import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../../DPGraph/Span.bend as Span
import ../../Core/Syntax.bend as Syntax
import ../../Core/MCS.bend as MCS
import ../../Core/Groups.bend as Groups
import ../../Verification/Semantics.bend as Semantics
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Snapshot.bend as Snapshot

# Behavioral live-group projection, separate head/assignment/target reference
# observations, and nearest-owner inherited reference lookup
# (Juodisius et al. §5 Definitions 2–3, pinned 0.5.7 S3/S4/S9 and T8/T11).
# Canonical Lean references: Clafer/Behavioral/{GroupObservation,
# ReferenceObservation,InheritedReference}.lean.

# ---------------------------------------------------------------------------
# Data-first observation types, accessors, and constructors
# ---------------------------------------------------------------------------

# Resolved declaration reference kind over At(nc).
# [impl->req~behavioral-reference-atoms~1]
type RefKind<-nc: Nat> is Data:
  RKBasic{}
  RKSet{+tgt: FinLib.At(nc)}
  RKBag{+tgt: FinLib.At(nc)}

def ref_kind_of(-nc: Nat, +r: MCS.ReferenceTo<nc>) -> RefKind<nc>:
  match r:
    case MCS.RefBasic{}: RKBasic{}
    case MCS.RefSetTo{t}: RKSet{t}
    case MCS.RefBagTo{t}: RKBag{t}

def ref_kind_to_mcs(-nc: Nat, +r: RefKind<nc>) -> MCS.ReferenceTo<nc>:
  match r:
    case RKBasic{}: MCS.RefBasic{}
    case RKSet{t}: MCS.RefSetTo{t}
    case RKBag{t}: MCS.RefBagTo{t}

def ref_kind_is_basic(-nc: Nat, +r: RefKind<nc>) -> Bool:
  match r:
    case RKBasic{}: True{}
    case RKSet{_}: False{}
    case RKBag{_}: False{}

def ref_kind_target(-nc: Nat, +r: RefKind<nc>) -> Maybe<&2, FinLib.At(nc)>:
  match r:
    case RKBasic{}: None{}
    case RKSet{t}: Some{t}
    case RKBag{t}: Some{t}

# Current-state observation configuration pairing root, live mask, and relations.
# [impl->req~behavioral-snapshot-bridge~1]
# [impl->req~behavioral-identities~1]
type ObsConfig<-nc: Nat, -nu: Nat> is Data:
  ObsConfig{
    +root: FinLib.At(nu),
    +live: FinLib.Vec(Bool, nu),
    +rel: Groups.RelConfig<nc, nu>
  }

def obs_root(-nc: Nat, -nu: Nat, cfg: ObsConfig<nc, nu>) -> FinLib.At(nu):
  match cfg:
    case ObsConfig{r, _, _}: r

def obs_live(-nc: Nat, -nu: Nat, cfg: ObsConfig<nc, nu>) -> FinLib.Vec(Bool, nu):
  match cfg:
    case ObsConfig{_, lv, _}: lv

def obs_rel(-nc: Nat, -nu: Nat, cfg: ObsConfig<nc, nu>) -> Groups.RelConfig<nc, nu>:
  match cfg:
    case ObsConfig{_, _, rl}: rl

# Lift a static structural candidate into an all-live observation config.
# [impl->req~behavioral-snapshot-bridge~1]
def obs_of_cand(+nc: Nat, +nu: Nat, +cand: Semantics.FinCandidate<nc, nu>) ->
    ObsConfig<nc, nu>:
  ObsConfig{
    Semantics.cand_root(nc, nu, cand),
    Snapshot.all_true(nu),
    Semantics.cand_rel(nc, nu, cand)
  }

# Lift one finite-lasso trace slot into an observation config.
# [impl->req~behavioral-snapshot-bridge~1]
def obs_of_slot(+nc: Nat, +nu: Nat, +last: Nat, +core: MCS.EffectiveCore<nc>,
    +tr: Trace.LassoTrace<nc, nu, last>, +s: FinLib.At(1n+last)) -> ObsConfig<nc, nu>:
  ObsConfig{
    Trace.ids_root(nc, nu, Trace.trace_ids(nc, nu, last, tr)),
    FinLib.get(FinLib.Vec(Bool, nu), 1n+last, Trace.trace_live(nc, nu, last, tr), s),
    Trace.raw_rel_at_slot(nc, nu, last, core, tr, s)
  }

# Result of nearest-declared reference lookup along the super chain.
# [impl->req~behavioral-inherited-reference-observation~1]
type OwnerResult<-nc: Nat> is Data:
  NoOwner{}
  FoundOwner{+owner: FinLib.At(nc), +tgt: FinLib.At(nc), +is_set: Bool}

def owner_res_owner(-nc: Nat, +fb: FinLib.At(nc), r: OwnerResult<nc>) -> FinLib.At(nc):
  match r:
    case NoOwner{}: fb
    case FoundOwner{ow, _, _}: ow

def owner_res_tgt(-nc: Nat, +fb: FinLib.At(nc), r: OwnerResult<nc>) -> FinLib.At(nc):
  match r:
    case NoOwner{}: fb
    case FoundOwner{_, t, _}: t

def owner_res_is_set(-nc: Nat, r: OwnerResult<nc>) -> Bool:
  match r:
    case NoOwner{}: False{}
    case FoundOwner{_, _, s}: s

def owner_res_eq(+nc: Nat, +a: OwnerResult<nc>, +b: OwnerResult<nc>) -> Bool:
  match a b:
    case NoOwner{} NoOwner{}: True{}
    case FoundOwner{o1, t1, s1} FoundOwner{o2, t2, s2}:
      Bool.and(FinLib.fin_eq(nc, o1, o2),
        Bool.and(FinLib.fin_eq(nc, t1, t2), Logic.bool_eq(s1, s2)))
    case _ _: False{}

def OwnerIsNone(-nc: Nat, r: OwnerResult<nc>) -> Data:
  match r:
    case NoOwner{}: Unit
    case FoundOwner{_, _, _}: Empty

def no_owner_found_empty(-nc: Nat, -ow: FinLib.At(nc), -tgt: FinLib.At(nc), -s: Bool,
    h: {NoOwner{} == FoundOwner{ow, tgt, s} : OwnerResult<nc>}) -> Empty:
  %h : OwnerIsNone(nc, _)
  Unit{}

def no_owner_found_absurd(-nc: Nat, -ow: FinLib.At(nc), -tgt: FinLib.At(nc), -s: Bool,
    h: {NoOwner{} == FoundOwner{ow, tgt, s} : OwnerResult<nc>}, -R: Type) -> R:
  Empty.absurd(R, no_owner_found_empty(nc, ow, tgt, s, h))

def make_nonbasic_ref(-nc: Nat, +tgt: FinLib.At(nc), +is_set: Bool) -> MCS.ReferenceTo<nc>:
  match is_set:
    case True{}: MCS.RefSetTo{tgt}
    case False{}: MCS.RefBagTo{tgt}

def ref_to_owner(-nc: Nat, +d: FinLib.At(nc), +r: MCS.ReferenceTo<nc>) -> OwnerResult<nc>:
  match r:
    case MCS.RefBasic{}: NoOwner{}
    case MCS.RefSetTo{t}: FoundOwner{d, t, True{}}
    case MCS.RefBagTo{t}: FoundOwner{d, t, False{}}

# Head-preserving (head, target) reference assignment pair.
# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-identities~1]
type AssignPair<-nu: Nat> is Data:
  AssignPair{+head: FinLib.At(nu), +tgt: FinLib.At(nu)}

def assign_head(-nu: Nat, a: AssignPair<nu>) -> FinLib.At(nu):
  match a:
    case AssignPair{h, _}: h

def assign_tgt(-nu: Nat, a: AssignPair<nu>) -> FinLib.At(nu):
  match a:
    case AssignPair{_, t}: t

def assign_pair_eq(+nu: Nat, +a: AssignPair<nu>, +b: AssignPair<nu>) -> Bool:
  match a b:
    case AssignPair{h1, t1} AssignPair{h2, t2}:
      Bool.and(FinLib.fin_eq(nu, h1, h2), FinLib.fin_eq(nu, t1, t2))

# ---------------------------------------------------------------------------
# Live-restricted group observation and Theorem 1 (group_live_count_agrees)
# ---------------------------------------------------------------------------

# Restricts D6 own+inherited child-object union mask to cfg.live.
# [impl->req~behavioral-snapshot-bridge~1]
# [impl->req~clafer-compile-groups~1]
def group_live_child_mask(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: ObsConfig<nc, nu>, +p: FinLib.At(nc), +x: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  Semantics.vec_and(nu,
    Groups.child_objects_mask(nc, nu, fam, obs_rel(nc, nu, cfg), p, x),
    obs_live(nc, nu, cfg))

def contains_live_over(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +live: FinLib.Vec(Bool, nu), +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(
            Semantics.mat_typed_bool(nu, nu, live, live, Semantics.contains_mat(nc, nu, rel, d)),
            contains_live_over(nc, nu, rel, live, k, tl))

# Checks that every contains[d][p][x] endpoint lies inside cfg.live.
# [impl->req~behavioral-snapshot-bridge~1]
def contains_live_bool(+nc: Nat, +nu: Nat, +cfg: ObsConfig<nc, nu>) -> Bool:
  contains_live_over(nc, nu, obs_rel(nc, nu, cfg), obs_live(nc, nu, cfg), nc, FinLib.indices(nc))

def vec_and_false_l(+nu: Nat, +b: FinLib.Vec(Bool, nu)) ->
    {Semantics.vec_and(nu, Groups.vec_false(nu), b) == Groups.vec_false(nu) : FinLib.Vec(Bool, nu)}:
  match nu:
    case 0n:
      match b:
        case FinLib.VNil{}: {==}
    case 1n+k:
      match b:
        case FinLib.Cell{_, tb}:
          Equal.cong(FinLib.Vec(Bool, k), FinLib.Vec(Bool, 1n+k),
            t => FinLib.Cell{False{}, t},
            Semantics.vec_and(k, Groups.vec_false(k), tb), Groups.vec_false(k),
            vec_and_false_l(k, tb))

def bool_and_or_distrib_r(+a: Bool, +b: Bool, +c: Bool) ->
    {Bool.and(Bool.or(a, b), c) == Bool.or(Bool.and(a, c), Bool.and(b, c)) : Bool}:
  match a b c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def vec_and_or_distrib_r(+nu: Nat, +a: FinLib.Vec(Bool, nu),
    +b: FinLib.Vec(Bool, nu), +c: FinLib.Vec(Bool, nu)) ->
    {Semantics.vec_and(nu, Groups.vec_or(nu, a, b), c) ==
     Groups.vec_or(nu, Semantics.vec_and(nu, a, c), Semantics.vec_and(nu, b, c)) :
     FinLib.Vec(Bool, nu)}:
  match nu:
    case 0n:
      match a b c:
        case FinLib.VNil{} FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+k:
      match a b c:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb} FinLib.Cell{hc, tc}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, k),
            Bool.and(Bool.or(ha, hb), hc), Bool.or(Bool.and(ha, hc), Bool.and(hb, hc)),
            Semantics.vec_and(k, Groups.vec_or(k, ta, tb), tc),
            Groups.vec_or(k, Semantics.vec_and(k, ta, tc), Semantics.vec_and(k, tb, tc)),
            bool_and_or_distrib_r(ha, hb, hc),
            vec_and_or_distrib_r(k, ta, tb, tc))

def vec_and_select_row(+nu: Nat, +cond: Bool, +row: FinLib.Vec(Bool, nu),
    +live: FinLib.Vec(Bool, nu)) ->
    {Semantics.vec_and(nu, Groups.select_row(nu, cond, row), live) ==
     Groups.select_row(nu, cond, Semantics.vec_and(nu, row, live)) : FinLib.Vec(Bool, nu)}:
  match cond:
    case True{}: {==}
    case False{}: vec_and_false_l(nu, live)

def row_typed_subset_tgt(+nu: Nat, +src_ok: Bool, +tgt: FinLib.Vec(Bool, nu),
    +row: FinLib.Vec(Bool, nu),
    +h: {Semantics.row_typed_bool(nu, src_ok, tgt, row) == True{} : Bool}) ->
    {Semantics.vec_and(nu, row, tgt) == row : FinLib.Vec(Bool, nu)}:
  match src_ok:
    case False{}:
      +ef: {row == Groups.vec_false(nu) : FinLib.Vec(Bool, nu)} =
        Semantics.vec_bool_eq_sound(nu, row, Groups.vec_false(nu), h)
      %Equal.sym(FinLib.Vec(Bool, nu), row, Groups.vec_false(nu), ef) :
        {Semantics.vec_and(nu, _, tgt) == _ : FinLib.Vec(Bool, nu)}
      vec_and_false_l(nu, tgt)
    case True{}:
      Semantics.vec_bool_eq_sound(nu, Semantics.vec_and(nu, row, tgt), row, h)

def contains_live_at(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +live: FinLib.Vec(Bool, nu), +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m),
    +h: {contains_live_over(nc, nu, rel, live, m, ds) == True{} : Bool},
    +c: FinLib.At(nc), +hmem: {Span.vec_mem_fin(nc, m, c, ds) == True{} : Bool}) ->
    {Semantics.mat_typed_bool(nu, nu, live, live, Semantics.contains_mat(nc, nu, rel, c)) ==
     True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {Semantics.mat_typed_bool(nu, nu, live, live, Semantics.contains_mat(nc, nu, rel, c)) ==
         True{} : Bool})
    case 1n+k:
      match ds:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(nc, c, hd), Span.vec_mem_fin(nc, k, c, tl),
            {Semantics.mat_typed_bool(nu, nu, live, live, Semantics.contains_mat(nc, nu, rel, c)) ==
             True{} : Bool}, hmem,
            heq =>
              +ec: {c == hd : FinLib.At(nc)} = FinLib.fin_eq_sound(nc, c, hd, heq)
              %Equal.sym(FinLib.At(nc), c, hd, ec) :
                {Semantics.mat_typed_bool(nu, nu, live, live, Semantics.contains_mat(nc, nu, rel, _)) ==
                 True{} : Bool}
              Logic.and_left(
                Semantics.mat_typed_bool(nu, nu, live, live, Semantics.contains_mat(nc, nu, rel, hd)),
                contains_live_over(nc, nu, rel, live, k, tl), h),
            hrest =>
              contains_live_at(nc, nu, rel, live, k, tl,
                Logic.and_right(
                  Semantics.mat_typed_bool(nu, nu, live, live, Semantics.contains_mat(nc, nu, rel, hd)),
                  contains_live_over(nc, nu, rel, live, k, tl), h),
                c, hrest))

def contains_row_live_subset(+nc: Nat, +nu: Nat, +cfg: ObsConfig<nc, nu>,
    +hlive: {contains_live_bool(nc, nu, cfg) == True{} : Bool},
    +c: FinLib.At(nc), +x: FinLib.At(nu)) ->
    {Semantics.vec_and(nu, Groups.contains_row(nc, nu, obs_rel(nc, nu, cfg), c, x),
       obs_live(nc, nu, cfg)) ==
     Groups.contains_row(nc, nu, obs_rel(nc, nu, cfg), c, x) : FinLib.Vec(Bool, nu)}:
  +rel: Groups.RelConfig<nc, nu> = obs_rel(nc, nu, cfg)
  +lv: FinLib.Vec(Bool, nu) = obs_live(nc, nu, cfg)
  +hm: {Semantics.mat_typed_bool(nu, nu, lv, lv, Semantics.contains_mat(nc, nu, rel, c)) ==
        True{} : Bool} =
    contains_live_at(nc, nu, rel, lv, nc, FinLib.indices(nc), hlive, c, Span.vec_mem_indices(nc, c))
  row_typed_subset_tgt(nu, FinLib.get(Bool, nu, lv, x), lv,
    Groups.contains_row(nc, nu, rel, c, x),
    Snapshot.mat_typed_at(nu, nu, lv, lv, Semantics.contains_mat(nc, nu, rel, c), hm, x))

def group_live_mask_agrees_over(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: ObsConfig<nc, nu>, +p: FinLib.At(nc), +x: FinLib.At(nu),
    +hlive: {contains_live_bool(nc, nu, cfg) == True{} : Bool},
    +m: Nat, +cs: FinLib.Vec(FinLib.At(nc), m)) ->
    {Semantics.vec_and(nu,
       Groups.child_objects_mask_over(nc, nu, fam, obs_rel(nc, nu, cfg), p, x, m, cs),
       obs_live(nc, nu, cfg)) ==
     Groups.child_objects_mask_over(nc, nu, fam, obs_rel(nc, nu, cfg), p, x, m, cs) :
     FinLib.Vec(Bool, nu)}:
  match m:
    case 0n: vec_and_false_l(nu, obs_live(nc, nu, cfg))
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          +rel: Groups.RelConfig<nc, nu> = obs_rel(nc, nu, cfg)
          +lv: FinLib.Vec(Bool, nu) = obs_live(nc, nu, cfg)
          +flag: Bool = Groups.parent_is_ancestor(nc, fam, p, c)
          +row: FinLib.Vec(Bool, nu) = Groups.contains_row(nc, nu, rel, c, x)
          +sel: FinLib.Vec(Bool, nu) = Groups.select_row(nu, flag, row)
          +rest: FinLib.Vec(Bool, nu) = Groups.child_objects_mask_over(nc, nu, fam, rel, p, x, k, tl)
          +esel: {Semantics.vec_and(nu, sel, lv) == sel : FinLib.Vec(Bool, nu)} =
            Equal.trans(FinLib.Vec(Bool, nu),
              Semantics.vec_and(nu, sel, lv),
              Groups.select_row(nu, flag, Semantics.vec_and(nu, row, lv)),
              sel,
              vec_and_select_row(nu, flag, row, lv),
              Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu),
                v => Groups.select_row(nu, flag, v),
                Semantics.vec_and(nu, row, lv), row,
                contains_row_live_subset(nc, nu, cfg, hlive, c, x)))
          Equal.trans(FinLib.Vec(Bool, nu),
            Semantics.vec_and(nu, Groups.vec_or(nu, sel, rest), lv),
            Groups.vec_or(nu, Semantics.vec_and(nu, sel, lv), Semantics.vec_and(nu, rest, lv)),
            Groups.vec_or(nu, sel, rest),
            vec_and_or_distrib_r(nu, sel, rest, lv),
            Groups.vec_or_congr(nu,
              Semantics.vec_and(nu, sel, lv), sel,
              Semantics.vec_and(nu, rest, lv), rest,
              esel,
              group_live_mask_agrees_over(nc, nu, fam, cfg, p, x, hlive, k, tl)))

def group_live_mask_agrees(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: ObsConfig<nc, nu>, +p: FinLib.At(nc), +x: FinLib.At(nu),
    +hlive: {contains_live_bool(nc, nu, cfg) == True{} : Bool}) ->
    {group_live_child_mask(nc, nu, fam, cfg, p, x) ==
     Groups.child_objects_mask(nc, nu, fam, obs_rel(nc, nu, cfg), p, x) : FinLib.Vec(Bool, nu)}:
  group_live_mask_agrees_over(nc, nu, fam, cfg, p, x, hlive, nc, FinLib.indices(nc))

# Law 1: when all contains endpoints are live, live-projected and raw D6 group
# child-object counts agree identically (Clafer/Behavioral/GroupObservation.lean).
# [proof->req~behavioral-snapshot-bridge~1]
# [proof->req~clafer-compile-groups~1]
def group_live_count_agrees(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: ObsConfig<nc, nu>, +p: FinLib.At(nc), +x: FinLib.At(nu),
    +hlive: {contains_live_bool(nc, nu, cfg) == True{} : Bool}) ->
    {FinLib.count_true(nu, group_live_child_mask(nc, nu, fam, cfg, p, x)) ==
     FinLib.count_true(nu, Groups.child_objects_mask(nc, nu, fam, obs_rel(nc, nu, cfg), p, x)) :
     Nat}:
  Equal.cong(FinLib.Vec(Bool, nu), Nat, v => FinLib.count_true(nu, v),
    group_live_child_mask(nc, nu, fam, cfg, p, x),
    Groups.child_objects_mask(nc, nu, fam, obs_rel(nc, nu, cfg), p, x),
    group_live_mask_agrees(nc, nu, fam, cfg, p, x, hlive))

# ---------------------------------------------------------------------------
# Separate heads, assignments, targets observations and Theorem 2
# ---------------------------------------------------------------------------

# Live heads h of declaration d owned by live parent p.
# [impl->req~behavioral-snapshot-bridge~1]
# [impl->req~behavioral-reference-atoms~1]
def obs_heads(+nc: Nat, +nu: Nat, +cfg: ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +p: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  Groups.select_row(nu,
    FinLib.get(Bool, nu, obs_live(nc, nu, cfg), p),
    Semantics.vec_and(nu,
      Groups.contains_row(nc, nu, obs_rel(nc, nu, cfg), d, p),
      Semantics.vec_and(nu,
        Groups.head_mask(nc, nu, obs_rel(nc, nu, cfg), d),
        obs_live(nc, nu, cfg))))

def cons_assign_if(-nu: Nat, +cond: Bool, +pair: AssignPair<nu>,
    +rest: List<&2, AssignPair<nu>>) -> List<&2, AssignPair<nu>>:
  match cond:
    case True{}: pair <> rest
    case False{}: rest

def select_assigns(-nu: Nat, +cond: Bool, +xs: List<&2, AssignPair<nu>>) ->
    List<&2, AssignPair<nu>>:
  match cond:
    case True{}: xs
    case False{}: Nil{}

def obs_assign_for_head(+nc: Nat, +nu: Nat, +cfg: ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +h: FinLib.At(nu),
    +m: Nat, +ts: FinLib.Vec(FinLib.At(nu), m)) -> List<&2, AssignPair<nu>>:
  match m:
    case 0n: Nil{}
    case 1n+k:
      match ts:
        case FinLib.Cell{t, tl}:
          cons_assign_if(nu,
            Bool.and(FinLib.get(Bool, nu, obs_live(nc, nu, cfg), t),
              Groups.deref_at(nc, nu, obs_rel(nc, nu, cfg), d, h, t)),
            AssignPair{h, t},
            obs_assign_for_head(nc, nu, cfg, d, h, k, tl))

def obs_assignments_over(+nc: Nat, +nu: Nat, +cfg: ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +hmask: FinLib.Vec(Bool, nu),
    +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m)) -> List<&2, AssignPair<nu>>:
  match m:
    case 0n: Nil{}
    case 1n+k:
      match hs:
        case FinLib.Cell{h, tl}:
          List.append(&2, AssignPair<nu>,
            select_assigns(nu,
              FinLib.get(Bool, nu, hmask, h),
              obs_assign_for_head(nc, nu, cfg, d, h, nu, FinLib.indices(nu))),
            obs_assignments_over(nc, nu, cfg, d, hmask, k, tl))

# Head-preserving (h, t) assignment pairs for live h in obs_heads(d, p) and live t.
# Distinct bag heads sharing a target stay separate AssignPair entries.
# [impl->req~behavioral-snapshot-bridge~1]
# [impl->req~behavioral-reference-atoms~1]
def obs_assignments(+nc: Nat, +nu: Nat, +cfg: ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +p: FinLib.At(nu)) -> List<&2, AssignPair<nu>>:
  obs_assignments_over(nc, nu, cfg, d, obs_heads(nc, nu, cfg, d, p), nu, FinLib.indices(nu))

def obs_targets_over(+nc: Nat, +nu: Nat, +cfg: ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +hmask: FinLib.Vec(Bool, nu),
    +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m)) -> FinLib.Vec(Bool, nu):
  match m:
    case 0n: Groups.vec_false(nu)
    case 1n+k:
      match hs:
        case FinLib.Cell{h, tl}:
          Groups.vec_or(nu,
            Groups.select_row(nu,
              FinLib.get(Bool, nu, hmask, h),
              Semantics.vec_and(nu,
                Groups.deref_row(nc, nu, obs_rel(nc, nu, cfg), d, h),
                obs_live(nc, nu, cfg))),
            obs_targets_over(nc, nu, cfg, d, hmask, k, tl))

# Distinct live target image mask for obs_heads(d, p) (set image, not bag count).
# [impl->req~behavioral-snapshot-bridge~1]
# [impl->req~behavioral-reference-atoms~1]
def obs_targets(+nc: Nat, +nu: Nat, +cfg: ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +p: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  obs_targets_over(nc, nu, cfg, d, obs_heads(nc, nu, cfg, d, p), nu, FinLib.indices(nu))

# Law 2: an absent parent owns an empty observed head mask.
# [proof->req~behavioral-snapshot-bridge~1]
def absent_parent_heads_empty(+nc: Nat, +nu: Nat, +cfg: ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +p: FinLib.At(nu),
    +habs: {FinLib.get(Bool, nu, obs_live(nc, nu, cfg), p) == False{} : Bool}) ->
    {obs_heads(nc, nu, cfg, d, p) == Groups.vec_false(nu) : FinLib.Vec(Bool, nu)}:
  Equal.cong(Bool, FinLib.Vec(Bool, nu),
    b => Groups.select_row(nu, b,
      Semantics.vec_and(nu,
        Groups.contains_row(nc, nu, obs_rel(nc, nu, cfg), d, p),
        Semantics.vec_and(nu,
          Groups.head_mask(nc, nu, obs_rel(nc, nu, cfg), d),
          obs_live(nc, nu, cfg)))),
    FinLib.get(Bool, nu, obs_live(nc, nu, cfg), p), False{}, habs)

# ---------------------------------------------------------------------------
# Inherited reference owner lookup and Theorems 3, 4, 5, 6
# ---------------------------------------------------------------------------

def lookup_owner_ref_step(-nc: Nat, +d: FinLib.At(nc),
    +r: MCS.ReferenceTo<nc>, +fallback: OwnerResult<nc>) -> OwnerResult<nc>:
  match r:
    case MCS.RefSetTo{t}: FoundOwner{d, t, True{}}
    case MCS.RefBagTo{t}: FoundOwner{d, t, False{}}
    case MCS.RefBasic{}: fallback

def lookup_owner_steps_opt(+nc: Nat, +steps: Nat,
    +refs: FinLib.Vec(MCS.ReferenceTo<nc>, nc),
    +supers: FinLib.Vec(Maybe<&2, FinLib.At(nc)>, nc),
    +md: Maybe<&2, FinLib.At(nc)>) -> OwnerResult<nc>:
  match steps:
    case 0n: NoOwner{}
    case 1n+k:
      match md:
        case None{}: NoOwner{}
        case Some{d}:
          lookup_owner_ref_step(nc, d,
            FinLib.get(MCS.ReferenceTo<nc>, nc, refs, d),
            lookup_owner_steps_opt(nc, k, refs, supers,
              FinLib.get(Maybe<&2, FinLib.At(nc)>, nc, supers, d)))

# Bounded nearest-declared reference lookup along the super chain.
# [impl->req~behavioral-inherited-reference-observation~1]
def lookup_owner_steps(+nc: Nat, +steps: Nat,
    +refs: FinLib.Vec(MCS.ReferenceTo<nc>, nc),
    +supers: FinLib.Vec(Maybe<&2, FinLib.At(nc)>, nc),
    +d: FinLib.At(nc)) -> OwnerResult<nc>:
  lookup_owner_steps_opt(nc, steps, refs, supers, Some{d})

# Nearest reference owner lookup over Family<nc> with nc fuel steps.
# [impl->req~behavioral-inherited-reference-observation~1]
def lookup_owner(+nc: Nat, +fam: MCS.Family<nc>, +d: FinLib.At(nc)) -> OwnerResult<nc>:
  lookup_owner_steps(nc, nc, MCS.fam_reference(nc, fam), MCS.fam_super(nc, fam), d)

def inherited_deref_from(+nc: Nat, +nu: Nat, +cfg: ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +t: FinLib.At(nu),
    +ow_res: OwnerResult<nc>) -> Bool:
  match ow_res:
    case NoOwner{}: False{}
    case FoundOwner{ow, _, _}:
      Bool.and(FinLib.get(Bool, nu, obs_live(nc, nu, cfg), h),
        Bool.and(FinLib.get(Bool, nu, obs_live(nc, nu, cfg), t),
          Bool.and(Groups.in_head(nc, nu, obs_rel(nc, nu, cfg), d, h),
            Groups.deref_at(nc, nu, obs_rel(nc, nu, cfg), ow, h, t))))

# Inherited dereference restricts the nearest owner's deref relation to head[d]
# and live endpoints (Clafer/Behavioral/InheritedReference.lean).
# [impl->req~behavioral-inherited-reference-observation~1]
# [impl->req~behavioral-reference-atoms~1]
def inherited_deref(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: ObsConfig<nc, nu>, +d: FinLib.At(nc),
    +h: FinLib.At(nu), +t: FinLib.At(nu)) -> Bool:
  inherited_deref_from(nc, nu, cfg, d, h, t, lookup_owner(nc, fam, d))

def absent_head_from(+nc: Nat, +nu: Nat, +cfg: ObsConfig<nc, nu>,
    +d: FinLib.At(nc), +h: FinLib.At(nu), +t: FinLib.At(nu),
    +ow_res: OwnerResult<nc>,
    +habs: {FinLib.get(Bool, nu, obs_live(nc, nu, cfg), h) == False{} : Bool}) ->
    {inherited_deref_from(nc, nu, cfg, d, h, t, ow_res) == False{} : Bool}:
  match ow_res:
    case NoOwner{}: {==}
    case FoundOwner{ow, _, _}:
      %Equal.sym(Bool, FinLib.get(Bool, nu, obs_live(nc, nu, cfg), h), False{}, habs) :
        {Bool.and(_,
           Bool.and(FinLib.get(Bool, nu, obs_live(nc, nu, cfg), t),
             Bool.and(Groups.in_head(nc, nu, obs_rel(nc, nu, cfg), d, h),
               Groups.deref_at(nc, nu, obs_rel(nc, nu, cfg), ow, h, t)))) == False{} : Bool}
      {==}

# Law 3: an absent head has no inherited dereference target.
# [proof->req~behavioral-inherited-reference-observation~1]
# [proof->req~behavioral-snapshot-bridge~1]
def absent_head_no_deref(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: ObsConfig<nc, nu>, +d: FinLib.At(nc),
    +h: FinLib.At(nu), +t: FinLib.At(nu),
    +habs: {FinLib.get(Bool, nu, obs_live(nc, nu, cfg), h) == False{} : Bool}) ->
    {inherited_deref(nc, nu, fam, cfg, d, h, t) == False{} : Bool}:
  absent_head_from(nc, nu, cfg, d, h, t, lookup_owner(nc, fam, d), habs)

def found_owner_eq_owner(+nc: Nat,
    +o1: FinLib.At(nc), +t1: FinLib.At(nc), +s1: Bool,
    +o2: FinLib.At(nc), +t2: FinLib.At(nc), +s2: Bool,
    h: {FoundOwner{o1, t1, s1} == FoundOwner{o2, t2, s2} : OwnerResult<nc>}) ->
    {o1 == o2 : FinLib.At(nc)}:
  Equal.cong(OwnerResult<nc>, FinLib.At(nc), r => owner_res_owner(nc, o1, r),
    FoundOwner{o1, t1, s1}, FoundOwner{o2, t2, s2}, h)

def found_owner_eq_tgt(+nc: Nat,
    +o1: FinLib.At(nc), +t1: FinLib.At(nc), +s1: Bool,
    +o2: FinLib.At(nc), +t2: FinLib.At(nc), +s2: Bool,
    h: {FoundOwner{o1, t1, s1} == FoundOwner{o2, t2, s2} : OwnerResult<nc>}) ->
    {t1 == t2 : FinLib.At(nc)}:
  Equal.cong(OwnerResult<nc>, FinLib.At(nc), r => owner_res_tgt(nc, t1, r),
    FoundOwner{o1, t1, s1}, FoundOwner{o2, t2, s2}, h)

def found_owner_eq_is_set(+nc: Nat,
    +o1: FinLib.At(nc), +t1: FinLib.At(nc), +s1: Bool,
    +o2: FinLib.At(nc), +t2: FinLib.At(nc), +s2: Bool,
    h: {FoundOwner{o1, t1, s1} == FoundOwner{o2, t2, s2} : OwnerResult<nc>}) ->
    {s1 == s2 : Bool}:
  Equal.cong(OwnerResult<nc>, Bool, r => owner_res_is_set(nc, r),
    FoundOwner{o1, t1, s1}, FoundOwner{o2, t2, s2}, h)

def found_owner_inj(+nc: Nat,
    +o1: FinLib.At(nc), +t1: FinLib.At(nc), +s1: Bool,
    +o2: FinLib.At(nc), +t2: FinLib.At(nc), +s2: Bool,
    +h: {FoundOwner{o1, t1, s1} == FoundOwner{o2, t2, s2} : OwnerResult<nc>}) ->
    Logic.And({o1 == o2 : FinLib.At(nc)},
      Logic.And({t1 == t2 : FinLib.At(nc)}, {s1 == s2 : Bool})):
  (found_owner_eq_owner(nc, o1, t1, s1, o2, t2, s2, h),
   (found_owner_eq_tgt(nc, o1, t1, s1, o2, t2, s2, h),
    found_owner_eq_is_set(nc, o1, t1, s1, o2, t2, s2, h)))

# Law 4: functional uniqueness of nearest reference owner lookup.
# [proof->req~behavioral-inherited-reference-observation~1]
def owner_unique(+nc: Nat, +fam: MCS.Family<nc>, +d: FinLib.At(nc),
    +o1: FinLib.At(nc), +t1: FinLib.At(nc), +s1: Bool,
    +o2: FinLib.At(nc), +t2: FinLib.At(nc), +s2: Bool,
    h1: {lookup_owner(nc, fam, d) == FoundOwner{o1, t1, s1} : OwnerResult<nc>},
    h2: {lookup_owner(nc, fam, d) == FoundOwner{o2, t2, s2} : OwnerResult<nc>}) ->
    Logic.And({o1 == o2 : FinLib.At(nc)},
      Logic.And({t1 == t2 : FinLib.At(nc)}, {s1 == s2 : Bool})):
  found_owner_inj(nc, o1, t1, s1, o2, t2, s2,
    Equal.trans(OwnerResult<nc>,
      FoundOwner{o1, t1, s1}, lookup_owner(nc, fam, d), FoundOwner{o2, t2, s2},
      Equal.sym(OwnerResult<nc>, lookup_owner(nc, fam, d), FoundOwner{o1, t1, s1}, h1),
      h2))

def owner_step_nearest_ref(+nc: Nat, +d: FinLib.At(nc), +r: MCS.ReferenceTo<nc>,
    +fb: OwnerResult<nc>,
    +hnb: {MCS.ref_to_is_basic(nc, r) == False{} : Bool}) ->
    {lookup_owner_ref_step(nc, d, r, fb) == ref_to_owner(nc, d, r) : OwnerResult<nc>}:
  match r:
    case MCS.RefBasic{}:
      Logic.bool_absurd(hnb, {fb == NoOwner{} : OwnerResult<nc>})
    case MCS.RefSetTo{_}: {==}
    case MCS.RefBagTo{_}: {==}

# Companion to Law 4: a declaration with its own non-basic reference stops
# lookup immediately and returns itself as owner.
# [proof->req~behavioral-inherited-reference-observation~1]
def owner_step_nearest(+nc: Nat, +fam: MCS.Family<nc>, +d: FinLib.At(nc),
    +hnb: {MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d)) == False{} : Bool}) ->
    {lookup_owner(nc, fam, d) == ref_to_owner(nc, d, MCS.reference_of(nc, fam, d)) :
     OwnerResult<nc>}:
  match nc:
    case 0n:
      Empty.absurd(
        {lookup_owner(0n, fam, d) == ref_to_owner(0n, d, MCS.reference_of(0n, fam, d)) :
         OwnerResult<0n>}, d)
    case 1n+k:
      owner_step_nearest_ref(1n+k, d, MCS.reference_of(1n+k, fam, d),
        lookup_owner_steps_opt(1n+k, k, MCS.fam_reference(1n+k, fam), MCS.fam_super(1n+k, fam),
          MCS.super_of(1n+k, fam, d)), hnb)

# Law 5: a declared set/bag reference on d yields FoundOwner{d, t, is_set} immediately.
# [proof->req~behavioral-inherited-reference-observation~1]
def owner_declared_own(+k: Nat, +fam: MCS.Family<1n+k>,
    +d: FinLib.At(1n+k), +t: FinLib.At(1n+k), +is_set: Bool,
    +hr: {MCS.reference_of(1n+k, fam, d) == make_nonbasic_ref(1n+k, t, is_set) :
          MCS.ReferenceTo<1n+k>}) ->
    {lookup_owner(1n+k, fam, d) == FoundOwner{d, t, is_set} : OwnerResult<1n+k>}:
  match is_set:
    case True{}:
      %Equal.sym(MCS.ReferenceTo<1n+k>, MCS.reference_of(1n+k, fam, d), MCS.RefSetTo{t}, hr) :
        {lookup_owner_ref_step(1n+k, d, _,
           lookup_owner_steps_opt(1n+k, k, MCS.fam_reference(1n+k, fam), MCS.fam_super(1n+k, fam),
             MCS.super_of(1n+k, fam, d))) == FoundOwner{d, t, True{}} : OwnerResult<1n+k>}
      {==}
    case False{}:
      %Equal.sym(MCS.ReferenceTo<1n+k>, MCS.reference_of(1n+k, fam, d), MCS.RefBagTo{t}, hr) :
        {lookup_owner_ref_step(1n+k, d, _,
           lookup_owner_steps_opt(1n+k, k, MCS.fam_reference(1n+k, fam), MCS.fam_super(1n+k, fam),
             MCS.super_of(1n+k, fam, d))) == FoundOwner{d, t, False{}} : OwnerResult<1n+k>}
      {==}

# [proof->req~behavioral-inherited-reference-observation~1]
def owner_declared_own_set(+k: Nat, +fam: MCS.Family<1n+k>,
    +d: FinLib.At(1n+k), +t: FinLib.At(1n+k),
    +hr: {MCS.reference_of(1n+k, fam, d) == MCS.RefSetTo{t} : MCS.ReferenceTo<1n+k>}) ->
    {lookup_owner(1n+k, fam, d) == FoundOwner{d, t, True{}} : OwnerResult<1n+k>}:
  owner_declared_own(k, fam, d, t, True{}, hr)

# [proof->req~behavioral-inherited-reference-observation~1]
def owner_declared_own_bag(+k: Nat, +fam: MCS.Family<1n+k>,
    +d: FinLib.At(1n+k), +t: FinLib.At(1n+k),
    +hr: {MCS.reference_of(1n+k, fam, d) == MCS.RefBagTo{t} : MCS.ReferenceTo<1n+k>}) ->
    {lookup_owner(1n+k, fam, d) == FoundOwner{d, t, False{}} : OwnerResult<1n+k>}:
  owner_declared_own(k, fam, d, t, False{}, hr)

# Law 6: two views sharing a nearest reference owner agree on shared heads.
# [proof->req~behavioral-inherited-reference-observation~1]
def shared_head_views_agree(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +cfg: ObsConfig<nc, nu>, +d1: FinLib.At(nc), +d2: FinLib.At(nc),
    +ow: FinLib.At(nc), +tgt: FinLib.At(nc), +s1: Bool, +s2: Bool,
    +h: FinLib.At(nu), +t: FinLib.At(nu),
    +ho1: {lookup_owner(nc, fam, d1) == FoundOwner{ow, tgt, s1} : OwnerResult<nc>},
    +ho2: {lookup_owner(nc, fam, d2) == FoundOwner{ow, tgt, s2} : OwnerResult<nc>},
    +hh1: {Groups.in_head(nc, nu, obs_rel(nc, nu, cfg), d1, h) == True{} : Bool},
    +hh2: {Groups.in_head(nc, nu, obs_rel(nc, nu, cfg), d2, h) == True{} : Bool}) ->
    {inherited_deref(nc, nu, fam, cfg, d1, h, t) ==
     inherited_deref(nc, nu, fam, cfg, d2, h, t) : Bool}:
  %Equal.sym(OwnerResult<nc>, lookup_owner(nc, fam, d1), FoundOwner{ow, tgt, s1}, ho1) :
    {inherited_deref_from(nc, nu, cfg, d1, h, t, _) ==
     inherited_deref(nc, nu, fam, cfg, d2, h, t) : Bool}
  %Equal.sym(OwnerResult<nc>, lookup_owner(nc, fam, d2), FoundOwner{ow, tgt, s2}, ho2) :
    {inherited_deref_from(nc, nu, cfg, d1, h, t, FoundOwner{ow, tgt, s1}) ==
     inherited_deref_from(nc, nu, cfg, d2, h, t, _) : Bool}
  %Equal.sym(Bool, Groups.in_head(nc, nu, obs_rel(nc, nu, cfg), d1, h), True{}, hh1) :
    {Bool.and(FinLib.get(Bool, nu, obs_live(nc, nu, cfg), h),
       Bool.and(FinLib.get(Bool, nu, obs_live(nc, nu, cfg), t),
         Bool.and(_, Groups.deref_at(nc, nu, obs_rel(nc, nu, cfg), ow, h, t)))) ==
     inherited_deref_from(nc, nu, cfg, d2, h, t, FoundOwner{ow, tgt, s2}) : Bool}
  %Equal.sym(Bool, Groups.in_head(nc, nu, obs_rel(nc, nu, cfg), d2, h), True{}, hh2) :
    {Bool.and(FinLib.get(Bool, nu, obs_live(nc, nu, cfg), h),
       Bool.and(FinLib.get(Bool, nu, obs_live(nc, nu, cfg), t),
         Groups.deref_at(nc, nu, obs_rel(nc, nu, cfg), ow, h, t))) ==
     Bool.and(FinLib.get(Bool, nu, obs_live(nc, nu, cfg), h),
       Bool.and(FinLib.get(Bool, nu, obs_live(nc, nu, cfg), t),
         Bool.and(_, Groups.deref_at(nc, nu, obs_rel(nc, nu, cfg), ow, h, t)))) : Bool}
  {==}

# ---------------------------------------------------------------------------
# Owner ancestry, declared-reference witness, and Supported-core lemmas
# (reused by Structural.bend and Wave 2 proofs)
# ---------------------------------------------------------------------------

def owner_steps_ancestor_ref(+nc: Nat, +fam: MCS.Family<nc>, +k: Nat,
    +d: FinLib.At(nc), +ow: FinLib.At(nc), +tgt: FinLib.At(nc), +is_set: Bool,
    +r: MCS.ReferenceTo<nc>,
    +ho: {lookup_owner_ref_step(nc, d, r,
            lookup_owner_steps_opt(nc, k, MCS.fam_reference(nc, fam), MCS.fam_super(nc, fam),
              MCS.super_of(nc, fam, d))) ==
          FoundOwner{ow, tgt, is_set} : OwnerResult<nc>},
    ih: {lookup_owner_steps_opt(nc, k, MCS.fam_reference(nc, fam), MCS.fam_super(nc, fam),
           MCS.super_of(nc, fam, d)) ==
         FoundOwner{ow, tgt, is_set} : OwnerResult<nc>} ->
        {Groups.ancestor_step(nc, fam, k, MCS.super_of(nc, fam, d), ow) == True{} : Bool}) ->
    {Groups.ancestor_step(nc, fam, 1n+k, Some{d}, ow) == True{} : Bool}:
  match r:
    case MCS.RefSetTo{t}:
      %found_owner_eq_owner(nc, d, t, True{}, ow, tgt, is_set, ho) :
        {Groups.ancestor_step(nc, fam, 1n+k, Some{d}, _) == True{} : Bool}
      Groups.ancestor_step_refl(nc, fam, 1n+k, d)
    case MCS.RefBagTo{t}:
      %found_owner_eq_owner(nc, d, t, False{}, ow, tgt, is_set, ho) :
        {Groups.ancestor_step(nc, fam, 1n+k, Some{d}, _) == True{} : Bool}
      Groups.ancestor_step_refl(nc, fam, 1n+k, d)
    case MCS.RefBasic{}:
      Logic.or_right_true(FinLib.fin_eq(nc, d, ow),
        Groups.ancestor_step(nc, fam, k, MCS.super_of(nc, fam, d), ow),
        ih(ho))

def owner_steps_opt_ancestor(+nc: Nat, +fam: MCS.Family<nc>, +steps: Nat,
    +md: Maybe<&2, FinLib.At(nc)>, +ow: FinLib.At(nc), +tgt: FinLib.At(nc), +is_set: Bool,
    +ho: {lookup_owner_steps_opt(nc, steps, MCS.fam_reference(nc, fam), MCS.fam_super(nc, fam), md) ==
          FoundOwner{ow, tgt, is_set} : OwnerResult<nc>}) ->
    {Groups.ancestor_step(nc, fam, steps, md, ow) == True{} : Bool}:
  match steps:
    case 0n:
      no_owner_found_absurd(nc, ow, tgt, is_set, ho,
        {Groups.ancestor_step(nc, fam, 0n, md, ow) == True{} : Bool})
    case 1n+k:
      match md:
        case None{}:
          no_owner_found_absurd(nc, ow, tgt, is_set, ho,
            {Groups.ancestor_step(nc, fam, 1n+k, None{}, ow) == True{} : Bool})
        case Some{d}:
          owner_steps_ancestor_ref(nc, fam, k, d, ow, tgt, is_set,
            MCS.reference_of(nc, fam, d), ho,
            hs => owner_steps_opt_ancestor(nc, fam, k, MCS.super_of(nc, fam, d), ow, tgt, is_set, hs))

# [proof->req~behavioral-inherited-reference-observation~1]
def owner_is_ancestor(+nc: Nat, +fam: MCS.Family<nc>,
    +d: FinLib.At(nc), +ow: FinLib.At(nc), +tgt: FinLib.At(nc), +is_set: Bool,
    +ho: {lookup_owner(nc, fam, d) == FoundOwner{ow, tgt, is_set} : OwnerResult<nc>}) ->
    {Groups.ancestor_bool(nc, fam, d, ow) == True{} : Bool}:
  owner_steps_opt_ancestor(nc, fam, nc, Some{d}, ow, tgt, is_set, ho)

def rw_ref_from_found(+nc: Nat, +fam: MCS.Family<nc>,
    +d: FinLib.At(nc), +t: FinLib.At(nc), +s0: Bool,
    +ow: FinLib.At(nc), +tgt: FinLib.At(nc), +is_set: Bool,
    +hr: {MCS.reference_of(nc, fam, d) == make_nonbasic_ref(nc, t, s0) : MCS.ReferenceTo<nc>},
    +ho: {FoundOwner{d, t, s0} == FoundOwner{ow, tgt, is_set} : OwnerResult<nc>}) ->
    {MCS.reference_of(nc, fam, ow) == make_nonbasic_ref(nc, tgt, is_set) : MCS.ReferenceTo<nc>}:
  %found_owner_eq_owner(nc, d, t, s0, ow, tgt, is_set, ho) :
    {MCS.reference_of(nc, fam, _) == make_nonbasic_ref(nc, tgt, is_set) : MCS.ReferenceTo<nc>}
  %found_owner_eq_tgt(nc, d, t, s0, ow, tgt, is_set, ho) :
    {MCS.reference_of(nc, fam, d) == make_nonbasic_ref(nc, _, is_set) : MCS.ReferenceTo<nc>}
  %found_owner_eq_is_set(nc, d, t, s0, ow, tgt, is_set, ho) :
    {MCS.reference_of(nc, fam, d) == make_nonbasic_ref(nc, t, _) : MCS.ReferenceTo<nc>}
  hr

def owner_steps_has_ref_branch(+nc: Nat, +fam: MCS.Family<nc>, +k: Nat,
    +d: FinLib.At(nc), +ow: FinLib.At(nc), +tgt: FinLib.At(nc), +is_set: Bool,
    +r: MCS.ReferenceTo<nc>,
    +hr: {MCS.reference_of(nc, fam, d) == r : MCS.ReferenceTo<nc>},
    +ho: {lookup_owner_ref_step(nc, d, r,
            lookup_owner_steps_opt(nc, k, MCS.fam_reference(nc, fam), MCS.fam_super(nc, fam),
              MCS.super_of(nc, fam, d))) ==
          FoundOwner{ow, tgt, is_set} : OwnerResult<nc>},
    ih: {lookup_owner_steps_opt(nc, k, MCS.fam_reference(nc, fam), MCS.fam_super(nc, fam),
           MCS.super_of(nc, fam, d)) ==
         FoundOwner{ow, tgt, is_set} : OwnerResult<nc>} ->
        {MCS.reference_of(nc, fam, ow) == make_nonbasic_ref(nc, tgt, is_set) :
         MCS.ReferenceTo<nc>}) ->
    {MCS.reference_of(nc, fam, ow) == make_nonbasic_ref(nc, tgt, is_set) : MCS.ReferenceTo<nc>}:
  match r:
    case MCS.RefSetTo{t}:
      rw_ref_from_found(nc, fam, d, t, True{}, ow, tgt, is_set, hr, ho)
    case MCS.RefBagTo{t}:
      rw_ref_from_found(nc, fam, d, t, False{}, ow, tgt, is_set, hr, ho)
    case MCS.RefBasic{}: ih(ho)

def owner_steps_opt_has_ref(+nc: Nat, +fam: MCS.Family<nc>, +steps: Nat,
    +md: Maybe<&2, FinLib.At(nc)>, +ow: FinLib.At(nc), +tgt: FinLib.At(nc), +is_set: Bool,
    +ho: {lookup_owner_steps_opt(nc, steps, MCS.fam_reference(nc, fam), MCS.fam_super(nc, fam), md) ==
          FoundOwner{ow, tgt, is_set} : OwnerResult<nc>}) ->
    {MCS.reference_of(nc, fam, ow) == make_nonbasic_ref(nc, tgt, is_set) : MCS.ReferenceTo<nc>}:
  match steps:
    case 0n:
      no_owner_found_absurd(nc, ow, tgt, is_set, ho,
        {MCS.reference_of(nc, fam, ow) == make_nonbasic_ref(nc, tgt, is_set) :
         MCS.ReferenceTo<nc>})
    case 1n+k:
      match md:
        case None{}:
          no_owner_found_absurd(nc, ow, tgt, is_set, ho,
            {MCS.reference_of(nc, fam, ow) == make_nonbasic_ref(nc, tgt, is_set) :
             MCS.ReferenceTo<nc>})
        case Some{d}:
          owner_steps_has_ref_branch(nc, fam, k, d, ow, tgt, is_set,
            MCS.reference_of(nc, fam, d), {==}, ho,
            hs => owner_steps_opt_has_ref(nc, fam, k, MCS.super_of(nc, fam, d), ow, tgt, is_set, hs))

# [proof->req~behavioral-inherited-reference-observation~1]
def owner_has_ref(+nc: Nat, +fam: MCS.Family<nc>,
    +d: FinLib.At(nc), +ow: FinLib.At(nc), +tgt: FinLib.At(nc), +is_set: Bool,
    +ho: {lookup_owner(nc, fam, d) == FoundOwner{ow, tgt, is_set} : OwnerResult<nc>}) ->
    {MCS.reference_of(nc, fam, ow) == make_nonbasic_ref(nc, tgt, is_set) : MCS.ReferenceTo<nc>}:
  owner_steps_opt_has_ref(nc, fam, nc, Some{d}, ow, tgt, is_set, ho)

def nonbasic_ref_is_not_basic(+nc: Nat, +tgt: FinLib.At(nc), +is_set: Bool) ->
    {MCS.ref_to_is_basic(nc, make_nonbasic_ref(nc, tgt, is_set)) == False{} : Bool}:
  match is_set:
    case True{}: {==}
    case False{}: {==}

def owner_has_nonbasic_ref(+nc: Nat, +fam: MCS.Family<nc>,
    +d: FinLib.At(nc), +ow: FinLib.At(nc), +tgt: FinLib.At(nc), +is_set: Bool,
    +ho: {lookup_owner(nc, fam, d) == FoundOwner{ow, tgt, is_set} : OwnerResult<nc>}) ->
    {MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, ow)) == False{} : Bool}:
  %Equal.sym(MCS.ReferenceTo<nc>, MCS.reference_of(nc, fam, ow), make_nonbasic_ref(nc, tgt, is_set),
     owner_has_ref(nc, fam, d, ow, tgt, is_set, ho)) :
    {MCS.ref_to_is_basic(nc, _) == False{} : Bool}
  nonbasic_ref_is_not_basic(nc, tgt, is_set)

def supp_abstract_basic(+nc: Nat, +core: MCS.EffectiveCore<nc>,
    +hsupp: {MCS.core_supported_bool(nc, core) == True{} : Bool}, +d: FinLib.At(nc),
    +habs: {MCS.is_abstract_of(nc, MCS.core_family(nc, core), d) == True{} : Bool}) ->
    {MCS.ref_to_is_basic(nc, MCS.reference_of(nc, MCS.core_family(nc, core), d)) == True{} : Bool}:
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  +hd: {MCS.core_decl_supported_ok(nc, core, d) == True{} : Bool} =
    Snapshot.supp_over_at(nc, core, nc, FinLib.indices(nc), hsupp, d, Span.vec_mem_indices(nc, d))
  +b1: Bool = Bool.or(Syntax.origin_is_root(MCS.origin_of(nc, fam, d)),
    Syntax.origin_is_user(MCS.origin_of(nc, fam, d)))
  +ba_tail: Bool = Bool.and(MCS.no_child_of_over(nc, fam, d, nc, FinLib.indices(nc)),
    Bool.and(NatLib.range_eq(MCS.group_of(nc, core, d), NatLib.unrestricted()),
      Bool.or(NatLib.range_eq(MCS.multiplicity_of(nc, fam, d), NatLib.unrestricted()),
        Bool.and(NatLib.range_eq(MCS.multiplicity_of(nc, fam, d), NatLib.exact_range(0n)),
          MCS.no_concrete_desc_over(nc, fam, d, nc, FinLib.indices(nc))))))
  +ba_all: Bool = Bool.and(Syntax.maybe_is_none(FinLib.At(nc), MCS.parent_of(nc, fam, d)),
    Bool.and(MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d)), ba_tail))
  +b2: Bool = Logic.imp_bool(MCS.is_abstract_of(nc, fam, d), ba_all)
  +b3: Bool = Bool.and(MCS.supp_super_ok(nc, fam, d, MCS.super_of(nc, fam, d)),
    Bool.and(MCS.supp_target_ok(nc, fam, MCS.ref_to_target(nc, MCS.reference_of(nc, fam, d))),
      Logic.imp_bool(NatLib.is_lt(0n, NatLib.range_lo(MCS.group_of(nc, core, d))),
        MCS.has_child_of_over(nc, fam, d, nc, FinLib.indices(nc)))))
  +h2: {b2 == True{} : Bool} = Logic.and_left(b2, b3, Logic.and_right(b1, Bool.and(b2, b3), hd))
  +ha: {ba_all == True{} : Bool} = Logic.imp_sound(MCS.is_abstract_of(nc, fam, d), ba_all, h2, habs)
  Logic.and_left(MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d)), ba_tail,
    Logic.and_right(Syntax.maybe_is_none(FinLib.At(nc), MCS.parent_of(nc, fam, d)),
      Bool.and(MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d)), ba_tail), ha))

# On a Supported EffectiveCore, any successful owner lookup must be self (d == ow).
# [proof->req~behavioral-structural-compatibility~1]
def owner_of_supported_eq(+nc: Nat, +core: MCS.EffectiveCore<nc>,
    +hsupp: {MCS.core_supported_bool(nc, core) == True{} : Bool},
    +d: FinLib.At(nc), +ow: FinLib.At(nc), +tgt: FinLib.At(nc), +is_set: Bool,
    +ho: {lookup_owner(nc, MCS.core_family(nc, core), d) == FoundOwner{ow, tgt, is_set} :
          OwnerResult<nc>}) ->
    {d == ow : FinLib.At(nc)}:
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  +hanc: {Groups.ancestor_bool(nc, fam, d, ow) == True{} : Bool} =
    owner_is_ancestor(nc, fam, d, ow, tgt, is_set, ho)
  Span.or_elim(
    {d == ow : FinLib.At(nc)},
    {MCS.is_abstract_of(nc, fam, ow) == True{} : Bool},
    {d == ow : FinLib.At(nc)},
    Snapshot.ancestor_step_eq_or_abs(nc, core, hsupp, nc, d, ow, hanc),
    eq => eq,
    habs =>
      Logic.bool_absurd(
        Equal.trans(Bool, True{},
          MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, ow)), False{},
          Equal.sym(Bool, MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, ow)), True{},
            supp_abstract_basic(nc, core, hsupp, ow, habs)),
          owner_has_nonbasic_ref(nc, fam, d, ow, tgt, is_set, ho)),
        {d == ow : FinLib.At(nc)}))
