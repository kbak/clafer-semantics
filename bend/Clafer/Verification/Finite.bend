import Base
import ../../Common/Logic.bend as Logic
import ../../Common/Nat.bend as NatLib
import ../../Common/Fin.bend as FinLib
import ../../DPGraph/Span.bend as Span
import ../../DPGraph/Predicates.bend as Predicates
import ../Core/MCS.bend as MCS
import ../Core/Groups.bend as Groups
import ./Semantics.bend as Semantics

# Executable finite structural checker, diagnostic predicate list,
# reference-head collapse mutant, and arbitrary finite bijection renaming
# invariance (SoSyM §§5.3–5.5, B.1/B.5).
# Canonical Lean reference: Clafer/Verification/{Finite,Examples}.lean,
# Clafer/Semantics/Renaming.lean.

# ---------------------------------------------------------------------------
# Diagnostic predicate tags, executable checker, and failed_predicates
# ---------------------------------------------------------------------------

# [impl->req~clafer-finite-checker~1]
type PredKind is Data:
  PTyped{}
  PRooted{}
  PInherits{}
  PAbstracts{}
  PParents{}
  PReferences{}
  PKeys{}
  PMultiplicity{}
  PGroups{}
  PDisjoint{}

def pred_kind_eq(+a: PredKind, +b: PredKind) -> Bool:
  match a b:
    case PTyped{} PTyped{}: True{}
    case PRooted{} PRooted{}: True{}
    case PInherits{} PInherits{}: True{}
    case PAbstracts{} PAbstracts{}: True{}
    case PParents{} PParents{}: True{}
    case PReferences{} PReferences{}: True{}
    case PKeys{} PKeys{}: True{}
    case PMultiplicity{} PMultiplicity{}: True{}
    case PGroups{} PGroups{}: True{}
    case PDisjoint{} PDisjoint{}: True{}
    case _ _: False{}

def is_nil_preds(+xs: List<&2, PredKind>) -> Bool:
  match xs:
    case Nil{}: True{}
    case _ <> _: False{}

def add_if_false(+ok: Bool, +k: PredKind, +rest: List<&2, PredKind>) -> List<&2, PredKind>:
  match ok:
    case True{}: rest
    case False{}: k <> rest

# [impl->req~clafer-finite-checker~1]
def check_candidate_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>) -> Bool:
  Semantics.structural_valid_bool(n, nu, core, cand)

# [impl->req~clafer-finite-checker~1]
def failed_predicates(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>) -> List<&2, PredKind>:
  add_if_false(Semantics.typed_bool(n, nu, core, cand), PTyped{},
    add_if_false(Semantics.rooted_bool(n, nu, core, cand), PRooted{},
      add_if_false(Semantics.inherits_bool(n, nu, core, cand), PInherits{},
        add_if_false(Semantics.abstracts_bool(n, nu, core, cand), PAbstracts{},
          add_if_false(Semantics.parents_bool(n, nu, core, cand), PParents{},
            add_if_false(Semantics.references_bool(n, nu, core, cand), PReferences{},
              add_if_false(Semantics.keys_bool(n, nu, core, cand), PKeys{},
                add_if_false(Semantics.multiplicity_bool(n, nu, core, cand), PMultiplicity{},
                  add_if_false(Semantics.groups_bool(n, nu, core, cand), PGroups{},
                    add_if_false(Semantics.disjoint_bool(n, nu, core, cand), PDisjoint{},
                      Nil{}))))))))))

# [proof->req~clafer-finite-checker~1]
def check_sound(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    +h: {check_candidate_bool(n, nu, core, cand) == True{} : Bool}) ->
    Semantics.StructuralValid<n, nu, core, cand>:
  Semantics.structural_valid_sound(n, nu, core, cand, h)

# [proof->req~clafer-finite-checker~1]
def check_complete(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    v: Semantics.StructuralValid<n, nu, core, cand>) ->
    {check_candidate_bool(n, nu, core, cand) == True{} : Bool}:
  Semantics.structural_valid_complete(n, nu, core, cand, v)

def is_nil_add_if_false(+ok: Bool, +k: PredKind, +rest: List<&2, PredKind>) ->
    {is_nil_preds(add_if_false(ok, k, rest)) == Bool.and(ok, is_nil_preds(rest)) : Bool}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def is_nil_add_step(+ok: Bool, +k: PredKind, +rest: List<&2, PredKind>, +rhs: Bool,
    ih: {is_nil_preds(rest) == rhs : Bool}) ->
    {is_nil_preds(add_if_false(ok, k, rest)) == Bool.and(ok, rhs) : Bool}:
  Equal.trans(Bool,
    is_nil_preds(add_if_false(ok, k, rest)),
    Bool.and(ok, is_nil_preds(rest)),
    Bool.and(ok, rhs),
    is_nil_add_if_false(ok, k, rest),
    Equal.cong(Bool, Bool, b => Bool.and(ok, b), is_nil_preds(rest), rhs, ih))

def is_nil_add_last(+ok: Bool, +k: PredKind) ->
    {is_nil_preds(add_if_false(ok, k, Nil{})) == ok : Bool}:
  match ok:
    case True{}: {==}
    case False{}: {==}

# [proof->req~clafer-finite-checker~1]
def failed_predicates_empty_iff(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>) ->
    {is_nil_preds(failed_predicates(n, nu, core, cand)) ==
     check_candidate_bool(n, nu, core, cand) : Bool}:
  +b1: Bool = Semantics.typed_bool(n, nu, core, cand)
  +b2: Bool = Semantics.rooted_bool(n, nu, core, cand)
  +b3: Bool = Semantics.inherits_bool(n, nu, core, cand)
  +b4: Bool = Semantics.abstracts_bool(n, nu, core, cand)
  +b5: Bool = Semantics.parents_bool(n, nu, core, cand)
  +b6: Bool = Semantics.references_bool(n, nu, core, cand)
  +b7: Bool = Semantics.keys_bool(n, nu, core, cand)
  +b8: Bool = Semantics.multiplicity_bool(n, nu, core, cand)
  +b9: Bool = Semantics.groups_bool(n, nu, core, cand)
  +b10: Bool = Semantics.disjoint_bool(n, nu, core, cand)
  +l10: List<&2, PredKind> = add_if_false(b10, PDisjoint{}, Nil{})
  +l9: List<&2, PredKind> = add_if_false(b9, PGroups{}, l10)
  +l8: List<&2, PredKind> = add_if_false(b8, PMultiplicity{}, l9)
  +l7: List<&2, PredKind> = add_if_false(b7, PKeys{}, l8)
  +l6: List<&2, PredKind> = add_if_false(b6, PReferences{}, l7)
  +l5: List<&2, PredKind> = add_if_false(b5, PParents{}, l6)
  +l4: List<&2, PredKind> = add_if_false(b4, PAbstracts{}, l5)
  +l3: List<&2, PredKind> = add_if_false(b3, PInherits{}, l4)
  +l2: List<&2, PredKind> = add_if_false(b2, PRooted{}, l3)
  +r9: Bool = Bool.and(b9, b10)
  +r8: Bool = Bool.and(b8, r9)
  +r7: Bool = Bool.and(b7, r8)
  +r6: Bool = Bool.and(b6, r7)
  +r5: Bool = Bool.and(b5, r6)
  +r4: Bool = Bool.and(b4, r5)
  +r3: Bool = Bool.and(b3, r4)
  +r2: Bool = Bool.and(b2, r3)
  is_nil_add_step(b1, PTyped{}, l2, r2,
    is_nil_add_step(b2, PRooted{}, l3, r3,
      is_nil_add_step(b3, PInherits{}, l4, r4,
        is_nil_add_step(b4, PAbstracts{}, l5, r5,
          is_nil_add_step(b5, PParents{}, l6, r6,
            is_nil_add_step(b6, PReferences{}, l7, r7,
              is_nil_add_step(b7, PKeys{}, l8, r8,
                is_nil_add_step(b8, PMultiplicity{}, l9, r9,
                  is_nil_add_step(b9, PGroups{}, l10, b10,
                    is_nil_add_last(b10, PDisjoint{}))))))))))

# [proof->req~clafer-finite-checker~1]
def malformed_typed_rejected(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    h: {Semantics.typed_bool(n, nu, core, cand) == False{} : Bool}) ->
    {check_candidate_bool(n, nu, core, cand) == False{} : Bool}:
  %Equal.sym(Bool, Semantics.typed_bool(n, nu, core, cand), False{}, h) :
    {Bool.and(_,
       Bool.and(Semantics.rooted_bool(n, nu, core, cand),
         Bool.and(Semantics.inherits_bool(n, nu, core, cand),
           Bool.and(Semantics.abstracts_bool(n, nu, core, cand),
             Bool.and(Semantics.parents_bool(n, nu, core, cand),
               Bool.and(Semantics.references_bool(n, nu, core, cand),
                 Bool.and(Semantics.keys_bool(n, nu, core, cand),
                   Bool.and(Semantics.multiplicity_bool(n, nu, core, cand),
                     Bool.and(Semantics.groups_bool(n, nu, core, cand),
                       Semantics.disjoint_bool(n, nu, core, cand)))))))))) == False{} : Bool}
  {==}

# ---------------------------------------------------------------------------
# Reference-head collapse mutant (Clafer/Verification/Examples.lean:289-305)
# ---------------------------------------------------------------------------

def collapsed_target_mask_go(+m: Nat, +nu: Nat,
    +c_row: FinLib.Vec(Bool, m), +d_rows: FinLib.Vec(FinLib.Vec(Bool, nu), m)) ->
    FinLib.Vec(Bool, nu):
  match m:
    case 0n: Groups.vec_false(nu)
    case 1n+k:
      match c_row d_rows:
        case FinLib.Cell{has_y, tc} FinLib.Cell{dy, td}:
          Groups.vec_or(nu, Groups.select_row(nu, has_y, dy),
            collapsed_target_mask_go(k, nu, tc, td))

# Distinct dereferenced targets t such that exists y with contains[d][p][y] && deref[d][y][t].
def collapsed_target_mask(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +p: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  collapsed_target_mask_go(nu, nu, Groups.contains_row(n, nu, rel, d, p),
    Semantics.deref_mat(n, nu, rel, d))

def collapsed_rows_go(+m: Nat, +nu: Nat, +d_mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    +c_rows: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match c_rows:
        case FinLib.Cell{cr, tl}:
          FinLib.Cell{collapsed_target_mask_go(nu, nu, cr, d_mat),
            collapsed_rows_go(k, nu, d_mat, tl)}

def collapsed_mult_rows(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +is_basic: Bool) -> FinLib.Vec(FinLib.Vec(Bool, nu), nu):
  match is_basic:
    case True{}: Semantics.contains_mat(n, nu, rel, d)
    case False{}:
      collapsed_rows_go(nu, nu, Semantics.deref_mat(n, nu, rel, d),
        Semantics.contains_mat(n, nu, rel, d))

def collapsed_mult_opt(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +mp: Maybe<&2, FinLib.At(n)>) -> Bool:
  match mp:
    case None{}: True{}
    case Some{c}:
      Semantics.rows_in_range_bool(nu, nu, MCS.multiplicity_of(n, fam, d),
        Groups.head_mask(n, nu, rel, c),
        collapsed_mult_rows(n, nu, rel, d, MCS.ref_to_is_basic(n, MCS.reference_of(n, fam, d))))

def collapsed_mult_ds(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(collapsed_mult_opt(n, nu, fam, rel, d, MCS.parent_of(n, fam, d)),
            collapsed_mult_ds(n, nu, fam, rel, k, tl))

# [impl->req~clafer-checker-witnesses~1]
def collapsed_multiplicity_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>) -> Bool:
  collapsed_mult_ds(n, nu, MCS.core_family(n, core), Semantics.cand_rel(n, nu, cand),
    n, FinLib.indices(n))

# Buggy mutant swapping multiplicity_bool for collapsed_multiplicity_bool.
# [impl->req~clafer-checker-witnesses~1]
def collapse_mutant_bool(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>) -> Bool:
  Bool.and(Semantics.typed_bool(n, nu, core, cand),
    Bool.and(Semantics.rooted_bool(n, nu, core, cand),
      Bool.and(Semantics.inherits_bool(n, nu, core, cand),
        Bool.and(Semantics.abstracts_bool(n, nu, core, cand),
          Bool.and(Semantics.parents_bool(n, nu, core, cand),
            Bool.and(Semantics.references_bool(n, nu, core, cand),
              Bool.and(Semantics.keys_bool(n, nu, core, cand),
                Bool.and(collapsed_multiplicity_bool(n, nu, core, cand),
                  Bool.and(Semantics.groups_bool(n, nu, core, cand),
                    Semantics.disjoint_bool(n, nu, core, cand))))))))))

# ---------------------------------------------------------------------------
# Finite Bijections, Candidate Renaming, and Bijection Invariance Theorem
# ---------------------------------------------------------------------------

# [impl->req~clafer-finite-checker~1]
type Bij<-nu: Nat> is Data:
  Bij{
    +fwd: FinLib.Vec(FinLib.At(nu), nu),
    +bwd: FinLib.Vec(FinLib.At(nu), nu)
  }

def bij_fwd_vec(-nu: Nat, bij: Bij<nu>) -> FinLib.Vec(FinLib.At(nu), nu):
  match bij:
    case Bij{f, _}: f

def bij_bwd_vec(-nu: Nat, bij: Bij<nu>) -> FinLib.Vec(FinLib.At(nu), nu):
  match bij:
    case Bij{_, b}: b

def bij_fwd(+nu: Nat, +bij: Bij<nu>, +x: FinLib.At(nu)) -> FinLib.At(nu):
  FinLib.get(FinLib.At(nu), nu, bij_fwd_vec(nu, bij), x)

def bij_bwd(+nu: Nat, +bij: Bij<nu>, +x: FinLib.At(nu)) -> FinLib.At(nu):
  FinLib.get(FinLib.At(nu), nu, bij_bwd_vec(nu, bij), x)

def bij_inv(-nu: Nat, bij: Bij<nu>) -> Bij<nu>:
  match bij:
    case Bij{f, b}: Bij{b, f}

def id_bij(+nu: Nat) -> Bij<nu>:
  Bij{FinLib.indices(nu), FinLib.indices(nu)}

def vec_is_left_inv_go(+nu: Nat, +f: FinLib.Vec(FinLib.At(nu), nu),
    +g: FinLib.Vec(FinLib.At(nu), nu), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Bool.and(
            FinLib.fin_eq(nu,
              FinLib.get(FinLib.At(nu), nu, g, FinLib.get(FinLib.At(nu), nu, f, x)), x),
            vec_is_left_inv_go(nu, f, g, k, tl))

# [impl->req~clafer-finite-checker~1]
def is_bij_bool(+nu: Nat, +bij: Bij<nu>) -> Bool:
  Bool.and(
    vec_is_left_inv_go(nu, bij_fwd_vec(nu, bij), bij_bwd_vec(nu, bij), nu, FinLib.indices(nu)),
    vec_is_left_inv_go(nu, bij_bwd_vec(nu, bij), bij_fwd_vec(nu, bij), nu, FinLib.indices(nu)))

def rename_mask(+nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +mask: FinLib.Vec(Bool, nu)) -> FinLib.Vec(Bool, nu):
  Predicates.vec_pullback(Bool, nu, nu, bwd, mask)

def rename_rows(+m: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m)) -> FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match rows:
        case FinLib.Cell{r, tl}:
          FinLib.Cell{rename_mask(nu, bwd, r), rename_rows(k, nu, bwd, tl)}

def rename_matrix(+nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu)) -> FinLib.Vec(FinLib.Vec(Bool, nu), nu):
  rename_rows(nu, nu, bwd, Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, bwd, mat))

def rename_mats(+m: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +mats: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m)) ->
    FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match mats:
        case FinLib.Cell{mt, tl}:
          FinLib.Cell{rename_matrix(nu, bwd, mt), rename_mats(k, nu, bwd, tl)}

def rename_rel(+n: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +rel: Groups.RelConfig<n, nu>) -> Groups.RelConfig<n, nu>:
  Groups.RelConfig{
    rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel)),
    rename_mats(n, nu, bwd, Groups.cfg_contains(n, nu, rel)),
    rename_mats(n, nu, bwd, Groups.cfg_deref(n, nu, rel))
  }

# Object renaming along a finite bijection (matching Clafer/Semantics/Renaming.lean).
# [impl->req~clafer-finite-checker~1]
def rename_candidate(+n: Nat, +nu: Nat, +bij: Bij<nu>,
    +cand: Semantics.FinCandidate<n, nu>) -> Semantics.FinCandidate<n, nu>:
  Semantics.FinCandidate{
    bij_fwd(nu, bij, Semantics.cand_root(n, nu, cand)),
    rename_rel(n, nu, bij_bwd_vec(nu, bij), Semantics.cand_rel(n, nu, cand))
  }

# --- Bijection extraction & basic cancellation lemmas ---

def vec_left_inv_at(+nu: Nat, +f: FinLib.Vec(FinLib.At(nu), nu),
    +g: FinLib.Vec(FinLib.At(nu), nu), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m),
    +h: {vec_is_left_inv_go(nu, f, g, m, xs) == True{} : Bool},
    +x: FinLib.At(nu), +hmem: {Span.vec_mem_fin(nu, m, x, xs) == True{} : Bool}) ->
    {FinLib.get(FinLib.At(nu), nu, g, FinLib.get(FinLib.At(nu), nu, f, x)) == x : FinLib.At(nu)}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {FinLib.get(FinLib.At(nu), nu, g, FinLib.get(FinLib.At(nu), nu, f, x)) == x : FinLib.At(nu)})
    case 1n+k:
      match xs:
        case FinLib.Cell{y, tl}:
          +by: Bool = FinLib.fin_eq(nu,
            FinLib.get(FinLib.At(nu), nu, g, FinLib.get(FinLib.At(nu), nu, f, y)), y)
          Span.or_split_use(FinLib.fin_eq(nu, x, y), Span.vec_mem_fin(nu, k, x, tl),
            {FinLib.get(FinLib.At(nu), nu, g, FinLib.get(FinLib.At(nu), nu, f, x)) == x : FinLib.At(nu)},
            hmem,
            heq =>
              +exy: {x == y : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, x, y, heq)
              %Equal.sym(FinLib.At(nu), x, y, exy) :
                {FinLib.get(FinLib.At(nu), nu, g, FinLib.get(FinLib.At(nu), nu, f, _)) == _ : FinLib.At(nu)}
              FinLib.fin_eq_sound(nu,
                FinLib.get(FinLib.At(nu), nu, g, FinLib.get(FinLib.At(nu), nu, f, y)), y,
                Logic.and_left(by, vec_is_left_inv_go(nu, f, g, k, tl), h)),
            hrest =>
              vec_left_inv_at(nu, f, g, k, tl,
                Logic.and_right(by, vec_is_left_inv_go(nu, f, g, k, tl), h), x, hrest))

def bij_bwd_fwd(+nu: Nat, +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +x: FinLib.At(nu)) -> {bij_bwd(nu, bij, bij_fwd(nu, bij, x)) == x : FinLib.At(nu)}:
  vec_left_inv_at(nu, bij_fwd_vec(nu, bij), bij_bwd_vec(nu, bij), nu, FinLib.indices(nu),
    Logic.and_left(
      vec_is_left_inv_go(nu, bij_fwd_vec(nu, bij), bij_bwd_vec(nu, bij), nu, FinLib.indices(nu)),
      vec_is_left_inv_go(nu, bij_bwd_vec(nu, bij), bij_fwd_vec(nu, bij), nu, FinLib.indices(nu)),
      hbij),
    x, Span.vec_mem_indices(nu, x))

def bij_fwd_bwd(+nu: Nat, +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +x: FinLib.At(nu)) -> {bij_fwd(nu, bij, bij_bwd(nu, bij, x)) == x : FinLib.At(nu)}:
  vec_left_inv_at(nu, bij_bwd_vec(nu, bij), bij_fwd_vec(nu, bij), nu, FinLib.indices(nu),
    Logic.and_right(
      vec_is_left_inv_go(nu, bij_fwd_vec(nu, bij), bij_bwd_vec(nu, bij), nu, FinLib.indices(nu)),
      vec_is_left_inv_go(nu, bij_bwd_vec(nu, bij), bij_fwd_vec(nu, bij), nu, FinLib.indices(nu)),
      hbij),
    x, Span.vec_mem_indices(nu, x))

def bij_inv_is_bij(+nu: Nat, +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool}) ->
    {is_bij_bool(nu, bij_inv(nu, bij)) == True{} : Bool}:
  match bij:
    case Bij{f, b}:
      +p1: Bool = vec_is_left_inv_go(nu, f, b, nu, FinLib.indices(nu))
      +p2: Bool = vec_is_left_inv_go(nu, b, f, nu, FinLib.indices(nu))
      Logic.and_join(p2, p1, Logic.and_right(p1, p2, hbij), Logic.and_left(p1, p2, hbij))

def bij_fwd_inj(+nu: Nat, +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +a: FinLib.At(nu), +b: FinLib.At(nu),
    h: {bij_fwd(nu, bij, a) == bij_fwd(nu, bij, b) : FinLib.At(nu)}) ->
    {a == b : FinLib.At(nu)}:
  Equal.trans(FinLib.At(nu), a, bij_bwd(nu, bij, bij_fwd(nu, bij, a)), b,
    Equal.sym(FinLib.At(nu), bij_bwd(nu, bij, bij_fwd(nu, bij, a)), a, bij_bwd_fwd(nu, bij, hbij, a)),
    Equal.trans(FinLib.At(nu),
      bij_bwd(nu, bij, bij_fwd(nu, bij, a)),
      bij_bwd(nu, bij, bij_fwd(nu, bij, b)), b,
      Equal.cong(FinLib.At(nu), FinLib.At(nu), z => bij_bwd(nu, bij, z),
        bij_fwd(nu, bij, a), bij_fwd(nu, bij, b), h),
      bij_bwd_fwd(nu, bij, hbij, b)))

def fin_eq_fwd_iff(+nu: Nat, +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +a: FinLib.At(nu), +b: FinLib.At(nu)) ->
    {FinLib.fin_eq(nu, bij_fwd(nu, bij, a), bij_fwd(nu, bij, b)) == FinLib.fin_eq(nu, a, b) : Bool}:
  Span.bool_eq_of_iff(
    FinLib.fin_eq(nu, bij_fwd(nu, bij, a), bij_fwd(nu, bij, b)),
    FinLib.fin_eq(nu, a, b),
    h => FinLib.fin_eq_complete(nu, a, b,
           bij_fwd_inj(nu, bij, hbij, a, b,
             FinLib.fin_eq_sound(nu, bij_fwd(nu, bij, a), bij_fwd(nu, bij, b), h))),
    h => FinLib.fin_eq_complete(nu, bij_fwd(nu, bij, a), bij_fwd(nu, bij, b),
           Equal.cong(FinLib.At(nu), FinLib.At(nu), z => bij_fwd(nu, bij, z),
             a, b, FinLib.fin_eq_sound(nu, a, b, h))))

def fin_eq_bwd_r(+nu: Nat, +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +y: FinLib.At(nu), +r: FinLib.At(nu)) ->
    {FinLib.fin_eq(nu, r, bij_bwd(nu, bij, y)) == FinLib.fin_eq(nu, bij_fwd(nu, bij, r), y) : Bool}:
  Span.bool_eq_of_iff(
    FinLib.fin_eq(nu, r, bij_bwd(nu, bij, y)),
    FinLib.fin_eq(nu, bij_fwd(nu, bij, r), y),
    h => FinLib.fin_eq_complete(nu, bij_fwd(nu, bij, r), y,
           Equal.trans(FinLib.At(nu), bij_fwd(nu, bij, r),
             bij_fwd(nu, bij, bij_bwd(nu, bij, y)), y,
             Equal.cong(FinLib.At(nu), FinLib.At(nu), z => bij_fwd(nu, bij, z),
               r, bij_bwd(nu, bij, y), FinLib.fin_eq_sound(nu, r, bij_bwd(nu, bij, y), h)),
             bij_fwd_bwd(nu, bij, hbij, y))),
    h => FinLib.fin_eq_complete(nu, r, bij_bwd(nu, bij, y),
           Equal.trans(FinLib.At(nu), r, bij_bwd(nu, bij, bij_fwd(nu, bij, r)), bij_bwd(nu, bij, y),
             Equal.sym(FinLib.At(nu), bij_bwd(nu, bij, bij_fwd(nu, bij, r)), r,
               bij_bwd_fwd(nu, bij, hbij, r)),
             Equal.cong(FinLib.At(nu), FinLib.At(nu), z => bij_bwd(nu, bij, z),
               bij_fwd(nu, bij, r), y, FinLib.fin_eq_sound(nu, bij_fwd(nu, bij, r), y, h)))))

# --- Key Lemma L1: count_true_rename via DPGraph.Predicates.lower_embed_to_le ---

def rename_mask_inv(+nu: Nat, +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +mask: FinLib.Vec(Bool, nu)) ->
    {rename_mask(nu, bij_fwd_vec(nu, bij), rename_mask(nu, bij_bwd_vec(nu, bij), mask)) ==
     mask : FinLib.Vec(Bool, nu)}:
  FinLib.vec_bool_ext(nu,
    rename_mask(nu, bij_fwd_vec(nu, bij), rename_mask(nu, bij_bwd_vec(nu, bij), mask)),
    mask,
    +i =>
      Equal.trans(Bool,
        FinLib.get(Bool, nu,
          rename_mask(nu, bij_fwd_vec(nu, bij), rename_mask(nu, bij_bwd_vec(nu, bij), mask)), i),
        FinLib.get(Bool, nu, rename_mask(nu, bij_bwd_vec(nu, bij), mask), bij_fwd(nu, bij, i)),
        FinLib.get(Bool, nu, mask, i),
        Predicates.vec_pullback_get(Bool, nu, nu, bij_fwd_vec(nu, bij),
          rename_mask(nu, bij_bwd_vec(nu, bij), mask), i),
        Equal.trans(Bool,
          FinLib.get(Bool, nu, rename_mask(nu, bij_bwd_vec(nu, bij), mask), bij_fwd(nu, bij, i)),
          FinLib.get(Bool, nu, mask, bij_bwd(nu, bij, bij_fwd(nu, bij, i))),
          FinLib.get(Bool, nu, mask, i),
          Predicates.vec_pullback_get(Bool, nu, nu, bij_bwd_vec(nu, bij), mask, bij_fwd(nu, bij, i)),
          Equal.cong(FinLib.At(nu), Bool, z => FinLib.get(Bool, nu, mask, z),
            bij_bwd(nu, bij, bij_fwd(nu, bij, i)), i, bij_bwd_fwd(nu, bij, hbij, i)))))

def map_fwd_in_mask(+m: Nat, +nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool}, +mask: FinLib.Vec(Bool, nu),
    +xs: FinLib.Vec(FinLib.At(nu), m),
    +hx: {Predicates.vec_all_in_mask(m, nu, mask, xs) == True{} : Bool}) ->
    {Predicates.vec_all_in_mask(m, nu, rename_mask(nu, bij_bwd_vec(nu, bij), mask),
       Predicates.vec_pullback(FinLib.At(nu), m, nu, xs, bij_fwd_vec(nu, bij))) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{x, tl}:
          +rm: FinLib.Vec(Bool, nu) = rename_mask(nu, bij_bwd_vec(nu, bij), mask)
          +fx: FinLib.At(nu) = bij_fwd(nu, bij, x)
          +hhd: {FinLib.get(Bool, nu, rm, fx) == True{} : Bool} =
            Equal.trans(Bool, FinLib.get(Bool, nu, rm, fx),
              FinLib.get(Bool, nu, mask, bij_bwd(nu, bij, fx)), True{},
              Predicates.vec_pullback_get(Bool, nu, nu, bij_bwd_vec(nu, bij), mask, fx),
              Equal.trans(Bool, FinLib.get(Bool, nu, mask, bij_bwd(nu, bij, fx)),
                FinLib.get(Bool, nu, mask, x), True{},
                Equal.cong(FinLib.At(nu), Bool, z => FinLib.get(Bool, nu, mask, z),
                  bij_bwd(nu, bij, fx), x, bij_bwd_fwd(nu, bij, hbij, x)),
                Logic.and_left(FinLib.get(Bool, nu, mask, x),
                  Predicates.vec_all_in_mask(p, nu, mask, tl), hx)))
          Logic.and_join(FinLib.get(Bool, nu, rm, fx),
            Predicates.vec_all_in_mask(p, nu, rm,
              Predicates.vec_pullback(FinLib.At(nu), p, nu, tl, bij_fwd_vec(nu, bij))),
            hhd,
            map_fwd_in_mask(p, nu, bij, hbij, mask, tl,
              Logic.and_right(FinLib.get(Bool, nu, mask, x),
                Predicates.vec_all_in_mask(p, nu, mask, tl), hx)))

def map_fwd_mem_eq(+m: Nat, +nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +x: FinLib.At(nu), +xs: FinLib.Vec(FinLib.At(nu), m)) ->
    {Span.vec_mem_fin(nu, m, bij_fwd(nu, bij, x),
       Predicates.vec_pullback(FinLib.At(nu), m, nu, xs, bij_fwd_vec(nu, bij))) ==
     Span.vec_mem_fin(nu, m, x, xs) : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}:
          Equal.trans(Bool,
            Bool.or(FinLib.fin_eq(nu, bij_fwd(nu, bij, x), bij_fwd(nu, bij, hd)),
              Span.vec_mem_fin(nu, p, bij_fwd(nu, bij, x),
                Predicates.vec_pullback(FinLib.At(nu), p, nu, tl, bij_fwd_vec(nu, bij)))),
            Bool.or(FinLib.fin_eq(nu, x, hd),
              Span.vec_mem_fin(nu, p, bij_fwd(nu, bij, x),
                Predicates.vec_pullback(FinLib.At(nu), p, nu, tl, bij_fwd_vec(nu, bij)))),
            Bool.or(FinLib.fin_eq(nu, x, hd), Span.vec_mem_fin(nu, p, x, tl)),
            Equal.cong(Bool, Bool, b =>
              Bool.or(b, Span.vec_mem_fin(nu, p, bij_fwd(nu, bij, x),
                Predicates.vec_pullback(FinLib.At(nu), p, nu, tl, bij_fwd_vec(nu, bij)))),
              FinLib.fin_eq(nu, bij_fwd(nu, bij, x), bij_fwd(nu, bij, hd)),
              FinLib.fin_eq(nu, x, hd), fin_eq_fwd_iff(nu, bij, hbij, x, hd)),
            Equal.cong(Bool, Bool, b => Bool.or(FinLib.fin_eq(nu, x, hd), b),
              Span.vec_mem_fin(nu, p, bij_fwd(nu, bij, x),
                Predicates.vec_pullback(FinLib.At(nu), p, nu, tl, bij_fwd_vec(nu, bij))),
              Span.vec_mem_fin(nu, p, x, tl), map_fwd_mem_eq(p, nu, bij, hbij, x, tl)))

def map_fwd_nodup(+m: Nat, +nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool}, +xs: FinLib.Vec(FinLib.At(nu), m),
    +hx: {Predicates.vec_nodup_fin(nu, m, xs) == True{} : Bool}) ->
    {Predicates.vec_nodup_fin(nu, m,
       Predicates.vec_pullback(FinLib.At(nu), m, nu, xs, bij_fwd_vec(nu, bij))) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}:
          +h1: {Bool.not(Span.vec_mem_fin(nu, p, bij_fwd(nu, bij, hd),
                  Predicates.vec_pullback(FinLib.At(nu), p, nu, tl, bij_fwd_vec(nu, bij)))) == True{} : Bool} =
            Equal.trans(Bool,
              Bool.not(Span.vec_mem_fin(nu, p, bij_fwd(nu, bij, hd),
                Predicates.vec_pullback(FinLib.At(nu), p, nu, tl, bij_fwd_vec(nu, bij)))),
              Bool.not(Span.vec_mem_fin(nu, p, hd, tl)), True{},
              Equal.cong(Bool, Bool, Bool.not,
                Span.vec_mem_fin(nu, p, bij_fwd(nu, bij, hd),
                  Predicates.vec_pullback(FinLib.At(nu), p, nu, tl, bij_fwd_vec(nu, bij))),
                Span.vec_mem_fin(nu, p, hd, tl), map_fwd_mem_eq(p, nu, bij, hbij, hd, tl)),
              Logic.and_left(Bool.not(Span.vec_mem_fin(nu, p, hd, tl)),
                Predicates.vec_nodup_fin(nu, p, tl), hx))
          Logic.and_join(
            Bool.not(Span.vec_mem_fin(nu, p, bij_fwd(nu, bij, hd),
              Predicates.vec_pullback(FinLib.At(nu), p, nu, tl, bij_fwd_vec(nu, bij)))),
            Predicates.vec_nodup_fin(nu, p,
              Predicates.vec_pullback(FinLib.At(nu), p, nu, tl, bij_fwd_vec(nu, bij))),
            h1,
            map_fwd_nodup(p, nu, bij, hbij, tl,
              Logic.and_right(Bool.not(Span.vec_mem_fin(nu, p, hd, tl)),
                Predicates.vec_nodup_fin(nu, p, tl), hx)))

def count_true_le_rename(+nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool}, +mask: FinLib.Vec(Bool, nu)) ->
    NatLib.Le(FinLib.count_true(nu, mask),
      FinLib.count_true(nu, rename_mask(nu, bij_bwd_vec(nu, bij), mask))):
  +c: Nat = FinLib.count_true(nu, mask)
  +vs: FinLib.Vec(FinLib.At(nu), c) = FinLib.enum_true(nu, mask)
  Predicates.lower_embed_to_le(c, nu, rename_mask(nu, bij_bwd_vec(nu, bij), mask),
    Predicates.LowerEmbed{
      Predicates.vec_pullback(FinLib.At(nu), c, nu, vs, bij_fwd_vec(nu, bij)),
      map_fwd_in_mask(c, nu, bij, hbij, mask, vs, Predicates.enum_true_in_mask(nu, mask)),
      map_fwd_nodup(c, nu, bij, hbij, vs, Predicates.enum_true_nodup(nu, mask))})

def count_true_rename(+nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool}, +mask: FinLib.Vec(Bool, nu)) ->
    {FinLib.count_true(nu, rename_mask(nu, bij_bwd_vec(nu, bij), mask)) ==
     FinLib.count_true(nu, mask) : Nat}:
  match bij:
    case Bij{f, b}:
      +rm: FinLib.Vec(Bool, nu) = rename_mask(nu, b, mask)
      +h2: NatLib.Le(FinLib.count_true(nu, rm), FinLib.count_true(nu, mask)) =
        %rename_mask_inv(nu, Bij{f, b}, hbij, mask) :
          NatLib.Le(FinLib.count_true(nu, rm), FinLib.count_true(nu, _))
        count_true_le_rename(nu, Bij{b, f}, bij_inv_is_bij(nu, Bij{f, b}, hbij), rm)
      NatLib.le_antisym(FinLib.count_true(nu, rm), FinLib.count_true(nu, mask),
        h2, count_true_le_rename(nu, Bij{f, b}, hbij, mask))

# --- Key Lemma L2 & L3: Commutation of rename_mask / rename_matrix ---

def rename_mask_false(+nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu)) ->
    {rename_mask(nu, bwd, Groups.vec_false(nu)) == Groups.vec_false(nu) : FinLib.Vec(Bool, nu)}:
  FinLib.vec_bool_ext(nu, rename_mask(nu, bwd, Groups.vec_false(nu)), Groups.vec_false(nu),
    +i =>
      Equal.trans(Bool, FinLib.get(Bool, nu, rename_mask(nu, bwd, Groups.vec_false(nu)), i),
        FinLib.get(Bool, nu, Groups.vec_false(nu), FinLib.get(FinLib.At(nu), nu, bwd, i)),
        FinLib.get(Bool, nu, Groups.vec_false(nu), i),
        Predicates.vec_pullback_get(Bool, nu, nu, bwd, Groups.vec_false(nu), i),
        Equal.trans(Bool,
          FinLib.get(Bool, nu, Groups.vec_false(nu), FinLib.get(FinLib.At(nu), nu, bwd, i)),
          False{}, FinLib.get(Bool, nu, Groups.vec_false(nu), i),
          Semantics.get_vec_false(nu, FinLib.get(FinLib.At(nu), nu, bwd, i)),
          Equal.sym(Bool, FinLib.get(Bool, nu, Groups.vec_false(nu), i), False{},
            Semantics.get_vec_false(nu, i)))))

def rename_mask_and(+nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu)) ->
    {rename_mask(nu, bwd, Semantics.vec_and(nu, a, b)) ==
     Semantics.vec_and(nu, rename_mask(nu, bwd, a), rename_mask(nu, bwd, b)) : FinLib.Vec(Bool, nu)}:
  FinLib.vec_bool_ext(nu,
    rename_mask(nu, bwd, Semantics.vec_and(nu, a, b)),
    Semantics.vec_and(nu, rename_mask(nu, bwd, a), rename_mask(nu, bwd, b)),
    +i =>
      +bi: FinLib.At(nu) = FinLib.get(FinLib.At(nu), nu, bwd, i)
      Equal.trans(Bool,
        FinLib.get(Bool, nu, rename_mask(nu, bwd, Semantics.vec_and(nu, a, b)), i),
        Bool.and(FinLib.get(Bool, nu, a, bi), FinLib.get(Bool, nu, b, bi)),
        FinLib.get(Bool, nu, Semantics.vec_and(nu, rename_mask(nu, bwd, a), rename_mask(nu, bwd, b)), i),
        Equal.trans(Bool,
          FinLib.get(Bool, nu, rename_mask(nu, bwd, Semantics.vec_and(nu, a, b)), i),
          FinLib.get(Bool, nu, Semantics.vec_and(nu, a, b), bi),
          Bool.and(FinLib.get(Bool, nu, a, bi), FinLib.get(Bool, nu, b, bi)),
          Predicates.vec_pullback_get(Bool, nu, nu, bwd, Semantics.vec_and(nu, a, b), i),
          Semantics.get_vec_and(nu, a, b, bi)),
        Equal.trans(Bool,
          Bool.and(FinLib.get(Bool, nu, a, bi), FinLib.get(Bool, nu, b, bi)),
          Bool.and(FinLib.get(Bool, nu, rename_mask(nu, bwd, a), i),
            FinLib.get(Bool, nu, rename_mask(nu, bwd, b), i)),
          FinLib.get(Bool, nu, Semantics.vec_and(nu, rename_mask(nu, bwd, a), rename_mask(nu, bwd, b)), i),
          Groups.bool_and_congr(
            FinLib.get(Bool, nu, a, bi), FinLib.get(Bool, nu, rename_mask(nu, bwd, a), i),
            FinLib.get(Bool, nu, b, bi), FinLib.get(Bool, nu, rename_mask(nu, bwd, b), i),
            Equal.sym(Bool, FinLib.get(Bool, nu, rename_mask(nu, bwd, a), i), FinLib.get(Bool, nu, a, bi),
              Predicates.vec_pullback_get(Bool, nu, nu, bwd, a, i)),
            Equal.sym(Bool, FinLib.get(Bool, nu, rename_mask(nu, bwd, b), i), FinLib.get(Bool, nu, b, bi),
              Predicates.vec_pullback_get(Bool, nu, nu, bwd, b, i))),
          Equal.sym(Bool,
            FinLib.get(Bool, nu, Semantics.vec_and(nu, rename_mask(nu, bwd, a), rename_mask(nu, bwd, b)), i),
            Bool.and(FinLib.get(Bool, nu, rename_mask(nu, bwd, a), i),
              FinLib.get(Bool, nu, rename_mask(nu, bwd, b), i)),
            Semantics.get_vec_and(nu, rename_mask(nu, bwd, a), rename_mask(nu, bwd, b), i)))))

def bool_or_congr(+a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    ea: {a1 == a2 : Bool}, eb: {b1 == b2 : Bool}) ->
    {Bool.or(a1, b1) == Bool.or(a2, b2) : Bool}:
  Equal.trans(Bool, Bool.or(a1, b1), Bool.or(a2, b1), Bool.or(a2, b2),
    Equal.cong(Bool, Bool, x => Bool.or(x, b1), a1, a2, ea),
    Equal.cong(Bool, Bool, y => Bool.or(a2, y), b1, b2, eb))

def rename_mask_or(+nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +a: FinLib.Vec(Bool, nu), +b: FinLib.Vec(Bool, nu)) ->
    {rename_mask(nu, bwd, Groups.vec_or(nu, a, b)) ==
     Groups.vec_or(nu, rename_mask(nu, bwd, a), rename_mask(nu, bwd, b)) : FinLib.Vec(Bool, nu)}:
  FinLib.vec_bool_ext(nu,
    rename_mask(nu, bwd, Groups.vec_or(nu, a, b)),
    Groups.vec_or(nu, rename_mask(nu, bwd, a), rename_mask(nu, bwd, b)),
    +i =>
      +bi: FinLib.At(nu) = FinLib.get(FinLib.At(nu), nu, bwd, i)
      Equal.trans(Bool,
        FinLib.get(Bool, nu, rename_mask(nu, bwd, Groups.vec_or(nu, a, b)), i),
        Bool.or(FinLib.get(Bool, nu, a, bi), FinLib.get(Bool, nu, b, bi)),
        FinLib.get(Bool, nu, Groups.vec_or(nu, rename_mask(nu, bwd, a), rename_mask(nu, bwd, b)), i),
        Equal.trans(Bool,
          FinLib.get(Bool, nu, rename_mask(nu, bwd, Groups.vec_or(nu, a, b)), i),
          FinLib.get(Bool, nu, Groups.vec_or(nu, a, b), bi),
          Bool.or(FinLib.get(Bool, nu, a, bi), FinLib.get(Bool, nu, b, bi)),
          Predicates.vec_pullback_get(Bool, nu, nu, bwd, Groups.vec_or(nu, a, b), i),
          Semantics.get_vec_or(nu, a, b, bi)),
        Equal.trans(Bool,
          Bool.or(FinLib.get(Bool, nu, a, bi), FinLib.get(Bool, nu, b, bi)),
          Bool.or(FinLib.get(Bool, nu, rename_mask(nu, bwd, a), i),
            FinLib.get(Bool, nu, rename_mask(nu, bwd, b), i)),
          FinLib.get(Bool, nu, Groups.vec_or(nu, rename_mask(nu, bwd, a), rename_mask(nu, bwd, b)), i),
          bool_or_congr(
            FinLib.get(Bool, nu, a, bi), FinLib.get(Bool, nu, rename_mask(nu, bwd, a), i),
            FinLib.get(Bool, nu, b, bi), FinLib.get(Bool, nu, rename_mask(nu, bwd, b), i),
            Equal.sym(Bool, FinLib.get(Bool, nu, rename_mask(nu, bwd, a), i), FinLib.get(Bool, nu, a, bi),
              Predicates.vec_pullback_get(Bool, nu, nu, bwd, a, i)),
            Equal.sym(Bool, FinLib.get(Bool, nu, rename_mask(nu, bwd, b), i), FinLib.get(Bool, nu, b, bi),
              Predicates.vec_pullback_get(Bool, nu, nu, bwd, b, i))),
          Equal.sym(Bool,
            FinLib.get(Bool, nu, Groups.vec_or(nu, rename_mask(nu, bwd, a), rename_mask(nu, bwd, b)), i),
            Bool.or(FinLib.get(Bool, nu, rename_mask(nu, bwd, a), i),
              FinLib.get(Bool, nu, rename_mask(nu, bwd, b), i)),
            Semantics.get_vec_or(nu, rename_mask(nu, bwd, a), rename_mask(nu, bwd, b), i)))))

def rename_mask_select(+nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +c: Bool, +row: FinLib.Vec(Bool, nu)) ->
    {rename_mask(nu, bwd, Groups.select_row(nu, c, row)) ==
     Groups.select_row(nu, c, rename_mask(nu, bwd, row)) : FinLib.Vec(Bool, nu)}:
  match c:
    case True{}: {==}
    case False{}: rename_mask_false(nu, bwd)

def rename_mask_singleton(+nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool}, +r: FinLib.At(nu)) ->
    {rename_mask(nu, bij_bwd_vec(nu, bij), Semantics.singleton_mask(nu, r)) ==
     Semantics.singleton_mask(nu, bij_fwd(nu, bij, r)) : FinLib.Vec(Bool, nu)}:
  FinLib.vec_bool_ext(nu,
    rename_mask(nu, bij_bwd_vec(nu, bij), Semantics.singleton_mask(nu, r)),
    Semantics.singleton_mask(nu, bij_fwd(nu, bij, r)),
    +y =>
      Equal.trans(Bool,
        FinLib.get(Bool, nu, rename_mask(nu, bij_bwd_vec(nu, bij), Semantics.singleton_mask(nu, r)), y),
        FinLib.fin_eq(nu, r, bij_bwd(nu, bij, y)),
        FinLib.get(Bool, nu, Semantics.singleton_mask(nu, bij_fwd(nu, bij, r)), y),
        Equal.trans(Bool,
          FinLib.get(Bool, nu, rename_mask(nu, bij_bwd_vec(nu, bij), Semantics.singleton_mask(nu, r)), y),
          FinLib.get(Bool, nu, Semantics.singleton_mask(nu, r), bij_bwd(nu, bij, y)),
          FinLib.fin_eq(nu, r, bij_bwd(nu, bij, y)),
          Predicates.vec_pullback_get(Bool, nu, nu, bij_bwd_vec(nu, bij),
            Semantics.singleton_mask(nu, r), y),
          Semantics.get_singleton_mask(nu, r, bij_bwd(nu, bij, y))),
        Equal.trans(Bool,
          FinLib.fin_eq(nu, r, bij_bwd(nu, bij, y)),
          FinLib.fin_eq(nu, bij_fwd(nu, bij, r), y),
          FinLib.get(Bool, nu, Semantics.singleton_mask(nu, bij_fwd(nu, bij, r)), y),
          fin_eq_bwd_r(nu, bij, hbij, y, r),
          Equal.sym(Bool,
            FinLib.get(Bool, nu, Semantics.singleton_mask(nu, bij_fwd(nu, bij, r)), y),
            FinLib.fin_eq(nu, bij_fwd(nu, bij, r), y),
            Semantics.get_singleton_mask(nu, bij_fwd(nu, bij, r), y)))))

def get_rename_rows(+m: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m), +i: FinLib.At(m)) ->
    {FinLib.get(FinLib.Vec(Bool, nu), m, rename_rows(m, nu, bwd, rows), i) ==
     rename_mask(nu, bwd, FinLib.get(FinLib.Vec(Bool, nu), m, rows, i)) : FinLib.Vec(Bool, nu)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(FinLib.Vec(Bool, nu), 0n, rename_rows(0n, nu, bwd, rows), i) ==
         rename_mask(nu, bwd, FinLib.get(FinLib.Vec(Bool, nu), 0n, rows, i)) : FinLib.Vec(Bool, nu)}, i)
    case 1n+k:
      match rows:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_rename_rows(k, nu, bwd, tl, j)

def get_rename_mats(+m: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +mats: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m), +i: FinLib.At(m)) ->
    {FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m, rename_mats(m, nu, bwd, mats), i) ==
     rename_matrix(nu, bwd, FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m, mats, i)) :
     FinLib.Vec(FinLib.Vec(Bool, nu), nu)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 0n, rename_mats(0n, nu, bwd, mats), i) ==
         rename_matrix(nu, bwd, FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), 0n, mats, i)) :
         FinLib.Vec(FinLib.Vec(Bool, nu), nu)}, i)
    case 1n+k:
      match mats:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_rename_mats(k, nu, bwd, tl, j)

def get_rename_matrix(+nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu), +y: FinLib.At(nu)) ->
    {FinLib.get(FinLib.Vec(Bool, nu), nu, rename_matrix(nu, bwd, mat), y) ==
     rename_mask(nu, bwd, FinLib.get(FinLib.Vec(Bool, nu), nu, mat,
       FinLib.get(FinLib.At(nu), nu, bwd, y))) : FinLib.Vec(Bool, nu)}:
  Equal.trans(FinLib.Vec(Bool, nu),
    FinLib.get(FinLib.Vec(Bool, nu), nu, rename_matrix(nu, bwd, mat), y),
    rename_mask(nu, bwd,
      FinLib.get(FinLib.Vec(Bool, nu), nu,
        Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, bwd, mat), y)),
    rename_mask(nu, bwd, FinLib.get(FinLib.Vec(Bool, nu), nu, mat,
      FinLib.get(FinLib.At(nu), nu, bwd, y))),
    get_rename_rows(nu, nu, bwd,
      Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, bwd, mat), y),
    Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu), r => rename_mask(nu, bwd, r),
      FinLib.get(FinLib.Vec(Bool, nu), nu,
        Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, bwd, mat), y),
      FinLib.get(FinLib.Vec(Bool, nu), nu, mat, FinLib.get(FinLib.At(nu), nu, bwd, y)),
      Predicates.vec_pullback_get(FinLib.Vec(Bool, nu), nu, nu, bwd, mat, y)))

def col_of_rename_matrix(+nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu), +y: FinLib.At(nu)) ->
    {Semantics.col_of_matrix(nu, nu, rename_matrix(nu, bwd, mat), y) ==
     rename_mask(nu, bwd, Semantics.col_of_matrix(nu, nu, mat,
       FinLib.get(FinLib.At(nu), nu, bwd, y))) : FinLib.Vec(Bool, nu)}:
  FinLib.vec_bool_ext(nu,
    Semantics.col_of_matrix(nu, nu, rename_matrix(nu, bwd, mat), y),
    rename_mask(nu, bwd, Semantics.col_of_matrix(nu, nu, mat,
      FinLib.get(FinLib.At(nu), nu, bwd, y))),
    +p =>
      +bp: FinLib.At(nu) = FinLib.get(FinLib.At(nu), nu, bwd, p)
      +by: FinLib.At(nu) = FinLib.get(FinLib.At(nu), nu, bwd, y)
      Equal.trans(Bool,
        FinLib.get(Bool, nu, Semantics.col_of_matrix(nu, nu, rename_matrix(nu, bwd, mat), y), p),
        FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nu, mat, bp), by),
        FinLib.get(Bool, nu, rename_mask(nu, bwd, Semantics.col_of_matrix(nu, nu, mat, by)), p),
        Equal.trans(Bool,
          FinLib.get(Bool, nu, Semantics.col_of_matrix(nu, nu, rename_matrix(nu, bwd, mat), y), p),
          FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nu, rename_matrix(nu, bwd, mat), p), y),
          FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nu, mat, bp), by),
          Semantics.get_col_of_matrix(nu, nu, rename_matrix(nu, bwd, mat), y, p),
          Equal.trans(Bool,
            FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nu, rename_matrix(nu, bwd, mat), p), y),
            FinLib.get(Bool, nu, rename_mask(nu, bwd, FinLib.get(FinLib.Vec(Bool, nu), nu, mat, bp)), y),
            FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nu, mat, bp), by),
            Equal.cong(FinLib.Vec(Bool, nu), Bool, r => FinLib.get(Bool, nu, r, y),
              FinLib.get(FinLib.Vec(Bool, nu), nu, rename_matrix(nu, bwd, mat), p),
              rename_mask(nu, bwd, FinLib.get(FinLib.Vec(Bool, nu), nu, mat, bp)),
              get_rename_matrix(nu, bwd, mat, p)),
            Predicates.vec_pullback_get(Bool, nu, nu, bwd,
              FinLib.get(FinLib.Vec(Bool, nu), nu, mat, bp), y))),
        Equal.trans(Bool,
          FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nu, mat, bp), by),
          FinLib.get(Bool, nu, Semantics.col_of_matrix(nu, nu, mat, by), bp),
          FinLib.get(Bool, nu, rename_mask(nu, bwd, Semantics.col_of_matrix(nu, nu, mat, by)), p),
          Equal.sym(Bool, FinLib.get(Bool, nu, Semantics.col_of_matrix(nu, nu, mat, by), bp),
            FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nu, mat, bp), by),
            Semantics.get_col_of_matrix(nu, nu, mat, by, bp)),
          Equal.sym(Bool,
            FinLib.get(Bool, nu, rename_mask(nu, bwd, Semantics.col_of_matrix(nu, nu, mat, by)), p),
            FinLib.get(Bool, nu, Semantics.col_of_matrix(nu, nu, mat, by), bp),
            Predicates.vec_pullback_get(Bool, nu, nu, bwd,
              Semantics.col_of_matrix(nu, nu, mat, by), p)))))

def get_transpose_go(+m: Nat, +nu: Nat, +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    +xs: FinLib.Vec(FinLib.At(nu), m), +i: FinLib.At(m)) ->
    {FinLib.get(FinLib.Vec(Bool, nu), m, Semantics.transpose_go(m, nu, mat, xs), i) ==
     Semantics.col_of_matrix(nu, nu, mat, FinLib.get(FinLib.At(nu), m, xs, i)) :
     FinLib.Vec(Bool, nu)}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(FinLib.Vec(Bool, nu), 0n, Semantics.transpose_go(0n, nu, mat, xs), i) ==
         Semantics.col_of_matrix(nu, nu, mat, FinLib.get(FinLib.At(nu), 0n, xs, i)) :
         FinLib.Vec(Bool, nu)}, i)
    case 1n+k:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_transpose_go(k, nu, mat, tl, j)

def get_transpose_mat(+nu: Nat, +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu), +z: FinLib.At(nu)) ->
    {FinLib.get(FinLib.Vec(Bool, nu), nu, Semantics.transpose_mat(nu, mat), z) ==
     Semantics.col_of_matrix(nu, nu, mat, z) : FinLib.Vec(Bool, nu)}:
  Equal.trans(FinLib.Vec(Bool, nu),
    FinLib.get(FinLib.Vec(Bool, nu), nu, Semantics.transpose_mat(nu, mat), z),
    Semantics.col_of_matrix(nu, nu, mat, FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), z)),
    Semantics.col_of_matrix(nu, nu, mat, z),
    get_transpose_go(nu, nu, mat, FinLib.indices(nu), z),
    Equal.cong(FinLib.At(nu), FinLib.Vec(Bool, nu), x => Semantics.col_of_matrix(nu, nu, mat, x),
      FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), z), z, Semantics.get_indices(nu, z)))

def transpose_rename_go(+m: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu), +xs: FinLib.Vec(FinLib.At(nu), m)) ->
    {Semantics.transpose_go(m, nu, rename_matrix(nu, bwd, mat), xs) ==
     rename_rows(m, nu, bwd,
       Predicates.vec_pullback(FinLib.Vec(Bool, nu), m, nu,
         Predicates.vec_pullback(FinLib.At(nu), m, nu, xs, bwd),
         Semantics.transpose_mat(nu, mat))) : FinLib.Vec(FinLib.Vec(Bool, nu), m)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          +bx: FinLib.At(nu) = FinLib.get(FinLib.At(nu), nu, bwd, x)
          FinLib.cell_congr(FinLib.Vec(Bool, nu), FinLib.Vec(FinLib.Vec(Bool, nu), k),
            Semantics.col_of_matrix(nu, nu, rename_matrix(nu, bwd, mat), x),
            rename_mask(nu, bwd, FinLib.get(FinLib.Vec(Bool, nu), nu, Semantics.transpose_mat(nu, mat), bx)),
            Semantics.transpose_go(k, nu, rename_matrix(nu, bwd, mat), tl),
            rename_rows(k, nu, bwd,
              Predicates.vec_pullback(FinLib.Vec(Bool, nu), k, nu,
                Predicates.vec_pullback(FinLib.At(nu), k, nu, tl, bwd),
                Semantics.transpose_mat(nu, mat))),
            Equal.trans(FinLib.Vec(Bool, nu),
              Semantics.col_of_matrix(nu, nu, rename_matrix(nu, bwd, mat), x),
              rename_mask(nu, bwd, Semantics.col_of_matrix(nu, nu, mat, bx)),
              rename_mask(nu, bwd, FinLib.get(FinLib.Vec(Bool, nu), nu, Semantics.transpose_mat(nu, mat), bx)),
              col_of_rename_matrix(nu, bwd, mat, x),
              Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu), r => rename_mask(nu, bwd, r),
                Semantics.col_of_matrix(nu, nu, mat, bx),
                FinLib.get(FinLib.Vec(Bool, nu), nu, Semantics.transpose_mat(nu, mat), bx),
                Equal.sym(FinLib.Vec(Bool, nu),
                  FinLib.get(FinLib.Vec(Bool, nu), nu, Semantics.transpose_mat(nu, mat), bx),
                  Semantics.col_of_matrix(nu, nu, mat, bx), get_transpose_mat(nu, mat, bx)))),
            transpose_rename_go(k, nu, bwd, mat, tl))

def pullback_indices_id(+nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu)) ->
    {Predicates.vec_pullback(FinLib.At(nu), nu, nu, FinLib.indices(nu), bwd) == bwd :
     FinLib.Vec(FinLib.At(nu), nu)}:
  FinLib.vec_fin_ext(nu, nu,
    Predicates.vec_pullback(FinLib.At(nu), nu, nu, FinLib.indices(nu), bwd), bwd,
    +i =>
      Equal.trans(FinLib.At(nu),
        FinLib.get(FinLib.At(nu), nu,
          Predicates.vec_pullback(FinLib.At(nu), nu, nu, FinLib.indices(nu), bwd), i),
        FinLib.get(FinLib.At(nu), nu, bwd, FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), i)),
        FinLib.get(FinLib.At(nu), nu, bwd, i),
        Predicates.vec_pullback_get(FinLib.At(nu), nu, nu, FinLib.indices(nu), bwd, i),
        Equal.cong(FinLib.At(nu), FinLib.At(nu), z => FinLib.get(FinLib.At(nu), nu, bwd, z),
          FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), i), i, Semantics.get_indices(nu, i))))

def transpose_rename_matrix(+nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu)) ->
    {Semantics.transpose_mat(nu, rename_matrix(nu, bwd, mat)) ==
     rename_matrix(nu, bwd, Semantics.transpose_mat(nu, mat)) :
     FinLib.Vec(FinLib.Vec(Bool, nu), nu)}:
  Equal.trans(FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    Semantics.transpose_go(nu, nu, rename_matrix(nu, bwd, mat), FinLib.indices(nu)),
    rename_rows(nu, nu, bwd,
      Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu,
        Predicates.vec_pullback(FinLib.At(nu), nu, nu, FinLib.indices(nu), bwd),
        Semantics.transpose_mat(nu, mat))),
    rename_matrix(nu, bwd, Semantics.transpose_mat(nu, mat)),
    transpose_rename_go(nu, nu, bwd, mat, FinLib.indices(nu)),
    Equal.cong(FinLib.Vec(FinLib.At(nu), nu), FinLib.Vec(FinLib.Vec(Bool, nu), nu),
      idx => rename_rows(nu, nu, bwd,
        Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, idx, Semantics.transpose_mat(nu, mat))),
      Predicates.vec_pullback(FinLib.At(nu), nu, nu, FinLib.indices(nu), bwd),
      bwd, pullback_indices_id(nu, bwd)))

def col_of_rename_rows(+m: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m), +y: FinLib.At(nu)) ->
    {Semantics.col_of_matrix(m, nu, rename_rows(m, nu, bwd, rows), y) ==
     Semantics.col_of_matrix(m, nu, rows, FinLib.get(FinLib.At(nu), nu, bwd, y)) :
     FinLib.Vec(Bool, m)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match rows:
        case FinLib.Cell{r, tl}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, k),
            FinLib.get(Bool, nu, rename_mask(nu, bwd, r), y),
            FinLib.get(Bool, nu, r, FinLib.get(FinLib.At(nu), nu, bwd, y)),
            Semantics.col_of_matrix(k, nu, rename_rows(k, nu, bwd, tl), y),
            Semantics.col_of_matrix(k, nu, tl, FinLib.get(FinLib.At(nu), nu, bwd, y)),
            Predicates.vec_pullback_get(Bool, nu, nu, bwd, r, y),
            col_of_rename_rows(k, nu, bwd, tl, y))

def direct_subtypes_rename_go(+n: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +d: FinLib.At(n), +y: FinLib.At(nu), +m: Nat,
    +sups: FinLib.Vec(Maybe<&2, FinLib.At(n)>, m),
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), m)) ->
    {Semantics.direct_subtypes_go(n, nu, d, y, m, sups, rename_rows(m, nu, bwd, heads)) ==
     Semantics.direct_subtypes_go(n, nu, d, FinLib.get(FinLib.At(nu), nu, bwd, y), m, sups, heads) :
     FinLib.Vec(Bool, m)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match sups heads:
        case FinLib.Cell{ms, ts} FinLib.Cell{hm, th}:
          FinLib.cell_congr(Bool, FinLib.Vec(Bool, k),
            Bool.and(MCS.maybe_fin_eq(n, ms, Some{d}),
              FinLib.get(Bool, nu, rename_mask(nu, bwd, hm), y)),
            Bool.and(MCS.maybe_fin_eq(n, ms, Some{d}),
              FinLib.get(Bool, nu, hm, FinLib.get(FinLib.At(nu), nu, bwd, y))),
            Semantics.direct_subtypes_go(n, nu, d, y, k, ts, rename_rows(k, nu, bwd, th)),
            Semantics.direct_subtypes_go(n, nu, d, FinLib.get(FinLib.At(nu), nu, bwd, y), k, ts, th),
            Equal.cong(Bool, Bool, b => Bool.and(MCS.maybe_fin_eq(n, ms, Some{d}), b),
              FinLib.get(Bool, nu, rename_mask(nu, bwd, hm), y),
              FinLib.get(Bool, nu, hm, FinLib.get(FinLib.At(nu), nu, bwd, y)),
              Predicates.vec_pullback_get(Bool, nu, nu, bwd, hm, y)),
            direct_subtypes_rename_go(n, nu, bwd, d, y, k, ts, th))

# --- Key Lemma L4: Row/Matrix predicates & clause preservation under rename ---

def mat_typed_get(+m: Nat, +nu: Nat, +src: FinLib.Vec(Bool, m), +tgt: FinLib.Vec(Bool, nu),
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +h: {Semantics.mat_typed_bool(m, nu, src, tgt, rows) == True{} : Bool}, +i: FinLib.At(m)) ->
    {Semantics.row_typed_bool(nu, FinLib.get(Bool, m, src, i), tgt,
       FinLib.get(FinLib.Vec(Bool, nu), m, rows, i)) == True{} : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {Semantics.row_typed_bool(nu, FinLib.get(Bool, 0n, src, i), tgt,
           FinLib.get(FinLib.Vec(Bool, nu), 0n, rows, i)) == True{} : Bool}, i)
    case 1n+k:
      match src rows:
        case FinLib.Cell{s, ts} FinLib.Cell{r, tr}:
          match i:
            case FinLib.ZeroIndex{}:
              Logic.and_left(Semantics.row_typed_bool(nu, s, tgt, r),
                Semantics.mat_typed_bool(k, nu, ts, tgt, tr), h)
            case FinLib.NextIndex{j}:
              mat_typed_get(k, nu, ts, tgt, tr,
                Logic.and_right(Semantics.row_typed_bool(nu, s, tgt, r),
                  Semantics.mat_typed_bool(k, nu, ts, tgt, tr), h), j)

def row_typed_rename(+nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +s: Bool, +tgt: FinLib.Vec(Bool, nu), +row: FinLib.Vec(Bool, nu),
    +h: {Semantics.row_typed_bool(nu, s, tgt, row) == True{} : Bool}) ->
    {Semantics.row_typed_bool(nu, s, rename_mask(nu, bwd, tgt), rename_mask(nu, bwd, row)) ==
     True{} : Bool}:
  match s:
    case False{}:
      Semantics.vec_bool_eq_complete(nu, rename_mask(nu, bwd, row), Groups.vec_false(nu),
        Equal.trans(FinLib.Vec(Bool, nu),
          rename_mask(nu, bwd, row), rename_mask(nu, bwd, Groups.vec_false(nu)), Groups.vec_false(nu),
          Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu), r => rename_mask(nu, bwd, r),
            row, Groups.vec_false(nu), Semantics.vec_bool_eq_sound(nu, row, Groups.vec_false(nu), h)),
          rename_mask_false(nu, bwd)))
    case True{}:
      Semantics.vec_bool_eq_complete(nu,
        Semantics.vec_and(nu, rename_mask(nu, bwd, row), rename_mask(nu, bwd, tgt)),
        rename_mask(nu, bwd, row),
        Equal.trans(FinLib.Vec(Bool, nu),
          Semantics.vec_and(nu, rename_mask(nu, bwd, row), rename_mask(nu, bwd, tgt)),
          rename_mask(nu, bwd, Semantics.vec_and(nu, row, tgt)),
          rename_mask(nu, bwd, row),
          Equal.sym(FinLib.Vec(Bool, nu),
            rename_mask(nu, bwd, Semantics.vec_and(nu, row, tgt)),
            Semantics.vec_and(nu, rename_mask(nu, bwd, row), rename_mask(nu, bwd, tgt)),
            rename_mask_and(nu, bwd, row, tgt)),
          Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu), r => rename_mask(nu, bwd, r),
            Semantics.vec_and(nu, row, tgt), row,
            Semantics.vec_bool_eq_sound(nu, Semantics.vec_and(nu, row, tgt), row, h))))

def mat_typed_rename_go(+m: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +idx: FinLib.Vec(FinLib.At(nu), m), +src: FinLib.Vec(Bool, nu),
    +tgt: FinLib.Vec(Bool, nu), +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    +h: {Semantics.mat_typed_bool(nu, nu, src, tgt, mat) == True{} : Bool}) ->
    {Semantics.mat_typed_bool(m, nu,
       Predicates.vec_pullback(Bool, m, nu, idx, src),
       rename_mask(nu, bwd, tgt),
       rename_rows(m, nu, bwd, Predicates.vec_pullback(FinLib.Vec(Bool, nu), m, nu, idx, mat))) ==
     True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match idx:
        case FinLib.Cell{i, tl}:
          Logic.and_join(
            Semantics.row_typed_bool(nu, FinLib.get(Bool, nu, src, i), rename_mask(nu, bwd, tgt),
              rename_mask(nu, bwd, FinLib.get(FinLib.Vec(Bool, nu), nu, mat, i))),
            Semantics.mat_typed_bool(k, nu,
              Predicates.vec_pullback(Bool, k, nu, tl, src), rename_mask(nu, bwd, tgt),
              rename_rows(k, nu, bwd, Predicates.vec_pullback(FinLib.Vec(Bool, nu), k, nu, tl, mat))),
            row_typed_rename(nu, bwd, FinLib.get(Bool, nu, src, i), tgt,
              FinLib.get(FinLib.Vec(Bool, nu), nu, mat, i), mat_typed_get(nu, nu, src, tgt, mat, h, i)),
            mat_typed_rename_go(k, nu, bwd, tl, src, tgt, mat, h))

def rows_unique_get(+m: Nat, +nu: Nat, +mask: FinLib.Vec(Bool, m),
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +h: {Semantics.rows_unique_bool(m, nu, mask, rows) == True{} : Bool}, +i: FinLib.At(m)) ->
    {Logic.imp_bool(FinLib.get(Bool, m, mask, i),
       NatLib.nat_eq(FinLib.count_true(nu, FinLib.get(FinLib.Vec(Bool, nu), m, rows, i)), 1n)) ==
     True{} : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {Logic.imp_bool(FinLib.get(Bool, 0n, mask, i),
           NatLib.nat_eq(FinLib.count_true(nu, FinLib.get(FinLib.Vec(Bool, nu), 0n, rows, i)), 1n)) ==
         True{} : Bool}, i)
    case 1n+k:
      match mask rows:
        case FinLib.Cell{b, tm} FinLib.Cell{r, tr}:
          match i:
            case FinLib.ZeroIndex{}:
              Logic.and_left(
                Logic.imp_bool(b, NatLib.nat_eq(FinLib.count_true(nu, r), 1n)),
                Semantics.rows_unique_bool(k, nu, tm, tr), h)
            case FinLib.NextIndex{j}:
              rows_unique_get(k, nu, tm, tr,
                Logic.and_right(
                  Logic.imp_bool(b, NatLib.nat_eq(FinLib.count_true(nu, r), 1n)),
                  Semantics.rows_unique_bool(k, nu, tm, tr), h), j)

def rows_unique_rename_go(+m: Nat, +nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +idx: FinLib.Vec(FinLib.At(nu), m), +mask: FinLib.Vec(Bool, nu),
    +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    +h: {Semantics.rows_unique_bool(nu, nu, mask, mat) == True{} : Bool}) ->
    {Semantics.rows_unique_bool(m, nu,
       Predicates.vec_pullback(Bool, m, nu, idx, mask),
       rename_rows(m, nu, bij_bwd_vec(nu, bij),
         Predicates.vec_pullback(FinLib.Vec(Bool, nu), m, nu, idx, mat))) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match idx:
        case FinLib.Cell{i, tl}:
          +bwd: FinLib.Vec(FinLib.At(nu), nu) = bij_bwd_vec(nu, bij)
          +ri: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), nu, mat, i)
          +bi: Bool = FinLib.get(Bool, nu, mask, i)
          +hhd: {Logic.imp_bool(bi, NatLib.nat_eq(FinLib.count_true(nu, rename_mask(nu, bwd, ri)), 1n)) ==
                 True{} : Bool} =
            %Equal.sym(Nat, FinLib.count_true(nu, rename_mask(nu, bwd, ri)), FinLib.count_true(nu, ri),
              count_true_rename(nu, bij, hbij, ri)) :
              {Logic.imp_bool(bi, NatLib.nat_eq(_, 1n)) == True{} : Bool}
            rows_unique_get(nu, nu, mask, mat, h, i)
          Logic.and_join(
            Logic.imp_bool(bi, NatLib.nat_eq(FinLib.count_true(nu, rename_mask(nu, bwd, ri)), 1n)),
            Semantics.rows_unique_bool(k, nu,
              Predicates.vec_pullback(Bool, k, nu, tl, mask),
              rename_rows(k, nu, bwd, Predicates.vec_pullback(FinLib.Vec(Bool, nu), k, nu, tl, mat))),
            hhd, rows_unique_rename_go(k, nu, bij, hbij, tl, mask, mat, h))

def rows_in_range_get(+m: Nat, +nu: Nat, +rg: NatLib.Range, +mask: FinLib.Vec(Bool, m),
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +h: {Semantics.rows_in_range_bool(m, nu, rg, mask, rows) == True{} : Bool}, +i: FinLib.At(m)) ->
    {Logic.imp_bool(FinLib.get(Bool, m, mask, i),
       NatLib.in_range_bool(rg, FinLib.count_true(nu, FinLib.get(FinLib.Vec(Bool, nu), m, rows, i)))) ==
     True{} : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {Logic.imp_bool(FinLib.get(Bool, 0n, mask, i),
           NatLib.in_range_bool(rg, FinLib.count_true(nu, FinLib.get(FinLib.Vec(Bool, nu), 0n, rows, i)))) ==
         True{} : Bool}, i)
    case 1n+k:
      match mask rows:
        case FinLib.Cell{b, tm} FinLib.Cell{r, tr}:
          match i:
            case FinLib.ZeroIndex{}:
              Logic.and_left(
                Logic.imp_bool(b, NatLib.in_range_bool(rg, FinLib.count_true(nu, r))),
                Semantics.rows_in_range_bool(k, nu, rg, tm, tr), h)
            case FinLib.NextIndex{j}:
              rows_in_range_get(k, nu, rg, tm, tr,
                Logic.and_right(
                  Logic.imp_bool(b, NatLib.in_range_bool(rg, FinLib.count_true(nu, r))),
                  Semantics.rows_in_range_bool(k, nu, rg, tm, tr), h), j)

def rows_in_range_rename_go(+m: Nat, +nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool}, +rg: NatLib.Range,
    +idx: FinLib.Vec(FinLib.At(nu), m), +mask: FinLib.Vec(Bool, nu),
    +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    +h: {Semantics.rows_in_range_bool(nu, nu, rg, mask, mat) == True{} : Bool}) ->
    {Semantics.rows_in_range_bool(m, nu, rg,
       Predicates.vec_pullback(Bool, m, nu, idx, mask),
       rename_rows(m, nu, bij_bwd_vec(nu, bij),
         Predicates.vec_pullback(FinLib.Vec(Bool, nu), m, nu, idx, mat))) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match idx:
        case FinLib.Cell{i, tl}:
          +bwd: FinLib.Vec(FinLib.At(nu), nu) = bij_bwd_vec(nu, bij)
          +ri: FinLib.Vec(Bool, nu) = FinLib.get(FinLib.Vec(Bool, nu), nu, mat, i)
          +bi: Bool = FinLib.get(Bool, nu, mask, i)
          +hhd: {Logic.imp_bool(bi, NatLib.in_range_bool(rg, FinLib.count_true(nu, rename_mask(nu, bwd, ri)))) ==
                 True{} : Bool} =
            %Equal.sym(Nat, FinLib.count_true(nu, rename_mask(nu, bwd, ri)), FinLib.count_true(nu, ri),
              count_true_rename(nu, bij, hbij, ri)) :
              {Logic.imp_bool(bi, NatLib.in_range_bool(rg, _)) == True{} : Bool}
            rows_in_range_get(nu, nu, rg, mask, mat, h, i)
          Logic.and_join(
            Logic.imp_bool(bi, NatLib.in_range_bool(rg, FinLib.count_true(nu, rename_mask(nu, bwd, ri)))),
            Semantics.rows_in_range_bool(k, nu, rg,
              Predicates.vec_pullback(Bool, k, nu, tl, mask),
              rename_rows(k, nu, bwd, Predicates.vec_pullback(FinLib.Vec(Bool, nu), k, nu, tl, mat))),
            hhd, rows_in_range_rename_go(k, nu, bij, hbij, rg, tl, mask, mat, h))

# --- Helpers for Rooted, Abstracts, Keys, Groups, Disjoint under rename ---

def maybe_head_rename(+n: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +rel: Groups.RelConfig<n, nu>, +md: Maybe<&2, FinLib.At(n)>) ->
    {Semantics.maybe_head_mask(n, nu, rename_rel(n, nu, bwd, rel), md) ==
     rename_mask(nu, bwd, Semantics.maybe_head_mask(n, nu, rel, md)) : FinLib.Vec(Bool, nu)}:
  match md:
    case None{}:
      Equal.sym(FinLib.Vec(Bool, nu), rename_mask(nu, bwd, Groups.vec_false(nu)),
        Groups.vec_false(nu), rename_mask_false(nu, bwd))
    case Some{c}: get_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), c)

def in_head_rename(+n: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n), +y: FinLib.At(nu)) ->
    {Groups.in_head(n, nu, rename_rel(n, nu, bwd, rel), d, y) ==
     Groups.in_head(n, nu, rel, d, FinLib.get(FinLib.At(nu), nu, bwd, y)) : Bool}:
  Equal.trans(Bool,
    FinLib.get(Bool, nu, Groups.head_mask(n, nu, rename_rel(n, nu, bwd, rel), d), y),
    FinLib.get(Bool, nu, rename_mask(nu, bwd, Groups.head_mask(n, nu, rel, d)), y),
    Groups.in_head(n, nu, rel, d, FinLib.get(FinLib.At(nu), nu, bwd, y)),
    Equal.cong(FinLib.Vec(Bool, nu), Bool, m => FinLib.get(Bool, nu, m, y),
      Groups.head_mask(n, nu, rename_rel(n, nu, bwd, rel), d),
      rename_mask(nu, bwd, Groups.head_mask(n, nu, rel, d)),
      get_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), d)),
    Predicates.vec_pullback_get(Bool, nu, nu, bwd, Groups.head_mask(n, nu, rel, d), y))

def contains_row_rename(+n: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n), +p: FinLib.At(nu)) ->
    {Groups.contains_row(n, nu, rename_rel(n, nu, bwd, rel), d, p) ==
     rename_mask(nu, bwd, Groups.contains_row(n, nu, rel, d, FinLib.get(FinLib.At(nu), nu, bwd, p))) :
     FinLib.Vec(Bool, nu)}:
  Equal.trans(FinLib.Vec(Bool, nu),
    FinLib.get(FinLib.Vec(Bool, nu), nu, Semantics.contains_mat(n, nu, rename_rel(n, nu, bwd, rel), d), p),
    FinLib.get(FinLib.Vec(Bool, nu), nu, rename_matrix(nu, bwd, Semantics.contains_mat(n, nu, rel, d)), p),
    rename_mask(nu, bwd, Groups.contains_row(n, nu, rel, d, FinLib.get(FinLib.At(nu), nu, bwd, p))),
    Equal.cong(FinLib.Vec(FinLib.Vec(Bool, nu), nu), FinLib.Vec(Bool, nu),
      mt => FinLib.get(FinLib.Vec(Bool, nu), nu, mt, p),
      Semantics.contains_mat(n, nu, rename_rel(n, nu, bwd, rel), d),
      rename_matrix(nu, bwd, Semantics.contains_mat(n, nu, rel, d)),
      get_rename_mats(n, nu, bwd, Groups.cfg_contains(n, nu, rel), d)),
    get_rename_matrix(nu, bwd, Semantics.contains_mat(n, nu, rel, d), p))

def child_objects_mask_rename_over(+n: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>, +p: FinLib.At(n), +y: FinLib.At(nu),
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m)) ->
    {Groups.child_objects_mask_over(n, nu, fam, rename_rel(n, nu, bwd, rel), p, y, m, cs) ==
     rename_mask(nu, bwd, Groups.child_objects_mask_over(n, nu, fam, rel, p,
       FinLib.get(FinLib.At(nu), nu, bwd, y), m, cs)) : FinLib.Vec(Bool, nu)}:
  match m:
    case 0n:
      Equal.sym(FinLib.Vec(Bool, nu), rename_mask(nu, bwd, Groups.vec_false(nu)),
        Groups.vec_false(nu), rename_mask_false(nu, bwd))
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          +by: FinLib.At(nu) = FinLib.get(FinLib.At(nu), nu, bwd, y)
          +cond: Bool = Groups.parent_is_ancestor(n, fam, p, c)
          +r_old: FinLib.Vec(Bool, nu) = Groups.contains_row(n, nu, rel, c, by)
          +r_new: FinLib.Vec(Bool, nu) = Groups.contains_row(n, nu, rename_rel(n, nu, bwd, rel), c, y)
          +e_sel: {Groups.select_row(nu, cond, r_new) ==
                   rename_mask(nu, bwd, Groups.select_row(nu, cond, r_old)) : FinLib.Vec(Bool, nu)} =
            Equal.trans(FinLib.Vec(Bool, nu),
              Groups.select_row(nu, cond, r_new),
              Groups.select_row(nu, cond, rename_mask(nu, bwd, r_old)),
              rename_mask(nu, bwd, Groups.select_row(nu, cond, r_old)),
              Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu),
                r => Groups.select_row(nu, cond, r), r_new, rename_mask(nu, bwd, r_old),
                contains_row_rename(n, nu, bwd, rel, c, y)),
              Equal.sym(FinLib.Vec(Bool, nu),
                rename_mask(nu, bwd, Groups.select_row(nu, cond, r_old)),
                Groups.select_row(nu, cond, rename_mask(nu, bwd, r_old)),
                rename_mask_select(nu, bwd, cond, r_old)))
          Equal.trans(FinLib.Vec(Bool, nu),
            Groups.vec_or(nu, Groups.select_row(nu, cond, r_new),
              Groups.child_objects_mask_over(n, nu, fam, rename_rel(n, nu, bwd, rel), p, y, k, tl)),
            Groups.vec_or(nu, rename_mask(nu, bwd, Groups.select_row(nu, cond, r_old)),
              rename_mask(nu, bwd, Groups.child_objects_mask_over(n, nu, fam, rel, p, by, k, tl))),
            rename_mask(nu, bwd, Groups.vec_or(nu, Groups.select_row(nu, cond, r_old),
              Groups.child_objects_mask_over(n, nu, fam, rel, p, by, k, tl))),
            Groups.vec_or_congr(nu,
              Groups.select_row(nu, cond, r_new),
              rename_mask(nu, bwd, Groups.select_row(nu, cond, r_old)),
              Groups.child_objects_mask_over(n, nu, fam, rename_rel(n, nu, bwd, rel), p, y, k, tl),
              rename_mask(nu, bwd, Groups.child_objects_mask_over(n, nu, fam, rel, p, by, k, tl)),
              e_sel, child_objects_mask_rename_over(n, nu, bwd, fam, rel, p, y, k, tl)),
            Equal.sym(FinLib.Vec(Bool, nu),
              rename_mask(nu, bwd, Groups.vec_or(nu, Groups.select_row(nu, cond, r_old),
                Groups.child_objects_mask_over(n, nu, fam, rel, p, by, k, tl))),
              Groups.vec_or(nu, rename_mask(nu, bwd, Groups.select_row(nu, cond, r_old)),
                rename_mask(nu, bwd, Groups.child_objects_mask_over(n, nu, fam, rel, p, by, k, tl))),
              rename_mask_or(nu, bwd, Groups.select_row(nu, cond, r_old),
                Groups.child_objects_mask_over(n, nu, fam, rel, p, by, k, tl))))

def all_used_get(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +r_obj: FinLib.At(nu), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m),
    +h: {Semantics.all_used_over(n, nu, fam, rel, r_obj, m, xs) == True{} : Bool},
    +x: FinLib.At(nu), +hmem: {Span.vec_mem_fin(nu, m, x, xs) == True{} : Bool}) ->
    {Semantics.used_obj_at_bool(n, nu, fam, rel, r_obj, x) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem, {Semantics.used_obj_at_bool(n, nu, fam, rel, r_obj, x) == True{} : Bool})
    case 1n+k:
      match xs:
        case FinLib.Cell{y, tl}:
          Span.or_split_use(FinLib.fin_eq(nu, x, y), Span.vec_mem_fin(nu, k, x, tl),
            {Semantics.used_obj_at_bool(n, nu, fam, rel, r_obj, x) == True{} : Bool}, hmem,
            heq =>
              +exy: {x == y : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, x, y, heq)
              %Equal.sym(FinLib.At(nu), x, y, exy) :
                {Semantics.used_obj_at_bool(n, nu, fam, rel, r_obj, _) == True{} : Bool}
              Logic.and_left(Semantics.used_obj_at_bool(n, nu, fam, rel, r_obj, y),
                Semantics.all_used_over(n, nu, fam, rel, r_obj, k, tl), h),
            hrest =>
              all_used_get(n, nu, fam, rel, r_obj, k, tl,
                Logic.and_right(Semantics.used_obj_at_bool(n, nu, fam, rel, r_obj, y),
                  Semantics.all_used_over(n, nu, fam, rel, r_obj, k, tl), h), x, hrest))

def all_used_rename_go(+n: Nat, +nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>, +r_obj: FinLib.At(nu),
    +h: {Semantics.all_used_over(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu)) == True{} : Bool},
    +m: Nat, +ys: FinLib.Vec(FinLib.At(nu), m)) ->
    {Semantics.all_used_over(n, nu, fam, rename_rel(n, nu, bij_bwd_vec(nu, bij), rel),
       bij_fwd(nu, bij, r_obj), m, ys) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ys:
        case FinLib.Cell{y, tl}:
          +bwd: FinLib.Vec(FinLib.At(nu), nu) = bij_bwd_vec(nu, bij)
          +by: FinLib.At(nu) = bij_bwd(nu, bij, y)
          +fr: FinLib.At(nu) = bij_fwd(nu, bij, r_obj)
          +efin: {FinLib.fin_eq(nu, y, fr) == FinLib.fin_eq(nu, by, r_obj) : Bool} =
            Equal.trans(Bool, FinLib.fin_eq(nu, y, fr), FinLib.fin_eq(nu, fr, y), FinLib.fin_eq(nu, by, r_obj),
              Span.fin_eq_symm(nu, y, fr),
              Equal.trans(Bool, FinLib.fin_eq(nu, fr, y), FinLib.fin_eq(nu, r_obj, by), FinLib.fin_eq(nu, by, r_obj),
                Equal.sym(Bool, FinLib.fin_eq(nu, r_obj, by), FinLib.fin_eq(nu, fr, y),
                  fin_eq_bwd_r(nu, bij, hbij, y, r_obj)),
                Span.fin_eq_symm(nu, r_obj, by)))
          +enr: {Semantics.non_root_decls_at(n, nu, fam, rename_rel(n, nu, bwd, rel), y) ==
                 Semantics.non_root_decls_at(n, nu, fam, rel, by) : FinLib.Vec(Bool, n)} =
            Equal.cong(FinLib.Vec(Bool, n), FinLib.Vec(Bool, n),
              v => FinLib.set(Bool, n, v, MCS.fam_root(n, fam), False{}),
              Semantics.col_of_matrix(n, nu, rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel)), y),
              Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), by),
              col_of_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), y))
          +hy: {Semantics.used_obj_at_bool(n, nu, fam, rename_rel(n, nu, bwd, rel), fr, y) == True{} : Bool} =
            %Equal.sym(Bool, FinLib.fin_eq(nu, y, fr), FinLib.fin_eq(nu, by, r_obj), efin) :
              {Logic.imp_bool(Bool.not(_),
                 FinLib.vec_any_true(n, Semantics.non_root_decls_at(n, nu, fam, rename_rel(n, nu, bwd, rel), y))) ==
               True{} : Bool}
            %Equal.sym(FinLib.Vec(Bool, n),
              Semantics.non_root_decls_at(n, nu, fam, rename_rel(n, nu, bwd, rel), y),
              Semantics.non_root_decls_at(n, nu, fam, rel, by), enr) :
              {Logic.imp_bool(Bool.not(FinLib.fin_eq(nu, by, r_obj)), FinLib.vec_any_true(n, _)) == True{} : Bool}
            all_used_get(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu), h, by, Span.vec_mem_indices(nu, by))
          Logic.and_join(
            Semantics.used_obj_at_bool(n, nu, fam, rename_rel(n, nu, bwd, rel), fr, y),
            Semantics.all_used_over(n, nu, fam, rename_rel(n, nu, bwd, rel), fr, k, tl),
            hy, all_used_rename_go(n, nu, bij, hbij, fam, rel, r_obj, h, k, tl))

def rooted_rename(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool}, +cand: Semantics.FinCandidate<n, nu>,
    +h: {Semantics.rooted_bool(n, nu, core, cand) == True{} : Bool}) ->
    {Semantics.rooted_bool(n, nu, core, rename_candidate(n, nu, bij, cand)) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +r_obj: FinLib.At(nu) = Semantics.cand_root(n, nu, cand)
  +bwd: FinLib.Vec(FinLib.At(nu), nu) = bij_bwd_vec(nu, bij)
  +rel2: Groups.RelConfig<n, nu> = rename_rel(n, nu, bwd, rel)
  +fr: FinLib.At(nu) = bij_fwd(nu, bij, r_obj)
  +b1: Bool = Semantics.vec_bool_eq(nu, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)),
    Semantics.singleton_mask(nu, r_obj))
  +b2: Bool = Semantics.vec_bool_eq(n, Semantics.non_root_decls_at(n, nu, fam, rel, r_obj), Groups.vec_false(n))
  +b3: Bool = Semantics.all_used_over(n, nu, fam, rel, r_obj, nu, FinLib.indices(nu))
  +h23: {Bool.and(b2, b3) == True{} : Bool} = Logic.and_right(b1, Bool.and(b2, b3), h)
  +p1: {Semantics.vec_bool_eq(nu, Groups.head_mask(n, nu, rel2, MCS.fam_root(n, fam)),
          Semantics.singleton_mask(nu, fr)) == True{} : Bool} =
    Semantics.vec_bool_eq_complete(nu, Groups.head_mask(n, nu, rel2, MCS.fam_root(n, fam)),
      Semantics.singleton_mask(nu, fr),
      Equal.trans(FinLib.Vec(Bool, nu),
        Groups.head_mask(n, nu, rel2, MCS.fam_root(n, fam)),
        rename_mask(nu, bwd, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam))),
        Semantics.singleton_mask(nu, fr),
        get_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), MCS.fam_root(n, fam)),
        Equal.trans(FinLib.Vec(Bool, nu),
          rename_mask(nu, bwd, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam))),
          rename_mask(nu, bwd, Semantics.singleton_mask(nu, r_obj)),
          Semantics.singleton_mask(nu, fr),
          Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu), r => rename_mask(nu, bwd, r),
            Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)), Semantics.singleton_mask(nu, r_obj),
            Semantics.vec_bool_eq_sound(nu, Groups.head_mask(n, nu, rel, MCS.fam_root(n, fam)),
              Semantics.singleton_mask(nu, r_obj), Logic.and_left(b1, Bool.and(b2, b3), h))),
          rename_mask_singleton(nu, bij, hbij, r_obj))))
  +p2: {Semantics.vec_bool_eq(n, Semantics.non_root_decls_at(n, nu, fam, rel2, fr),
          Groups.vec_false(n)) == True{} : Bool} =
    Semantics.vec_bool_eq_complete(n, Semantics.non_root_decls_at(n, nu, fam, rel2, fr), Groups.vec_false(n),
      Equal.trans(FinLib.Vec(Bool, n),
        Semantics.non_root_decls_at(n, nu, fam, rel2, fr),
        Semantics.non_root_decls_at(n, nu, fam, rel, r_obj),
        Groups.vec_false(n),
        Equal.trans(FinLib.Vec(Bool, n),
          Semantics.non_root_decls_at(n, nu, fam, rel2, fr),
          Semantics.non_root_decls_at(n, nu, fam, rel, bij_bwd(nu, bij, fr)),
          Semantics.non_root_decls_at(n, nu, fam, rel, r_obj),
          Equal.cong(FinLib.Vec(Bool, n), FinLib.Vec(Bool, n),
            v => FinLib.set(Bool, n, v, MCS.fam_root(n, fam), False{}),
            Semantics.col_of_matrix(n, nu, rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel)), fr),
            Semantics.col_of_matrix(n, nu, Groups.cfg_head(n, nu, rel), bij_bwd(nu, bij, fr)),
            col_of_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), fr)),
          Equal.cong(FinLib.At(nu), FinLib.Vec(Bool, n),
            x => Semantics.non_root_decls_at(n, nu, fam, rel, x),
            bij_bwd(nu, bij, fr), r_obj, bij_bwd_fwd(nu, bij, hbij, r_obj))),
        Semantics.vec_bool_eq_sound(n, Semantics.non_root_decls_at(n, nu, fam, rel, r_obj),
          Groups.vec_false(n), Logic.and_left(b2, b3, h23))))
  Logic.and_join(
    Semantics.vec_bool_eq(nu, Groups.head_mask(n, nu, rel2, MCS.fam_root(n, fam)), Semantics.singleton_mask(nu, fr)),
    Bool.and(
      Semantics.vec_bool_eq(n, Semantics.non_root_decls_at(n, nu, fam, rel2, fr), Groups.vec_false(n)),
      Semantics.all_used_over(n, nu, fam, rel2, fr, nu, FinLib.indices(nu))),
    p1,
    Logic.and_join(
      Semantics.vec_bool_eq(n, Semantics.non_root_decls_at(n, nu, fam, rel2, fr), Groups.vec_false(n)),
      Semantics.all_used_over(n, nu, fam, rel2, fr, nu, FinLib.indices(nu)),
      p2, all_used_rename_go(n, nu, bij, hbij, fam, rel, r_obj, Logic.and_right(b2, b3, h23), nu, FinLib.indices(nu))))

def abstract_xs_get(+n: Nat, +nu: Nat, +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m),
    +h: {Semantics.abstract_xs(n, nu, fam, rel, d, m, xs) == True{} : Bool},
    +x: FinLib.At(nu), +hmem: {Span.vec_mem_fin(nu, m, x, xs) == True{} : Bool}) ->
    {Semantics.abstract_at_x_bool(n, nu, fam, rel, d, x) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem, {Semantics.abstract_at_x_bool(n, nu, fam, rel, d, x) == True{} : Bool})
    case 1n+k:
      match xs:
        case FinLib.Cell{y, tl}:
          Span.or_split_use(FinLib.fin_eq(nu, x, y), Span.vec_mem_fin(nu, k, x, tl),
            {Semantics.abstract_at_x_bool(n, nu, fam, rel, d, x) == True{} : Bool}, hmem,
            heq =>
              +exy: {x == y : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, x, y, heq)
              %Equal.sym(FinLib.At(nu), x, y, exy) :
                {Semantics.abstract_at_x_bool(n, nu, fam, rel, d, _) == True{} : Bool}
              Logic.and_left(Semantics.abstract_at_x_bool(n, nu, fam, rel, d, y),
                Semantics.abstract_xs(n, nu, fam, rel, d, k, tl), h),
            hrest =>
              abstract_xs_get(n, nu, fam, rel, d, k, tl,
                Logic.and_right(Semantics.abstract_at_x_bool(n, nu, fam, rel, d, y),
                  Semantics.abstract_xs(n, nu, fam, rel, d, k, tl), h), x, hrest))

def abstract_xs_rename(+n: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n),
    +h: {Semantics.abstract_xs(n, nu, fam, rel, d, nu, FinLib.indices(nu)) == True{} : Bool},
    +m: Nat, +ys: FinLib.Vec(FinLib.At(nu), m)) ->
    {Semantics.abstract_xs(n, nu, fam, rename_rel(n, nu, bwd, rel), d, m, ys) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ys:
        case FinLib.Cell{y, tl}:
          +by: FinLib.At(nu) = FinLib.get(FinLib.At(nu), nu, bwd, y)
          +rel2: Groups.RelConfig<n, nu> = rename_rel(n, nu, bwd, rel)
          +esubs: {Semantics.direct_subtypes_at(n, nu, fam, rel2, d, y) ==
                   Semantics.direct_subtypes_at(n, nu, fam, rel, d, by) : FinLib.Vec(Bool, n)} =
            direct_subtypes_rename_go(n, nu, bwd, d, y, n, MCS.fam_super(n, fam), Groups.cfg_head(n, nu, rel))
          +hy: {Semantics.abstract_at_x_bool(n, nu, fam, rel2, d, y) == True{} : Bool} =
            %Equal.sym(Bool, Groups.in_head(n, nu, rel2, d, y), Groups.in_head(n, nu, rel, d, by),
              in_head_rename(n, nu, bwd, rel, d, y)) :
              {Bool.and(
                 Logic.imp_bool(_, FinLib.vec_any_true(n, Semantics.direct_subtypes_at(n, nu, fam, rel2, d, y))),
                 NatLib.is_le(FinLib.count_true(n, Semantics.direct_subtypes_at(n, nu, fam, rel2, d, y)), 1n)) ==
               True{} : Bool}
            %Equal.sym(FinLib.Vec(Bool, n), Semantics.direct_subtypes_at(n, nu, fam, rel2, d, y),
              Semantics.direct_subtypes_at(n, nu, fam, rel, d, by), esubs) :
              {Bool.and(
                 Logic.imp_bool(Groups.in_head(n, nu, rel, d, by), FinLib.vec_any_true(n, _)),
                 NatLib.is_le(FinLib.count_true(n, _), 1n)) == True{} : Bool}
            abstract_xs_get(n, nu, fam, rel, d, nu, FinLib.indices(nu), h, by, Span.vec_mem_indices(nu, by))
          Logic.and_join(Semantics.abstract_at_x_bool(n, nu, fam, rel2, d, y),
            Semantics.abstract_xs(n, nu, fam, rel2, d, k, tl),
            hy, abstract_xs_rename(n, nu, bwd, fam, rel, d, h, k, tl))

def keys_ts_get(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +p: FinLib.At(nu), +m: Nat, +ts: FinLib.Vec(FinLib.At(nu), m),
    +h: {Semantics.keys_ts(n, nu, rel, d, p, m, ts) == True{} : Bool},
    +t: FinLib.At(nu), +hmem: {Span.vec_mem_fin(nu, m, t, ts) == True{} : Bool}) ->
    {NatLib.is_le(FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel, d, p, t)), 1n) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {NatLib.is_le(FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel, d, p, t)), 1n) == True{} : Bool})
    case 1n+k:
      match ts:
        case FinLib.Cell{y, tl}:
          Span.or_split_use(FinLib.fin_eq(nu, t, y), Span.vec_mem_fin(nu, k, t, tl),
            {NatLib.is_le(FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel, d, p, t)), 1n) == True{} : Bool},
            hmem,
            heq =>
              +ety: {t == y : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, t, y, heq)
              %Equal.sym(FinLib.At(nu), t, y, ety) :
                {NatLib.is_le(FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel, d, p, _)), 1n) == True{} : Bool}
              Logic.and_left(
                NatLib.is_le(FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel, d, p, y)), 1n),
                Semantics.keys_ts(n, nu, rel, d, p, k, tl), h),
            hrest =>
              keys_ts_get(n, nu, rel, d, p, k, tl,
                Logic.and_right(
                  NatLib.is_le(FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel, d, p, y)), 1n),
                  Semantics.keys_ts(n, nu, rel, d, p, k, tl), h), t, hrest))

def keys_ps_get(+n: Nat, +nu: Nat, +rel: Groups.RelConfig<n, nu>,
    +d: FinLib.At(n), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m),
    +h: {Semantics.keys_ps(n, nu, rel, d, m, ps) == True{} : Bool},
    +p: FinLib.At(nu), +hmem: {Span.vec_mem_fin(nu, m, p, ps) == True{} : Bool}) ->
    {Semantics.keys_ts(n, nu, rel, d, p, nu, FinLib.indices(nu)) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem, {Semantics.keys_ts(n, nu, rel, d, p, nu, FinLib.indices(nu)) == True{} : Bool})
    case 1n+k:
      match ps:
        case FinLib.Cell{y, tl}:
          Span.or_split_use(FinLib.fin_eq(nu, p, y), Span.vec_mem_fin(nu, k, p, tl),
            {Semantics.keys_ts(n, nu, rel, d, p, nu, FinLib.indices(nu)) == True{} : Bool}, hmem,
            heq =>
              +epy: {p == y : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, p, y, heq)
              %Equal.sym(FinLib.At(nu), p, y, epy) :
                {Semantics.keys_ts(n, nu, rel, d, _, nu, FinLib.indices(nu)) == True{} : Bool}
              Logic.and_left(Semantics.keys_ts(n, nu, rel, d, y, nu, FinLib.indices(nu)),
                Semantics.keys_ps(n, nu, rel, d, k, tl), h),
            hrest =>
              keys_ps_get(n, nu, rel, d, k, tl,
                Logic.and_right(Semantics.keys_ts(n, nu, rel, d, y, nu, FinLib.indices(nu)),
                  Semantics.keys_ps(n, nu, rel, d, k, tl), h), p, hrest))

def key_fiber_rename(+n: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n), +p: FinLib.At(nu), +t: FinLib.At(nu)) ->
    {Semantics.key_fiber_mask(n, nu, rename_rel(n, nu, bwd, rel), d, p, t) ==
     rename_mask(nu, bwd, Semantics.key_fiber_mask(n, nu, rel, d,
       FinLib.get(FinLib.At(nu), nu, bwd, p), FinLib.get(FinLib.At(nu), nu, bwd, t))) :
     FinLib.Vec(Bool, nu)}:
  +bp: FinLib.At(nu) = FinLib.get(FinLib.At(nu), nu, bwd, p)
  +bt: FinLib.At(nu) = FinLib.get(FinLib.At(nu), nu, bwd, t)
  +rel2: Groups.RelConfig<n, nu> = rename_rel(n, nu, bwd, rel)
  +ec: {Groups.contains_row(n, nu, rel2, d, p) ==
        rename_mask(nu, bwd, Groups.contains_row(n, nu, rel, d, bp)) : FinLib.Vec(Bool, nu)} =
    contains_row_rename(n, nu, bwd, rel, d, p)
  +ed: {Semantics.deref_col(n, nu, rel2, d, t) ==
        rename_mask(nu, bwd, Semantics.deref_col(n, nu, rel, d, bt)) : FinLib.Vec(Bool, nu)} =
    Equal.trans(FinLib.Vec(Bool, nu),
      Semantics.col_of_matrix(nu, nu, Semantics.deref_mat(n, nu, rel2, d), t),
      Semantics.col_of_matrix(nu, nu, rename_matrix(nu, bwd, Semantics.deref_mat(n, nu, rel, d)), t),
      rename_mask(nu, bwd, Semantics.deref_col(n, nu, rel, d, bt)),
      Equal.cong(FinLib.Vec(FinLib.Vec(Bool, nu), nu), FinLib.Vec(Bool, nu),
        mt => Semantics.col_of_matrix(nu, nu, mt, t),
        Semantics.deref_mat(n, nu, rel2, d),
        rename_matrix(nu, bwd, Semantics.deref_mat(n, nu, rel, d)),
        get_rename_mats(n, nu, bwd, Groups.cfg_deref(n, nu, rel), d)),
      col_of_rename_matrix(nu, bwd, Semantics.deref_mat(n, nu, rel, d), t))
  Equal.trans(FinLib.Vec(Bool, nu),
    Semantics.vec_and(nu, Groups.contains_row(n, nu, rel2, d, p), Semantics.deref_col(n, nu, rel2, d, t)),
    Semantics.vec_and(nu,
      rename_mask(nu, bwd, Groups.contains_row(n, nu, rel, d, bp)),
      rename_mask(nu, bwd, Semantics.deref_col(n, nu, rel, d, bt))),
    rename_mask(nu, bwd, Semantics.key_fiber_mask(n, nu, rel, d, bp, bt)),
    Equal.trans(FinLib.Vec(Bool, nu),
      Semantics.vec_and(nu, Groups.contains_row(n, nu, rel2, d, p), Semantics.deref_col(n, nu, rel2, d, t)),
      Semantics.vec_and(nu, rename_mask(nu, bwd, Groups.contains_row(n, nu, rel, d, bp)),
        Semantics.deref_col(n, nu, rel2, d, t)),
      Semantics.vec_and(nu, rename_mask(nu, bwd, Groups.contains_row(n, nu, rel, d, bp)),
        rename_mask(nu, bwd, Semantics.deref_col(n, nu, rel, d, bt))),
      Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu),
        v => Semantics.vec_and(nu, v, Semantics.deref_col(n, nu, rel2, d, t)),
        Groups.contains_row(n, nu, rel2, d, p),
        rename_mask(nu, bwd, Groups.contains_row(n, nu, rel, d, bp)), ec),
      Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu),
        v => Semantics.vec_and(nu, rename_mask(nu, bwd, Groups.contains_row(n, nu, rel, d, bp)), v),
        Semantics.deref_col(n, nu, rel2, d, t),
        rename_mask(nu, bwd, Semantics.deref_col(n, nu, rel, d, bt)), ed)),
    Equal.sym(FinLib.Vec(Bool, nu),
      rename_mask(nu, bwd, Semantics.key_fiber_mask(n, nu, rel, d, bp, bt)),
      Semantics.vec_and(nu, rename_mask(nu, bwd, Groups.contains_row(n, nu, rel, d, bp)),
        rename_mask(nu, bwd, Semantics.deref_col(n, nu, rel, d, bt))),
      rename_mask_and(nu, bwd, Groups.contains_row(n, nu, rel, d, bp),
        Semantics.deref_col(n, nu, rel, d, bt))))

def keys_ts_rename(+n: Nat, +nu: Nat, +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n), +p: FinLib.At(nu),
    +h: {Semantics.keys_ts(n, nu, rel, d, bij_bwd(nu, bij, p), nu, FinLib.indices(nu)) == True{} : Bool},
    +m: Nat, +ts: FinLib.Vec(FinLib.At(nu), m)) ->
    {Semantics.keys_ts(n, nu, rename_rel(n, nu, bij_bwd_vec(nu, bij), rel), d, p, m, ts) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ts:
        case FinLib.Cell{t, tl}:
          +bwd: FinLib.Vec(FinLib.At(nu), nu) = bij_bwd_vec(nu, bij)
          +bp: FinLib.At(nu) = bij_bwd(nu, bij, p)
          +bt: FinLib.At(nu) = bij_bwd(nu, bij, t)
          +rel2: Groups.RelConfig<n, nu> = rename_rel(n, nu, bwd, rel)
          +ecnt: {FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel2, d, p, t)) ==
                  FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel, d, bp, bt)) : Nat} =
            Equal.trans(Nat,
              FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel2, d, p, t)),
              FinLib.count_true(nu, rename_mask(nu, bwd, Semantics.key_fiber_mask(n, nu, rel, d, bp, bt))),
              FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel, d, bp, bt)),
              Equal.cong(FinLib.Vec(Bool, nu), Nat, v => FinLib.count_true(nu, v),
                Semantics.key_fiber_mask(n, nu, rel2, d, p, t),
                rename_mask(nu, bwd, Semantics.key_fiber_mask(n, nu, rel, d, bp, bt)),
                key_fiber_rename(n, nu, bwd, rel, d, p, t)),
              count_true_rename(nu, bij, hbij, Semantics.key_fiber_mask(n, nu, rel, d, bp, bt)))
          +ht: {NatLib.is_le(FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel2, d, p, t)), 1n) ==
                True{} : Bool} =
            %Equal.sym(Nat,
              FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel2, d, p, t)),
              FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel, d, bp, bt)), ecnt) :
              {NatLib.is_le(_, 1n) == True{} : Bool}
            keys_ts_get(n, nu, rel, d, bp, nu, FinLib.indices(nu), h, bt, Span.vec_mem_indices(nu, bt))
          Logic.and_join(
            NatLib.is_le(FinLib.count_true(nu, Semantics.key_fiber_mask(n, nu, rel2, d, p, t)), 1n),
            Semantics.keys_ts(n, nu, rel2, d, p, k, tl),
            ht, keys_ts_rename(n, nu, bij, hbij, rel, d, p, h, k, tl))

def keys_ps_rename(+n: Nat, +nu: Nat, +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n),
    +h: {Semantics.keys_ps(n, nu, rel, d, nu, FinLib.indices(nu)) == True{} : Bool},
    +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) ->
    {Semantics.keys_ps(n, nu, rename_rel(n, nu, bij_bwd_vec(nu, bij), rel), d, m, ps) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          +bp: FinLib.At(nu) = bij_bwd(nu, bij, p)
          +rel2: Groups.RelConfig<n, nu> = rename_rel(n, nu, bij_bwd_vec(nu, bij), rel)
          Logic.and_join(
            Semantics.keys_ts(n, nu, rel2, d, p, nu, FinLib.indices(nu)),
            Semantics.keys_ps(n, nu, rel2, d, k, tl),
            keys_ts_rename(n, nu, bij, hbij, rel, d, p,
              keys_ps_get(n, nu, rel, d, nu, FinLib.indices(nu), h, bp, Span.vec_mem_indices(nu, bp)),
              nu, FinLib.indices(nu)),
            keys_ps_rename(n, nu, bij, hbij, rel, d, h, k, tl))

def group_holds_get(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +rel: Groups.RelConfig<n, nu>,
    +p: FinLib.At(n), +m: Nat, +xs: FinLib.Vec(FinLib.At(nu), m),
    +h: {Groups.group_holds_over(n, nu, core, rel, p, m, xs) == True{} : Bool},
    +x: FinLib.At(nu), +hmem: {Span.vec_mem_fin(nu, m, x, xs) == True{} : Bool}) ->
    {Logic.imp_bool(Groups.in_head(n, nu, rel, p, x),
       NatLib.in_range_bool(MCS.group_of(n, core, p),
         FinLib.count_true(nu, Groups.child_objects_mask(n, nu, MCS.core_family(n, core), rel, p, x)))) ==
     True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {Logic.imp_bool(Groups.in_head(n, nu, rel, p, x),
           NatLib.in_range_bool(MCS.group_of(n, core, p),
             FinLib.count_true(nu, Groups.child_objects_mask(n, nu, MCS.core_family(n, core), rel, p, x)))) ==
         True{} : Bool})
    case 1n+k:
      match xs:
        case FinLib.Cell{y, tl}:
          +by: Bool = Logic.imp_bool(Groups.in_head(n, nu, rel, p, y),
            NatLib.in_range_bool(MCS.group_of(n, core, p),
              FinLib.count_true(nu, Groups.child_objects_mask(n, nu, MCS.core_family(n, core), rel, p, y))))
          Span.or_split_use(FinLib.fin_eq(nu, x, y), Span.vec_mem_fin(nu, k, x, tl),
            {Logic.imp_bool(Groups.in_head(n, nu, rel, p, x),
               NatLib.in_range_bool(MCS.group_of(n, core, p),
                 FinLib.count_true(nu, Groups.child_objects_mask(n, nu, MCS.core_family(n, core), rel, p, x)))) ==
             True{} : Bool}, hmem,
            heq =>
              +exy: {x == y : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, x, y, heq)
              %Equal.sym(FinLib.At(nu), x, y, exy) :
                {Logic.imp_bool(Groups.in_head(n, nu, rel, p, _),
                   NatLib.in_range_bool(MCS.group_of(n, core, p),
                     FinLib.count_true(nu, Groups.child_objects_mask(n, nu, MCS.core_family(n, core), rel, p, _)))) ==
                 True{} : Bool}
              Logic.and_left(by, Groups.group_holds_over(n, nu, core, rel, p, k, tl), h),
            hrest =>
              group_holds_get(n, nu, core, rel, p, k, tl,
                Logic.and_right(by, Groups.group_holds_over(n, nu, core, rel, p, k, tl), h), x, hrest))

def group_holds_rename_over(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool}, +rel: Groups.RelConfig<n, nu>, +p: FinLib.At(n),
    +h: {Groups.group_holds_bool(n, nu, core, rel, p) == True{} : Bool},
    +m: Nat, +ys: FinLib.Vec(FinLib.At(nu), m)) ->
    {Groups.group_holds_over(n, nu, core, rename_rel(n, nu, bij_bwd_vec(nu, bij), rel), p, m, ys) ==
     True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ys:
        case FinLib.Cell{y, tl}:
          +bwd: FinLib.Vec(FinLib.At(nu), nu) = bij_bwd_vec(nu, bij)
          +by: FinLib.At(nu) = bij_bwd(nu, bij, y)
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          +rel2: Groups.RelConfig<n, nu> = rename_rel(n, nu, bwd, rel)
          +ecnt: {FinLib.count_true(nu, Groups.child_objects_mask(n, nu, fam, rel2, p, y)) ==
                  FinLib.count_true(nu, Groups.child_objects_mask(n, nu, fam, rel, p, by)) : Nat} =
            Equal.trans(Nat,
              FinLib.count_true(nu, Groups.child_objects_mask(n, nu, fam, rel2, p, y)),
              FinLib.count_true(nu, rename_mask(nu, bwd, Groups.child_objects_mask(n, nu, fam, rel, p, by))),
              FinLib.count_true(nu, Groups.child_objects_mask(n, nu, fam, rel, p, by)),
              Equal.cong(FinLib.Vec(Bool, nu), Nat, v => FinLib.count_true(nu, v),
                Groups.child_objects_mask(n, nu, fam, rel2, p, y),
                rename_mask(nu, bwd, Groups.child_objects_mask(n, nu, fam, rel, p, by)),
                child_objects_mask_rename_over(n, nu, bwd, fam, rel, p, y, n, FinLib.indices(n))),
              count_true_rename(nu, bij, hbij, Groups.child_objects_mask(n, nu, fam, rel, p, by)))
          +hy: {Logic.imp_bool(Groups.in_head(n, nu, rel2, p, y),
                  NatLib.in_range_bool(MCS.group_of(n, core, p),
                    FinLib.count_true(nu, Groups.child_objects_mask(n, nu, fam, rel2, p, y)))) ==
                True{} : Bool} =
            %Equal.sym(Bool, Groups.in_head(n, nu, rel2, p, y), Groups.in_head(n, nu, rel, p, by),
              in_head_rename(n, nu, bwd, rel, p, y)) :
              {Logic.imp_bool(_,
                 NatLib.in_range_bool(MCS.group_of(n, core, p),
                   FinLib.count_true(nu, Groups.child_objects_mask(n, nu, fam, rel2, p, y)))) ==
               True{} : Bool}
            %Equal.sym(Nat,
              FinLib.count_true(nu, Groups.child_objects_mask(n, nu, fam, rel2, p, y)),
              FinLib.count_true(nu, Groups.child_objects_mask(n, nu, fam, rel, p, by)), ecnt) :
              {Logic.imp_bool(Groups.in_head(n, nu, rel, p, by),
                 NatLib.in_range_bool(MCS.group_of(n, core, p), _)) == True{} : Bool}
            group_holds_get(n, nu, core, rel, p, nu, FinLib.indices(nu), h, by, Span.vec_mem_indices(nu, by))
          Logic.and_join(
            Logic.imp_bool(Groups.in_head(n, nu, rel2, p, y),
              NatLib.in_range_bool(MCS.group_of(n, core, p),
                FinLib.count_true(nu, Groups.child_objects_mask(n, nu, fam, rel2, p, y)))),
            Groups.group_holds_over(n, nu, core, rel2, p, k, tl),
            hy, group_holds_rename_over(n, nu, core, bij, hbij, rel, p, h, k, tl))

def disjoint_pair_rename(+n: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>, +d1: FinLib.At(n), +d2: FinLib.At(n),
    +h: {Semantics.disjoint_pair_bool(n, nu, fam, rel, d1, d2) == True{} : Bool}) ->
    {Semantics.disjoint_pair_bool(n, nu, fam, rename_rel(n, nu, bwd, rel), d1, d2) == True{} : Bool}:
  +a12: Bool = Groups.ancestor_bool(n, fam, d1, d2)
  +a21: Bool = Groups.ancestor_bool(n, fam, d2, d1)
  +m1: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d1)
  +m2: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d2)
  +rel2: Groups.RelConfig<n, nu> = rename_rel(n, nu, bwd, rel)
  +m1p: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel2, d1)
  +m2p: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel2, d2)
  Span.or_split_use(Bool.or(a12, a21), Semantics.masks_disjoint_bool(nu, m1, m2),
    {Semantics.disjoint_pair_bool(n, nu, fam, rel2, d1, d2) == True{} : Bool}, h,
    hanc => Logic.or_left_true(Bool.or(a12, a21), Semantics.masks_disjoint_bool(nu, m1p, m2p), hanc),
    hmd =>
      +e1: {m1p == rename_mask(nu, bwd, m1) : FinLib.Vec(Bool, nu)} =
        get_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), d1)
      +e2: {m2p == rename_mask(nu, bwd, m2) : FinLib.Vec(Bool, nu)} =
        get_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), d2)
      +eqf: {Semantics.vec_and(nu, m1p, m2p) == Groups.vec_false(nu) : FinLib.Vec(Bool, nu)} =
        Equal.trans(FinLib.Vec(Bool, nu),
          Semantics.vec_and(nu, m1p, m2p),
          Semantics.vec_and(nu, rename_mask(nu, bwd, m1), rename_mask(nu, bwd, m2)),
          Groups.vec_false(nu),
          Equal.trans(FinLib.Vec(Bool, nu),
            Semantics.vec_and(nu, m1p, m2p),
            Semantics.vec_and(nu, rename_mask(nu, bwd, m1), m2p),
            Semantics.vec_and(nu, rename_mask(nu, bwd, m1), rename_mask(nu, bwd, m2)),
            Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu), v => Semantics.vec_and(nu, v, m2p),
              m1p, rename_mask(nu, bwd, m1), e1),
            Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu),
              v => Semantics.vec_and(nu, rename_mask(nu, bwd, m1), v),
              m2p, rename_mask(nu, bwd, m2), e2)),
          Equal.trans(FinLib.Vec(Bool, nu),
            Semantics.vec_and(nu, rename_mask(nu, bwd, m1), rename_mask(nu, bwd, m2)),
            rename_mask(nu, bwd, Semantics.vec_and(nu, m1, m2)),
            Groups.vec_false(nu),
            Equal.sym(FinLib.Vec(Bool, nu), rename_mask(nu, bwd, Semantics.vec_and(nu, m1, m2)),
              Semantics.vec_and(nu, rename_mask(nu, bwd, m1), rename_mask(nu, bwd, m2)),
              rename_mask_and(nu, bwd, m1, m2)),
            Equal.trans(FinLib.Vec(Bool, nu),
              rename_mask(nu, bwd, Semantics.vec_and(nu, m1, m2)),
              rename_mask(nu, bwd, Groups.vec_false(nu)),
              Groups.vec_false(nu),
              Equal.cong(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu), r => rename_mask(nu, bwd, r),
                Semantics.vec_and(nu, m1, m2), Groups.vec_false(nu),
                Semantics.vec_bool_eq_sound(nu, Semantics.vec_and(nu, m1, m2), Groups.vec_false(nu), hmd)),
              rename_mask_false(nu, bwd))))
      Logic.or_right_true(Bool.or(a12, a21), Semantics.masks_disjoint_bool(nu, m1p, m2p),
        Semantics.vec_bool_eq_complete(nu, Semantics.vec_and(nu, m1p, m2p), Groups.vec_false(nu), eqf)))

def disjoint_d2s_rename(+n: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>, +d1: FinLib.At(n),
    +m: Nat, +d2s: FinLib.Vec(FinLib.At(n), m),
    +h: {Semantics.disjoint_d2s(n, nu, fam, rel, d1, m, d2s) == True{} : Bool}) ->
    {Semantics.disjoint_d2s(n, nu, fam, rename_rel(n, nu, bwd, rel), d1, m, d2s) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match d2s:
        case FinLib.Cell{d2, tl}:
          Logic.and_join(
            Semantics.disjoint_pair_bool(n, nu, fam, rename_rel(n, nu, bwd, rel), d1, d2),
            Semantics.disjoint_d2s(n, nu, fam, rename_rel(n, nu, bwd, rel), d1, k, tl),
            disjoint_pair_rename(n, nu, bwd, fam, rel, d1, d2,
              Logic.and_left(Semantics.disjoint_pair_bool(n, nu, fam, rel, d1, d2),
                Semantics.disjoint_d2s(n, nu, fam, rel, d1, k, tl), h)),
            disjoint_d2s_rename(n, nu, bwd, fam, rel, d1, k, tl,
              Logic.and_right(Semantics.disjoint_pair_bool(n, nu, fam, rel, d1, d2),
                Semantics.disjoint_d2s(n, nu, fam, rel, d1, k, tl), h)))

def inherits_opt_rename(+n: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n), +ms: Maybe<&2, FinLib.At(n)>,
    +h: {Semantics.inherits_opt_bool(n, nu, rel, d, ms) == True{} : Bool}) ->
    {Semantics.inherits_opt_bool(n, nu, rename_rel(n, nu, bwd, rel), d, ms) == True{} : Bool}:
  match ms:
    case None{}: {==}
    case Some{s}:
      +rel2: Groups.RelConfig<n, nu> = rename_rel(n, nu, bwd, rel)
      +md: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d)
      +ms_m: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, s)
      %Equal.sym(FinLib.Vec(Bool, nu), Groups.head_mask(n, nu, rel2, d), rename_mask(nu, bwd, md),
        get_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), d)) :
        {Semantics.mask_subset_bool(nu, _, Groups.head_mask(n, nu, rel2, s)) == True{} : Bool}
      %Equal.sym(FinLib.Vec(Bool, nu), Groups.head_mask(n, nu, rel2, s), rename_mask(nu, bwd, ms_m),
        get_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), s)) :
        {Semantics.mask_subset_bool(nu, rename_mask(nu, bwd, md), _) == True{} : Bool}
      row_typed_rename(nu, bwd, True{}, ms_m, md, h)

def opt_rows_unique_rename(+n: Nat, +nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool}, +opt: Maybe<&2, FinLib.At(n)>,
    +mask: FinLib.Vec(Bool, nu), +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    +h: {Semantics.opt_rows_unique_bool(n, nu, opt, mask, mat) == True{} : Bool}) ->
    {Semantics.opt_rows_unique_bool(n, nu, opt,
       rename_mask(nu, bij_bwd_vec(nu, bij), mask),
       rename_matrix(nu, bij_bwd_vec(nu, bij), mat)) == True{} : Bool}:
  match opt:
    case None{}: {==}
    case Some{_}: rows_unique_rename_go(nu, nu, bij, hbij, bij_bwd_vec(nu, bij), mask, mat, h)

def mult_opt_rename(+n: Nat, +nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +fam: MCS.Family<n>, +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n),
    +mp: Maybe<&2, FinLib.At(n)>,
    +h: {Semantics.mult_opt_bool(n, nu, fam, rel, d, mp) == True{} : Bool}) ->
    {Semantics.mult_opt_bool(n, nu, fam, rename_rel(n, nu, bij_bwd_vec(nu, bij), rel), d, mp) ==
     True{} : Bool}:
  match mp:
    case None{}: {==}
    case Some{c}:
      +bwd: FinLib.Vec(FinLib.At(nu), nu) = bij_bwd_vec(nu, bij)
      +rel2: Groups.RelConfig<n, nu> = rename_rel(n, nu, bwd, rel)
      %Equal.sym(FinLib.Vec(Bool, nu), Groups.head_mask(n, nu, rel2, c),
        rename_mask(nu, bwd, Groups.head_mask(n, nu, rel, c)),
        get_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), c)) :
        {Semantics.rows_in_range_bool(nu, nu, MCS.multiplicity_of(n, fam, d), _,
           Semantics.contains_mat(n, nu, rel2, d)) == True{} : Bool}
      %Equal.sym(FinLib.Vec(FinLib.Vec(Bool, nu), nu), Semantics.contains_mat(n, nu, rel2, d),
        rename_matrix(nu, bwd, Semantics.contains_mat(n, nu, rel, d)),
        get_rename_mats(n, nu, bwd, Groups.cfg_contains(n, nu, rel), d)) :
        {Semantics.rows_in_range_bool(nu, nu, MCS.multiplicity_of(n, fam, d),
           rename_mask(nu, bwd, Groups.head_mask(n, nu, rel, c)), _) == True{} : Bool}
      rows_in_range_rename_go(nu, nu, bij, hbij, MCS.multiplicity_of(n, fam, d),
        bwd, Groups.head_mask(n, nu, rel, c), Semantics.contains_mat(n, nu, rel, d), h)

def keys_ref_rename(+n: Nat, +nu: Nat, +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n), +rf: MCS.ReferenceTo<n>,
    +h: {Semantics.keys_ref_bool(n, nu, rel, d, rf) == True{} : Bool}) ->
    {Semantics.keys_ref_bool(n, nu, rename_rel(n, nu, bij_bwd_vec(nu, bij), rel), d, rf) ==
     True{} : Bool}:
  match rf:
    case MCS.RefBasic{}: {==}
    case MCS.RefBagTo{_}: {==}
    case MCS.RefSetTo{_}: keys_ps_rename(n, nu, bij, hbij, rel, d, h, nu, FinLib.indices(nu))

def imp_bool_mono(+a: Bool, +b1: Bool, +b2: Bool,
    +h: {Logic.imp_bool(a, b1) == True{} : Bool},
    f: {b1 == True{} : Bool} -> {b2 == True{} : Bool}) -> {Logic.imp_bool(a, b2) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: f(h)

def decl_clause_rename(+tag: Semantics.DeclClause, +n: Nat, +nu: Nat,
    +core: MCS.EffectiveCore<n>, +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +rel: Groups.RelConfig<n, nu>, +d: FinLib.At(n),
    +h: {Semantics.decl_clause_bool(tag, n, nu, core, rel, d) == True{} : Bool}) ->
    {Semantics.decl_clause_bool(tag, n, nu, core,
       rename_rel(n, nu, bij_bwd_vec(nu, bij), rel), d) == True{} : Bool}:
  match tag:
    case Semantics.CTyped{}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +bwd: FinLib.Vec(FinLib.At(nu), nu) = bij_bwd_vec(nu, bij)
      +rel2: Groups.RelConfig<n, nu> = rename_rel(n, nu, bwd, rel)
      +s1: FinLib.Vec(Bool, nu) = Semantics.maybe_head_mask(n, nu, rel, MCS.parent_of(n, fam, d))
      +t1: FinLib.Vec(Bool, nu) = Groups.head_mask(n, nu, rel, d)
      +m1: FinLib.Vec(FinLib.Vec(Bool, nu), nu) = Semantics.contains_mat(n, nu, rel, d)
      +t2: FinLib.Vec(Bool, nu) = Semantics.maybe_head_mask(n, nu, rel,
        MCS.ref_to_target(n, MCS.reference_of(n, fam, d)))
      +m2: FinLib.Vec(FinLib.Vec(Bool, nu), nu) = Semantics.deref_mat(n, nu, rel, d)
      +hc: {Semantics.mat_typed_bool(nu, nu,
              Semantics.maybe_head_mask(n, nu, rel2, MCS.parent_of(n, fam, d)),
              Groups.head_mask(n, nu, rel2, d), Semantics.contains_mat(n, nu, rel2, d)) == True{} : Bool} =
        %Equal.sym(FinLib.Vec(Bool, nu), Semantics.maybe_head_mask(n, nu, rel2, MCS.parent_of(n, fam, d)),
          rename_mask(nu, bwd, s1), maybe_head_rename(n, nu, bwd, rel, MCS.parent_of(n, fam, d))) :
          {Semantics.mat_typed_bool(nu, nu, _, Groups.head_mask(n, nu, rel2, d),
             Semantics.contains_mat(n, nu, rel2, d)) == True{} : Bool}
        %Equal.sym(FinLib.Vec(Bool, nu), Groups.head_mask(n, nu, rel2, d), rename_mask(nu, bwd, t1),
          get_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), d)) :
          {Semantics.mat_typed_bool(nu, nu, rename_mask(nu, bwd, s1), _,
             Semantics.contains_mat(n, nu, rel2, d)) == True{} : Bool}
        %Equal.sym(FinLib.Vec(FinLib.Vec(Bool, nu), nu), Semantics.contains_mat(n, nu, rel2, d),
          rename_matrix(nu, bwd, m1), get_rename_mats(n, nu, bwd, Groups.cfg_contains(n, nu, rel), d)) :
          {Semantics.mat_typed_bool(nu, nu, rename_mask(nu, bwd, s1), rename_mask(nu, bwd, t1), _) ==
           True{} : Bool}
        mat_typed_rename_go(nu, nu, bwd, bwd, s1, t1, m1,
          Logic.and_left(Semantics.mat_typed_bool(nu, nu, s1, t1, m1),
            Semantics.mat_typed_bool(nu, nu, t1, t2, m2), h))
      +hd: {Semantics.mat_typed_bool(nu, nu, Groups.head_mask(n, nu, rel2, d),
              Semantics.maybe_head_mask(n, nu, rel2, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
              Semantics.deref_mat(n, nu, rel2, d)) == True{} : Bool} =
        %Equal.sym(FinLib.Vec(Bool, nu), Groups.head_mask(n, nu, rel2, d), rename_mask(nu, bwd, t1),
          get_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), d)) :
          {Semantics.mat_typed_bool(nu, nu, _,
             Semantics.maybe_head_mask(n, nu, rel2, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
             Semantics.deref_mat(n, nu, rel2, d)) == True{} : Bool}
        %Equal.sym(FinLib.Vec(Bool, nu),
          Semantics.maybe_head_mask(n, nu, rel2, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
          rename_mask(nu, bwd, t2),
          maybe_head_rename(n, nu, bwd, rel, MCS.ref_to_target(n, MCS.reference_of(n, fam, d)))) :
          {Semantics.mat_typed_bool(nu, nu, rename_mask(nu, bwd, t1), _,
             Semantics.deref_mat(n, nu, rel2, d)) == True{} : Bool}
        %Equal.sym(FinLib.Vec(FinLib.Vec(Bool, nu), nu), Semantics.deref_mat(n, nu, rel2, d),
          rename_matrix(nu, bwd, m2), get_rename_mats(n, nu, bwd, Groups.cfg_deref(n, nu, rel), d)) :
          {Semantics.mat_typed_bool(nu, nu, rename_mask(nu, bwd, t1), rename_mask(nu, bwd, t2), _) ==
           True{} : Bool}
        mat_typed_rename_go(nu, nu, bwd, bwd, t1, t2, m2,
          Logic.and_right(Semantics.mat_typed_bool(nu, nu, s1, t1, m1),
            Semantics.mat_typed_bool(nu, nu, t1, t2, m2), h))
      Logic.and_join(
        Semantics.mat_typed_bool(nu, nu, Semantics.maybe_head_mask(n, nu, rel2, MCS.parent_of(n, fam, d)),
          Groups.head_mask(n, nu, rel2, d), Semantics.contains_mat(n, nu, rel2, d)),
        Semantics.mat_typed_bool(nu, nu, Groups.head_mask(n, nu, rel2, d),
          Semantics.maybe_head_mask(n, nu, rel2, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
          Semantics.deref_mat(n, nu, rel2, d)), hc, hd)
    case Semantics.CInherits{}:
      inherits_opt_rename(n, nu, bij_bwd_vec(nu, bij), rel, d,
        MCS.super_of(n, MCS.core_family(n, core), d), h)
    case Semantics.CAbstracts{}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +bwd: FinLib.Vec(FinLib.At(nu), nu) = bij_bwd_vec(nu, bij)
      imp_bool_mono(MCS.is_abstract_of(n, fam, d),
        Semantics.abstract_xs(n, nu, fam, rel, d, nu, FinLib.indices(nu)),
        Semantics.abstract_xs(n, nu, fam, rename_rel(n, nu, bwd, rel), d, nu, FinLib.indices(nu)),
        h, hx => abstract_xs_rename(n, nu, bwd, fam, rel, d, hx, nu, FinLib.indices(nu)))
    case Semantics.CParents{}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +bwd: FinLib.Vec(FinLib.At(nu), nu) = bij_bwd_vec(nu, bij)
      +rel2: Groups.RelConfig<n, nu> = rename_rel(n, nu, bwd, rel)
      +etr: {Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel2, d)) ==
             rename_matrix(nu, bwd, Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel, d))) :
             FinLib.Vec(FinLib.Vec(Bool, nu), nu)} =
        Equal.trans(FinLib.Vec(FinLib.Vec(Bool, nu), nu),
          Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel2, d)),
          Semantics.transpose_mat(nu, rename_matrix(nu, bwd, Semantics.contains_mat(n, nu, rel, d))),
          rename_matrix(nu, bwd, Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel, d))),
          Equal.cong(FinLib.Vec(FinLib.Vec(Bool, nu), nu), FinLib.Vec(FinLib.Vec(Bool, nu), nu),
            mt => Semantics.transpose_mat(nu, mt),
            Semantics.contains_mat(n, nu, rel2, d),
            rename_matrix(nu, bwd, Semantics.contains_mat(n, nu, rel, d)),
            get_rename_mats(n, nu, bwd, Groups.cfg_contains(n, nu, rel), d)),
          transpose_rename_matrix(nu, bwd, Semantics.contains_mat(n, nu, rel, d)))
      %Equal.sym(FinLib.Vec(Bool, nu), Groups.head_mask(n, nu, rel2, d),
        rename_mask(nu, bwd, Groups.head_mask(n, nu, rel, d)),
        get_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), d)) :
        {Semantics.opt_rows_unique_bool(n, nu, MCS.parent_of(n, fam, d), _,
           Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel2, d))) == True{} : Bool}
      %Equal.sym(FinLib.Vec(FinLib.Vec(Bool, nu), nu),
        Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel2, d)),
        rename_matrix(nu, bwd, Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel, d))), etr) :
        {Semantics.opt_rows_unique_bool(n, nu, MCS.parent_of(n, fam, d),
           rename_mask(nu, bwd, Groups.head_mask(n, nu, rel, d)), _) == True{} : Bool}
      opt_rows_unique_rename(n, nu, bij, hbij, MCS.parent_of(n, fam, d),
        Groups.head_mask(n, nu, rel, d), Semantics.transpose_mat(nu, Semantics.contains_mat(n, nu, rel, d)), h)
    case Semantics.CReferences{}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +bwd: FinLib.Vec(FinLib.At(nu), nu) = bij_bwd_vec(nu, bij)
      +rel2: Groups.RelConfig<n, nu> = rename_rel(n, nu, bwd, rel)
      %Equal.sym(FinLib.Vec(Bool, nu), Groups.head_mask(n, nu, rel2, d),
        rename_mask(nu, bwd, Groups.head_mask(n, nu, rel, d)),
        get_rename_rows(n, nu, bwd, Groups.cfg_head(n, nu, rel), d)) :
        {Semantics.opt_rows_unique_bool(n, nu, MCS.ref_to_target(n, MCS.reference_of(n, fam, d)), _,
           Semantics.deref_mat(n, nu, rel2, d)) == True{} : Bool}
      %Equal.sym(FinLib.Vec(FinLib.Vec(Bool, nu), nu), Semantics.deref_mat(n, nu, rel2, d),
        rename_matrix(nu, bwd, Semantics.deref_mat(n, nu, rel, d)),
        get_rename_mats(n, nu, bwd, Groups.cfg_deref(n, nu, rel), d)) :
        {Semantics.opt_rows_unique_bool(n, nu, MCS.ref_to_target(n, MCS.reference_of(n, fam, d)),
           rename_mask(nu, bwd, Groups.head_mask(n, nu, rel, d)), _) == True{} : Bool}
      opt_rows_unique_rename(n, nu, bij, hbij, MCS.ref_to_target(n, MCS.reference_of(n, fam, d)),
        Groups.head_mask(n, nu, rel, d), Semantics.deref_mat(n, nu, rel, d), h)
    case Semantics.CKeys{}:
      keys_ref_rename(n, nu, bij, hbij, rel, d, MCS.reference_of(n, MCS.core_family(n, core), d), h)
    case Semantics.CMultiplicity{}:
      mult_opt_rename(n, nu, bij, hbij, MCS.core_family(n, core), rel, d,
        MCS.parent_of(n, MCS.core_family(n, core), d), h)
    case Semantics.CGroups{}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +bwd: FinLib.Vec(FinLib.At(nu), nu) = bij_bwd_vec(nu, bij)
      imp_bool_mono(Groups.group_emitted_bool(n, fam, d),
        Groups.group_holds_bool(n, nu, core, rel, d),
        Groups.group_holds_bool(n, nu, core, rename_rel(n, nu, bwd, rel), d),
        h, hg => group_holds_rename_over(n, nu, core, bij, hbij, rel, d, hg, nu, FinLib.indices(nu)))
    case Semantics.CDisjoint{}:
      disjoint_d2s_rename(n, nu, bij_bwd_vec(nu, bij), MCS.core_family(n, core), rel, d,
        n, FinLib.indices(n), h)

def all_decls_rename(+tag: Semantics.DeclClause, +n: Nat, +nu: Nat,
    +core: MCS.EffectiveCore<n>, +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +rel: Groups.RelConfig<n, nu>, +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m),
    +h: {Semantics.all_decls_bool(tag, n, nu, core, rel, m, ds) == True{} : Bool}) ->
    {Semantics.all_decls_bool(tag, n, nu, core,
       rename_rel(n, nu, bij_bwd_vec(nu, bij), rel), m, ds) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +rel2: Groups.RelConfig<n, nu> = rename_rel(n, nu, bij_bwd_vec(nu, bij), rel)
          Logic.and_join(
            Semantics.decl_clause_bool(tag, n, nu, core, rel2, d),
            Semantics.all_decls_bool(tag, n, nu, core, rel2, k, tl),
            decl_clause_rename(tag, n, nu, core, bij, hbij, rel, d,
              Logic.and_left(Semantics.decl_clause_bool(tag, n, nu, core, rel, d),
                Semantics.all_decls_bool(tag, n, nu, core, rel, k, tl), h)),
            all_decls_rename(tag, n, nu, core, bij, hbij, rel, k, tl,
              Logic.and_right(Semantics.decl_clause_bool(tag, n, nu, core, rel, d),
                Semantics.all_decls_bool(tag, n, nu, core, rel, k, tl), h)))

def rename_preserves_check_fwd(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +cand: Semantics.FinCandidate<n, nu>,
    +h: {check_candidate_bool(n, nu, core, cand) == True{} : Bool}) ->
    {check_candidate_bool(n, nu, core, rename_candidate(n, nu, bij, cand)) == True{} : Bool}:
  +rel: Groups.RelConfig<n, nu> = Semantics.cand_rel(n, nu, cand)
  +c2: Semantics.FinCandidate<n, nu> = rename_candidate(n, nu, bij, cand)
  +b1: Bool = Semantics.typed_bool(n, nu, core, cand)
  +b2: Bool = Semantics.rooted_bool(n, nu, core, cand)
  +b3: Bool = Semantics.inherits_bool(n, nu, core, cand)
  +b4: Bool = Semantics.abstracts_bool(n, nu, core, cand)
  +b5: Bool = Semantics.parents_bool(n, nu, core, cand)
  +b6: Bool = Semantics.references_bool(n, nu, core, cand)
  +b7: Bool = Semantics.keys_bool(n, nu, core, cand)
  +b8: Bool = Semantics.multiplicity_bool(n, nu, core, cand)
  +b9: Bool = Semantics.groups_bool(n, nu, core, cand)
  +b10: Bool = Semantics.disjoint_bool(n, nu, core, cand)
  +r9: Bool = Bool.and(b9, b10)
  +r8: Bool = Bool.and(b8, r9)
  +r7: Bool = Bool.and(b7, r8)
  +r6: Bool = Bool.and(b6, r7)
  +r5: Bool = Bool.and(b5, r6)
  +r4: Bool = Bool.and(b4, r5)
  +r3: Bool = Bool.and(b3, r4)
  +r2: Bool = Bool.and(b2, r3)
  +h2: {r2 == True{} : Bool} = Logic.and_right(b1, r2, h)
  +h3: {r3 == True{} : Bool} = Logic.and_right(b2, r3, h2)
  +h4: {r4 == True{} : Bool} = Logic.and_right(b3, r4, h3)
  +h5: {r5 == True{} : Bool} = Logic.and_right(b4, r5, h4)
  +h6: {r6 == True{} : Bool} = Logic.and_right(b5, r6, h5)
  +h7: {r7 == True{} : Bool} = Logic.and_right(b6, r7, h6)
  +h8: {r8 == True{} : Bool} = Logic.and_right(b7, r8, h7)
  +h9: {r9 == True{} : Bool} = Logic.and_right(b8, r9, h8)
  +q1: Bool = Semantics.typed_bool(n, nu, core, c2)
  +q2: Bool = Semantics.rooted_bool(n, nu, core, c2)
  +q3: Bool = Semantics.inherits_bool(n, nu, core, c2)
  +q4: Bool = Semantics.abstracts_bool(n, nu, core, c2)
  +q5: Bool = Semantics.parents_bool(n, nu, core, c2)
  +q6: Bool = Semantics.references_bool(n, nu, core, c2)
  +q7: Bool = Semantics.keys_bool(n, nu, core, c2)
  +q8: Bool = Semantics.multiplicity_bool(n, nu, core, c2)
  +q9: Bool = Semantics.groups_bool(n, nu, core, c2)
  +q10: Bool = Semantics.disjoint_bool(n, nu, core, c2)
  +s9: Bool = Bool.and(q9, q10)
  +s8: Bool = Bool.and(q8, s9)
  +s7: Bool = Bool.and(q7, s8)
  +s6: Bool = Bool.and(q6, s7)
  +s5: Bool = Bool.and(q5, s6)
  +s4: Bool = Bool.and(q4, s5)
  +s3: Bool = Bool.and(q3, s4)
  +s2: Bool = Bool.and(q2, s3)
  Logic.and_join(q1, s2,
    all_decls_rename(Semantics.CTyped{}, n, nu, core, bij, hbij, rel, n, FinLib.indices(n), Logic.and_left(b1, r2, h)),
    Logic.and_join(q2, s3, rooted_rename(n, nu, core, bij, hbij, cand, Logic.and_left(b2, r3, h2)),
      Logic.and_join(q3, s4,
        all_decls_rename(Semantics.CInherits{}, n, nu, core, bij, hbij, rel, n, FinLib.indices(n), Logic.and_left(b3, r4, h3)),
        Logic.and_join(q4, s5,
          all_decls_rename(Semantics.CAbstracts{}, n, nu, core, bij, hbij, rel, n, FinLib.indices(n), Logic.and_left(b4, r5, h4)),
          Logic.and_join(q5, s6,
            all_decls_rename(Semantics.CParents{}, n, nu, core, bij, hbij, rel, n, FinLib.indices(n), Logic.and_left(b5, r6, h5)),
            Logic.and_join(q6, s7,
              all_decls_rename(Semantics.CReferences{}, n, nu, core, bij, hbij, rel, n, FinLib.indices(n), Logic.and_left(b6, r7, h6)),
              Logic.and_join(q7, s8,
                all_decls_rename(Semantics.CKeys{}, n, nu, core, bij, hbij, rel, n, FinLib.indices(n), Logic.and_left(b7, r8, h7)),
                Logic.and_join(q8, s9,
                  all_decls_rename(Semantics.CMultiplicity{}, n, nu, core, bij, hbij, rel, n, FinLib.indices(n), Logic.and_left(b8, r9, h8)),
                  Logic.and_join(q9, q10,
                    all_decls_rename(Semantics.CGroups{}, n, nu, core, bij, hbij, rel, n, FinLib.indices(n), Logic.and_left(b9, b10, h9)),
                    all_decls_rename(Semantics.CDisjoint{}, n, nu, core, bij, hbij, rel, n, FinLib.indices(n), Logic.and_right(b9, b10, h9)))))))))))

# --- Inverse cancellation rename_candidate(bij_inv(bij), rename_candidate(bij, cand)) == cand ---

def rename_rows_inv(+m: Nat, +nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m)) ->
    {rename_rows(m, nu, bij_fwd_vec(nu, bij), rename_rows(m, nu, bij_bwd_vec(nu, bij), rows)) ==
     rows : FinLib.Vec(FinLib.Vec(Bool, nu), m)}:
  match m:
    case 0n:
      match rows:
        case FinLib.VNil{}: {==}
    case 1n+k:
      match rows:
        case FinLib.Cell{r, tl}:
          FinLib.cell_congr(FinLib.Vec(Bool, nu), FinLib.Vec(FinLib.Vec(Bool, nu), k),
            rename_mask(nu, bij_fwd_vec(nu, bij), rename_mask(nu, bij_bwd_vec(nu, bij), r)), r,
            rename_rows(k, nu, bij_fwd_vec(nu, bij), rename_rows(k, nu, bij_bwd_vec(nu, bij), tl)), tl,
            rename_mask_inv(nu, bij, hbij, r), rename_rows_inv(k, nu, bij, hbij, tl))

def pullback_rename_rows(+m: Nat, +nu: Nat, +bwd: FinLib.Vec(FinLib.At(nu), nu),
    +idx: FinLib.Vec(FinLib.At(nu), m), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), nu)) ->
    {Predicates.vec_pullback(FinLib.Vec(Bool, nu), m, nu, idx, rename_rows(nu, nu, bwd, rows)) ==
     rename_rows(m, nu, bwd, Predicates.vec_pullback(FinLib.Vec(Bool, nu), m, nu, idx, rows)) :
     FinLib.Vec(FinLib.Vec(Bool, nu), m)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match idx:
        case FinLib.Cell{i, tl}:
          FinLib.cell_congr(FinLib.Vec(Bool, nu), FinLib.Vec(FinLib.Vec(Bool, nu), k),
            FinLib.get(FinLib.Vec(Bool, nu), nu, rename_rows(nu, nu, bwd, rows), i),
            rename_mask(nu, bwd, FinLib.get(FinLib.Vec(Bool, nu), nu, rows, i)),
            Predicates.vec_pullback(FinLib.Vec(Bool, nu), k, nu, tl, rename_rows(nu, nu, bwd, rows)),
            rename_rows(k, nu, bwd, Predicates.vec_pullback(FinLib.Vec(Bool, nu), k, nu, tl, rows)),
            get_rename_rows(nu, nu, bwd, rows, i),
            pullback_rename_rows(k, nu, bwd, tl, rows))

def vec_pullback_inv_rows(+m: Nat, +nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +xs: FinLib.Vec(FinLib.At(nu), m), +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu)) ->
    {Predicates.vec_pullback(FinLib.Vec(Bool, nu), m, nu,
       Predicates.vec_pullback(FinLib.At(nu), m, nu, xs, bij_fwd_vec(nu, bij)),
       Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, bij_bwd_vec(nu, bij), mat)) ==
     Predicates.vec_pullback(FinLib.Vec(Bool, nu), m, nu, xs, mat) :
     FinLib.Vec(FinLib.Vec(Bool, nu), m)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          +fx: FinLib.At(nu) = bij_fwd(nu, bij, x)
          +ehd: {FinLib.get(FinLib.Vec(Bool, nu), nu,
                   Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, bij_bwd_vec(nu, bij), mat), fx) ==
                 FinLib.get(FinLib.Vec(Bool, nu), nu, mat, x) : FinLib.Vec(Bool, nu)} =
            Equal.trans(FinLib.Vec(Bool, nu),
              FinLib.get(FinLib.Vec(Bool, nu), nu,
                Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, bij_bwd_vec(nu, bij), mat), fx),
              FinLib.get(FinLib.Vec(Bool, nu), nu, mat, bij_bwd(nu, bij, fx)),
              FinLib.get(FinLib.Vec(Bool, nu), nu, mat, x),
              Predicates.vec_pullback_get(FinLib.Vec(Bool, nu), nu, nu, bij_bwd_vec(nu, bij), mat, fx),
              Equal.cong(FinLib.At(nu), FinLib.Vec(Bool, nu),
                z => FinLib.get(FinLib.Vec(Bool, nu), nu, mat, z),
                bij_bwd(nu, bij, fx), x, bij_bwd_fwd(nu, bij, hbij, x)))
          FinLib.cell_congr(FinLib.Vec(Bool, nu), FinLib.Vec(FinLib.Vec(Bool, nu), k),
            FinLib.get(FinLib.Vec(Bool, nu), nu,
              Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, bij_bwd_vec(nu, bij), mat), fx),
            FinLib.get(FinLib.Vec(Bool, nu), nu, mat, x),
            Predicates.vec_pullback(FinLib.Vec(Bool, nu), k, nu,
              Predicates.vec_pullback(FinLib.At(nu), k, nu, tl, bij_fwd_vec(nu, bij)),
              Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, bij_bwd_vec(nu, bij), mat)),
            Predicates.vec_pullback(FinLib.Vec(Bool, nu), k, nu, tl, mat),
            ehd, vec_pullback_inv_rows(k, nu, bij, hbij, tl, mat))

def vec_pullback_map_next(-A: Data, +p: Nat, +m: Nat, +hd: A, +tl: FinLib.Vec(A, p),
    +xs: FinLib.Vec(FinLib.At(p), m)) ->
    {Predicates.vec_pullback(A, m, 1n+p, FinLib.vec_map_next(p, m, xs), FinLib.Cell{hd, tl}) ==
     Predicates.vec_pullback(A, m, p, xs, tl) : FinLib.Vec(A, m)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, rest}:
          Equal.cong(FinLib.Vec(A, k), FinLib.Vec(A, 1n+k),
            t => FinLib.Cell{FinLib.get(A, p, tl, x), t},
            Predicates.vec_pullback(A, k, 1n+p, FinLib.vec_map_next(p, k, rest), FinLib.Cell{hd, tl}),
            Predicates.vec_pullback(A, k, p, rest, tl),
            vec_pullback_map_next(A, p, k, hd, tl, rest))

def vec_pullback_indices(-A: Data, +n: Nat, +xs: FinLib.Vec(A, n)) ->
    {Predicates.vec_pullback(A, n, n, FinLib.indices(n), xs) == xs : FinLib.Vec(A, n)}:
  match n:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}:
          Equal.cong(FinLib.Vec(A, p), FinLib.Vec(A, 1n+p), t => FinLib.Cell{hd, t},
            Predicates.vec_pullback(A, p, 1n+p, FinLib.vec_map_next(p, p, FinLib.indices(p)), FinLib.Cell{hd, tl}),
            tl,
            Equal.trans(FinLib.Vec(A, p),
              Predicates.vec_pullback(A, p, 1n+p, FinLib.vec_map_next(p, p, FinLib.indices(p)), FinLib.Cell{hd, tl}),
              Predicates.vec_pullback(A, p, p, FinLib.indices(p), tl), tl,
              vec_pullback_map_next(A, p, p, hd, tl, FinLib.indices(p)),
              vec_pullback_indices(A, p, tl)))

def rename_matrix_inv(+nu: Nat, +bij: Bij<nu>, +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +mat: FinLib.Vec(FinLib.Vec(Bool, nu), nu)) ->
    {rename_matrix(nu, bij_fwd_vec(nu, bij), rename_matrix(nu, bij_bwd_vec(nu, bij), mat)) ==
     mat : FinLib.Vec(FinLib.Vec(Bool, nu), nu)}:
  +fwd: FinLib.Vec(FinLib.At(nu), nu) = bij_fwd_vec(nu, bij)
  +bwd: FinLib.Vec(FinLib.At(nu), nu) = bij_bwd_vec(nu, bij)
  +pb: FinLib.Vec(FinLib.Vec(Bool, nu), nu) = Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, bwd, mat)
  +epb: {Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, fwd, pb) == mat :
         FinLib.Vec(FinLib.Vec(Bool, nu), nu)} =
    Equal.trans(FinLib.Vec(FinLib.Vec(Bool, nu), nu),
      Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, fwd, pb),
      Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu,
        Predicates.vec_pullback(FinLib.At(nu), nu, nu, FinLib.indices(nu), fwd), pb),
      mat,
      Equal.cong(FinLib.Vec(FinLib.At(nu), nu), FinLib.Vec(FinLib.Vec(Bool, nu), nu),
        idx => Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, idx, pb),
        fwd, Predicates.vec_pullback(FinLib.At(nu), nu, nu, FinLib.indices(nu), fwd),
        Equal.sym(FinLib.Vec(FinLib.At(nu), nu),
          Predicates.vec_pullback(FinLib.At(nu), nu, nu, FinLib.indices(nu), fwd), fwd,
          pullback_indices_id(nu, fwd))),
      Equal.trans(FinLib.Vec(FinLib.Vec(Bool, nu), nu),
        Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu,
          Predicates.vec_pullback(FinLib.At(nu), nu, nu, FinLib.indices(nu), fwd), pb),
        Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, FinLib.indices(nu), mat),
        mat,
        vec_pullback_inv_rows(nu, nu, bij, hbij, FinLib.indices(nu), mat),
        vec_pullback_indices(FinLib.Vec(Bool, nu), nu, mat)))
  Equal.trans(FinLib.Vec(FinLib.Vec(Bool, nu), nu),
    rename_rows(nu, nu, fwd, Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, fwd, rename_rows(nu, nu, bwd, pb))),
    rename_rows(nu, nu, fwd, rename_rows(nu, nu, bwd, Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, fwd, pb))),
    mat,
    Equal.cong(FinLib.Vec(FinLib.Vec(Bool, nu), nu), FinLib.Vec(FinLib.Vec(Bool, nu), nu),
      rows => rename_rows(nu, nu, fwd, rows),
      Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, fwd, rename_rows(nu, nu, bwd, pb)),
      rename_rows(nu, nu, bwd, Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, fwd, pb)),
      pullback_rename_rows(nu, nu, bwd, fwd, pb)),
    Equal.trans(FinLib.Vec(FinLib.Vec(Bool, nu), nu),
      rename_rows(nu, nu, fwd, rename_rows(nu, nu, bwd, Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, fwd, pb))),
      Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, fwd, pb),
      mat,
      rename_rows_inv(nu, nu, bij, hbij, Predicates.vec_pullback(FinLib.Vec(Bool, nu), nu, nu, fwd, pb)),
      epb))

def rename_mats_inv(+m: Nat, +nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +mats: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m)) ->
    {rename_mats(m, nu, bij_fwd_vec(nu, bij), rename_mats(m, nu, bij_bwd_vec(nu, bij), mats)) ==
     mats : FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m)}:
  match m:
    case 0n:
      match mats:
        case FinLib.VNil{}: {==}
    case 1n+k:
      match mats:
        case FinLib.Cell{mt, tl}:
          FinLib.cell_congr(FinLib.Vec(FinLib.Vec(Bool, nu), nu),
            FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), k),
            rename_matrix(nu, bij_fwd_vec(nu, bij), rename_matrix(nu, bij_bwd_vec(nu, bij), mt)), mt,
            rename_mats(k, nu, bij_fwd_vec(nu, bij), rename_mats(k, nu, bij_bwd_vec(nu, bij), tl)), tl,
            rename_matrix_inv(nu, bij, hbij, mt), rename_mats_inv(k, nu, bij, hbij, tl))

def rel_config_congr(-n: Nat, -nu: Nat,
    +h1: FinLib.Vec(FinLib.Vec(Bool, nu), n), +h2: FinLib.Vec(FinLib.Vec(Bool, nu), n),
    +c1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +c2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d1: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    +d2: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n),
    eh: {h1 == h2 : FinLib.Vec(FinLib.Vec(Bool, nu), n)},
    ec: {c1 == c2 : FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n)},
    ed: {d1 == d2 : FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n)}) ->
    {Groups.RelConfig{h1, c1, d1} == Groups.RelConfig{h2, c2, d2} : Groups.RelConfig<n, nu>}:
  Equal.trans(Groups.RelConfig<n, nu>,
    Groups.RelConfig{h1, c1, d1}, Groups.RelConfig{h2, c1, d1}, Groups.RelConfig{h2, c2, d2},
    Equal.cong(FinLib.Vec(FinLib.Vec(Bool, nu), n), Groups.RelConfig<n, nu>,
      h => Groups.RelConfig{h, c1, d1}, h1, h2, eh),
    Equal.trans(Groups.RelConfig<n, nu>,
      Groups.RelConfig{h2, c1, d1}, Groups.RelConfig{h2, c2, d1}, Groups.RelConfig{h2, c2, d2},
      Equal.cong(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n), Groups.RelConfig<n, nu>,
        c => Groups.RelConfig{h2, c, d1}, c1, c2, ec),
      Equal.cong(FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), n), Groups.RelConfig<n, nu>,
        d => Groups.RelConfig{h2, c2, d}, d1, d2, ed)))

def fin_cand_congr(-n: Nat, -nu: Nat,
    +r1: FinLib.At(nu), +r2: FinLib.At(nu),
    +l1: Groups.RelConfig<n, nu>, +l2: Groups.RelConfig<n, nu>,
    er: {r1 == r2 : FinLib.At(nu)}, el: {l1 == l2 : Groups.RelConfig<n, nu>}) ->
    {Semantics.FinCandidate{r1, l1} == Semantics.FinCandidate{r2, l2} : Semantics.FinCandidate<n, nu>}:
  Equal.trans(Semantics.FinCandidate<n, nu>,
    Semantics.FinCandidate{r1, l1}, Semantics.FinCandidate{r2, l1}, Semantics.FinCandidate{r2, l2},
    Equal.cong(FinLib.At(nu), Semantics.FinCandidate<n, nu>, r => Semantics.FinCandidate{r, l1}, r1, r2, er),
    Equal.cong(Groups.RelConfig<n, nu>, Semantics.FinCandidate<n, nu>, l => Semantics.FinCandidate{r2, l}, l1, l2, el))

def rename_candidate_inv(+n: Nat, +nu: Nat, +bij: Bij<nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool},
    +cand: Semantics.FinCandidate<n, nu>) ->
    {rename_candidate(n, nu, bij_inv(nu, bij), rename_candidate(n, nu, bij, cand)) ==
     cand : Semantics.FinCandidate<n, nu>}:
  match bij cand:
    case Bij{f, b} Semantics.FinCandidate{r, Groups.RelConfig{hd, ct, dr}}:
      fin_cand_congr(n, nu,
        FinLib.get(FinLib.At(nu), nu, b, FinLib.get(FinLib.At(nu), nu, f, r)), r,
        Groups.RelConfig{
          rename_rows(n, nu, f, rename_rows(n, nu, b, hd)),
          rename_mats(n, nu, f, rename_mats(n, nu, b, ct)),
          rename_mats(n, nu, f, rename_mats(n, nu, b, dr))},
        Groups.RelConfig{hd, ct, dr},
        bij_bwd_fwd(nu, Bij{f, b}, hbij, r),
        rel_config_congr(n, nu,
          rename_rows(n, nu, f, rename_rows(n, nu, b, hd)), hd,
          rename_mats(n, nu, f, rename_mats(n, nu, b, ct)), ct,
          rename_mats(n, nu, f, rename_mats(n, nu, b, dr)), dr,
          rename_rows_inv(n, nu, Bij{f, b}, hbij, hd),
          rename_mats_inv(n, nu, Bij{f, b}, hbij, ct),
          rename_mats_inv(n, nu, Bij{f, b}, hbij, dr)))

# Full arbitrary finite bijection invariance of structural checking.
# [proof->req~clafer-structural-satisfaction~1]
def rename_preserves_check(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +bij: Bij<nu>, +cand: Semantics.FinCandidate<n, nu>,
    +hbij: {is_bij_bool(nu, bij) == True{} : Bool}) ->
    {check_candidate_bool(n, nu, core, rename_candidate(n, nu, bij, cand)) ==
     check_candidate_bool(n, nu, core, cand) : Bool}:
  Span.bool_eq_of_iff(
    check_candidate_bool(n, nu, core, rename_candidate(n, nu, bij, cand)),
    check_candidate_bool(n, nu, core, cand),
    h =>
      %rename_candidate_inv(n, nu, bij, hbij, cand) :
        {check_candidate_bool(n, nu, core, _) == True{} : Bool}
      rename_preserves_check_fwd(n, nu, core, bij_inv(nu, bij), bij_inv_is_bij(nu, bij, hbij),
        rename_candidate(n, nu, bij, cand), h),
    h => rename_preserves_check_fwd(n, nu, core, bij, hbij, cand, h))
