import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../../DPGraph/Span.bend as Span
import ../../Core/Syntax.bend as Syntax
import ../../Core/MCS.bend as MCS
import ../../Core/Groups.bend as Groups
import ../../Verification/Semantics.bend as Semantics
import ../../Verification/Finite.bend as Finite
import ../TracesLifetime/Snapshot.bend as Snapshot
import ./References.bend as Refs

# Behavioral structural core, relaxed 0.5.7 structural well-formedness,
# reference-refinement coherence, fiber-scoped inherited set keys, common
# guarded-fragment exact agreement, and head-retaining support links
# (SoSyM §§5.3.4–5.5, §6.2.2, behavioral §5 Definitions 1–3, S3–S9, T8/T11).
# Canonical Lean references: Clafer/Behavioral/{Structural,
# StructuralCompatibility,StructuralObservation,StructuralSnapshot,
# StructuralBinding}.lean.

# ---------------------------------------------------------------------------
# StructCore, authored-abstract projection, and SupportLink
# ---------------------------------------------------------------------------

# Behavioral structural core retaining authored abstractness separately from
# effective-core is_abstract (Clafer/Behavioral/Structural.lean).
# [impl->req~behavioral-structural-compatibility~1]
type StructCore<-nc: Nat> is Data:
  StructCore{
    +core: MCS.EffectiveCore<nc>,
    +authored_abstract: FinLib.Vec(Bool, nc)
  }

def struct_core(-nc: Nat, sc: StructCore<nc>) -> MCS.EffectiveCore<nc>:
  match sc:
    case StructCore{c, _}: c

def struct_authored_abstract(-nc: Nat, sc: StructCore<nc>) -> FinLib.Vec(Bool, nc):
  match sc:
    case StructCore{_, aa}: aa

def struct_family(+nc: Nat, +sc: StructCore<nc>) -> MCS.Family<nc>:
  MCS.core_family(nc, struct_core(nc, sc))

def authored_abstract_of(+nc: Nat, +sc: StructCore<nc>, +d: FinLib.At(nc)) -> Bool:
  FinLib.get(Bool, nc, struct_authored_abstract(nc, sc), d)

# Embed a guarded EffectiveCore into StructCore with authored_abstract := is_abstract.
# [impl->req~behavioral-structural-compatibility~1]
def of_effective(+nc: Nat, +core: MCS.EffectiveCore<nc>) -> StructCore<nc>:
  StructCore{core, MCS.fam_is_abstract(nc, MCS.core_family(nc, core))}

# EffectiveCore projection using authored_abstract for Abstracts/Groups clauses.
def authored_core(+nc: Nat, +sc: StructCore<nc>) -> MCS.EffectiveCore<nc>:
  +core: MCS.EffectiveCore<nc> = struct_core(nc, sc)
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  MCS.EffectiveCore{
    MCS.Family{
      MCS.fam_root(nc, fam),
      MCS.fam_parent(nc, fam),
      MCS.fam_reference(nc, fam),
      MCS.fam_super(nc, fam),
      MCS.fam_origin(nc, fam),
      struct_authored_abstract(nc, sc),
      MCS.fam_name(nc, fam),
      MCS.fam_multiplicity(nc, fam)
    },
    MCS.core_ids(nc, core),
    MCS.core_group(nc, core)
  }

def authored_core_of_effective(+nc: Nat, +core: MCS.EffectiveCore<nc>) ->
    {authored_core(nc, of_effective(nc, core)) == core : MCS.EffectiveCore<nc>}:
  match core:
    case MCS.EffectiveCore{fam, ids, grp}:
      match fam:
        case MCS.Family{r, p, rf, s, o, ia, nm, mult}: {==}

# Full current-state support links (Clafer/Behavioral/StructuralBinding.lean).
# TargetLink keeps the intermediate head h so bag occurrences never collapse.
# [impl->req~behavioral-reference-atoms~1]
type SupportLink<-nu: Nat> is Data:
  HeadLink{+p: FinLib.At(nu), +x: FinLib.At(nu)}
  ParentLink{+p: FinLib.At(nu), +x: FinLib.At(nu)}
  DerefLink{+x: FinLib.At(nu), +y: FinLib.At(nu)}
  TargetLink{+p: FinLib.At(nu), +h: FinLib.At(nu), +y: FinLib.At(nu)}
  InclLink{+x: FinLib.At(nu)}

def support_link_src(-nu: Nat, l: SupportLink<nu>) -> FinLib.At(nu):
  match l:
    case HeadLink{p, _}: p
    case ParentLink{_, x}: x
    case DerefLink{x, _}: x
    case TargetLink{p, _, _}: p
    case InclLink{x}: x

def support_link_tgt(-nu: Nat, l: SupportLink<nu>) -> FinLib.At(nu):
  match l:
    case HeadLink{_, x}: x
    case ParentLink{p, _}: p
    case DerefLink{_, y}: y
    case TargetLink{_, _, y}: y
    case InclLink{x}: x

def support_link_mid(-nu: Nat, +fb: FinLib.At(nu), l: SupportLink<nu>) -> FinLib.At(nu):
  match l:
    case TargetLink{_, h, _}: h
    case _: fb

def support_link_eq(+nu: Nat, +a: SupportLink<nu>, +b: SupportLink<nu>) -> Bool:
  match a b:
    case HeadLink{p1, x1} HeadLink{p2, x2}:
      Bool.and(FinLib.fin_eq(nu, p1, p2), FinLib.fin_eq(nu, x1, x2))
    case ParentLink{p1, x1} ParentLink{p2, x2}:
      Bool.and(FinLib.fin_eq(nu, p1, p2), FinLib.fin_eq(nu, x1, x2))
    case DerefLink{x1, y1} DerefLink{x2, y2}:
      Bool.and(FinLib.fin_eq(nu, x1, x2), FinLib.fin_eq(nu, y1, y2))
    case TargetLink{p1, h1, y1} TargetLink{p2, h2, y2}:
      Bool.and(FinLib.fin_eq(nu, p1, p2),
        Bool.and(FinLib.fin_eq(nu, h1, h2), FinLib.fin_eq(nu, y1, y2)))
    case InclLink{x1} InclLink{x2}: FinLib.fin_eq(nu, x1, x2)
    case _ _: False{}

# ---------------------------------------------------------------------------
# Relaxed 0.5.7 structural well-formedness and Law 7 (of_effective_preserves_wf)
# ---------------------------------------------------------------------------

def struct_root_shape_ok(+nc: Nat, +sc: StructCore<nc>) -> Bool:
  +fam: MCS.Family<nc> = struct_family(nc, sc)
  +r: FinLib.At(nc) = MCS.fam_root(nc, fam)
  Bool.and(
    Syntax.maybe_is_none(FinLib.At(nc), MCS.parent_of(nc, fam, r)),
    Bool.and(
      MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, r)),
      Bool.and(
        Syntax.maybe_is_none(FinLib.At(nc), MCS.super_of(nc, fam, r)),
        Bool.and(
          Bool.not(authored_abstract_of(nc, sc, r)),
          Bool.not(MCS.is_abstract_of(nc, fam, r))))))

def refined_parent_ok(+nc: Nat, +fam: MCS.Family<nc>,
    +pd: Maybe<&2, FinLib.At(nc)>, +ps: Maybe<&2, FinLib.At(nc)>) -> Bool:
  match pd ps:
    case _ None{}: True{}
    case None{} Some{_}: False{}
    case Some{q} Some{p}: Groups.ancestor_bool(nc, fam, q, p)

def ref_refine_target_ok(+nc: Nat, +fam: MCS.Family<nc>,
    +d: FinLib.At(nc), +ow: FinLib.At(nc), +b: FinLib.At(nc),
    +md: Maybe<&2, FinLib.At(nc)>) -> Bool:
  match md:
    case None{}: True{}
    case Some{a}:
      Bool.and(
        Groups.ancestor_bool(nc, fam, a, b),
        Syntax.can_extend_bool(
          MCS.ref_to_kind(nc, MCS.reference_of(nc, fam, d)),
          MCS.ref_to_kind(nc, MCS.reference_of(nc, fam, ow))))

def ref_refine_owner_ok(+nc: Nat, +fam: MCS.Family<nc>,
    +d: FinLib.At(nc), +ow_res: Refs.OwnerResult<nc>) -> Bool:
  match ow_res:
    case Refs.NoOwner{}: True{}
    case Refs.FoundOwner{ow, b, _}:
      ref_refine_target_ok(nc, fam, d, ow, b,
        MCS.ref_to_target(nc, MCS.reference_of(nc, fam, d)))

def struct_inh_ok(+nc: Nat, +fam: MCS.Family<nc>, +d: FinLib.At(nc),
    +ms: Maybe<&2, FinLib.At(nc)>) -> Bool:
  match ms:
    case None{}: True{}
    case Some{s}:
      Bool.and(
        refined_parent_ok(nc, fam, MCS.parent_of(nc, fam, d), MCS.parent_of(nc, fam, s)),
        ref_refine_owner_ok(nc, fam, d, Refs.lookup_owner(nc, fam, s)))

def struct_decl_wf_ok(+nc: Nat, +sc: StructCore<nc>, +d: FinLib.At(nc)) -> Bool:
  +fam: MCS.Family<nc> = struct_family(nc, sc)
  Bool.and(
    Logic.bool_eq(Syntax.origin_is_root(MCS.origin_of(nc, fam, d)),
      FinLib.fin_eq(nc, d, MCS.fam_root(nc, fam))),
    Bool.and(
      MCS.fam_prim_shape_ok(nc, fam, d, MCS.origin_of(nc, fam, d)),
      Bool.and(
        MCS.fam_unique_prim_at(nc, fam, d, MCS.origin_of(nc, fam, d)),
        Bool.and(
          Logic.imp_bool(authored_abstract_of(nc, sc, d), MCS.is_abstract_of(nc, fam, d)),
          Bool.and(
            Logic.imp_bool(
              Bool.and(Syntax.maybe_is_none(FinLib.At(nc), MCS.parent_of(nc, fam, d)),
                Bool.not(FinLib.fin_eq(nc, d, MCS.fam_root(nc, fam)))),
              authored_abstract_of(nc, sc, d)),
            Bool.and(
              struct_inh_ok(nc, fam, d, MCS.super_of(nc, fam, d)),
              Bool.and(
                MCS.parent_acyclic_from(nc, fam, nc, Some{d}),
                Bool.and(
                  MCS.super_acyclic_from(nc, fam, nc, Some{d}),
                  NatLib.valid_range_bool(MCS.multiplicity_of(nc, fam, d))))))))))

def struct_all_decls_wf(+nc: Nat, +sc: StructCore<nc>,
    +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(struct_decl_wf_ok(nc, sc, d), struct_all_decls_wf(nc, sc, k, tl))

# Resolved 0.5.7 structural core well-formedness (Clafer/Behavioral/Structural.lean).
# Relaxes nested abstractness and concrete/refined inheritance while preserving
# root shape, primitives, acyclicity, reference-kind refinement, ids, and bounds.
# [impl->req~behavioral-structural-compatibility~1]
def struct_wf_bool(+nc: Nat, +sc: StructCore<nc>) -> Bool:
  +core: MCS.EffectiveCore<nc> = struct_core(nc, sc)
  Bool.and(
    struct_root_shape_ok(nc, sc),
    Bool.and(
      struct_all_decls_wf(nc, sc, nc, FinLib.indices(nc)),
      Bool.and(
        MCS.vec_nodup_nat(nc, MCS.core_ids(nc, core)),
        MCS.valid_groups_over(nc, core, nc, FinLib.indices(nc)))))

def bool_imp_refl(+b: Bool) -> {Logic.imp_bool(b, b) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def refined_parent_of_inh_parent(+nc: Nat, +fam: MCS.Family<nc>,
    +pd: Maybe<&2, FinLib.At(nc)>, +ps: Maybe<&2, FinLib.At(nc)>,
    +h: {MCS.fam_inh_parent_ok(nc, pd, ps) == True{} : Bool}) ->
    {refined_parent_ok(nc, fam, pd, ps) == True{} : Bool}:
  match pd ps:
    case _ None{}: {==}
    case None{} Some{_}: Logic.false_eq_true_absurd(h, {False{} == True{} : Bool})
    case Some{q} Some{p}:
      +eq: {q == p : FinLib.At(nc)} = FinLib.fin_eq_sound(nc, q, p, h)
      %eq : {Groups.ancestor_bool(nc, fam, q, _) == True{} : Bool}
      Groups.ancestor_refl(nc, fam, q)

def ref_basic_target_none(+nc: Nat, +r: MCS.ReferenceTo<nc>,
    +hb: {MCS.ref_to_is_basic(nc, r) == True{} : Bool}) ->
    {MCS.ref_to_target(nc, r) == None{} : Maybe<&2, FinLib.At(nc)>}:
  match r:
    case MCS.RefBasic{}: {==}
    case MCS.RefSetTo{t}:
      Logic.false_eq_true_absurd(hb, {Some{t} == None{} : Maybe<&2, FinLib.At(nc)>})
    case MCS.RefBagTo{t}:
      Logic.false_eq_true_absurd(hb, {Some{t} == None{} : Maybe<&2, FinLib.At(nc)>})

def ref_refine_owner_of_basic(+nc: Nat, +fam: MCS.Family<nc>, +d: FinLib.At(nc),
    +ow_res: Refs.OwnerResult<nc>,
    +hb: {MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d)) == True{} : Bool}) ->
    {ref_refine_owner_ok(nc, fam, d, ow_res) == True{} : Bool}:
  match ow_res:
    case Refs.NoOwner{}: {==}
    case Refs.FoundOwner{ow, b, _}:
      +htn: {MCS.ref_to_target(nc, MCS.reference_of(nc, fam, d)) == None{} :
             Maybe<&2, FinLib.At(nc)>} =
        ref_basic_target_none(nc, MCS.reference_of(nc, fam, d), hb)
      %Equal.sym(Maybe<&2, FinLib.At(nc)>,
         MCS.ref_to_target(nc, MCS.reference_of(nc, fam, d)), None{}, htn) :
        {ref_refine_target_ok(nc, fam, d, ow, b, _) == True{} : Bool}
      {==}

def struct_inh_of_wf_supp(+nc: Nat, +fam: MCS.Family<nc>, +d: FinLib.At(nc),
    +ms: Maybe<&2, FinLib.At(nc)>,
    +hinh: {MCS.fam_inh_ok(nc, fam, d, ms) == True{} : Bool},
    +hsup: {MCS.supp_super_ok(nc, fam, d, ms) == True{} : Bool}) ->
    {struct_inh_ok(nc, fam, d, ms) == True{} : Bool}:
  match ms:
    case None{}: {==}
    case Some{s}:
      +hp_ok: {MCS.fam_inh_parent_ok(nc, MCS.parent_of(nc, fam, d), MCS.parent_of(nc, fam, s)) ==
               True{} : Bool} =
        Logic.and_right(
          Syntax.can_extend_bool(
            MCS.ref_to_kind(nc, MCS.reference_of(nc, fam, d)),
            MCS.ref_to_kind(nc, MCS.reference_of(nc, fam, s))),
          MCS.fam_inh_parent_ok(nc, MCS.parent_of(nc, fam, d), MCS.parent_of(nc, fam, s)),
          hinh)
      +hb: {MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d)) == True{} : Bool} =
        Logic.and_right(
          MCS.is_abstract_of(nc, fam, s),
          MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d)),
          hsup)
      Logic.and_join(
        refined_parent_ok(nc, fam, MCS.parent_of(nc, fam, d), MCS.parent_of(nc, fam, s)),
        ref_refine_owner_ok(nc, fam, d, Refs.lookup_owner(nc, fam, s)),
        refined_parent_of_inh_parent(nc, fam, MCS.parent_of(nc, fam, d), MCS.parent_of(nc, fam, s), hp_ok),
        ref_refine_owner_of_basic(nc, fam, d, Refs.lookup_owner(nc, fam, s), hb))

def supp_decl_super_ok(+nc: Nat, +core: MCS.EffectiveCore<nc>, +d: FinLib.At(nc),
    +hd: {MCS.core_decl_supported_ok(nc, core, d) == True{} : Bool}) ->
    {MCS.supp_super_ok(nc, MCS.core_family(nc, core), d,
       MCS.super_of(nc, MCS.core_family(nc, core), d)) == True{} : Bool}:
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  +b1: Bool = Bool.or(Syntax.origin_is_root(MCS.origin_of(nc, fam, d)),
    Syntax.origin_is_user(MCS.origin_of(nc, fam, d)))
  +b2: Bool = Logic.imp_bool(MCS.is_abstract_of(nc, fam, d),
    Bool.and(Syntax.maybe_is_none(FinLib.At(nc), MCS.parent_of(nc, fam, d)),
      Bool.and(MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d)),
        Bool.and(MCS.no_child_of_over(nc, fam, d, nc, FinLib.indices(nc)),
          Bool.and(NatLib.range_eq(MCS.group_of(nc, core, d), NatLib.unrestricted()),
            Bool.or(NatLib.range_eq(MCS.multiplicity_of(nc, fam, d), NatLib.unrestricted()),
              Bool.and(NatLib.range_eq(MCS.multiplicity_of(nc, fam, d), NatLib.exact_range(0n)),
                MCS.no_concrete_desc_over(nc, fam, d, nc, FinLib.indices(nc)))))))))
  +b3: Bool = MCS.supp_super_ok(nc, fam, d, MCS.super_of(nc, fam, d))
  +b4: Bool = Bool.and(
    MCS.supp_target_ok(nc, fam, MCS.ref_to_target(nc, MCS.reference_of(nc, fam, d))),
    Logic.imp_bool(NatLib.is_lt(0n, NatLib.range_lo(MCS.group_of(nc, core, d))),
      MCS.has_child_of_over(nc, fam, d, nc, FinLib.indices(nc))))
  Logic.and_left(b3, b4, Logic.and_right(b2, Bool.and(b3, b4),
    Logic.and_right(b1, Bool.and(b2, Bool.and(b3, b4)), hd)))

def struct_root_of_effective(+nc: Nat, +core: MCS.EffectiveCore<nc>,
    +hroot: {MCS.fam_root_shape_ok(nc, MCS.core_family(nc, core)) == True{} : Bool}) ->
    {struct_root_shape_ok(nc, of_effective(nc, core)) == True{} : Bool}:
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  +r: FinLib.At(nc) = MCS.fam_root(nc, fam)
  +b1: Bool = Syntax.maybe_is_none(FinLib.At(nc), MCS.parent_of(nc, fam, r))
  +b2: Bool = MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, r))
  +b3: Bool = Syntax.maybe_is_none(FinLib.At(nc), MCS.super_of(nc, fam, r))
  +b4: Bool = Bool.not(MCS.is_abstract_of(nc, fam, r))
  +h234: {Bool.and(b2, Bool.and(b3, b4)) == True{} : Bool} =
    Logic.and_right(b1, Bool.and(b2, Bool.and(b3, b4)), hroot)
  +h34: {Bool.and(b3, b4) == True{} : Bool} = Logic.and_right(b2, Bool.and(b3, b4), h234)
  +h4: {b4 == True{} : Bool} = Logic.and_right(b3, b4, h34)
  Logic.and_join(b1, Bool.and(b2, Bool.and(b3, Bool.and(b4, b4))),
    Logic.and_left(b1, Bool.and(b2, Bool.and(b3, b4)), hroot),
    Logic.and_join(b2, Bool.and(b3, Bool.and(b4, b4)),
      Logic.and_left(b2, Bool.and(b3, b4), h234),
      Logic.and_join(b3, Bool.and(b4, b4),
        Logic.and_left(b3, b4, h34),
        Logic.and_join(b4, b4, h4, h4))))

def struct_decl_wf_of_effective(+nc: Nat, +core: MCS.EffectiveCore<nc>, +d: FinLib.At(nc),
    +hwf_d: {MCS.fam_decl_wf_ok(nc, MCS.core_family(nc, core), d) == True{} : Bool},
    +hsupp_d: {MCS.core_decl_supported_ok(nc, core, d) == True{} : Bool}) ->
    {struct_decl_wf_ok(nc, of_effective(nc, core), d) == True{} : Bool}:
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  +b1: Bool = Logic.bool_eq(Syntax.origin_is_root(MCS.origin_of(nc, fam, d)),
    FinLib.fin_eq(nc, d, MCS.fam_root(nc, fam)))
  +b2: Bool = MCS.fam_prim_shape_ok(nc, fam, d, MCS.origin_of(nc, fam, d))
  +b3: Bool = MCS.fam_unique_prim_at(nc, fam, d, MCS.origin_of(nc, fam, d))
  +b4: Bool = Logic.imp_bool(
    Bool.and(Syntax.maybe_is_none(FinLib.At(nc), MCS.parent_of(nc, fam, d)),
      Bool.not(FinLib.fin_eq(nc, d, MCS.fam_root(nc, fam)))),
    MCS.is_abstract_of(nc, fam, d))
  +b5: Bool = MCS.fam_nested_abs_ok(nc, fam, d, MCS.parent_of(nc, fam, d))
  +b6: Bool = MCS.fam_inh_ok(nc, fam, d, MCS.super_of(nc, fam, d))
  +b_tail: Bool = Bool.and(MCS.parent_acyclic_from(nc, fam, nc, Some{d}),
    Bool.and(MCS.super_acyclic_from(nc, fam, nc, Some{d}),
      NatLib.valid_range_bool(MCS.multiplicity_of(nc, fam, d))))
  +r6: Bool = Bool.and(b6, b_tail)
  +r5: Bool = Bool.and(b5, r6)
  +r4: Bool = Bool.and(b4, r5)
  +r3: Bool = Bool.and(b3, r4)
  +r2: Bool = Bool.and(b2, r3)
  +h2: {r2 == True{} : Bool} = Logic.and_right(b1, r2, hwf_d)
  +h3: {r3 == True{} : Bool} = Logic.and_right(b2, r3, h2)
  +h4: {r4 == True{} : Bool} = Logic.and_right(b3, r4, h3)
  +h5: {r5 == True{} : Bool} = Logic.and_right(b4, r5, h4)
  +h6: {r6 == True{} : Bool} = Logic.and_right(b5, r6, h5)
  +s_inh: Bool = struct_inh_ok(nc, fam, d, MCS.super_of(nc, fam, d))
  +s_ae: Bool = Logic.imp_bool(MCS.is_abstract_of(nc, fam, d), MCS.is_abstract_of(nc, fam, d))
  +ht6: {Bool.and(s_inh, b_tail) == True{} : Bool} =
    Logic.and_join(s_inh, b_tail,
      struct_inh_of_wf_supp(nc, fam, d, MCS.super_of(nc, fam, d),
        Logic.and_left(b6, b_tail, h6), supp_decl_super_ok(nc, core, d, hsupp_d)),
      Logic.and_right(b6, b_tail, h6))
  Logic.and_join(b1, Bool.and(b2, Bool.and(b3, Bool.and(s_ae, Bool.and(b4, Bool.and(s_inh, b_tail))))),
    Logic.and_left(b1, r2, hwf_d),
    Logic.and_join(b2, Bool.and(b3, Bool.and(s_ae, Bool.and(b4, Bool.and(s_inh, b_tail)))),
      Logic.and_left(b2, r3, h2),
      Logic.and_join(b3, Bool.and(s_ae, Bool.and(b4, Bool.and(s_inh, b_tail))),
        Logic.and_left(b3, r4, h3),
        Logic.and_join(s_ae, Bool.and(b4, Bool.and(s_inh, b_tail)),
          bool_imp_refl(MCS.is_abstract_of(nc, fam, d)),
          Logic.and_join(b4, Bool.and(s_inh, b_tail),
            Logic.and_left(b4, r5, h4), ht6)))))

def struct_all_decls_of_effective(+nc: Nat, +core: MCS.EffectiveCore<nc>,
    +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m),
    +hwf: {MCS.fam_all_decls_wf(nc, MCS.core_family(nc, core), m, ds) == True{} : Bool},
    +hsupp: {MCS.core_supported_over(nc, core, m, ds) == True{} : Bool}) ->
    {struct_all_decls_wf(nc, of_effective(nc, core), m, ds) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +fam: MCS.Family<nc> = MCS.core_family(nc, core)
          Logic.and_join(
            struct_decl_wf_ok(nc, of_effective(nc, core), d),
            struct_all_decls_wf(nc, of_effective(nc, core), k, tl),
            struct_decl_wf_of_effective(nc, core, d,
              Logic.and_left(MCS.fam_decl_wf_ok(nc, fam, d),
                MCS.fam_all_decls_wf(nc, fam, k, tl), hwf),
              Logic.and_left(MCS.core_decl_supported_ok(nc, core, d),
                MCS.core_supported_over(nc, core, k, tl), hsupp)),
            struct_all_decls_of_effective(nc, core, k, tl,
              Logic.and_right(MCS.fam_decl_wf_ok(nc, fam, d),
                MCS.fam_all_decls_wf(nc, fam, k, tl), hwf),
              Logic.and_right(MCS.core_decl_supported_ok(nc, core, d),
                MCS.core_supported_over(nc, core, k, tl), hsupp)))

# Law 7: guarded EffectiveCore well-formedness + support implies StructCore
# well-formedness (Clafer/Behavioral/StructuralCompatibility.lean).
# [proof->req~behavioral-structural-compatibility~1]
def of_effective_preserves_wf(+nc: Nat, +core: MCS.EffectiveCore<nc>,
    +hwf: {MCS.core_well_formed_bool(nc, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(nc, core) == True{} : Bool}) ->
    {struct_wf_bool(nc, of_effective(nc, core)) == True{} : Bool}:
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  +sc: StructCore<nc> = of_effective(nc, core)
  +b_ids_grp: Bool = Bool.and(
    MCS.vec_nodup_nat(nc, MCS.core_ids(nc, core)),
    MCS.valid_groups_over(nc, core, nc, FinLib.indices(nc)))
  +hfam: {MCS.family_well_formed_bool(nc, fam) == True{} : Bool} =
    Logic.and_left(MCS.family_well_formed_bool(nc, fam), b_ids_grp, hwf)
  +hids_grp: {b_ids_grp == True{} : Bool} =
    Logic.and_right(MCS.family_well_formed_bool(nc, fam), b_ids_grp, hwf)
  +hroot: {MCS.fam_root_shape_ok(nc, fam) == True{} : Bool} =
    Logic.and_left(MCS.fam_root_shape_ok(nc, fam),
      MCS.fam_all_decls_wf(nc, fam, nc, FinLib.indices(nc)), hfam)
  +hall: {MCS.fam_all_decls_wf(nc, fam, nc, FinLib.indices(nc)) == True{} : Bool} =
    Logic.and_right(MCS.fam_root_shape_ok(nc, fam),
      MCS.fam_all_decls_wf(nc, fam, nc, FinLib.indices(nc)), hfam)
  Logic.and_join(
    struct_root_shape_ok(nc, sc),
    Bool.and(struct_all_decls_wf(nc, sc, nc, FinLib.indices(nc)), b_ids_grp),
    struct_root_of_effective(nc, core, hroot),
    Logic.and_join(
      struct_all_decls_wf(nc, sc, nc, FinLib.indices(nc)), b_ids_grp,
      struct_all_decls_of_effective(nc, core, nc, FinLib.indices(nc), hall, hsupp),
      hids_grp))

# ---------------------------------------------------------------------------
# Reference coherence, fiber-scoped inherited keys, and struct_state_valid_bool
# ---------------------------------------------------------------------------

def ref_coherent_rows(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +d: FinLib.At(nc), +ow: FinLib.At(nc),
    +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match hs:
        case FinLib.Cell{h, tl}:
          Bool.and(
            Logic.imp_bool(
              Groups.in_head(nc, nu, rel, d, h),
              Semantics.vec_bool_eq(nu,
                Groups.deref_row(nc, nu, rel, d, h),
                Groups.deref_row(nc, nu, rel, ow, h))),
            ref_coherent_rows(nc, nu, rel, d, ow, k, tl))

def ref_coherent_owner_bool(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +d: FinLib.At(nc), +ow_res: Refs.OwnerResult<nc>) -> Bool:
  match ow_res:
    case Refs.NoOwner{}: True{}
    case Refs.FoundOwner{ow, _, _}:
      ref_coherent_rows(nc, nu, rel, d, ow, nu, FinLib.indices(nu))

def ref_coherent_super_bool(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +rel: Groups.RelConfig<nc, nu>, +d: FinLib.At(nc),
    +ms: Maybe<&2, FinLib.At(nc)>) -> Bool:
  match ms:
    case None{}: True{}
    case Some{s}: ref_coherent_owner_bool(nc, nu, rel, d, Refs.lookup_owner(nc, fam, s))

def ref_coherent_decl_bool(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +rel: Groups.RelConfig<nc, nu>, +d: FinLib.At(nc)) -> Bool:
  Logic.imp_bool(
    Bool.not(MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d))),
    ref_coherent_super_bool(nc, nu, fam, rel, d, MCS.super_of(nc, fam, d)))

def ref_coherent_over(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +rel: Groups.RelConfig<nc, nu>, +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(ref_coherent_decl_bool(nc, nu, fam, rel, d),
            ref_coherent_over(nc, nu, fam, rel, k, tl))

# Refined reference views agree with their super's nearest reference owner on
# every head h in head[d].
# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-structural-compatibility~1]
def ref_coherent_bool(+nc: Nat, +nu: Nat, +sc: StructCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>) -> Bool:
  ref_coherent_over(nc, nu, struct_family(nc, sc), Semantics.cand_rel(nc, nu, cand),
    nc, FinLib.indices(nc))

def inh_key_fiber_mask(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +d: FinLib.At(nc), +ow: FinLib.At(nc),
    +p: FinLib.At(nu), +t: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  Semantics.vec_and(nu,
    Groups.contains_row(nc, nu, rel, d, p),
    Semantics.deref_col(nc, nu, rel, ow, t))

def inh_keys_ts(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +d: FinLib.At(nc), +ow: FinLib.At(nc), +p: FinLib.At(nu),
    +m: Nat, +ts: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ts:
        case FinLib.Cell{t, tl}:
          Bool.and(
            NatLib.is_le(FinLib.count_true(nu, inh_key_fiber_mask(nc, nu, rel, d, ow, p, t)), 1n),
            inh_keys_ts(nc, nu, rel, d, ow, p, k, tl))

def inh_keys_ps(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +d: FinLib.At(nc), +ow: FinLib.At(nc),
    +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          Bool.and(inh_keys_ts(nc, nu, rel, d, ow, p, nu, FinLib.indices(nu)),
            inh_keys_ps(nc, nu, rel, d, ow, k, tl))

def inh_keys_owner_bool(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +d: FinLib.At(nc), +ow_res: Refs.OwnerResult<nc>) -> Bool:
  match ow_res:
    case Refs.NoOwner{}: True{}
    case Refs.FoundOwner{_, _, False{}}: True{}
    case Refs.FoundOwner{ow, _, True{}}:
      inh_keys_ps(nc, nu, rel, d, ow, nu, FinLib.indices(nu))

def inherited_keys_over(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +rel: Groups.RelConfig<nc, nu>, +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(inh_keys_owner_bool(nc, nu, rel, d, Refs.lookup_owner(nc, fam, d)),
            inherited_keys_over(nc, nu, fam, rel, k, tl))

# Fiber-scoped set-reference uniqueness along inherited reference owners:
# distinct concrete declarations under an abstract set reference keep separate
# containment fibers (Clafer/Behavioral/Structural.lean).
# [impl->req~behavioral-reference-atoms~1]
# [impl->req~behavioral-structural-compatibility~1]
def inherited_keys_bool(+nc: Nat, +nu: Nat, +sc: StructCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>) -> Bool:
  inherited_keys_over(nc, nu, struct_family(nc, sc), Semantics.cand_rel(nc, nu, cand),
    nc, FinLib.indices(nc))

# Behavioral structural state validity: extends Semantics.structural_valid_bool
# (with authored_abstract for Abstracts/Groups) by ref_coherent_bool and
# fiber-scoped inherited_keys_bool.
# [impl->req~behavioral-structural-compatibility~1]
# [impl->req~behavioral-reference-atoms~1]
def struct_state_valid_bool(+nc: Nat, +nu: Nat, +sc: StructCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>) -> Bool:
  Bool.and(
    Semantics.structural_valid_bool(nc, nu, authored_core(nc, sc), cand),
    Bool.and(
      ref_coherent_bool(nc, nu, sc, cand),
      inherited_keys_bool(nc, nu, sc, cand)))

# ---------------------------------------------------------------------------
# Law 8: common_fragment_valid_agrees
# ---------------------------------------------------------------------------

def imp_true_r(+a: Bool) -> {Logic.imp_bool(a, True{}) == True{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: {==}

def ref_coherent_decl_supported_ms(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +rel: Groups.RelConfig<nc, nu>, +d: FinLib.At(nc), +ms: Maybe<&2, FinLib.At(nc)>,
    +hsup: {MCS.supp_super_ok(nc, fam, d, ms) == True{} : Bool}) ->
    {Logic.imp_bool(Bool.not(MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d))),
       ref_coherent_super_bool(nc, nu, fam, rel, d, ms)) == True{} : Bool}:
  match ms:
    case None{}:
      imp_true_r(Bool.not(MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d))))
    case Some{s}:
      +hb: {MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d)) == True{} : Bool} =
        Logic.and_right(MCS.is_abstract_of(nc, fam, s),
          MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d)), hsup)
      %Equal.sym(Bool, MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d)), True{}, hb) :
        {Logic.imp_bool(Bool.not(_),
           ref_coherent_super_bool(nc, nu, fam, rel, d, Some{s})) == True{} : Bool}
      {==}

def ref_coherent_over_supported(+nc: Nat, +nu: Nat, +core: MCS.EffectiveCore<nc>,
    +rel: Groups.RelConfig<nc, nu>, +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m),
    +hsupp: {MCS.core_supported_over(nc, core, m, ds) == True{} : Bool}) ->
    {ref_coherent_over(nc, nu, MCS.core_family(nc, core), rel, m, ds) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +fam: MCS.Family<nc> = MCS.core_family(nc, core)
          +hd: {MCS.core_decl_supported_ok(nc, core, d) == True{} : Bool} =
            Logic.and_left(MCS.core_decl_supported_ok(nc, core, d),
              MCS.core_supported_over(nc, core, k, tl), hsupp)
          Logic.and_join(
            ref_coherent_decl_bool(nc, nu, fam, rel, d),
            ref_coherent_over(nc, nu, fam, rel, k, tl),
            ref_coherent_decl_supported_ms(nc, nu, fam, rel, d, MCS.super_of(nc, fam, d),
              supp_decl_super_ok(nc, core, d, hd)),
            ref_coherent_over_supported(nc, nu, core, rel, k, tl,
              Logic.and_right(MCS.core_decl_supported_ok(nc, core, d),
                MCS.core_supported_over(nc, core, k, tl), hsupp)))

def inh_keys_ts_self(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +d: FinLib.At(nc), +p: FinLib.At(nu), +m: Nat, +ts: FinLib.Vec(FinLib.At(nu), m)) ->
    {inh_keys_ts(nc, nu, rel, d, d, p, m, ts) == Semantics.keys_ts(nc, nu, rel, d, p, m, ts) : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ts:
        case FinLib.Cell{t, tl}:
          Equal.cong(Bool, Bool,
            b => Bool.and(
                   NatLib.is_le(FinLib.count_true(nu, Semantics.key_fiber_mask(nc, nu, rel, d, p, t)), 1n),
                   b),
            inh_keys_ts(nc, nu, rel, d, d, p, k, tl),
            Semantics.keys_ts(nc, nu, rel, d, p, k, tl),
            inh_keys_ts_self(nc, nu, rel, d, p, k, tl))

def inh_keys_ps_self(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +d: FinLib.At(nc), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) ->
    {inh_keys_ps(nc, nu, rel, d, d, m, ps) == Semantics.keys_ps(nc, nu, rel, d, m, ps) : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          Groups.bool_and_congr(
            inh_keys_ts(nc, nu, rel, d, d, p, nu, FinLib.indices(nu)),
            Semantics.keys_ts(nc, nu, rel, d, p, nu, FinLib.indices(nu)),
            inh_keys_ps(nc, nu, rel, d, d, k, tl),
            Semantics.keys_ps(nc, nu, rel, d, k, tl),
            inh_keys_ts_self(nc, nu, rel, d, p, nu, FinLib.indices(nu)),
            inh_keys_ps_self(nc, nu, rel, d, k, tl))

def keys_bool_of_check(+nc: Nat, +nu: Nat, +core: MCS.EffectiveCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>,
    +hchk: {Finite.check_candidate_bool(nc, nu, core, cand) == True{} : Bool}) ->
    {Semantics.keys_bool(nc, nu, core, cand) == True{} : Bool}:
  +b1: Bool = Semantics.typed_bool(nc, nu, core, cand)
  +b2: Bool = Semantics.rooted_bool(nc, nu, core, cand)
  +b3: Bool = Semantics.inherits_bool(nc, nu, core, cand)
  +b4: Bool = Semantics.abstracts_bool(nc, nu, core, cand)
  +b5: Bool = Semantics.parents_bool(nc, nu, core, cand)
  +b6: Bool = Semantics.references_bool(nc, nu, core, cand)
  +b7: Bool = Semantics.keys_bool(nc, nu, core, cand)
  +r7: Bool = Bool.and(Semantics.multiplicity_bool(nc, nu, core, cand),
    Bool.and(Semantics.groups_bool(nc, nu, core, cand),
      Semantics.disjoint_bool(nc, nu, core, cand)))
  +h7: {Bool.and(b7, r7) == True{} : Bool} =
    Logic.and_right(b6, Bool.and(b7, r7),
      Logic.and_right(b5, Bool.and(b6, Bool.and(b7, r7)),
        Logic.and_right(b4, Bool.and(b5, Bool.and(b6, Bool.and(b7, r7))),
          Logic.and_right(b3, Bool.and(b4, Bool.and(b5, Bool.and(b6, Bool.and(b7, r7)))),
            Logic.and_right(b2, Bool.and(b3, Bool.and(b4, Bool.and(b5, Bool.and(b6, Bool.and(b7, r7))))),
              Logic.and_right(b1, Bool.and(b2, Bool.and(b3, Bool.and(b4, Bool.and(b5, Bool.and(b6, Bool.and(b7, r7)))))),
                hchk))))))
  Logic.and_left(b7, r7, h7)

def inh_keys_owner_supported(+nc: Nat, +nu: Nat, +core: MCS.EffectiveCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>, +d: FinLib.At(nc),
    +hsupp: {MCS.core_supported_bool(nc, core) == True{} : Bool},
    +hkeys: {Semantics.keys_bool(nc, nu, core, cand) == True{} : Bool},
    +ow_res: Refs.OwnerResult<nc>,
    +how: {Refs.lookup_owner(nc, MCS.core_family(nc, core), d) == ow_res : Refs.OwnerResult<nc>}) ->
    {inh_keys_owner_bool(nc, nu, Semantics.cand_rel(nc, nu, cand), d, ow_res) == True{} : Bool}:
  match ow_res:
    case Refs.NoOwner{}: {==}
    case Refs.FoundOwner{ow, tgt, is_set}:
      match is_set:
        case False{}: {==}
        case True{}:
          +fam: MCS.Family<nc> = MCS.core_family(nc, core)
          +rel: Groups.RelConfig<nc, nu> = Semantics.cand_rel(nc, nu, cand)
          +ed: {d == ow : FinLib.At(nc)} =
            Refs.owner_of_supported_eq(nc, core, hsupp, d, ow, tgt, True{}, how)
          +href_ow: {MCS.reference_of(nc, fam, ow) == MCS.RefSetTo{tgt} : MCS.ReferenceTo<nc>} =
            Refs.owner_has_ref(nc, fam, d, ow, tgt, True{}, how)
          +href_d: {MCS.reference_of(nc, fam, d) == MCS.RefSetTo{tgt} : MCS.ReferenceTo<nc>} =
            %Equal.sym(FinLib.At(nc), d, ow, ed) :
              {MCS.reference_of(nc, fam, _) == MCS.RefSetTo{tgt} : MCS.ReferenceTo<nc>}
            href_ow
          +hk_d: {Semantics.keys_ref_bool(nc, nu, rel, d, MCS.reference_of(nc, fam, d)) == True{} : Bool} =
            Snapshot.all_decls_at(Semantics.CKeys{}, nc, nu, core, rel, nc, FinLib.indices(nc),
              hkeys, d, Span.vec_mem_indices(nc, d))
          +hk_ps: {Semantics.keys_ps(nc, nu, rel, d, nu, FinLib.indices(nu)) == True{} : Bool} =
            %href_d : {Semantics.keys_ref_bool(nc, nu, rel, d, _) == True{} : Bool}
            hk_d
          %ed : {inh_keys_ps(nc, nu, rel, d, _, nu, FinLib.indices(nu)) == True{} : Bool}
          Equal.trans(Bool,
            inh_keys_ps(nc, nu, rel, d, d, nu, FinLib.indices(nu)),
            Semantics.keys_ps(nc, nu, rel, d, nu, FinLib.indices(nu)),
            True{},
            inh_keys_ps_self(nc, nu, rel, d, nu, FinLib.indices(nu)),
            hk_ps)

def inherited_keys_over_supported(+nc: Nat, +nu: Nat, +core: MCS.EffectiveCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>,
    +hsupp: {MCS.core_supported_bool(nc, core) == True{} : Bool},
    +hkeys: {Semantics.keys_bool(nc, nu, core, cand) == True{} : Bool},
    +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m)) ->
    {inherited_keys_over(nc, nu, MCS.core_family(nc, core),
       Semantics.cand_rel(nc, nu, cand), m, ds) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +fam: MCS.Family<nc> = MCS.core_family(nc, core)
          +rel: Groups.RelConfig<nc, nu> = Semantics.cand_rel(nc, nu, cand)
          Logic.and_join(
            inh_keys_owner_bool(nc, nu, rel, d, Refs.lookup_owner(nc, fam, d)),
            inherited_keys_over(nc, nu, fam, rel, k, tl),
            inh_keys_owner_supported(nc, nu, core, cand, d, hsupp, hkeys,
              Refs.lookup_owner(nc, fam, d), {==}),
            inherited_keys_over_supported(nc, nu, core, cand, hsupp, hkeys, k, tl))

def common_fragment_branch(+nc: Nat, +nu: Nat,
    +core: MCS.EffectiveCore<nc>, +cand: Semantics.FinCandidate<nc, nu>,
    +hsupp: {MCS.core_supported_bool(nc, core) == True{} : Bool},
    +b: Bool,
    +hb: {Finite.check_candidate_bool(nc, nu, core, cand) == b : Bool}) ->
    {Bool.and(b,
       Bool.and(ref_coherent_bool(nc, nu, of_effective(nc, core), cand),
         inherited_keys_bool(nc, nu, of_effective(nc, core), cand))) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}:
      Logic.and_join(
        ref_coherent_bool(nc, nu, of_effective(nc, core), cand),
        inherited_keys_bool(nc, nu, of_effective(nc, core), cand),
        ref_coherent_over_supported(nc, nu, core, Semantics.cand_rel(nc, nu, cand),
          nc, FinLib.indices(nc), hsupp),
        inherited_keys_over_supported(nc, nu, core, cand, hsupp,
          keys_bool_of_check(nc, nu, core, cand, hb), nc, FinLib.indices(nc)))

# Law 8: on the guarded common fragment (EffectiveCore.WellFormed + Supported),
# struct_state_valid_bool agrees identically with Finite.check_candidate_bool.
# [proof->req~behavioral-structural-compatibility~1]
def common_fragment_valid_agrees(+nc: Nat, +nu: Nat,
    +core: MCS.EffectiveCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>,
    +hwf: {MCS.core_well_formed_bool(nc, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(nc, core) == True{} : Bool}) ->
    {struct_state_valid_bool(nc, nu, of_effective(nc, core), cand) ==
     Finite.check_candidate_bool(nc, nu, core, cand) : Bool}:
  +sc: StructCore<nc> = of_effective(nc, core)
  +e_ac: {authored_core(nc, sc) == core : MCS.EffectiveCore<nc>} =
    authored_core_of_effective(nc, core)
  %Equal.sym(MCS.EffectiveCore<nc>, authored_core(nc, sc), core, e_ac) :
    {Bool.and(Semantics.structural_valid_bool(nc, nu, _, cand),
       Bool.and(ref_coherent_bool(nc, nu, sc, cand),
         inherited_keys_bool(nc, nu, sc, cand))) ==
     Finite.check_candidate_bool(nc, nu, core, cand) : Bool}
  common_fragment_branch(nc, nu, core, cand, hsupp,
    Finite.check_candidate_bool(nc, nu, core, cand), {==})

# ---------------------------------------------------------------------------
# Law 9: refined_reference_coherent
# ---------------------------------------------------------------------------

def ref_coherent_over_at(+nc: Nat, +nu: Nat, +fam: MCS.Family<nc>,
    +rel: Groups.RelConfig<nc, nu>, +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m),
    +h: {ref_coherent_over(nc, nu, fam, rel, m, ds) == True{} : Bool},
    +d: FinLib.At(nc), +hmem: {Span.vec_mem_fin(nc, m, d, ds) == True{} : Bool}) ->
    {ref_coherent_decl_bool(nc, nu, fam, rel, d) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem, {ref_coherent_decl_bool(nc, nu, fam, rel, d) == True{} : Bool})
    case 1n+k:
      match ds:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(nc, d, hd), Span.vec_mem_fin(nc, k, d, tl),
            {ref_coherent_decl_bool(nc, nu, fam, rel, d) == True{} : Bool}, hmem,
            heq =>
              +ed: {d == hd : FinLib.At(nc)} = FinLib.fin_eq_sound(nc, d, hd, heq)
              %Equal.sym(FinLib.At(nc), d, hd, ed) :
                {ref_coherent_decl_bool(nc, nu, fam, rel, _) == True{} : Bool}
              Logic.and_left(ref_coherent_decl_bool(nc, nu, fam, rel, hd),
                ref_coherent_over(nc, nu, fam, rel, k, tl), h),
            hrest =>
              ref_coherent_over_at(nc, nu, fam, rel, k, tl,
                Logic.and_right(ref_coherent_decl_bool(nc, nu, fam, rel, hd),
                  ref_coherent_over(nc, nu, fam, rel, k, tl), h), d, hrest))

def ref_coherent_rows_at(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +d: FinLib.At(nc), +ow: FinLib.At(nc),
    +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m),
    +hcoh: {ref_coherent_rows(nc, nu, rel, d, ow, m, hs) == True{} : Bool},
    +h: FinLib.At(nu), +hmem: {Span.vec_mem_fin(nu, m, h, hs) == True{} : Bool}) ->
    {Logic.imp_bool(Groups.in_head(nc, nu, rel, d, h),
       Semantics.vec_bool_eq(nu, Groups.deref_row(nc, nu, rel, d, h),
         Groups.deref_row(nc, nu, rel, ow, h))) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {Logic.imp_bool(Groups.in_head(nc, nu, rel, d, h),
           Semantics.vec_bool_eq(nu, Groups.deref_row(nc, nu, rel, d, h),
             Groups.deref_row(nc, nu, rel, ow, h))) == True{} : Bool})
    case 1n+k:
      match hs:
        case FinLib.Cell{hd, tl}:
          +bhd: Bool = Logic.imp_bool(Groups.in_head(nc, nu, rel, d, hd),
            Semantics.vec_bool_eq(nu, Groups.deref_row(nc, nu, rel, d, hd),
              Groups.deref_row(nc, nu, rel, ow, hd)))
          Span.or_split_use(FinLib.fin_eq(nu, h, hd), Span.vec_mem_fin(nu, k, h, tl),
            {Logic.imp_bool(Groups.in_head(nc, nu, rel, d, h),
               Semantics.vec_bool_eq(nu, Groups.deref_row(nc, nu, rel, d, h),
                 Groups.deref_row(nc, nu, rel, ow, h))) == True{} : Bool}, hmem,
            heq =>
              +eh: {h == hd : FinLib.At(nu)} = FinLib.fin_eq_sound(nu, h, hd, heq)
              %Equal.sym(FinLib.At(nu), h, hd, eh) :
                {Logic.imp_bool(Groups.in_head(nc, nu, rel, d, _),
                   Semantics.vec_bool_eq(nu, Groups.deref_row(nc, nu, rel, d, _),
                     Groups.deref_row(nc, nu, rel, ow, _))) == True{} : Bool}
              Logic.and_left(bhd, ref_coherent_rows(nc, nu, rel, d, ow, k, tl), hcoh),
            hrest =>
              ref_coherent_rows_at(nc, nu, rel, d, ow, k, tl,
                Logic.and_right(bhd, ref_coherent_rows(nc, nu, rel, d, ow, k, tl), hcoh),
                h, hrest))

def ref_coherent_rows_of_nonbasic(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +d: FinLib.At(nc), +s: FinLib.At(nc), +rs: MCS.ReferenceTo<nc>,
    +hs_nb: {MCS.ref_to_is_basic(nc, rs) == False{} : Bool},
    +hok: {ref_coherent_owner_bool(nc, nu, rel, d, Refs.ref_to_owner(nc, s, rs)) == True{} : Bool}) ->
    {ref_coherent_rows(nc, nu, rel, d, s, nu, FinLib.indices(nu)) == True{} : Bool}:
  match rs:
    case MCS.RefBasic{}:
      Logic.bool_absurd(hs_nb,
        {ref_coherent_rows(nc, nu, rel, d, s, nu, FinLib.indices(nu)) == True{} : Bool})
    case MCS.RefSetTo{_}: hok
    case MCS.RefBagTo{_}: hok

# Law 9: when a valid structural state has d refining super s's non-basic
# reference, their deref relations agree pointwise on every head h in head[d].
# [proof->req~behavioral-reference-atoms~1]
# [proof->req~behavioral-structural-compatibility~1]
def refined_reference_coherent(+nc: Nat, +nu: Nat, +sc: StructCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>,
    +d: FinLib.At(nc), +s: FinLib.At(nc),
    +h: FinLib.At(nu), +t: FinLib.At(nu),
    +hv: {struct_state_valid_bool(nc, nu, sc, cand) == True{} : Bool},
    +hsup: {MCS.super_of(nc, struct_family(nc, sc), d) == Some{s} : Maybe<&2, FinLib.At(nc)>},
    +hd_nb: {MCS.ref_to_is_basic(nc, MCS.reference_of(nc, struct_family(nc, sc), d)) == False{} : Bool},
    +hs_nb: {MCS.ref_to_is_basic(nc, MCS.reference_of(nc, struct_family(nc, sc), s)) == False{} : Bool},
    +hh: {Groups.in_head(nc, nu, Semantics.cand_rel(nc, nu, cand), d, h) == True{} : Bool}) ->
    {Groups.deref_at(nc, nu, Semantics.cand_rel(nc, nu, cand), d, h, t) ==
     Groups.deref_at(nc, nu, Semantics.cand_rel(nc, nu, cand), s, h, t) : Bool}:
  +fam: MCS.Family<nc> = struct_family(nc, sc)
  +rel: Groups.RelConfig<nc, nu> = Semantics.cand_rel(nc, nu, cand)
  +hcoh_all: {ref_coherent_bool(nc, nu, sc, cand) == True{} : Bool} =
    Logic.and_left(
      ref_coherent_bool(nc, nu, sc, cand),
      inherited_keys_bool(nc, nu, sc, cand),
      Logic.and_right(
        Semantics.structural_valid_bool(nc, nu, authored_core(nc, sc), cand),
        Bool.and(ref_coherent_bool(nc, nu, sc, cand), inherited_keys_bool(nc, nu, sc, cand)),
        hv))
  +hd: {ref_coherent_decl_bool(nc, nu, fam, rel, d) == True{} : Bool} =
    ref_coherent_over_at(nc, nu, fam, rel, nc, FinLib.indices(nc), hcoh_all,
      d, Span.vec_mem_indices(nc, d))
  +hnot: {Bool.not(MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d))) == True{} : Bool} =
    Equal.cong(Bool, Bool, Bool.not,
      MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d)), False{}, hd_nb)
  +hsup_ok: {ref_coherent_super_bool(nc, nu, fam, rel, d, MCS.super_of(nc, fam, d)) == True{} : Bool} =
    Logic.imp_sound(
      Bool.not(MCS.ref_to_is_basic(nc, MCS.reference_of(nc, fam, d))),
      ref_coherent_super_bool(nc, nu, fam, rel, d, MCS.super_of(nc, fam, d)),
      hd, hnot)
  +how_ok: {ref_coherent_owner_bool(nc, nu, rel, d, Refs.lookup_owner(nc, fam, s)) == True{} : Bool} =
    %hsup : {ref_coherent_super_bool(nc, nu, fam, rel, d, _) == True{} : Bool}
    hsup_ok
  +how_ref: {ref_coherent_owner_bool(nc, nu, rel, d,
               Refs.ref_to_owner(nc, s, MCS.reference_of(nc, fam, s))) == True{} : Bool} =
    %Refs.owner_step_nearest(nc, fam, s, hs_nb) :
      {ref_coherent_owner_bool(nc, nu, rel, d, _) == True{} : Bool}
    how_ok
  +hrows: {ref_coherent_rows(nc, nu, rel, d, s, nu, FinLib.indices(nu)) == True{} : Bool} =
    ref_coherent_rows_of_nonbasic(nc, nu, rel, d, s, MCS.reference_of(nc, fam, s), hs_nb, how_ref)
  +hrow_eq: {Semantics.vec_bool_eq(nu, Groups.deref_row(nc, nu, rel, d, h),
               Groups.deref_row(nc, nu, rel, s, h)) == True{} : Bool} =
    Logic.imp_sound(
      Groups.in_head(nc, nu, rel, d, h),
      Semantics.vec_bool_eq(nu, Groups.deref_row(nc, nu, rel, d, h),
        Groups.deref_row(nc, nu, rel, s, h)),
      ref_coherent_rows_at(nc, nu, rel, d, s, nu, FinLib.indices(nu), hrows,
        h, Span.vec_mem_indices(nu, h)),
      hh)
  Equal.cong(FinLib.Vec(Bool, nu), Bool, r => FinLib.get(Bool, nu, r, t),
    Groups.deref_row(nc, nu, rel, d, h),
    Groups.deref_row(nc, nu, rel, s, h),
    Semantics.vec_bool_eq_sound(nu,
      Groups.deref_row(nc, nu, rel, d, h),
      Groups.deref_row(nc, nu, rel, s, h), hrow_eq))

# ---------------------------------------------------------------------------
# Head-retaining target support links and Law 10 (target_link_retains_head)
# ---------------------------------------------------------------------------

def cons_link_if(-nu: Nat, +cond: Bool, +l: SupportLink<nu>,
    +rest: List<&2, SupportLink<nu>>) -> List<&2, SupportLink<nu>>:
  match cond:
    case True{}: l <> rest
    case False{}: rest

def select_links(-nu: Nat, +cond: Bool, +xs: List<&2, SupportLink<nu>>) ->
    List<&2, SupportLink<nu>>:
  match cond:
    case True{}: xs
    case False{}: Nil{}

def target_links_ys(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +d: FinLib.At(nc), +p: FinLib.At(nu), +h: FinLib.At(nu),
    +m: Nat, +ys: FinLib.Vec(FinLib.At(nu), m)) -> List<&2, SupportLink<nu>>:
  match m:
    case 0n: Nil{}
    case 1n+k:
      match ys:
        case FinLib.Cell{y, tl}:
          cons_link_if(nu,
            Groups.deref_at(nc, nu, rel, d, h, y),
            TargetLink{p, h, y},
            target_links_ys(nc, nu, rel, d, p, h, k, tl))

def target_links_hs(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +d: FinLib.At(nc), +p: FinLib.At(nu),
    +m: Nat, +hs: FinLib.Vec(FinLib.At(nu), m)) -> List<&2, SupportLink<nu>>:
  match m:
    case 0n: Nil{}
    case 1n+k:
      match hs:
        case FinLib.Cell{h, tl}:
          List.append(&2, SupportLink<nu>,
            select_links(nu,
              Groups.contains_at(nc, nu, rel, d, p, h),
              target_links_ys(nc, nu, rel, d, p, h, nu, FinLib.indices(nu))),
            target_links_hs(nc, nu, rel, d, p, k, tl))

def target_links_ps(+nc: Nat, +nu: Nat, +rel: Groups.RelConfig<nc, nu>,
    +d: FinLib.At(nc), +m: Nat, +ps: FinLib.Vec(FinLib.At(nu), m)) ->
    List<&2, SupportLink<nu>>:
  match m:
    case 0n: Nil{}
    case 1n+k:
      match ps:
        case FinLib.Cell{p, tl}:
          List.append(&2, SupportLink<nu>,
            target_links_hs(nc, nu, rel, d, p, nu, FinLib.indices(nu)),
            target_links_ps(nc, nu, rel, d, k, tl))

# Emits head-retaining TargetLink{p, h, y} support links for declaration d so
# distinct bag heads pointing to the same target y remain distinct links.
# [impl->req~behavioral-reference-atoms~1]
def target_links(+nc: Nat, +nu: Nat, +cand: Semantics.FinCandidate<nc, nu>,
    +d: FinLib.At(nc)) -> List<&2, SupportLink<nu>>:
  target_links_ps(nc, nu, Semantics.cand_rel(nc, nu, cand), d, nu, FinLib.indices(nu))

# Law 10: TargetLink is injective in its intermediate head coordinate h.
# [proof->req~behavioral-reference-atoms~1]
def target_link_retains_head(+nu: Nat, +p: FinLib.At(nu),
    +h1: FinLib.At(nu), +h2: FinLib.At(nu), +y: FinLib.At(nu),
    heq: {TargetLink{p, h1, y} == TargetLink{p, h2, y} : SupportLink<nu>}) ->
    {h1 == h2 : FinLib.At(nu)}:
  Equal.cong(SupportLink<nu>, FinLib.At(nu), l => support_link_mid(nu, h1, l),
    TargetLink{p, h1, y}, TargetLink{p, h2, y}, heq)

# Companion to Law 10: distinct intermediate heads yield distinct TargetLinks
# even when parent p and target y coincide.
# [proof->req~behavioral-reference-atoms~1]
def target_link_distinct_heads(+nu: Nat, +p: FinLib.At(nu),
    +h1: FinLib.At(nu), +h2: FinLib.At(nu), +y: FinLib.At(nu),
    +hne: {FinLib.fin_eq(nu, h1, h2) == False{} : Bool}) ->
    {support_link_eq(nu, TargetLink{p, h1, y}, TargetLink{p, h2, y}) == False{} : Bool}:
  %Equal.sym(Bool, FinLib.fin_eq(nu, p, p), True{}, FinLib.fin_eq_refl(nu, p)) :
    {Bool.and(_, Bool.and(FinLib.fin_eq(nu, h1, h2), FinLib.fin_eq(nu, y, y))) == False{} : Bool}
  %Equal.sym(Bool, FinLib.fin_eq(nu, h1, h2), False{}, hne) :
    {Bool.and(_, FinLib.fin_eq(nu, y, y)) == False{} : Bool}
  {==}

def target_link_ne_of_head_ne(+nu: Nat, +p: FinLib.At(nu),
    +h1: FinLib.At(nu), +h2: FinLib.At(nu), +y: FinLib.At(nu),
    +hne: {FinLib.fin_eq(nu, h1, h2) == False{} : Bool},
    heq: {TargetLink{p, h1, y} == TargetLink{p, h2, y} : SupportLink<nu>}) -> Empty:
  Logic.true_eq_false_empty(
    Equal.trans(Bool, True{}, FinLib.fin_eq(nu, h1, h2), False{},
      Equal.sym(Bool, FinLib.fin_eq(nu, h1, h2), True{},
        FinLib.fin_eq_complete(nu, h1, h2, target_link_retains_head(nu, p, h1, h2, y, heq))),
      hne))
