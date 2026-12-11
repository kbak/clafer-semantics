import Base
import ../../Common/Logic.bend as Logic
import ../../Common/Nat.bend as NatLib
import ../../Common/Int.bend as IntLib
import ../../Common/Fin.bend as FinLib
import ./Syntax.bend as Syntax
import ./MCS.bend as MCS
import ./Groups.bend as Groups
import ./Constraints.bend as Constraints
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# V2-04 Clafer/Core semantic laws (19 laws matching bend/check.py::CLAFER_CORE_SPEC.laws).

# [proof->req~clafer-individual-shapes~1]
law role_endpoints_present:
  for +k: Syntax.ClaferKind
  for +p: Bool
  for +r: Syntax.MapRole
  for +h: {Syntax.map_present(k, p, r) == True{} : Bool}
  Logic.And(
    {Syntax.class_present(k, p, Syntax.role_source(r)) == True{} : Bool},
    {Syntax.class_present(k, p, Syntax.role_target(r)) == True{} : Bool})

# [proof->req~clafer-individual-shapes~1]
law root_shape_no_maps:
  for +r: Syntax.MapRole
  {Syntax.map_present(Syntax.Basic{}, False{}, r) == False{} : Bool}

# [proof->req~clafer-resolved-syntax~1]
law opt_child_default_differs:
  Logic.And(
    {Syntax.group_card_range(Syntax.GOpt{}) ==
     Syntax.group_card_range(Syntax.GBounds{NatLib.unrestricted()}) : NatLib.Range},
    {NatLib.range_eq(
       Syntax.group_card_child_default(Syntax.GOpt{}),
       Syntax.group_card_child_default(Syntax.GBounds{NatLib.unrestricted()})) == False{} : Bool})

# [proof->req~clafer-resolved-syntax~1]
law can_extend_basic_only_basic:
  for +sup: Syntax.ClaferKind
  for h: {Syntax.can_extend_bool(Syntax.Basic{}, sup) == True{} : Bool}
  {sup == Syntax.Basic{} : Syntax.ClaferKind}

# [proof->req~clafer-compile-structure~1]
# [proof->req~clafer-effective-core~1]
law erase_preserves_shape:
  for +a: Syntax.AST
  for +fam: MCS.Family<MCS.ast_len(a)>
  for +heq: {MCS.erase_ast_family(a) == Some{fam} : Maybe<&2, MCS.Family<MCS.ast_len(a)>>}
  for +c: FinLib.At(MCS.ast_len(a))
  {MCS.family_shape(MCS.ast_len(a), fam, c) ==
   Syntax.located_shape(FinLib.get(Syntax.Located, MCS.ast_len(a), MCS.ast_locs_vec(a), c)) :
   Syntax.Shape}

# [proof->req~clafer-compile-groups~1]
law ancestor_refl:
  for +n: Nat
  for +fam: MCS.Family<n>
  for +p: FinLib.At(n)
  {Groups.ancestor_bool(n, fam, p, p) == True{} : Bool}

# [proof->req~clafer-compile-groups~1]
law empty_group_holds_iff:
  for +n: Nat
  for +nu: Nat
  for +core: MCS.EffectiveCore<n>
  for +cfg: Groups.RelConfig<n, nu>
  for +p: FinLib.At(n)
  for +hempty: {Groups.no_group_children_bool(n, MCS.core_family(n, core), p) == True{} : Bool}
  {Groups.group_holds_bool(n, nu, core, cfg, p) ==
   Logic.imp_bool(FinLib.vec_any_true(nu, Groups.head_mask(n, nu, cfg, p)),
     NatLib.in_range_bool(MCS.group_of(n, core, p), 0n)) : Bool}

# [proof->req~clafer-compile-groups~1]
law direct_group_agrees:
  for +n: Nat
  for +nu: Nat
  for +fam: MCS.Family<n>
  for +cfg: Groups.RelConfig<n, nu>
  for +p: FinLib.At(n)
  for +x: FinLib.At(nu)
  for +hno_inh: {Groups.no_strict_ancestor_children_bool(n, fam, p) == True{} : Bool}
  {Groups.child_objects_mask(n, nu, fam, cfg, p, x) ==
   Groups.direct_child_objects_mask(n, nu, fam, cfg, p, x) : FinLib.Vec(Bool, nu)}

# [proof->req~clafer-compile-groups~1]
law group_holds_sound:
  for +n: Nat
  for +nu: Nat
  for +core: MCS.EffectiveCore<n>
  for +cfg: Groups.RelConfig<n, nu>
  for +p: FinLib.At(n)
  for +h: {Groups.group_holds_bool(n, nu, core, cfg, p) == True{} : Bool}
  Groups.GroupHolds(n, nu, core, cfg, p)

# [proof->req~clafer-compile-groups~1]
law group_holds_complete:
  for +n: Nat
  for +nu: Nat
  for +core: MCS.EffectiveCore<n>
  for +cfg: Groups.RelConfig<n, nu>
  for +p: FinLib.At(n)
  for +gh: Groups.GroupHolds(n, nu, core, cfg, p)
  {Groups.group_holds_bool(n, nu, core, cfg, p) == True{} : Bool}

# [proof->req~clafer-constraint-semantic-laws~1]
# [proof->req~clafer-constraint-denotation~1]
law widen_denote_invariant:
  for +nc: Nat
  for +nm: Nat
  for +nu: Nat
  for +b: Constraints.FinBinding<nc, nm, nu>
  for +env: Constraints.Env<nu>
  for +e: Constraints.Expr<nc, nm>
  Logic.And(
    {Constraints.eval(nc, nm, nu, b, env, Constraints.EWidenObj{e}) ==
     Constraints.eval(nc, nm, nu, b, env, e) : Constraints.OptVal(nu)},
    {Constraints.eval(nc, nm, nu, b, env, Constraints.EWidenRel{e}) ==
     Constraints.eval(nc, nm, nu, b, env, e) : Constraints.OptVal(nu)})

# [proof->req~clafer-constraint-semantic-laws~1]
# [proof->req~clafer-constraint-denotation~1]
law empty_universal_true:
  for +nc: Nat
  for +nm: Nat
  for +nu: Nat
  for +b: Constraints.FinBinding<nc, nm, nu>
  for +env: Constraints.Env<nu>
  for +x: Nat
  for +c: FinLib.At(nc)
  for +body: Constraints.Expr<nc, nm>
  {Constraints.eval(nc, nm, nu, b, env, Constraints.EAll{x, Constraints.EEmpty{c}, body}) ==
   Some{Constraints.VBool{True{}}} : Constraints.OptVal(nu)}

# [proof->req~clafer-constraint-semantic-laws~1]
# [proof->req~clafer-constraint-denotation~1]
law nonempty_undefined_universal_none:
  for +nc: Nat
  for +nm: Nat
  for +nu: Nat
  for +b: Constraints.FinBinding<nc, nm, nu>
  for +env: Constraints.Env<nu>
  for +x: Nat
  for +dom: Constraints.Expr<nc, nm>
  for +body: Constraints.Expr<nc, nm>
  for +m: Constraints.Mask(nu)
  for +u: FinLib.At(nu)
  for hdom: {Constraints.eval(nc, nm, nu, b, env, dom) == Some{Constraints.VMask{m}} : Constraints.OptVal(nu)}
  for hm: {FinLib.get(Bool, nu, m, u) == True{} : Bool}
  for hbody: {Constraints.eval(nc, nm, nu, b, Constraints.push_env(nu, env, x, u), body) == None{} : Constraints.OptVal(nu)}
  {Constraints.eval(nc, nm, nu, b, env, Constraints.EAll{x, dom, body}) == None{} : Constraints.OptVal(nu)}

# [proof->req~clafer-integer-extraction~1]
law extract_encoded_singleton:
  for +nu: Nat
  for +tags: FinLib.Vec(Constraints.ObjTag, nu)
  for +u: FinLib.At(nu)
  for +z: IntLib.Integer
  for ht: {FinLib.get(Constraints.ObjTag, nu, tags, u) == Constraints.IntObj{z} : Constraints.ObjTag}
  {Constraints.extract_int(nu, tags, Constraints.singleton_mask(nu, u)) == Some{z} : Constraints.OptInt()}

# [proof->req~clafer-integer-extraction~1]
law extract_empty_none:
  for +nu: Nat
  for +tags: FinLib.Vec(Constraints.ObjTag, nu)
  {Constraints.extract_int(nu, tags, Constraints.empty_mask(nu)) == None{} : Constraints.OptInt()}

# [proof->req~clafer-integer-extraction~1]
law extract_wrong_domain_none:
  for +nu: Nat
  for +tags: FinLib.Vec(Constraints.ObjTag, nu)
  for +u: FinLib.At(nu)
  for +k: Nat
  for ht: {FinLib.get(Constraints.ObjTag, nu, tags, u) == Constraints.StructObj{k} : Constraints.ObjTag}
  {Constraints.extract_int(nu, tags, Constraints.singleton_mask(nu, u)) == None{} : Constraints.OptInt()}

# [proof->req~clafer-version-navigation~1]
law compare_versions_not_less:
  for +nu: Nat
  for +tags: FinLib.Vec(Constraints.ObjTag, nu)
  for +ud: FinLib.At(nu)
  for +ue: FinLib.At(nu)
  for +d: IntLib.Integer
  for +e: IntLib.Integer
  for hd: {FinLib.get(Constraints.ObjTag, nu, tags, ud) == Constraints.IntObj{d} : Constraints.ObjTag}
  for he: {FinLib.get(Constraints.ObjTag, nu, tags, ue) == Constraints.IntObj{e} : Constraints.ObjTag}
  {Constraints.compare_versions(nu, tags,
     Constraints.singleton_mask(nu, ud),
     Constraints.singleton_mask(nu, ue)) ==
   Some{Bool.not(IntLib.int_lt_bool(d, e))} : Maybe<&2, Bool>}

# [proof->req~clafer-compile-groups~1]
# [utest->req~clafer-finite-checker~1]
# [utest->req~clafer-checker-witnesses~1]
law group_overlap_counts_once:
  {Candidate.check_overlap_group() == True{} : Bool}

# [itest->req~clafer-compile-groups~1]
# [itest->req~clafer-integer-extraction~1]
# [itest->req~clafer-finite-checker~1]
law observations:
  {Comparison.main() ==
   [1n, 0n, 0n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 1n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 0n] :
   List<&2, Nat>}
