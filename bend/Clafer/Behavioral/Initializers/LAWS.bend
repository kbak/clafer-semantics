import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/Syntax.bend as Syntax
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ../Patterns/Modifiers.bend as Modifiers
import ./Transport.bend as Transport
import ./Bounds.bend as Bounds
import ./Classification.bend as Classification
import ./Lowering.bend as Lowering
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# V2-10 Clafer/Behavioral/Initializers semantic laws
# (22 laws matching bend/check.py::BEHAVIORAL_INITIALIZERS_SPEC.laws).

# [proof->req~behavioral-environments~1]
law transport_restore_move:
  for +nu: Nat
  for +depth: Nat
  for +env: Environment.Env<nu, depth>
  for +x: FinLib.At(nu)
  {Transport.restore_frame(nu, depth, Transport.move_frame(nu, depth, env, x)) == env :
   Environment.Env<nu, depth>}

# [proof->req~behavioral-environments~1]
law transport_restore_push:
  for +nu: Nat
  for +depth: Nat
  for +f: Transport.Frame<nu, depth>
  for +s: FinLib.Vec(Bool, nu)
  {Transport.restore_frame(nu, 1n+depth, Transport.push_frame(nu, depth, f, s)) ==
   Environment.push_env(nu, depth, Transport.restore_frame(nu, depth, f), s) :
   Environment.Env<nu, 1n+depth>}

# [proof->req~behavioral-reference-atoms~1]
law transport_choose_defined_iff:
  for -A: Data
  for +c: Maybe<&2, Bool>
  for +yes: Maybe<&2, A>
  for +no: Maybe<&2, A>
  {Transport.is_some(A, Transport.choose_opt(A, c, yes, no)) ==
   Bool.and(Transport.is_some(Bool, c),
     Bool.and(Transport.is_some(A, yes), Transport.is_some(A, no))) : Bool}

# [proof->req~behavioral-environments~1]
# [proof->req~behavioral-initializer-contract~1]
law transport_attach_parent_root:
  for +nc: Nat
  for +nu: Nat
  for +depth: Nat
  for +ids: Trace.Identities<nc, nu>
  for +caps: FinLib.Vec(FinLib.Vec(Bool, nu), depth)
  for +x: FinLib.At(nu)
  for +p: FinLib.At(nu)
  for +hpar: {FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(nc, nu, ids), x) ==
              Some{p} : Maybe<&2, FinLib.At(nu)>}
  Logic.And(
    {Transport.attach_env(nc, nu, depth, ids, Transport.ORoot{}, caps, x) ==
     Some{Environment.Env{Trace.ids_root(nc, nu, ids), caps}} :
     Maybe<&2, Environment.Env<nu, depth>>},
    Logic.And(
      {Transport.attach_env(nc, nu, depth, ids, Transport.OParent{}, caps, x) ==
       Some{Environment.Env{p, caps}} :
       Maybe<&2, Environment.Env<nu, depth>>},
      Logic.And(
        {Transport.attach_frame(nc, nu, depth, ids, Transport.ORoot{}, caps, x) ==
         Some{Transport.move_frame(nu, depth, Environment.Env{Trace.ids_root(nc, nu, ids), caps}, x)} :
         Maybe<&2, Transport.Frame<nu, depth>>},
        {Transport.attach_frame(nc, nu, depth, ids, Transport.OParent{}, caps, x) ==
         Some{Transport.move_frame(nu, depth, Environment.Env{p, caps}, x)} :
         Maybe<&2, Transport.Frame<nu, depth>>})))

# [proof->req~behavioral-structural-compatibility~1]
law legacy_default_rejected:
  for +nu: Nat
  for +heads: FinLib.Vec(Bool, nu)
  for +targets: FinLib.Vec(Bool, nu)
  Logic.And(
    {Bounds.legacy_elaborate(Bounds.LegacyDefault{}) == None{} : Maybe<&2, Bool>},
    Logic.And(
      {Bounds.legacy_strict_bool(nu, Bounds.vec_false(nu), Bounds.vec_false(nu), None{}) ==
       False{} : Bool},
      {Bounds.legacy_strict_bool(nu, heads, targets, None{}) == False{} : Bool}))

# [proof->req~behavioral-reference-atoms~1]
law guarded_empty_and_undefined:
  for +nu: Nat
  for +heads: FinLib.Vec(Bool, nu)
  for +targets: FinLib.Vec(Bool, nu)
  for +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>
  Logic.And(
    {Bounds.guarded_bool(nu, Bounds.vec_false(nu), targets, rhs) == True{} : Bool},
    {Bounds.guarded_bool(nu, heads, targets, None{}) == Bounds.is_empty_mask(nu, heads) : Bool})

# [proof->req~behavioral-reference-atoms~1]
law guarded_empty_rhs_rejected:
  for +nu: Nat
  for +heads: FinLib.Vec(Bool, nu)
  for +targets: FinLib.Vec(Bool, nu)
  for +hh: {Bounds.is_empty_mask(nu, heads) == False{} : Bool}
  for +ht: {Bounds.is_empty_mask(nu, targets) == False{} : Bool}
  {Bounds.guarded_bool(nu, heads, targets, Some{Bounds.vec_false(nu)}) == False{} : Bool}

# [proof->req~behavioral-initializer-birth-test~1]
law birth_iff_not_previous:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +H: Lifetime.Sig(last)
  for +t: Nat
  for +henc: {Bounds.guard_encloses_pred(last, loop, P, H, t) == True{} : Bool}
  {Bounds.past_birth_test(last, loop, P, H, t) == Bounds.starts_sig_at(last, loop, H, t) : Bool}

# [proof->req~behavioral-initializer-birth-test~1]
law past_enclosing_guard_agrees:
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +P: Lifetime.Sig(last)
  for +Q: Lifetime.Sig(last)
  for +H: Lifetime.Sig(last)
  for +t: Nat
  for +hp: {Bounds.guard_encloses_pred(last, loop, P, H, t) == True{} : Bool}
  for +hq: {Bounds.guard_encloses_pred(last, loop, Q, H, t) == True{} : Bool}
  {Bounds.past_birth_test(last, loop, P, H, t) ==
   Bounds.past_birth_test(last, loop, Q, H, t) : Bool}

# [proof->req~behavioral-initializer-contract~1]
law scalar_sound:
  for +nu: Nat
  for +leaf_scalar: List<&2, Bool>
  for +leaves: List<&2, Maybe<&2, FinLib.Vec(Bool, nu)>>
  for +conds: List<&2, Maybe<&2, Bool>>
  for +e: Bounds.SetExpr
  for +m: FinLib.Vec(Bool, nu)
  for +hs: {Bounds.leaves_sound(nu, leaf_scalar, leaves) == True{} : Bool}
  for +he: {Bounds.scalar_expr(leaf_scalar, e) == True{} : Bool}
  for +hv: {Bounds.eval_set_expr(nu, leaves, conds, e) == Some{m} :
            Maybe<&2, FinLib.Vec(Bool, nu)>}
  {Bounds.card_le_one(nu, m) == True{} : Bool}

# [proof->req~behavioral-initializer-contract~1]
law aggregate_iff_singletons_scalar:
  for +nu: Nat
  for +heads: FinLib.Vec(Bool, nu)
  for +head_tgt: FinLib.Vec(FinLib.At(nu), nu)
  for +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>
  for +hscalar: {Bounds.maybe_card_le_one(nu, rhs) == True{} : Bool}
  {Bounds.guarded_bool(nu, heads, Bounds.targets_of_heads(nu, heads, head_tgt), rhs) ==
   Bounds.singletons_bool(nu, heads, head_tgt, rhs) : Bool}

# [proof->req~behavioral-initializer-contract~1]
law aggregate_iff_singletons_head_bound:
  for +nu: Nat
  for +heads: FinLib.Vec(Bool, nu)
  for +head_tgt: FinLib.Vec(FinLib.At(nu), nu)
  for +rhs: Maybe<&2, FinLib.Vec(Bool, nu)>
  for +hcard: {Bounds.card_le_one(nu, heads) == True{} : Bool}
  {Bounds.guarded_bool(nu, heads, Bounds.targets_of_heads(nu, heads, head_tgt), rhs) ==
   Bounds.singletons_bool(nu, heads, head_tgt, rhs) : Bool}

# [proof->req~behavioral-initializer-contract~1]
law choose_preserves_scalar:
  for +nu: Nat
  for +c: Maybe<&2, Bool>
  for +yes: Maybe<&2, FinLib.Vec(Bool, nu)>
  for +no: Maybe<&2, FinLib.Vec(Bool, nu)>
  for +m: FinLib.Vec(Bool, nu)
  for +hy: {Bounds.maybe_card_le_one(nu, yes) == True{} : Bool}
  for +hn: {Bounds.maybe_card_le_one(nu, no) == True{} : Bool}
  for +hch: {Transport.choose_opt(FinLib.Vec(Bool, nu), c, yes, no) == Some{m} :
             Maybe<&2, FinLib.Vec(Bool, nu)>}
  {Bounds.card_le_one(nu, m) == True{} : Bool}

# [proof->req~behavioral-initializer-contract~1]
law classification_ordinary_default_single:
  for +g: Syntax.GroupCard
  {Classification.classify(Classification.DeclMeta{False{}, True{}, None{}, g}, False{}, None{}) ==
   Classification.COk{Classification.CInstBirth{}} :
   Classification.ClassOutcome<Classification.Clock>}

# [proof->req~initializer-clock-selection~1]
law classification_explicit_bound_independent:
  for +is_abs: Bool
  for +parented: Bool
  for +g: Syntax.GroupCard
  for +a: Maybe<&2, NatLib.Range>
  for +b: Maybe<&2, NatLib.Range>
  for +scalar_rhs: Bool
  for +ch: Classification.ClockChoice
  for ha: {Classification.valid_range_opt(a) == True{} : Bool}
  for hb: {Classification.valid_range_opt(b) == True{} : Bool}
  {Classification.classify(Classification.DeclMeta{is_abs, parented, a, g}, scalar_rhs, Some{ch}) ==
   Classification.classify(Classification.DeclMeta{is_abs, parented, b, g}, scalar_rhs, Some{ch}) :
   Classification.ClassOutcome<Classification.Clock>}

# [proof->req~initializer-clock-selection~1]
law classification_explicit_collection_and_constant:
  for +d: Nat
  for +meta: Classification.DeclMeta
  for +scalar_rhs: Bool
  for +rhs_id: Nat
  for +ch1: Maybe<&2, Classification.ClockChoice>
  for +ch2: Maybe<&2, Classification.ClockChoice>
  for hv: {Classification.valid_range_opt(Classification.meta_authored(meta)) == True{} : Bool}
  Logic.And(
    {Classification.classify(meta, scalar_rhs, Some{Classification.SelColl{}}) ==
     Classification.COk{Classification.collection_clock(Classification.meta_parented(meta))} :
     Classification.ClassOutcome<Classification.Clock>},
    {Classification.elaborate(d, Classification.FormConst{}, meta, scalar_rhs, rhs_id, ch1) ==
     Classification.elaborate(d, Classification.FormConst{}, meta, scalar_rhs, rhs_id, ch2) :
     Classification.ClassOutcome<Classification.Obligation>})

# [proof->req~behavioral-initializer-contract~1]
law bundle_append_iff:
  for +nu: Nat
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +view: Lowering.FinView<nu, last>
  for +xs: List<&2, Classification.Obligation>
  for +ys: List<&2, Classification.Obligation>
  {Lowering.check_bundle(nu, last, loop, view, Lowering.list_append(xs, ys)) ==
   Bool.and(Lowering.check_bundle(nu, last, loop, view, xs),
     Lowering.check_bundle(nu, last, loop, view, ys)) : Bool}

# [proof->req~behavioral-snapshot-bridge~1]
# [proof->req~behavioral-structural-compatibility~1]
# [proof->req~initializer-clock-selection~1]
law constant_trace_compatibility:
  for +nu: Nat
  for +view: Lowering.FinView<nu, 0n>
  for +o: Classification.Obligation
  {Lowering.check_obligation(nu, 0n, FinLib.ZeroIndex{}, view, o) ==
   Lowering.check_static_view(nu, view, o) : Bool}

# [proof->req~behavioral-modifiers~1]
law finalref_births_iff_every:
  for +nu: Nat
  for +last: Nat
  for +loop: FinLib.At(1n+last)
  for +H: Lifetime.Sig(last)
  for +val: FinLib.Vec(FinLib.At(nu), 1n+last)
  for +rhs: FinLib.Vec(Maybe<&2, FinLib.At(nu)>, 1n+last)
  for +t: Nat
  for +hval: {Bounds.finalref_stable_upto(nu, last, loop, H, val, t) == True{} : Bool}
  for +hrhs: {Bounds.rhs_stable_upto(nu, last, loop, H, rhs, t) == True{} : Bool}
  {Bounds.all_births_eq_upto(nu, last, loop, H, val, rhs, t) ==
   Bounds.every_live_eq_upto(nu, last, loop, H, val, rhs, t) : Bool}

# [proof->req~behavioral-past-formulas~1]
# [proof->req~behavioral-modifiers~1]
law anchor_and_modifier_lowering_free:
  for +f: Formula.SourceFormula
  for +m: Modifiers.Modifier
  for +heads_dom: Nat
  for +ref_dom: Nat
  for +targets_dom: Nat
  Logic.And(
    {Lowering.anchor_free_source(Lowering.expand_anchors(f)) == True{} : Bool},
    Logic.And(
      {Lowering.anchor_free_source(Lowering.lower_modifier_source(m, heads_dom, ref_dom, targets_dom)) ==
       True{} : Bool},
      {Lowering.core_anchor_free(Lowering.lower_modifier_core(m, heads_dom, ref_dom, targets_dom)) ==
       True{} : Bool}))

# [proof->req~initializer-clock-selection~1]
# [utest->req~initializer-clock-selection~1]
law explicit_clock_overrides_shorthand:
  {Bool.and(Candidate.check_bounded_explicit_collection(),
     Bool.and(Candidate.check_bounded_explicit_instance(),
       Bool.not(Candidate.check_constant_bag_explicit_instance()))) == True{} : Bool}

# [itest->req~behavioral-structural-compatibility~1]
# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [utest->req~behavioral-initializer-contract~1]
# [utest->req~initializer-clock-selection~1]
# [utest->req~behavioral-initializer-birth-test~1]
# [utest->req~behavioral-past-formulas~1]
# [utest->req~behavioral-modifiers~1]
# [utest->req~behavioral-environments~1]
# [utest->req~behavioral-formula-denotation~1]
# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-snapshot-bridge~1]
# [utest->req~behavioral-qualification~1]
law observations:
  {Comparison.main() ==
   [1n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 1n, 0n, 0n, 1n, 1n, 1n, 1n, 0n, 0n, 1n, 0n] :
   List<&2, Nat>}
