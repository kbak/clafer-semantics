import Base
import ../../../Common/Int.bend as IntLib
import ./NextDistribution.bend as ND
import ./Candidate.bend as Candidate
import ./Examples.bend as Examples
import ./Comparison.bend as Comparison

# Clafer/Behavioral/NextDistribution semantic laws (#448).

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-reference-atoms~1]
law not_next_sat_eq:
  for +tr: ND.Trace
  for +env: List<&2, Nat>
  for +t: Nat
  for +s: Bool
  for +a: ND.Form
  {ND.eval_sat(ND.FNot{ND.FNext{a}}, tr, env, t, s) ==
   ND.eval_sat(ND.FNext{ND.FNot{a}}, tr, env, t, s) : Bool}

# Covers all 5 binary connectives (&&, ||, =>, <=>, xor) for BOTH source signs
# and arbitrary temporal subformulas under T2 parent death and D3 strict definedness.
# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-reference-atoms~1]
law bin_next_sat_eq:
  for +op: ND.BinOp
  for +tr: ND.Trace
  for +env: List<&2, Nat>
  for +t: Nat
  for +s: Bool
  for +a: ND.Form
  for +b: ND.Form
  {ND.eval_sat(ND.FBin{op, ND.FNext{a}, ND.FNext{b}}, tr, env, t, s) ==
   ND.eval_sat(ND.FNext{ND.FBin{op, a, b}}, tr, env, t, s) : Bool}

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-reference-atoms~1]
law ite_next_sat_eq:
  for +tr: ND.Trace
  for +env: List<&2, Nat>
  for +t: Nat
  for +s: Bool
  for +c: ND.Form
  for +a: ND.Form
  for +b: ND.Form
  {ND.eval_sat(ND.FIte{ND.FNext{c}, ND.FNext{a}, ND.FNext{b}}, tr, env, t, s) ==
   ND.eval_sat(ND.FNext{ND.FIte{c, a, b}}, tr, env, t, s) : Bool}

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-reference-atoms~1]
law or_next_eq_not_imp_next:
  for +tr: ND.Trace
  for +env: List<&2, Nat>
  for +t: Nat
  for +s: Bool
  for +p: ND.Form
  for +a: ND.Form
  {ND.eval_sat(ND.f_or(p, ND.FNext{a}), tr, env, t, s) ==
   ND.eval_sat(ND.f_imp(ND.FNot{p}, ND.FNext{a}), tr, env, t, s) : Bool}

# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-past-formulas~1]
law denote_polarity_cover:
  for +f: ND.Form
  for +tr: ND.Trace
  for +env: List<&2, Nat>
  for +t: Nat
  {Bool.or(ND.eval_denote(f, tr, env, t, True{}),
     ND.eval_denote(f, tr, env, t, False{})) == True{} : Bool}

# Mutation-sensitive universal soundness laws over `Candidate.extract_common_next`:
# mutating `Candidate.extract_common_next` to pull `X` across `FLetDom` fails here!
# [proof->req~behavioral-reference-atoms~1]
law extract_common_next_def_sound:
  for +f: ND.Form
  for +inner: ND.Form
  for +tr: ND.Trace
  for +env: List<&2, Nat>
  for +t: Nat
  for +h: {Candidate.extract_common_next(f) == Some{inner} : Maybe<&2, ND.Form>}
  {ND.eval_def(f, tr, env, t) == ND.eval_def(ND.FNext{inner}, tr, env, t) : Bool}

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
law extract_common_next_denote_sound:
  for +f: ND.Form
  for +inner: ND.Form
  for +tr: ND.Trace
  for +env: List<&2, Nat>
  for +t: Nat
  for +s: Bool
  for +h: {Candidate.extract_common_next(f) == Some{inner} : Maybe<&2, ND.Form>}
  {ND.eval_denote(f, tr, env, t, s) == ND.eval_denote(ND.FNext{inner}, tr, env, t, s) : Bool}

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-reference-atoms~1]
law extract_common_next_sound:
  for +f: ND.Form
  for +inner: ND.Form
  for +tr: ND.Trace
  for +env: List<&2, Nat>
  for +t: Nat
  for +s: Bool
  for +h: {Candidate.extract_common_next(f) == Some{inner} : Maybe<&2, ND.Form>}
  {ND.eval_sat(f, tr, env, t, s) == ND.eval_sat(ND.FNext{inner}, tr, env, t, s) : Bool}

# Iterated `extract_next_depth_aux` soundness for nested `X` (e.g. `X (X a) => X (X b)`).
# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-reference-atoms~1]
law extract_next_depth_sound:
  for +fuel: Nat
  for +f: ND.Form
  for +tr: ND.Trace
  for +env: List<&2, Nat>
  for +t: Nat
  for +s: Bool
  {ND.eval_sat(f, tr, env, t, s) ==
   ND.eval_sat(Candidate.rebuild_extracted(fuel, f), tr, env, t, s) : Bool}

# Concrete mutable `let` and quantifier counterexample laws.
# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-environments~1]
law mutable_let_breaks_next_pull:
  {Bool.and(
     ND.eval_sat(Examples.form_let_next_eq6(), Examples.mutable_let_trace(), Nil{}, 0n, True{}),
     Bool.not(ND.eval_sat(Examples.form_next_let_eq6(), Examples.mutable_let_trace(), Nil{}, 0n, True{}))) ==
   True{} : Bool}

# [proof->req~behavioral-formula-denotation~1]
law mutable_quant_breaks_next_pull:
  {Bool.and(
     Bool.not(ND.eval_sat(Examples.form_all_next_false(), Examples.parent_death_trace(), Nil{}, 0n, True{})),
     ND.eval_sat(Examples.form_next_all_false(), Examples.parent_death_trace(), Nil{}, 0n, True{})) ==
   True{} : Bool}

# Frame-constant always-defined `let` lifting across `X` and `G` (both signs,
# including T2 parent death and strict D3 definedness).
# [proof->req~behavioral-environments~1]
# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-reference-atoms~1]
law frame_const_let_next_sat_eq:
  for +tr: ND.Trace
  for +env: List<&2, Nat>
  for +t: Nat
  for +s: Bool
  for +v: Nat
  for +a: ND.Form
  for +ht: {ND.step_let_val(ND.step_at(tr, t)) == Some{v} : Maybe<&2, Nat>}
  for +ht1: {ND.step_let_val(ND.step_at(tr, 1n+t)) == Some{v} : Maybe<&2, Nat>}
  {ND.eval_sat(ND.FLetDom{ND.FNext{a}}, tr, env, t, s) ==
   ND.eval_sat(ND.FNext{ND.FLetDom{a}}, tr, env, t, s) : Bool}

# [proof->req~behavioral-environments~1]
# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-reference-atoms~1]
law frame_const_let_always_sat_eq:
  for +tr: ND.Trace
  for +env: List<&2, Nat>
  for +t: Nat
  for +s: Bool
  for +v: Nat
  for +a: ND.Form
  for +h0: {ND.step_let_val(ND.step_at(tr, t)) == Some{v} : Maybe<&2, Nat>}
  for +h1: {ND.step_let_val(ND.step_at(tr, 1n+t)) == Some{v} : Maybe<&2, Nat>}
  for +h2: {ND.step_let_val(ND.step_at(tr, 2n+t)) == Some{v} : Maybe<&2, Nat>}
  for +h3: {ND.step_let_val(ND.step_at(tr, 3n+t)) == Some{v} : Maybe<&2, Nat>}
  {ND.eval_sat(ND.FLetDom{ND.FAlways{a}}, tr, env, t, s) ==
   ND.eval_sat(ND.FAlways{ND.FLetDom{a}}, tr, env, t, s) : Bool}

# Occurrence-bag (`occurrencesOf`) preservation & shadowing hygiene laws.
# [proof->req~behavioral-environments~1]
# [proof->req~behavioral-integer-aggregates~1]
law let_occ_preserves_bag_sum:
  for +env: ND.OccEnv
  for +x: Nat
  for +val: List<&2, IntLib.Integer>
  for +bag: List<&2, IntLib.Integer>
  {ND.oenv_query_sum(ND.oenv_bind(env, x, ND.OccBind{val, Some{bag}}), x) ==
   Some{ND.bag_sum(bag)} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-environments~1]
# [proof->req~behavioral-integer-aggregates~1]
law let_occ_bag_drop_breaks_sum:
  {Bool.and(
     IntLib.maybe_int_eq(
       ND.oenv_query_sum(ND.oenv_bind(ND.oenv_empty(), 0n, Examples.occ_bind_one_plus_one()), 0n),
       Some{IntLib.of_nat(2n)}),
     IntLib.maybe_int_eq(
       ND.oenv_query_sum(ND.oenv_bind_drop_occ(ND.oenv_empty(), 0n, Examples.occ_bind_one_plus_one()), 0n),
       Some{IntLib.of_nat(1n)})) == True{} : Bool}

# [proof->req~behavioral-environments~1]
# [proof->req~behavioral-integer-aggregates~1]
law let_occ_shadow_clears_outer:
  for +env: ND.OccEnv
  for +x: Nat
  for +outer_b: ND.OccBinding
  for +inner_val: List<&2, IntLib.Integer>
  {ND.oenv_query_sum(
     ND.oenv_bind(ND.oenv_bind(env, x, outer_b), x, ND.OccBind{inner_val, None{}}),
     x) ==
   Some{ND.dedup_sum(inner_val)} : Maybe<&2, IntLib.Integer>}

# [proof->req~behavioral-environments~1]
# [proof->req~behavioral-integer-aggregates~1]
law let_occ_shadow_leak_breaks_sum:
  {Bool.and(
     IntLib.maybe_int_eq(
       ND.oenv_query_sum(
         ND.oenv_bind(
           ND.oenv_bind(ND.oenv_empty(), 0n, Examples.occ_bind_one_plus_one()),
           0n, Examples.occ_bind_five()),
         0n),
       Some{IntLib.of_nat(5n)}),
     IntLib.maybe_int_eq(
       ND.oenv_query_sum(
         ND.oenv_bind_leak_occ(
           ND.oenv_bind(ND.oenv_empty(), 0n, Examples.occ_bind_one_plus_one()),
           0n, [IntLib.of_nat(5n)]),
         0n),
       Some{IntLib.of_nat(2n)})) == True{} : Bool}

# [utest->req~behavioral-formula-denotation~1]
# [utest->req~behavioral-signed-normalization~1]
# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-past-formulas~1]
# [utest->req~behavioral-environments~1]
# [utest->req~behavioral-integer-aggregates~1]
law observations:
  {Comparison.main() ==
   [1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 1n, 1n, 1n, 1n, 1n, 1n, 1n] : List<&2, Nat>}
