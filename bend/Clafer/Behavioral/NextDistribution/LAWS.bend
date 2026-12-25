import Base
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

# [utest->req~behavioral-formula-denotation~1]
# [utest->req~behavioral-signed-normalization~1]
# [utest->req~behavioral-reference-atoms~1]
# [utest->req~behavioral-past-formulas~1]
law observations:
  {Comparison.main() ==
   [1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 1n, 1n, 1n, 1n] : List<&2, Nat>}
