module

public import Clafer.Behavioral.NextDistribution
public import Clafer.Behavioral.LetCaptureExamples

/-!
# Witnesses and negative boundaries for general `X`-distribution (`extractCommonNext`)

All trace witnesses use the independently admitted, structurally valid `cycling`
trace from `Examples` (parent `1` of context `3` is live at `0, 1, 3, 4` and
absent at `2`; root `0` is always live; `extent 2` is `{3, 4}` at `0` and `∅`
at `1`; `targets` of head `3` is `{6}` at `3` and `{5}` at `4`).

Covers:
1. Mutable `let` domain changing from `t` to `t + 1` (`letSet d (X a) ≠ X (letSet d a)`)
   and strict D3 definedness gap for `let` under parent death.
2. Mutable quantifier domain (`all` and `some`) changing from `t` to `t + 1`.
3. Non-`X` future formula mixed with `X` (`F a || X b ≠ X (F a || b)`).
4. Concrete nested-temporal witness `X (G p) => X (G q) ↔ X (G p => G q)` under
   parent survival, parent death at `t + 1`, and partial undefinedness.
5. Iterated depth-2 extraction (`X (X (G p)) => X (X (F q))` ↔ `X^2 (G p => F q)`)
   including cancellation at an intermediate gap (`t + 2`).
6. `iff`, `xor`, and `ite` of `X` subformulas across both source signs (`true`
   and `false`), contrasting `Formula.denote` against `Formula.raw` (`one`
   counting barrier) and constant `.truth` under negative polarity.
7. Past-disjunct factoring (`p || X a ↔ !p => X a`) and `initially` `+`/`-`
   overlap vs. `IsClassicalPast` disjointness inside `ite`.
8. Frame-constant always-defined `letSet` lifting across `X` and `G` (surviving
   and dying parent, both source signs), contrasting with mutable/partial `let`.
9. Occurrence-bag (`occurrencesOf`) preservation under frame-constant `letOcc`
   lifting vs. dropped-occurrences (`1 ++ 1`: `sum = 2` vs `1`; `2 ++ 2`:
   `product = 4` vs `2`) and leaked-shadowing (`let s = (1 ++ 1)` shadowed by
   `let s = 5` or `all s : {5}`: hygienic `5` vs leaked `2`).
-/

@[expose] public section
namespace Clafer.Behavioral.NextDistributionExamples
open Examples FormulaExamples LetCaptureExamples

private theorem parent_source_alive_1 : cycling.ParentPresent 3 1 := by
  simp [Trace.ParentPresent, cycling, pool, phaseLive]

private theorem parent_source_gone_2 : ¬ cycling.ParentPresent 3 2 := by
  simp [Trace.ParentPresent, cycling, pool, phaseLive]

private theorem parent_machine_alive (t : Nat) : cycling.ParentPresent 1 t :=
  Or.inr ⟨0, rfl, cycling_valid.root_live t⟩

private theorem machine_not_starts_1 : ¬ cycling.Starts 1 1 := by
  rintro ⟨_, h0 | ⟨k, hk, hlive⟩⟩
  · omega
  · have : k = 0 := by omega
    subst k
    exact hlive (by simp [cycling, phaseLive])

/-! ## 1. Mutable `let` domain and strict D3 definedness boundaries -/

-- [utest->req~behavioral-formula-denotation~1]
-- [utest->req~behavioral-environments~1]
/-- Mutable `let` domain changing from `t = 3` (`{6}`) to `t = 4` (`{5}`):
pulling `X` outside `letSet` breaks satisfaction even on a surviving parent,
and `extractCommonNext` rejects it (`none`). -/
theorem letSet_next_mutable_domain_ne :
    cycling.Admissible model ∧
    Formula.extractCommonNext (Formula.letSet targets (.next sameOld)) = none ∧
    (Formula.letSet targets (.next sameOld)).Satisfies cycling (.ofTotal sets) true oldTarget 3 ∧
    ¬ (Formula.next (.letSet targets sameOld)).Satisfies cycling (.ofTotal sets) true oldTarget 3 := by
  refine ⟨target_capture_distinguishes.1,
    by rw [Formula.extractCommonNext_eq]; rfl, ?_, ?_⟩
  · exact (Formula.total_agrees cycling sets _ true oldTarget 3).mpr target_capture_distinguishes.2.1
  · intro h
    exact target_capture_distinguishes.2.2
      ((Formula.total_agrees cycling sets _ true oldTarget 3).mp h)

/-- Partial observation whose domain is missing (`none`) at `t = 1`. -/
def missingDomAt1 : PartialObservation (fun _ => Unit) (fun _ => Unit) (Fin 8) where
  atom _ _ _ := some True
  domain _ _ t := if t = 1 then none else some {5}

-- [utest->req~behavioral-reference-atoms~1]
-- [utest->req~behavioral-formula-denotation~1]
/-- Strict D3 definedness boundary for `letSet` under parent death (`t = 1 → 2`):
`letSet d (X true)` demands `d` be defined at `t = 1` (so fails `Satisfies` in
both signs), whereas `X (letSet d true)` is cancelled at `t = 2` (so satisfies
both signs). -/
theorem letSet_next_partial_defined_boundary :
    ¬ (Formula.letSet () (.next (.truth : F 1))).Defined cycling missingDomAt1 source 1 ∧
    ¬ (Formula.letSet () (.next (.truth : F 1))).Satisfies cycling missingDomAt1 true source 1 ∧
    ¬ (Formula.letSet () (.next (.truth : F 1))).Satisfies cycling missingDomAt1 false source 1 ∧
    (Formula.next (.letSet () (.truth : F 1))).Satisfies cycling missingDomAt1 true source 1 ∧
    (Formula.next (.letSet () (.truth : F 1))).Satisfies cycling missingDomAt1 false source 1 := by
  have hndef : ¬ (Formula.letSet () (.next (.truth : F 1))).Defined cycling missingDomAt1 source 1 := by
    simp [Formula.Defined, missingDomAt1]
  have ⟨hnt, hnf⟩ := Formula.undefined_neither cycling missingDomAt1 _ source 1 hndef
  refine ⟨hndef, hnt, hnf, ?_, ?_⟩
  · exact ⟨fun hp => absurd hp parent_source_gone_2, fun hp => absurd hp parent_source_gone_2⟩
  · exact ⟨fun hp => absurd hp parent_source_gone_2, fun hp => absurd hp parent_source_gone_2⟩

/-! ## 2. Mutable quantifier domain (`all` and `some`) boundaries -/

private theorem extent2_at_0 :
    (SetExpr.extent 2 : SetExpr (Fin 4) 0).eval model cycling source 0 = {3, 4} :=
  changing_set_and_rebirth.1

private theorem extent2_at_1 :
    (SetExpr.extent 2 : SetExpr (Fin 4) 0).eval model cycling source 1 = ∅ :=
  changing_set_and_rebirth.2.1

-- [utest->req~behavioral-formula-denotation~1]
/-- Mutable quantifier domain (`extent 2` is `{3, 4}` at `t = 0` and `∅` at
`t = 1`, while parent `1` survives at `t = 1`):
`all x : extent 2 | X (!true)` is false while `X (all x : extent 2 | !true)` is
vacuously true; dually `some x : extent 2 | X true` is true while
`X (some x : extent 2 | true)` is false. `extractCommonNext` rejects both. -/
theorem quant_next_mutable_domain_ne :
    Formula.extractCommonNext
        (Formula.quant .all (.extent 2) (.next (.not .truth) : SF 1)) = none ∧
    Formula.extractCommonNext
        (Formula.quant .some (.extent 2) (.next .truth : SF 1)) = none ∧
    ¬ (Formula.quant .all (.extent 2) (.next (.not .truth) : SF 1)).Satisfies
        cycling (.ofTotal sets) true source 0 ∧
    (Formula.next (.quant .all (.extent 2) (.not .truth : SF 1))).Satisfies
        cycling (.ofTotal sets) true source 0 ∧
    (Formula.quant .some (.extent 2) (.next .truth : SF 1)).Satisfies
        cycling (.ofTotal sets) true source 0 ∧
    ¬ (Formula.next (.quant .some (.extent 2) (.truth : SF 1))).Satisfies
        cycling (.ofTotal sets) true source 0 := by
  refine ⟨by rw [Formula.extractCommonNext_eq]; rfl,
    by rw [Formula.extractCommonNext_eq]; rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    have hd := (Formula.total_agrees cycling sets _ true source 0).mp h
    have hmem : (3 : Fin 8) ∈ sets.domain (.extent 2) source 0 := by
      change (3 : Fin 8) ∈ (SetExpr.extent 2).eval model cycling source 0
      rw [extent2_at_0]
      simp
    exact hd 3 hmem parent_source_alive_1 trivial
  · refine (Formula.total_agrees cycling sets _ true source 0).mpr ?_
    intro _ x hx
    change x ∈ (SetExpr.extent 2).eval model cycling source 1 at hx
    rw [extent2_at_1] at hx
    exact False.elim hx
  · refine (Formula.total_agrees cycling sets _ true source 0).mpr ?_
    refine ⟨3, ?_, fun _ => trivial⟩
    change (3 : Fin 8) ∈ (SetExpr.extent 2).eval model cycling source 0
    rw [extent2_at_0]
    simp
  · intro h
    have hd := (Formula.total_agrees cycling sets _ true source 0).mp h
    obtain ⟨x, hx, _⟩ := hd parent_source_alive_1
    change x ∈ (SetExpr.extent 2).eval model cycling source 1 at hx
    rw [extent2_at_1] at hx
    exact False.elim hx

/-! ## 3. Non-`X` future formula mixed with `X` (`F a || X b ≠ X (F a || b)`) -/

abbrev TwoAtom (_ : Nat) := Bool
abbrev TwoF (n : Nat) := Formula TwoAtom (fun _ => Unit) n

def atZeroAndNever : Observation TwoAtom (fun _ => Unit) (Fin 8) where
  atom a _ t := if a then t = 0 else False
  domain _ _ _ := {5}

-- [utest->req~behavioral-formula-denotation~1]
/-- Non-`X` future formula mixed with `X`: when `p` holds only at `t = 0` and
`q` is always false under a permanent parent, `F p || X q` holds at `t = 0`
while `X (F p || q)` fails, and `extractCommonNext` returns `none`. -/
theorem eventually_or_next_ne :
    Formula.extractCommonNext
        (Formula.or (.eventually (.atom true)) (.next (.atom false)) : TwoF 0) = none ∧
    (Formula.or (.eventually (.atom true)) (.next (.atom false)) : TwoF 0).Satisfies
        cycling (.ofTotal atZeroAndNever) true machine 0 ∧
    ¬ (Formula.next (.or (.eventually (.atom true)) (.atom false)) : TwoF 0).Satisfies
        cycling (.ofTotal atZeroAndNever) true machine 0 := by
  refine ⟨by rw [Formula.extractCommonNext_eq]; simp only [Formula.extractCommonNextStep]; rw [Formula.extractCommonNext_eq]; rfl, ?_, ?_⟩
  · refine (Formula.total_agrees cycling atZeroAndNever _ true machine 0).mpr ?_
    exact Or.inl (Or.inr ⟨0, le_rfl, fun _ _ _ => parent_machine_alive _, rfl⟩)
  · intro h
    have hd := (Formula.total_agrees cycling atZeroAndNever _ true machine 0).mp h
    rcases hd (parent_machine_alive 1) with (⟨j, _, hn⟩ | ⟨j, hj, _, heq⟩) | hq
    · exact hn (parent_machine_alive j)
    · change j = 0 at heq
      omega
    · exact hq

/-! ## 4. Concrete nested-temporal witness: `X (G p) => X (G q)` ↔ `X (G p => G q)` -/

/-- Total observation: `p` (`true`) always holds; `q` (`false`) holds iff `t < 2`. -/
def alwaysP_qBefore2 : Observation TwoAtom (fun _ => Unit) (Fin 8) where
  atom a _ t := if a then True else t < 2
  domain _ _ _ := {5}

/-- Partial observation: `p` (`true`) is `some (t = 0)` (false at `t = 1`);
`q` (`false`) is `none` at `t = 2` and `some True` elsewhere. -/
def partialQMissingAt2 : PartialObservation TwoAtom (fun _ => Unit) (Fin 8) where
  atom a _ t := if a then some (t = 0) else if t = 2 then none else some True
  domain _ _ _ := some {5}

def nextAlwaysImp : TwoF 0 :=
  .implies (.next (.always (.atom true))) (.next (.always (.atom false)))

def nextOfAlwaysImp : TwoF 0 :=
  .next (.implies (.always (.atom true)) (.always (.atom false)))

-- [utest->req~behavioral-formula-denotation~1]
-- [utest->req~behavioral-signed-normalization~1]
-- [utest->req~behavioral-reference-atoms~1]
/-- Concrete nested-temporal witness for `X (G p) => X (G q)` ↔ `X (G p => G q)`
across all three regimes:
1. Parent survival (`machine`, `t = 0`): both are defined, fail `+`, satisfy `-`.
2. Parent death at `t + 1` (`source`, `t = 1`, even with `q` undefined at `t = 2`):
   both are defined and satisfy BOTH `+` and `-`.
3. Partial undefinedness on surviving parent (`machine`, `t = 0`, `q = none` at
   `t = 2` even though `p` is false at `t = 1`): both fail `Defined` and fail
   both `+` and `-` satisfaction. -/
theorem nested_temporal_next_always_implies :
    Formula.extractCommonNext nextAlwaysImp =
        some (.implies (.always (.atom true)) (.always (.atom false))) ∧
    -- (1) Parent survival: both fail positive, both satisfy negative
    (¬ nextAlwaysImp.Satisfies cycling (.ofTotal alwaysP_qBefore2) true machine 0 ∧
     ¬ nextOfAlwaysImp.Satisfies cycling (.ofTotal alwaysP_qBefore2) true machine 0 ∧
     nextAlwaysImp.Satisfies cycling (.ofTotal alwaysP_qBefore2) false machine 0 ∧
     nextOfAlwaysImp.Satisfies cycling (.ofTotal alwaysP_qBefore2) false machine 0) ∧
    -- (2) Parent death at t + 1 (even with missing atom at t = 2): both satisfy BOTH signs
    (nextAlwaysImp.Satisfies cycling partialQMissingAt2 true source 1 ∧
     nextOfAlwaysImp.Satisfies cycling partialQMissingAt2 true source 1 ∧
     nextAlwaysImp.Satisfies cycling partialQMissingAt2 false source 1 ∧
     nextOfAlwaysImp.Satisfies cycling partialQMissingAt2 false source 1) ∧
    -- (3) Partial undefinedness on surviving parent: both fail Defined & both signs
    (¬ nextAlwaysImp.Defined cycling partialQMissingAt2 machine 0 ∧
     ¬ nextOfAlwaysImp.Defined cycling partialQMissingAt2 machine 0 ∧
     ¬ nextAlwaysImp.Satisfies cycling partialQMissingAt2 true machine 0 ∧
     ¬ nextOfAlwaysImp.Satisfies cycling partialQMissingAt2 true machine 0 ∧
     ¬ nextAlwaysImp.Satisfies cycling partialQMissingAt2 false machine 0 ∧
     ¬ nextOfAlwaysImp.Satisfies cycling partialQMissingAt2 false machine 0) := by
  have hext : Formula.extractCommonNext nextAlwaysImp =
      some (.implies (.always (.atom true)) (.always (.atom false))) := by
    simp only [nextAlwaysImp]
    rw [Formula.extractCommonNext_eq]
    simp only [Formula.extractCommonNextStep]
    rw [Formula.extractCommonNext_eq, Formula.extractCommonNext_eq]
    rfl
  have hiff_tot (s : Bool) :
      nextAlwaysImp.Satisfies cycling (.ofTotal alwaysP_qBefore2) s machine 0 ↔
        nextOfAlwaysImp.Satisfies cycling (.ofTotal alwaysP_qBefore2) s machine 0 :=
    Formula.extractCommonNext_satisfies_iff cycling (.ofTotal alwaysP_qBefore2) hext s machine 0
  have hiff_part_src (s : Bool) :
      nextAlwaysImp.Satisfies cycling partialQMissingAt2 s source 1 ↔
        nextOfAlwaysImp.Satisfies cycling partialQMissingAt2 s source 1 :=
    Formula.extractCommonNext_satisfies_iff cycling partialQMissingAt2 hext s source 1
  have hiff_part_mach_def :
      nextAlwaysImp.Defined cycling partialQMissingAt2 machine 0 ↔
        nextOfAlwaysImp.Defined cycling partialQMissingAt2 machine 0 :=
    Formula.extractCommonNext_defined_iff cycling partialQMissingAt2 hext machine 0
  have hsurv_pos : ¬ nextOfAlwaysImp.Satisfies cycling (.ofTotal alwaysP_qBefore2) true machine 0 := by
    intro h
    have hd := (Formula.total_agrees cycling alwaysP_qBefore2 _ true machine 0).mp h
    rcases hd (parent_machine_alive 1) with (⟨j, _, hn⟩ | ⟨_, _, _, hnp⟩) | hq
    · exact hn (parent_machine_alive j)
    · exact hnp trivial
    · have h2 := hq 2 (by decide) (fun _ _ _ => parent_machine_alive _)
      exact (by decide : ¬ (2 < 2)) h2
  have hsurv_neg : nextOfAlwaysImp.Satisfies cycling (.ofTotal alwaysP_qBefore2) false machine 0 := by
    refine (Formula.total_agrees cycling alwaysP_qBefore2 _ false machine 0).mpr ?_
    intro _
    refine ⟨fun _ _ _ => trivial, Or.inr ⟨2, by decide, fun _ _ _ => parent_machine_alive _, ?_⟩⟩
    change ¬ (2 < 2)
    decide
  have hdead_sat (s : Bool) : nextOfAlwaysImp.Satisfies cycling partialQMissingAt2 s source 1 :=
    ⟨fun hp => absurd hp parent_source_gone_2, fun hp => absurd hp parent_source_gone_2⟩
  have hundef : ¬ nextOfAlwaysImp.Defined cycling partialQMissingAt2 machine 0 := by
    intro hdef
    have ⟨_, hqdef⟩ := hdef (parent_machine_alive 1)
    have ⟨p, hp⟩ := hqdef 2 (by decide) (fun _ _ _ => parent_machine_alive _)
    simp [partialQMissingAt2] at hp
  have hundef_lhs : ¬ nextAlwaysImp.Defined cycling partialQMissingAt2 machine 0 :=
    fun h => hundef (hiff_part_mach_def.mp h)
  refine ⟨hext,
    ⟨fun h => hsurv_pos ((hiff_tot true).mp h), hsurv_pos,
     (hiff_tot false).mpr hsurv_neg, hsurv_neg⟩,
    ⟨(hiff_part_src true).mpr (hdead_sat true), hdead_sat true,
     (hiff_part_src false).mpr (hdead_sat false), hdead_sat false⟩,
    ⟨hundef_lhs, hundef,
     (Formula.undefined_neither cycling partialQMissingAt2 _ machine 0 hundef_lhs).1,
     (Formula.undefined_neither cycling partialQMissingAt2 _ machine 0 hundef).1,
     (Formula.undefined_neither cycling partialQMissingAt2 _ machine 0 hundef_lhs).2,
     (Formula.undefined_neither cycling partialQMissingAt2 _ machine 0 hundef).2⟩⟩

/-! ## 5. Iterated `extractNextDepth` witness (`X (X (G p)) => X (X (F q))`) -/

def doubleNextImp : TwoF 0 :=
  .implies (.next (.next (.always (.atom true)))) (.next (.next (.eventually (.atom false))))

-- [utest->req~behavioral-formula-denotation~1]
-- [utest->req~behavioral-signed-normalization~1]
/-- Iterated depth-2 extraction (`extractNextDepth`) peels both `X` layers and
cancels cleanly on `source` at `t = 0` where parent `1` survives `t = 1` but
dies at `t = 2`. -/
theorem nested_double_next_implies :
    Formula.extractNextDepth doubleNextImp =
        (2, .implies (.always (.atom true)) (.eventually (.atom false))) ∧
    (∀ s, doubleNextImp.Satisfies cycling partialQMissingAt2 s source 0 ∧
      (Formula.iterNext 2 (.implies (.always (.atom true)) (.eventually (.atom false)))).Satisfies
        cycling partialQMissingAt2 s source 0) := by
  have hdepth : Formula.extractNextDepth doubleNextImp =
      (2, .implies (.always (.atom true)) (.eventually (.atom false))) := by
    have h1 : Formula.extractCommonNext doubleNextImp =
        some (.implies (.next (.always (.atom true))) (.next (.eventually (.atom false)))) := by
      simp only [doubleNextImp]
      rw [Formula.extractCommonNext_eq]; simp only [Formula.extractCommonNextStep]
      rw [Formula.extractCommonNext_eq, Formula.extractCommonNext_eq]; rfl
    have h2 : Formula.extractCommonNext
        (.implies (.next (.always (.atom true))) (.next (.eventually (.atom false))) : TwoF 0) =
        some (.implies (.always (.atom true)) (.eventually (.atom false))) := by
      rw [Formula.extractCommonNext_eq]; simp only [Formula.extractCommonNextStep]
      rw [Formula.extractCommonNext_eq, Formula.extractCommonNext_eq]; rfl
    have h3 : Formula.extractCommonNext
        (.implies (.always (.atom true)) (.eventually (.atom false)) : TwoF 0) = none := by
      rw [Formula.extractCommonNext_eq]; simp only [Formula.extractCommonNextStep]
      rw [Formula.extractCommonNext_eq]; rfl
    rw [Formula.extractNextDepth_eq_step h1, Formula.extractNextDepth_eq_step h2,
      Formula.extractNextDepth_eq_zero h3]
  refine ⟨hdepth, fun s => ?_⟩
  have heq := Formula.extractNextDepth_satisfies_iff cycling partialQMissingAt2 doubleNextImp s source 0
  rw [hdepth] at heq
  have hrhs :
      (Formula.iterNext 2 (.implies (.always (.atom true)) (.eventually (.atom false)))).Satisfies
        cycling partialQMissingAt2 s source 0 := by
    rw [Formula.iterNext_satisfies_iff]
    intro hall
    exact absurd (hall 2 (by decide) (by decide)) parent_source_gone_2
  exact ⟨heq.mpr hrhs, hrhs⟩

/-! ## 6. `iff`/`xor`/`ite` both signs vs `Formula.raw` (`one`) and `.truth` boundaries -/

-- [utest->req~behavioral-formula-denotation~1]
-- [utest->req~behavioral-signed-normalization~1]
/-- `iff`, `xor`, and `ite` distribute over `X` in BOTH signs under
`Formula.Satisfies`, even on parent death (`t = 1`, `source`) where every
cancelled branch evaluates to `True`. -/
theorem iff_xor_ite_next_both_signs_cancel (s : Bool) :
    ((Formula.iff (.next (.always (.atom true))) (.next (.eventually (.atom false))) : TwoF 0).Satisfies
        cycling partialQMissingAt2 s source 1 ∧
     (Formula.next (.iff (.always (.atom true)) (.eventually (.atom false))) : TwoF 0).Satisfies
        cycling partialQMissingAt2 s source 1) ∧
    ((Formula.xor (.next (.always (.atom true))) (.next (.eventually (.atom false))) : TwoF 0).Satisfies
        cycling partialQMissingAt2 s source 1 ∧
     (Formula.next (.xor (.always (.atom true)) (.eventually (.atom false))) : TwoF 0).Satisfies
        cycling partialQMissingAt2 s source 1) ∧
    ((Formula.ite (.next (.atom true)) (.next (.always (.atom true)))
        (.next (.eventually (.atom false))) : TwoF 0).Satisfies
        cycling partialQMissingAt2 s source 1 ∧
     (Formula.next (.ite (.atom true) (.always (.atom true))
        (.eventually (.atom false))) : TwoF 0).Satisfies
        cycling partialQMissingAt2 s source 1) := by
  have hdead (f : TwoF 0) : (Formula.next f).Satisfies cycling partialQMissingAt2 s source 1 :=
    ⟨fun hp => absurd hp parent_source_gone_2, fun hp => absurd hp parent_source_gone_2⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := hdead (.iff (.always (.atom true)) (.eventually (.atom false)))
    exact ⟨(Formula.iff_next_satisfies_iff cycling partialQMissingAt2 _ _ s source 1).mpr h, h⟩
  · have h := hdead (.xor (.always (.atom true)) (.eventually (.atom false)))
    exact ⟨(Formula.xor_next_satisfies_iff cycling partialQMissingAt2 _ _ s source 1).mpr h, h⟩
  · have h := hdead (.ite (.atom true) (.always (.atom true)) (.eventually (.atom false)))
    exact ⟨(Formula.ite_next_satisfies_iff cycling partialQMissingAt2 _ _ _ s source 1).mpr h, h⟩

-- [utest->req~behavioral-signed-normalization~1]
/-- Boundary witnesses on `cycling` at `t = 1`, `source` (parent dies at `t = 2`):
1. Inside a `one` counting barrier (`Formula.raw`), `!X a` ≠ `X !a` and
   `(X a) xor (X b)` ≠ `X (a xor b)`.
2. Constant `.truth` ≠ `X .truth` under negative polarity `s = false`. -/
theorem raw_counting_barrier_and_truth_boundaries :
    (¬ (Formula.quant .one () (.not (.next (.atom true))) : TwoF 0).denote
        cycling alwaysP_qBefore2 true source 1 ∧
     (Formula.quant .one () (.next (.not (.atom true))) : TwoF 0).denote
        cycling alwaysP_qBefore2 true source 1) ∧
    (¬ (Formula.quant .one () (.xor (.next (.atom true)) (.next (.atom false))) : TwoF 0).denote
        cycling alwaysP_qBefore2 true source 1 ∧
     (Formula.quant .one () (.next (.xor (.atom true) (.atom false))) : TwoF 0).denote
        cycling alwaysP_qBefore2 true source 1) ∧
    (Formula.extractCommonNext (Formula.truth : TwoF 0) = none ∧
     ¬ (Formula.truth : TwoF 0).denote cycling alwaysP_qBefore2 false source 1 ∧
     (Formula.next (.truth : TwoF 0)).denote cycling alwaysP_qBefore2 false source 1) := by
  have hdom : alwaysP_qBefore2.domain () source 1 = {(5 : Fin 8)} := rfl
  refine ⟨Formula.quant_one_not_next_cancel_ne cycling alwaysP_qBefore2 source 1 ()
      (.atom true) hdom parent_source_gone_2, ?_,
    by rw [Formula.extractCommonNext_eq]; rfl,
    Formula.truth_next_denote_false_cancel_ne cycling alwaysP_qBefore2 source 1
      parent_source_gone_2⟩
  have hdead' : ¬ cycling.ParentPresent (source.push {5}).this 2 := parent_source_gone_2
  constructor
  · rintro ⟨x, ⟨hx, hxor⟩, _⟩
    rw [hdom, Set.mem_singleton_iff] at hx
    subst x
    exact (Formula.xor_next_raw_cancel_ne cycling alwaysP_qBefore2
      (.atom true) (.atom false) (source.push {5}) 1 hdead').1 hxor
  · refine ⟨5, ⟨by rw [hdom]; exact Set.mem_singleton_iff.mpr rfl,
      (Formula.xor_next_raw_cancel_ne cycling alwaysP_qBefore2
        (.atom true) (.atom false) (source.push {5}) 1 hdead').2⟩, ?_⟩
    rintro y ⟨hy, _⟩
    rw [hdom, Set.mem_singleton_iff] at hy
    exact hy

/-! ## 7. Past-disjunct factoring and `initially` overlap vs `IsClassicalPast` -/

-- [utest->req~behavioral-past-formulas~1]
-- [utest->req~behavioral-signed-normalization~1]
/-- Concrete witness separating `initially` (past-only with `+`/`-` overlap at
`¬ Starts`) from `previous` (`IsClassicalPast`, disjoint `+`/`-`):
at `machine = .closed 1`, `t = 1` (`¬ cycling.Starts 1 1`), `initially q` holds
in BOTH polarities, so `ite (initially q) (!true) (!true)` holds positively
while disjunctive case-splitting `(c⁺ ∧ False) ∨ (c⁻ ∧ False)` fails. -/
theorem past_disjunct_and_initially_overlap_witness :
    (Formula.initially (.atom false) : TwoF 0).IsPastOnly ∧
    ¬ (Formula.initially (.atom false) : TwoF 0).IsClassicalPast ∧
    (Formula.previous (.atom true) : TwoF 0).IsClassicalPast ∧
    ((Formula.initially (.atom false) : TwoF 0).denote cycling atZeroAndNever true machine 1 ∧
     (Formula.initially (.atom false) : TwoF 0).denote cycling atZeroAndNever false machine 1) ∧
    (Formula.ite (.initially (.atom false)) (.not .truth) (.not .truth) : TwoF 0).denote
      cycling atZeroAndNever true machine 1 ∧
    ¬ ((Formula.previous (.atom true) : TwoF 0).denote cycling atZeroAndNever true machine 1 ∧
       (Formula.previous (.atom true) : TwoF 0).denote cycling atZeroAndNever false machine 1) ∧
    ((Formula.or (.previous (.atom true)) (.next (.atom false)) : TwoF 0).Satisfies
        cycling (.ofTotal atZeroAndNever) true machine 1 ↔
     (Formula.implies (.not (.previous (.atom true))) (.next (.atom false)) : TwoF 0).Satisfies
        cycling (.ofTotal atZeroAndNever) true machine 1) := by
  have hprev_cl : (Formula.previous (.atom true) : TwoF 0).IsClassicalPast := by
    rw [Formula.IsClassicalPast, Formula.isClassicalPast_eq]
    simp only [Formula.isClassicalPastStep]
    rw [Formula.isClassicalPast_eq]; rfl
  refine ⟨by rw [Formula.IsPastOnly, Formula.isPastOnly_eq]; simp only [Formula.isPastOnlyStep]; rw [Formula.isPastOnly_eq]; rfl,
    by rw [Formula.IsClassicalPast, Formula.isClassicalPast_eq]; simp [Formula.isClassicalPastStep],
    hprev_cl,
    Formula.initially_polarity_overlap cycling atZeroAndNever (.atom false) machine 1
      machine_not_starts_1,
    Formula.ite_initially_overlap_true cycling atZeroAndNever (.atom false) (.not .truth)
      (.not .truth) machine 1 machine_not_starts_1,
    Formula.classicalPast_polarity_disjoint cycling atZeroAndNever (.previous (.atom true))
      hprev_cl machine 1,
    Formula.or_next_iff_implies_next cycling (.ofTotal atZeroAndNever)
      (.previous (.atom true)) (.atom false) true machine 1⟩

/-! ## 8. Frame-constant always-defined `letSet` lifting over `X` and `G` -/

-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-formula-denotation~1]
-- [utest->req~behavioral-reference-atoms~1]
/-- Frame-constant always-defined `letSet` lifting witness on `cycling`:
for `partialQMissingAt2` (whose domain is constantly `some {5}` across all
environments and times), `letSet () (X a)` ↔ `X (letSet () a)` and
`letSet () (G a)` ↔ `G (letSet () a)` hold strictly in BOTH source signs on
both a surviving parent (`machine`, `t = 0`) and a dying parent (`source`,
`t = 1 → 2` where `q` is even undefined at `t = 2`). -/
theorem frameConstant_letSet_next_and_always_witness :
    Formula.FrameConstantDomain (n := 0) partialQMissingAt2 () {(5 : Fin 8)} ∧
    (∀ s,
      (Formula.letSet () (.next (.atom true)) : TwoF 0).Satisfies
          cycling partialQMissingAt2 s machine 0 ↔
        (Formula.next (.letSet () (.atom true)) : TwoF 0).Satisfies
          cycling partialQMissingAt2 s machine 0) ∧
    (∀ s,
      (Formula.letSet () (.next (.atom false)) : TwoF 0).Satisfies
          cycling partialQMissingAt2 s source 1 ∧
      (Formula.next (.letSet () (.atom false)) : TwoF 0).Satisfies
          cycling partialQMissingAt2 s source 1) ∧
    (∀ s,
      (Formula.letSet () (.always (.atom true)) : TwoF 0).Satisfies
          cycling (.ofTotal alwaysP_qBefore2) s machine 0 ↔
        (Formula.always (.letSet () (.atom true)) : TwoF 0).Satisfies
          cycling (.ofTotal alwaysP_qBefore2) s machine 0) ∧
    (Formula.letSet () (.always (.atom true)) : TwoF 0).Satisfies
        cycling (.ofTotal alwaysP_qBefore2) true machine 0 ∧
    (Formula.always (.letSet () (.atom true)) : TwoF 0).Satisfies
        cycling (.ofTotal alwaysP_qBefore2) true machine 0 := by
  have hconstPart : Formula.FrameConstantDomain (n := 0) partialQMissingAt2 () {(5 : Fin 8)} :=
    fun _ _ => rfl
  have hconstTot : Formula.FrameConstantDomain (n := 0) (.ofTotal alwaysP_qBefore2) () {(5 : Fin 8)} :=
    fun _ _ => rfl
  have hdead (s : Bool) :
      (Formula.next (.letSet () (.atom false)) : TwoF 0).Satisfies
        cycling partialQMissingAt2 s source 1 :=
    ⟨fun hp => absurd hp parent_source_gone_2, fun hp => absurd hp parent_source_gone_2⟩
  have halw :
      (Formula.always (.letSet () (.atom true)) : TwoF 0).Satisfies
        cycling (.ofTotal alwaysP_qBefore2) true machine 0 := by
    refine (Formula.total_agrees cycling alwaysP_qBefore2 _ true machine 0).mpr ?_
    intro _ _ _
    trivial
  refine ⟨hconstPart,
    fun s => Formula.frameConstant_letSet_next_satisfies_iff cycling partialQMissingAt2
      () (.atom true) s {5} hconstPart machine 0,
    fun s => ⟨(Formula.frameConstant_letSet_next_satisfies_iff cycling partialQMissingAt2
        () (.atom false) s {5} hconstPart source 1).mpr (hdead s), hdead s⟩,
    fun s => Formula.frameConstant_letSet_always_satisfies_iff cycling (.ofTotal alwaysP_qBefore2)
      () (.atom true) s {5} hconstTot machine 0,
    (Formula.frameConstant_letSet_always_satisfies_iff cycling (.ofTotal alwaysP_qBefore2)
      () (.atom true) true {5} hconstTot machine 0).mpr halw,
    halw⟩

/-! ## 9. Occurrence-bag (`occurrencesOf`) preservation & shadowing hygiene witnesses -/

/-- Three frame-constant occurrence-bearing RHSs for concrete witnesses:
- `0`: `1 ++ 1` (`val = [1]`, `occ = some [1, 1]`)
- `1`: `2 ++ 2` (`val = [2]`, `occ = some [2, 2]`)
- `2`: scalar `5` / quantifier domain `{5}` (`val = [5]`, `occ = none`) -/
def constOccObs : OccObservation Nat String where
  rhs d _ _ :=
    match d with
    | 0 => some ⟨dedupBag [1, 1], some [1, 1]⟩
    | 1 => some ⟨dedupBag [2, 2], some [2, 2]⟩
    | _ => some ⟨[5], none⟩

-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-integer-aggregates~1]
/-- Occurrence-bag preservation & dropped-occurrences boundary witness:
1. Frame-constant `let s = (1 ++ 1)` lifted across `X` and `G` preserves BOTH
   `1 ∈ s` and `sum s = 2` on `cycling` (surviving parent `machine` and dying
   parent `source`), agreeing with `Aggregate.Fold.sum.eval` (`some 2`).
2. Dropping `occurrencesOf` collapses `sum s` from `2` to `1` (and `product` on
   `2 ++ 2` from `4` to `2`). -/
theorem letOcc_preservation_and_dropped_witness :
    let b11 : OccBinding := ⟨dedupBag [1, 1], some [1, 1]⟩
    let body : OccFormula Nat String := .and (.query (.mem "s" 1)) (.query (.sumEq "s" 2))
    FrameConstantOcc constOccObs 0 b11 ∧
    Aggregate.Fold.sum.eval (Set.univ : Set (Fin [1, 1].length))
      (fun i => some ([1, 1].get i)) = some 2 ∧
    (OccFormula.letOcc "s" 0 (.next body)).Satisfies (cycling.ParentPresent 1) constOccObs
        true OccEnv.empty 0 ∧
    (OccFormula.next (.letOcc "s" 0 body)).Satisfies (cycling.ParentPresent 1) constOccObs
        true OccEnv.empty 0 ∧
    (∀ s,
      (OccFormula.letOcc "s" 0 (.always body)).Satisfies (cycling.ParentPresent 1) constOccObs
          s OccEnv.empty 0 ↔
        (OccFormula.always (.letOcc "s" 0 body)).Satisfies (cycling.ParentPresent 1) constOccObs
          s OccEnv.empty 0) ∧
    ((OccEnv.empty.bind "s" b11).querySum "s" = some 2 ∧
     (OccEnv.empty.bindDropOcc "s" b11).querySum "s" = some 1 ∧
     (OccEnv.empty.bind "s" b11).querySum "s" ≠
       (OccEnv.empty.bindDropOcc "s" b11).querySum "s") ∧
    ((OccEnv.empty.bind "s" ⟨dedupBag [2, 2], some [2, 2]⟩).queryProduct "s" = some 4 ∧
     (OccEnv.empty.bindDropOcc "s" ⟨dedupBag [2, 2], some [2, 2]⟩).queryProduct "s" = some 2) := by
  have hconst : FrameConstantOcc constOccObs 0 ⟨dedupBag [1, 1], some [1, 1]⟩ :=
    fun _ _ => rfl
  have hsum : Aggregate.Fold.sum.eval (Set.univ : Set (Fin [1, 1].length))
      (fun i => some ([1, 1].get i)) = some 2 := by
    simpa [bagSum] using bagSum_eq_aggregate_fold [1, 1]
  have hbodySat :
      (OccFormula.letOcc "s" 0
        (.next (.and (.query (.mem "s" 1)) (.query (.sumEq "s" 2))))).Satisfies
        (cycling.ParentPresent 1) constOccObs true OccEnv.empty 0 := by
    refine ⟨⟨⟨dedupBag [1, 1], some [1, 1]⟩, rfl, fun _ => ?_⟩, fun _ => ?_⟩
    · refine ⟨⟨(1 : Int) ∈ dedupBag [1, 1], ?_⟩, ⟨bagSum [1, 1] = 2, ?_⟩⟩
      · simp [OccQuery.eval, OccEnv.bind]
      · simp [OccQuery.eval, OccEnv.querySum, OccEnv.bind]
    · constructor
      · simp [OccFormula.denote, polarity, OccQuery.eval, OccEnv.bind, dedupBag]
      · simp [OccFormula.denote, polarity, OccQuery.eval, OccEnv.querySum, OccEnv.bind, bagSum]
  have hdrop := let_dropped_occurrences_sum_boundary (OccEnv.empty : OccEnv String) "s"
  have hdropP := let_dropped_occurrences_product_boundary (OccEnv.empty : OccEnv String) "s"
  have hsound (s : Bool) := frameConstant_letOcc_sound (cycling.ParentPresent 1) constOccObs
    "s" 0 ⟨dedupBag [1, 1], some [1, 1]⟩ hconst
    (.and (.query (.mem "s" 1)) (.query (.sumEq "s" 2))) s OccEnv.empty 0
  refine ⟨hconst, hsum, hbodySat, (hsound true).2.2.1.mp hbodySat,
    fun s => (hsound s).2.2.2,
    ⟨hdrop.2.2.2.2.2.1, hdrop.2.2.2.2.2.2.1, hdrop.2.2.2.2.2.2.2⟩,
    ⟨hdropP.2.2.1, hdropP.2.2.2.1⟩⟩

-- [utest->req~behavioral-environments~1]
-- [utest->req~behavioral-integer-aggregates~1]
/-- Shadowing hygiene vs. leaked-occurrences counterexample witness:
under outer `let s = (1 ++ 1)` (`occ = some [1, 1]`) shadowed by inner
`let s = 5` OR inner `all s : {5}` (`val = [5], occ = none`):
1. Hygienic shadowing clears `occEnv "s"` so `sum s = 5` (both in `OccEnv`
   directly and inside `OccFormula.letOcc "s" 0 (quantAll "s" 2 (sum s = 5))`,
   including when lifted across `X`).
2. Leaked shadowing (`bindLeakOcc`) updates `valEnv "s"` to `[5]` while leaving
   stale `occEnv "s" = some [1, 1]`, evaluating `sum s` to `2 ≠ 5`. -/
theorem letOcc_shadow_hygiene_and_leak_witness :
    let bOuter : OccBinding := ⟨dedupBag [1, 1], some [1, 1]⟩
    let envGood := (OccEnv.empty.bind "s" bOuter).bind "s" ⟨[5], none⟩
    let envLeak := (OccEnv.empty.bind "s" bOuter).bindLeakOcc "s" [5]
    (envGood.occEnv "s" = none ∧ envGood.querySum "s" = some 5) ∧
    (envLeak.valEnv "s" = some [5] ∧ envLeak.occEnv "s" = some [1, 1] ∧
     envLeak.querySum "s" = some 2 ∧ envLeak.querySum "s" ≠ some 5) ∧
    (OccFormula.letOcc "s" 0 (.quantAll "s" 2 (.query (.sumEq "s" 5)))).Satisfies
        (cycling.ParentPresent 1) constOccObs true OccEnv.empty 0 ∧
    ((OccFormula.letOcc "s" 0 (.next (.quantAll "s" 2 (.query (.sumEq "s" 5))))).Satisfies
        (cycling.ParentPresent 1) constOccObs true OccEnv.empty 0 ∧
     (OccFormula.next (.letOcc "s" 0 (.quantAll "s" 2 (.query (.sumEq "s" 5))))).Satisfies
        (cycling.ParentPresent 1) constOccObs true OccEnv.empty 0) := by
  have hsh := let_shadow_leaked_occurrences_boundary (OccEnv.empty : OccEnv String) "s"
  have hconst : FrameConstantOcc constOccObs 0 ⟨dedupBag [1, 1], some [1, 1]⟩ :=
    fun _ _ => rfl
  have hquant :
      (OccFormula.letOcc "s" 0 (.quantAll "s" 2 (.query (.sumEq "s" 5)))).Satisfies
        (cycling.ParentPresent 1) constOccObs true OccEnv.empty 0 := by
    refine ⟨⟨⟨dedupBag [1, 1], some [1, 1]⟩, rfl, ⟨⟨[5], none⟩, rfl, fun v hv => ?_⟩⟩, ?_⟩
    · simp only [List.mem_singleton] at hv
      subst hv
      exact ⟨dedupSum [5] = 5, by simp [OccQuery.eval, OccEnv.querySum, OccEnv.bind]⟩
    · simp only [OccFormula.denote, constOccObs, ↓reduceIte, List.mem_singleton]
      intro v hv
      subst hv
      simp [polarity, OccQuery.eval, OccEnv.querySum, OccEnv.bind,
        dedupSum, dedupBag, bagSum]
  have hnextLhs :
      (OccFormula.letOcc "s" 0 (.next (.quantAll "s" 2 (.query (.sumEq "s" 5))))).Satisfies
        (cycling.ParentPresent 1) constOccObs true OccEnv.empty 0 := by
    refine ⟨⟨⟨dedupBag [1, 1], some [1, 1]⟩, rfl, fun _ =>
        ⟨⟨[5], none⟩, rfl, fun v hv => ?_⟩⟩, fun _ => ?_⟩
    · simp only [List.mem_singleton] at hv
      subst hv
      exact ⟨dedupSum [5] = 5, by simp [OccQuery.eval, OccEnv.querySum, OccEnv.bind]⟩
    · simp only [OccFormula.denote, constOccObs, ↓reduceIte, List.mem_singleton]
      intro v hv
      subst hv
      simp [polarity, OccQuery.eval, OccEnv.querySum, OccEnv.bind,
        dedupSum, dedupBag, bagSum]
  have hnextRhs :=
    (OccFormula.frameConstant_letOcc_next_satisfies_iff (cycling.ParentPresent 1) constOccObs
      "s" 0 ⟨dedupBag [1, 1], some [1, 1]⟩ hconst
      (.quantAll "s" 2 (.query (.sumEq "s" 5))) true OccEnv.empty 0).mp hnextLhs
  refine ⟨⟨hsh.1, hsh.2.2.1⟩, ⟨hsh.2.2.2.2.1, hsh.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.1, hsh.2.2.2.2.2.2.2.2⟩,
    hquant, ⟨hnextLhs, hnextRhs⟩⟩

end Clafer.Behavioral.NextDistributionExamples
