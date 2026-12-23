-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/CapacityBounds/Comparison.bend (#432).
import Clafer.Behavioral.CapacityBoundsExamples

open Clafer.Behavioral Clafer.Behavioral.CapacityBounds Clafer.Behavioral.CapacityBoundsExamples
open Clafer.Behavioral.TraceSystem

private def accept {P : Prop} (_ : P) : Nat := 1
private def reject {P : Prop} (_ : ¬ P) : Nat := 0

private theorem ads5_static_lane_universal :
    ∀ (τ : Trace (Fin 6) CapObj) (scopes : Fin 6 → Option Nat),
      Structural.Valid (capModel 5) τ →
      Modifiers.Holds (capModel 5) τ capDeclared →
      WithinScope (capModel 5).toEffectiveCore τ scopes →
      scopes 2 = some 5 →
      ∀ p, (EverLiveUnder (capModel 5).toEffectiveCore τ 2 p).encard ≤ 1 :=
  fun τ sc hv hmod hs h2 p => (ads5_static_lane_capacity_one τ sc hv hmod hs h2 p).2

private theorem ads5_pigeonhole_saturated_universal :
    ∀ (τ : Trace (Fin 6) CapObj) (scopes : Fin 6 → Option Nat),
      Structural.Valid (capModel 5) τ →
      WithinScope (capModel 5).toEffectiveCore τ scopes →
      scopes 3 = some 5 →
      ∃ P₀ : Finset CapObj, P₀.card = 5 ∧
        (∀ v ∈ P₀, (EverLiveUnder (capModel 5).toEffectiveCore τ 3 v).encard = 1) ∧
        (∀ p ∉ P₀, EverLiveUnder (capModel 5).toEffectiveCore τ 3 p = ∅) := by
  intro τ sc hv hs h3
  obtain ⟨P₀, hcard, hin, hout⟩ := ads5_pigeonhole_phase_saturated_and_fixed τ sc hv hs h3
  exact ⟨P₀, hcard, fun v hvP => (hin v hvP).2.1, hout⟩

private theorem ads5_pigeonhole_slack_universal :
    ∀ (τ : Trace (Fin 6) CapObj) (scopes : Fin 6 → Option Nat),
      Structural.Valid (capModel 5) τ →
      WithinScope (capModel 5).toEffectiveCore τ scopes →
      scopes 3 = some 7 →
      ∀ p, (EverLiveUnder (capModel 5).toEffectiveCore τ 3 p).encard ≤ 3 :=
  fun τ sc hv hs h7 => (ads5_pigeonhole_slack_and_initial τ sc hv hs).1 h7

private theorem collapsed_twoWaitTrace_rejects_obsTwoDistinctWaits :
    ¬ Formula.Satisfies (collapseLeaf twoWaitTrace capCanon2)
      (PartialObservation.ofTotal
        (Observation.sets (capModel 2).toEffectiveCore
          (Structural.observed (capModel 2) (collapseLeaf twoWaitTrace capCanon2))))
      obsTwoDistinctWaitsFormula true (Environment.closed (CapObj.ph 0)) 0 := by
  have hbound := cap2_leaf_collapse_and_identity_observability_boundary
  have hcap' := hbound.2.2.2.2.2.2.2.2.1
  have hforbid := hbound.2.2.2.2.2.2.2.2.2.2.2
  have hveh1 : CapObj.veh 0 ∈ (collapseLeaf twoWaitTrace capCanon2).live 1 :=
    Or.inl ⟨by simp [twoWaitTrace, mkCap2Trace], by decide⟩
  have hveh2 : CapObj.veh 0 ∈ (collapseLeaf twoWaitTrace capCanon2).live 2 :=
    Or.inl ⟨by simp [twoWaitTrace, mkCap2Trace], by decide⟩
  exact hforbid (collapseLeaf twoWaitTrace capCanon2) rfl hcap' hveh1 hveh2

-- [utest->req~behavioral-k-induction~1]
def observations : List Nat :=
  [ -- 0. Static `final` lane capacity under 5 `final` vehicles is `<= min 5 1 = 1` (with reduced-pool equivalence)
    accept (And.intro ads5_static_lane_universal ads5_reduced_pool_asserts_and_possible_iff),
    -- 1. Pigeonhole exact saturation for `phase 1..1` under 5 vehicles (`scope = 5`, with reduced-pool equivalence)
    accept (And.intro ads5_pigeonhole_saturated_universal ads5_reduced_pool_asserts_and_possible_iff),
    -- 2. Pigeonhole slack bound for `phase 1..1` under 5 vehicles (`scope = 7 -> <= 3`)
    accept ads5_pigeonhole_slack_universal,
    -- 3. `twoWaitTrace` is T1-scoped (`scope = 2`), satisfies identity-observing `obsTwoDistinctWaitsFormula`, leaves `ph 1` empty
    accept (And.intro cap2_leaf_collapse_and_identity_observability_boundary.2.2.1
      (And.intro cap2_leaf_collapse_and_identity_observability_boundary.2.2.2.1
        cap2_leaf_collapse_and_identity_observability_boundary.2.2.2.2.1)),
    -- 4. `collapseLeaf twoWaitTrace` achieves `SingleSlotCap` while preserving validity and syntactic sets/primitives observations
    accept (And.intro cap2_leaf_collapse_and_identity_observability_boundary.2.2.2.2.2.1
      (And.intro cap2_leaf_collapse_and_identity_observability_boundary.2.2.2.2.2.2.2.2.1
        (@cap2_leaf_quotient_sets_and_primitives_witness CapObj))),
    -- 5. Collapsed trace satisfies global scope automatically when `K = 2 <= 2 = S`
    accept cap2_leaf_collapse_and_identity_observability_boundary.2.2.2.2.2.2.2.2.2.2.1,
    -- 6. `overScopeTrace` (`K = 2 > 1 = S`) violates global `WithinScope` despite `CanonicalLeaf`
    reject cap2_drop_global_scope_unsound_when_K_gt_S.2.2.2.2.2,
    -- 7. Collapsed single-slot trace rejects identity-observing `obsTwoDistinctWaitsFormula` (via universal `SingleSlotCap` impossibility)
    reject collapsed_twoWaitTrace_rejects_obsTwoDistinctWaits
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
