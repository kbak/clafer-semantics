-- Standalone canonical Lean comparison oracle for bend/Clafer/Verification/Comparison.bend (V2-05).
import Clafer.Verification.Examples
import Clafer.Verification.ImportExamples

open Clafer Clafer.Verification DPGraph.Predicates

private def accept {P : Prop} (_ : P) : Nat := 1

private def reject {P : Prop} (_ : ¬ P) : Nat := 0

private def verifyCode : Clafer.Verification.Result → Nat
  | .satisfies => 1
  | .violates => 0
  | .malformed .duplicateObject => 2
  | .malformed .duplicateMembership => 3
  | .malformed .duplicateLink => 4
  | .malformed .missingRoot => 5
  | .malformed .danglingObject => 6
  | .malformed .unknownClass => 7
  | .malformed .illTyped => 8

private def verifyWitness (actual : Result) {expected : Result} (_ : actual = expected) : Nat :=
  verifyCode actual

-- [itest->req~clafer-finite-checker~1]
-- [itest->req~clafer-checker-witnesses~1]
-- [itest->req~clafer-effective-core~1]
-- [utest->req~clafer-resolved-import~1]
def observations : List Nat :=
  [ -- 0. `bag_accepts`: `check (refs false) bag = true`
    accept (P := check (Examples.refs false) Examples.bag = true)
      Examples.bag_accepts,
    -- 1. `set_rejects_repetition`: `check (refs true) bag = false`
    reject (P := check (Examples.refs true) Examples.bag = true)
      (Bool.ne_true_of_eq_false Examples.set_rejects_repetition),
    -- 2. `optional_rejects_two` (and `collapse_mutant_killed.1`, mutation index `0 -> 1`)
    reject (P := check (Examples.refs false optional) Examples.bag = true ∨
        ¬ (check (Examples.refs false optional) Examples.bag = false ∧
          Examples.collapseMutant (Examples.refs false optional) Examples.bag = true))
      (fun h => h.elim (Bool.ne_true_of_eq_false Examples.optional_rejects_two)
        (· Examples.collapse_mutant_killed)),
    -- 3. `group_three_accepts`: `check (refs false unrestricted ⟨3, .finite 3⟩) bag = true`
    accept (P := check (Examples.refs false unrestricted ⟨3, .finite 3⟩) Examples.bag = true)
      Examples.group_three_accepts,
    -- 4. `group_two_rejects`: `check (refs false unrestricted ⟨2, .finite 2⟩) bag = false`
    reject (P := check (Examples.refs false unrestricted ⟨2, .finite 2⟩) Examples.bag = true)
      (Bool.ne_true_of_eq_false Examples.group_two_rejects),
    -- 5. `missing_target_violates`: `check (refs false) missingTarget = false`
    reject (P := check (Examples.refs false) Examples.missingTarget = true)
      (Bool.ne_true_of_eq_false Examples.missing_target_violates),
    -- 6. `unrelated_overlap_rejected`: `check (refs false ⟨2, .finite 2⟩ ⟨2, .finite 2⟩) overlapping = false`
    reject (P := check (Examples.refs false ⟨2, .finite 2⟩ ⟨2, .finite 2⟩) Examples.overlapping = true)
      (Bool.ne_true_of_eq_false Examples.unrelated_overlap_rejected),
    -- 7. `nested_accepts`: `check inheritance nested = true`
    accept (P := check Examples.inheritance Examples.nested = true)
      Examples.nested_accepts,
    -- 8. `sibling_overlap_rejected`: `check inheritance siblingOverlap = false`
    reject (P := check Examples.inheritance Examples.siblingOverlap = true)
      (Bool.ne_true_of_eq_false Examples.sibling_overlap_rejected),
    -- 9. `nested_overlap_rejected`: `check inheritance nestedOverlap = false`
    reject (P := check Examples.inheritance Examples.nestedOverlap = true)
      (Bool.ne_true_of_eq_false Examples.nested_overlap_rejected),
    -- 10. `uncovered_abstract_rejected`: `check inheritance uncovered = false`
    reject (P := check Examples.inheritance Examples.uncovered = true)
      (Bool.ne_true_of_eq_false Examples.uncovered_abstract_rejected),
    -- 11. `reference_cycle_accepts`: `check cyclic cycle = true`
    accept (P := check Examples.cyclic Examples.cycle = true)
      Examples.reference_cycle_accepts,
    -- 12. `set_shared_target_accepts`: `check twoParents sharedTarget = true`
    accept (P := check Examples.twoParents Examples.sharedTarget = true)
      Examples.set_shared_target_accepts,
    -- 13. `multiple_parents_rejected`: `check twoParents multipleParents = false`
    reject (P := check Examples.twoParents Examples.multipleParents = true)
      (Bool.ne_true_of_eq_false Examples.multiple_parents_rejected),
    -- 14. `multiple_targets_rejected`: `check twoParents multipleTargets = false`
    reject (P := check Examples.twoParents Examples.multipleTargets = true)
      (Bool.ne_true_of_eq_false Examples.multiple_targets_rejected),
    -- 15. `unused_chain_satisfies`: `check unusedChain onlyRoot = true`
    accept (P := Semantics.StructuralSatisfies Examples.unusedChain (realize Examples.onlyRoot) ∧
        check Examples.unusedChain Examples.onlyRoot = true)
      ⟨Examples.unused_chain_satisfies,
        (check_correct _ _ Examples.unused_chain_valid Examples.unused_chain_supported).mpr
          Examples.unused_chain_satisfies⟩,
    -- 16. `missing_child_group_rejected`: `check inheritance missingChild = false`
    reject (P := check Examples.inheritance Examples.missingChild = true)
      (Bool.ne_true_of_eq_false Examples.missing_child_group_rejected),
    -- 17. `protocol_accepts`: `run (refs false) refCertificate rawBag = .candidate .satisfies`
    accept (P := run (Examples.refs false) Examples.refCertificate Examples.rawBag =
        .candidate .satisfies)
      Examples.protocol_accepts,
    -- 18. `protocol_set_violates`: `run (refs true) refCertificate rawBag = .candidate .violates`
    reject (P := run (Examples.refs true) Examples.refCertificate Examples.rawBag =
        .candidate .satisfies)
      (fun h => by rw [Examples.protocol_set_violates] at h; cases h),
    -- 19. `duplicate_identity`: `verify (refs false) { rawBag with objects := [10, 20, 30, 30] } = .malformed .duplicateObject` (`2`)
    verifyWitness
      (verify (Examples.refs false) { Examples.rawBag with objects := [10, 20, 30, 30] })
      Examples.duplicate_identity,
    -- 20. `missing_root`: `verify (refs false) { rawBag with root := 99 } = .malformed .missingRoot` (`5`)
    verifyWitness
      (verify (Examples.refs false) { Examples.rawBag with root := 99 })
      Examples.missing_root,
    -- 21. `ill_typed_endpoint`: `verify (refs false) { rawBag with references := [(⟨2⟩, 30, 10)] } = .malformed .illTyped` (`8`)
    verifyWitness
      (verify (Examples.refs false) { Examples.rawBag with references := [(⟨2⟩, 30, 10)] })
      Examples.ill_typed_endpoint,
    -- 22. `Import.Examples.repeated_bag_satisfies` + `Import.Examples.uid_translation_exact`
    accept (P := verify (Import.Examples.repeated "bag").normalize Import.Examples.repeatedCandidate =
          .satisfies ∧
        Import.Examples.uidCandidate.translate (Import.Examples.repeated "bag") =
          .ok Import.Examples.repeatedCandidate)
      ⟨Import.Examples.repeated_bag_satisfies, Import.Examples.uid_translation_exact⟩,
    -- 23. `Import.Examples.repeated_set_violates`
    reject (P := verify (Import.Examples.repeated "set").normalize Import.Examples.repeatedCandidate =
        .satisfies)
      (fun h => by rw [Import.Examples.repeated_set_violates] at h; cases h),
    -- 24. `Import.Examples` malformed import rejections (`duplicate_uid`, `dangling_target`, `illegal_sentinel`, `wrong_mode`)
    reject (P := (Import.Input.mk [Import.Examples.target, Import.Examples.target]).bindingChecks ∨
        (Import.Input.mk [Import.Examples.heads "bag"]).bindingChecks ∨
        (Import.Input.mk [{ Import.Examples.target with card := [0, -2] }]).bindingChecks ∨
        (Import.Examples.repeated "unknown").bindingChecks)
      (fun h => h.elim Import.Examples.duplicate_uid_rejected
        (fun h => h.elim Import.Examples.dangling_target_rejected
          (fun h => h.elim Import.Examples.illegal_sentinel_rejected
            Import.Examples.wrong_mode_rejected))) ]

theorem observations_exact :
    observations = [1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 5, 8, 1, 0, 0] := rfl

def main : IO Unit :=
  IO.println (repr observations)
