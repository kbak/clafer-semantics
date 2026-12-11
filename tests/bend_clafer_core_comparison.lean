-- Standalone canonical Lean comparison oracle for bend/Clafer/Core/Comparison.bend (V2-04).
import Clafer.Examples
import Clafer.MCS.Examples
import Clafer.Compile.Examples
import Clafer.Compile.GroupExamples
import Clafer.Compile.EmptyGroupExamples
import Clafer.Compile.GroupOverlapExamples
import Clafer.Constraints.Examples
import Clafer.Constraints.IntegerExamples
import Clafer.Constraints.DenotationExamples

open Clafer

private def accept {P : Prop} (_ : P) : Nat := 1

private def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [itest->req~clafer-compile-groups~1]
-- [itest->req~clafer-integer-extraction~1]
-- [itest->req~clafer-finite-checker~1]
def observations : List Nat :=
  [ -- 0. `Clafer.Examples.sample` is `WellFormed`
    accept (P := Examples.sample.WellFormed)
      Examples.sample_wellFormed,
    -- 1. `Clafer.Examples.orphan` is not `WellFormed`
    reject (P := Examples.orphan.WellFormed)
      Examples.concrete_orphan_rejected,
    -- 2. `Clafer.Examples.badParents` is not `WellFormed`
    reject (P := Examples.badParents.WellFormed)
      Examples.different_inheritance_parents_rejected,
    -- 3. `Defaults setDecl (some (numericParent one)) none` fails
    reject (P := Defaults Examples.setDecl (some (Examples.numericParent one)) none)
      Examples.numeric_mandatory_default_rejected,
    -- 4. `opt` provenance matters and `referenceSet` can extend `referenceBag`
    accept (P := (GroupCard.opt.range = (GroupCard.bounds unrestricted).range ∧
          GroupCard.opt.childDefault ≠ (GroupCard.bounds unrestricted).childDefault) ∧
        Kind.CanExtend .referenceSet .referenceBag)
      ⟨Examples.opt_provenance_matters, Examples.set_bag_inheritance_allowed⟩,
    -- 5. `referenceBag` cannot extend `referenceSet`
    reject (P := Kind.CanExtend .referenceBag .referenceSet)
      Examples.bag_set_inheritance_rejected,
    -- 6. `Clafer.MCS.Examples` sample MCS is `Valid`
    accept (P := MCS.Valid MCS.Examples.labels MCS.Examples.formulas)
      MCS.Examples.sample_valid,
    -- 7. User declaration named `"Sing"` violates MCS label discipline
    reject (P := ({MCS.Examples.labels with className := fun _ => "Sing"} :
          MCS.Labels (V := MCS.Examples.Owner) MCS.Examples.family).WellFormed MCS.Examples.roles)
      MCS.Examples.user_named_Sing_rejected,
    -- 8. `Clafer.Compile.Examples` compiled output is valid and retains isolated vertex 4
    accept (P := MCS.Valid Compile.Examples.result.labels Compile.Examples.result.formulas ∧
        (∀ e : (Compile.support Compile.Examples.input Compile.Examples.q0).Edge,
          ((Compile.support Compile.Examples.input Compile.Examples.q0).mapRef e).source ≠
            ⟨4, by decide⟩ ∧
          ((Compile.support Compile.Examples.input Compile.Examples.q0).mapRef e).target ≠
            ⟨4, by decide⟩) ∧
        (Compile.binding Compile.Examples.input Compile.Examples.q0).obj ⟨4, by decide⟩ =
          Compile.Examples.basic)
      ⟨Compile.Examples.output_valid, Compile.Examples.isolated_vertex_retained⟩,
    -- 9. Zero-map constraint support fails positive compile support guard
    reject (P := 0 < Compile.Examples.zeroConstraint.support.mapCount)
      Compile.Examples.zero_not_compile_support,
    -- 10. Compiled and glued inherited `xor` accepts 1 child
    accept (P := Compile.GroupExamples.Accepted none (by decide) 1)
      Compile.GroupExamples.xor_compiled_glued.1,
    -- 11. Compiled and glued inherited `xor` rejects 2 children
    reject (P := Compile.GroupExamples.Accepted none (by decide) 2)
      Compile.GroupExamples.xor_compiled_glued.2.2,
    -- 12. Inhabited empty-inventory `xor` context is rejected
    reject (P := Compile.EmptyGroupExamples.Accepted .xor (by decide) true)
      Compile.EmptyGroupExamples.inhabited_context_positive_rejected,
    -- 13. Same object visible through own and inherited heads counts once for `xor`
    accept (P := (Compile.groupInterpretation (Compile.GroupExamples.input none (by decide))
          (Compile.GroupExamples.Objects 1)
          (Compile.GroupExamples.authored none (by decide) _)).Satisfies
        (Compile.GroupOverlapExamples.overlap.interpret
          (Compile.GroupExamples.core none (by decide)))
        (Compile.generatedGroup (Compile.GroupExamples.input none (by decide))
          (Compile.GroupExamples.parentId none (by decide))))
      Compile.GroupOverlapExamples.compiled_overlap_xor,
    -- 14. `Clafer.Constraints.Examples.constraint` is a valid resolved input
    accept (P := Constraints.Examples.constraint.Input Examples.sample
        Constraints.Examples.boundary)
      Constraints.Examples.constraint_input,
    -- 15. Duplicate binder ID is rejected
    reject (P := ∀ old ∈ [Constraints.Examples.b], old.id ≠ Constraints.Examples.b.id)
      Constraints.Examples.duplicate_binder_id_rejected,
    -- 16. Denotation: intersection ≠ difference, `no empty` holds, `joinedServer` denotes `{ecu}`
    accept (P := ((Constraints.Expr.setOp .intersection Constraints.DenotationExamples.comp
            Constraints.DenotationExamples.self).denote Constraints.DenotationExamples.m
            Constraints.DenotationExamples.env ≠
          (Constraints.Expr.setOp .difference Constraints.DenotationExamples.comp
            Constraints.DenotationExamples.self).denote Constraints.DenotationExamples.m
            Constraints.DenotationExamples.env) ∧
        Constraints.DenotationExamples.empty.no.Holds
          Constraints.DenotationExamples.m Constraints.DenotationExamples.env ∧
        Constraints.DenotationExamples.joinedServer.denote
          Constraints.DenotationExamples.m Constraints.DenotationExamples.env =
          Option.some {Constraints.IntegerExamples.ecu.val})
      ⟨Constraints.DenotationExamples.intersection_is_not_difference,
        Constraints.DenotationExamples.no_empty,
        Constraints.DenotationExamples.joined_server⟩,
    -- 17. `some empty` fails
    reject (P := Constraints.DenotationExamples.empty.some.Holds
        Constraints.DenotationExamples.m Constraints.DenotationExamples.env)
      Constraints.DenotationExamples.some_empty_fails,
    -- 18. Nested binder shadowing holds and empty-domain quantifier with undefined body holds
    accept (P := Constraints.DenotationExamples.shadow.Holds
          Constraints.DenotationExamples.m Constraints.DenotationExamples.env ∧
        (Constraints.Expr.all Constraints.DenotationExamples.outer (by simp)
          Constraints.DenotationExamples.empty
          Constraints.DenotationExamples.undefinedComparison).Holds
          Constraints.DenotationExamples.m Constraints.DenotationExamples.env)
      ⟨Constraints.DenotationExamples.nested_shadowing,
        Constraints.DenotationExamples.empty_undefined_quantifier⟩,
    -- 19. Nonempty-domain quantifier with undefined body is undefined (`denote = none`)
    reject (P := (Constraints.Expr.all Constraints.DenotationExamples.outer (by simp)
          Constraints.DenotationExamples.comp
          Constraints.DenotationExamples.undefinedComparison).Defined
        Constraints.DenotationExamples.m Constraints.DenotationExamples.env)
      (fun ⟨_, h⟩ => by
        rw [Constraints.DenotationExamples.nonempty_undefined_quantifier] at h
        cases h),
    -- 20. Version comparison holds for `(ecu=2, display=3)` and `(ecu=2, display=2)`
    accept (P := Constraints.VersionNavigation.comparison.Holds
          Constraints.DenotationExamples.m Constraints.DenotationExamples.env ∧
        Constraints.VersionNavigation.comparison.Holds
          (Constraints.IntegerExamples.model 2 2).toIntegerBinding
          (.closed Constraints.IntegerExamples.display.val))
      ⟨Constraints.DenotationExamples.greater_version,
        Constraints.DenotationExamples.equal_version⟩,
    -- 21. Version comparison fails for `(ecu=3, display=2)`
    reject (P := Constraints.VersionNavigation.comparison.Holds
        (Constraints.IntegerExamples.model 3 2).toIntegerBinding
        (.closed Constraints.IntegerExamples.display.val))
      Constraints.DenotationExamples.lower_version_fails,
    -- 22. Forged primitive annotation on version reference class is rejected
    reject (P := Constraints.IntegerExamples.badSupport.Resolved
        Constraints.VersionNavigation.fragment)
      Constraints.IntegerExamples.forged_primitive_rejected ]

theorem observations_exact :
    observations = [1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0] := rfl

def main : IO Unit :=
  IO.println observations
