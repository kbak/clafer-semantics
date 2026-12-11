-- Standalone canonical Lean comparison oracle for bend/FormalCD/Comparison.bend (V2-03).
import FormalCD.Examples
import FormalCD.Integer
import FormalCD.Metamodel.Basic
import FormalCD.Metamodel.NameExamples
import FormalCD.Telematics.Basic
import FormalCD.Telematics.VC
import FormalCD.Telematics.Examples

open CategoryTheory FormalCD

private def accept {P : Prop} (_ : P) : Nat := 1

private def reject {P : Prop} (_ : ¬ P) : Nat := 0

/-- Guarded integer comparison parameterized by relation, generalizing `Telematics.VCMeaning`. -/
private def GuardedRel (rel : Int → Int → Prop) (s : Bool) (e d : Int) : Prop :=
  let m := Telematics.vcBinding.comp (Telematics.Examples.modelMap s e d)
  m.obj .int = Telematics.Examples.integers.domain ∧
  ∀ sl : (m.map Telematics.VCEdge.server).Link, ∀ nd ne : Int,
    Telematics.InheritedVersion Telematics.Examples.integers
      (m.map Telematics.VCEdge.i2) (m.map Telematics.VCEdge.version)
      ((m.map Telematics.VCEdge.server).source sl) nd →
    Telematics.InheritedVersion Telematics.Examples.integers
      (m.map Telematics.VCEdge.i1) (m.map Telematics.VCEdge.version)
      ((m.map Telematics.VCEdge.server).target sl) ne →
    rel ne nd

private theorem guardedRel_le_eq (s : Bool) (e d : Int) :
    GuardedRel (· ≤ ·) s e d =
      (Telematics.interpretation Telematics.Examples.integers).Satisfies
        (Telematics.Examples.modelMap s e d) Telematics.vc := rfl

private theorem guardedRel_iff (rel : Int → Int → Prop) (s : Bool) (e d : Int) :
    GuardedRel rel s e d ↔ (s = true → rel e d) := by
  constructor
  · intro h hs
    exact h.2 ⟨(), hs⟩ d e
      ((Telematics.Examples.inherited_version true e d d).mpr rfl)
      ((Telematics.Examples.inherited_version false e d e).mpr rfl)
  · intro h
    refine ⟨rfl, ?_⟩
    intro sl nd ne hd he
    have hd' : nd = d := (Telematics.Examples.inherited_version true e d nd).mp hd
    have he' : ne = e := (Telematics.Examples.inherited_version false e d ne).mp he
    rw [hd', he']
    exact h sl.property

-- [itest->req~clafer-finite-checker~1]
-- [itest->req~clafer-checker-witnesses~1]
def observations : List Nat :=
  [ -- 0. `FormalCD.Examples.raw` is `WellFormed`
    accept (P := Examples.raw.WellFormed)
      Examples.wellFormed,
    -- 1. `setValuedFormula Arrow.bag ∈ Examples.raw.declarations` fails
    reject (P := setValuedFormula (G := Examples.graph) Examples.Arrow.bag ∈ Examples.raw.declarations)
      Examples.no_bag_default,
    -- 2. `Examples.reservedUser` is not `WellFormed`
    reject (P := Examples.reservedUser.WellFormed)
      Examples.reserved_user_invalid,
    -- 3. `Examples.wrongPredefined` is not `WellFormed`
    reject (P := Examples.wrongPredefined.WellFormed)
      Examples.wrong_predefined_invalid,
    -- 4. `Examples.duplicatePredefined` is not `WellFormed`
    reject (P := Examples.duplicatePredefined.WellFormed)
      Examples.duplicate_predefined_invalid,
    -- 5. `Examples.missingDeclarations` is not `WellFormed`
    reject (P := Examples.missingDeclarations.WellFormed)
      Examples.missing_inclusion_invalid,
    -- 6. `Examples.wrongInclusionName` is not `WellFormed`
    reject (P := Examples.wrongInclusionName.WellFormed)
      Examples.wrong_inclusion_name_invalid,
    -- 7. `(collapseHom.comp swapHom).toDPHom.toPrefunctor.obj .right = .right`
    accept (P := (Examples.collapseHom.comp Examples.swapHom).toDPHom.toPrefunctor.obj .right =
        Examples.Class.right)
      Examples.explicit_composite,
    -- 8. Figure 21c metamodel (`WellFormed`, `args` is `bag` + total, and no `setValued`)
    accept (P := Metamodel.raw.WellFormed ∧
        Metamodel.raw.mode Metamodel.Edge.args = .bag ∧
        Metamodel.vocabulary.embed ⟨.total, arrowBinding Metamodel.Edge.args⟩ ∈
          Metamodel.raw.declarations ∧
        Metamodel.vocabulary.embed (setValuedFormula Metamodel.Edge.args) ∉
          Metamodel.raw.declarations ∧
        Fintype.card Metamodel.Node = 11 ∧
        Metamodel.edges.length = 13)
      ⟨Metamodel.wellFormed,
        Metamodel.args_bag_total.1,
        Metamodel.args_bag_total.2,
        Metamodel.args_no_setValued,
        Metamodel.eleven_nodes,
        Metamodel.thirteen_arrows⟩,
    -- 9. `Metamodel.Examples.nameDiagram true` and `false` satisfy `NameDiscipline`
    accept (P := Metamodel.NameDiscipline (Metamodel.Examples.nameContext true)
          (Metamodel.Examples.nameDiagram true) ∧
        Metamodel.NameDiscipline (Metamodel.Examples.nameContext false)
          (Metamodel.Examples.nameDiagram false))
      ⟨Metamodel.Examples.names_valid true,
        Metamodel.Examples.names_valid false⟩,
    -- 10. `NameExamples.reservedUser` / `wrongPredefined` satisfy `NameDiscipline` (both fail)
    reject (P := Metamodel.NameDiscipline Metamodel.Examples.reservedUser
          (Metamodel.Examples.nameDiagram false) ∨
        Metamodel.NameDiscipline Metamodel.Examples.wrongPredefined
          (Metamodel.Examples.nameDiagram true))
      (fun h => h.elim
        Metamodel.Examples.reserved_user_rejected
        Metamodel.Examples.wrong_predefined_rejected),
    -- 11. `isolatedFormula` / `repeatedFormula` keep isolated vertex / repeated arguments
    accept (P := Examples.isolatedFormula.binding.obj .center = Examples.Class.one ∧
        Examples.repeatedFormula.binding.map (DPGraph.Predicates.Arity.InEdge.edge 0) =
          Examples.repeatedFormula.binding.map (DPGraph.Predicates.Arity.InEdge.edge 1))
      ⟨Examples.isolated_vertex,
        Examples.repeated_arguments⟩,
    -- 12. `IntegerRealization`: `decode (encode (-5)) = -5` and `extract` on singleton/empty/multiple/wrong domain
    accept (P := Telematics.Examples.integers.decode (Telematics.Examples.integers.encode (-5)) = -5 ∧
        Telematics.Examples.integers.extract {Telematics.Examples.integers.encode (-5)} = some (-5) ∧
        Telematics.Examples.integers.extract ∅ = none ∧
        Telematics.Examples.integers.extract
          {Telematics.Examples.integers.encode 2, Telematics.Examples.integers.encode 3} = none ∧
        Telematics.Examples.integers.extract {Sum.inl false} = none)
      ⟨Telematics.Examples.integers.decode_encode (-5),
        Telematics.Examples.integers.extract_encoded (-5),
        Telematics.Examples.integers.extract_empty,
        Telematics.Examples.integers.extract_multiple
          (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _)) (by decide),
        Telematics.Examples.integers.extract_wrong_domain (by rintro ⟨n, hn⟩; cases hn)⟩,
    -- 13. `FormalCD.Telematics.raw`: 4 classes, 5 arrows, 12 distinct effective declarations, `WellFormed`
    accept (P := Fintype.card Telematics.Node = 4 ∧
        Telematics.edges.length = 5 ∧
        Telematics.edges.Nodup ∧
        Fintype.card {f // f ∈ Telematics.raw.declarations} = 12 ∧
        Telematics.raw.WellFormed)
      ⟨Telematics.four_classes,
        Telematics.five_arrows,
        Telematics.edges_nodup,
        Telematics.twelve_effective_formulas,
        Telematics.wellFormed⟩,
    -- 14. `Telematics` model `(served=true, ecu=2, display=3)` holds
    accept (P := (Telematics.interpretation Telematics.Examples.integers).IsModel
        Telematics.diagram.toDPGraph (Telematics.Examples.modelMap true 2 3))
      Telematics.Examples.model.property,
    -- 15. `Telematics` model `(served=true, ecu=2, display=2)` holds
    accept (P := (Telematics.interpretation Telematics.Examples.integers).IsModel
        Telematics.diagram.toDPGraph (Telematics.Examples.modelMap true 2 2))
      ((Telematics.Examples.model_iff true 2 2).mpr (by intro _; decide)),
    -- 16. `Telematics` model `(served=true, ecu=3, display=2)` fails
    reject (P := (Telematics.interpretation Telematics.Examples.integers).IsModel
        Telematics.diagram.toDPGraph (Telematics.Examples.modelMap true 3 2))
      (fun h => Telematics.Examples.lower_not_vc (h _ (Telematics.declared .vc))),
    -- 17. `Telematics` model `(served=false, ecu=3, display=2)` holds (vacuous guard)
    accept (P := (Telematics.interpretation Telematics.Examples.integers).IsModel
        Telematics.diagram.toDPGraph (Telematics.Examples.modelMap false 3 2))
      Telematics.Examples.unserved_model,
    -- 18. `Telematics` negative versions: `(true, -2, -1)` holds and `(true, -1, -2)` fails
    accept (P := (Telematics.interpretation Telematics.Examples.integers).IsModel
          Telematics.diagram.toDPGraph (Telematics.Examples.modelMap true (-2) (-1)) ∧
        ¬ (Telematics.interpretation Telematics.Examples.integers).IsModel
          Telematics.diagram.toDPGraph (Telematics.Examples.modelMap true (-1) (-2)))
      ⟨(Telematics.Examples.model_iff true (-2) (-1)).mpr (by intro _; decide),
        fun h => (by decide : ¬ (-1 : Int) ≤ -2)
          ((Telematics.Examples.model_iff true (-1) (-2)).mp h rfl)⟩,
    -- 19. Guarded `< / = / !=` comparators on served `(2, 3)` and unserved `(3, 2)`
    accept (P := GuardedRel (· < ·) true 2 3 ∧
        ¬ GuardedRel (· = ·) true 2 3 ∧
        GuardedRel (· ≠ ·) true 2 3 ∧
        GuardedRel (· < ·) false 3 2 ∧
        GuardedRel (· = ·) false 3 2 ∧
        GuardedRel (· ≠ ·) false 3 2)
      ⟨(guardedRel_iff (· < ·) true 2 3).mpr (by intro _; decide),
        fun h => (by decide : (2 : Int) ≠ 3) ((guardedRel_iff (· = ·) true 2 3).mp h rfl),
        (guardedRel_iff (· ≠ ·) true 2 3).mpr (by intro _; decide),
        (guardedRel_iff (· < ·) false 3 2).mpr (by intro h; cases h),
        (guardedRel_iff (· = ·) false 3 2).mpr (by intro h; cases h),
        (guardedRel_iff (· ≠ ·) false 3 2).mpr (by intro h; cases h)⟩ ]

theorem observations_exact :
    observations = [1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1] := rfl

def main : IO Unit :=
  IO.println observations
