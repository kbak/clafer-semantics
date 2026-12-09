module

public import DPGraph.BendMorphism
public import DPGraph.Pushout.Models

/-!
Ordinary whole-model amalgamation over a supplied carrier pushout.
SoSyM B.4 Definitions 9–10 and abstract B.5 Theorem 3. There are two parallel
loops at zero and infinitely many isolated vertices. Meanings constrain edge
actions while the inverse laws must also retain every isolated vertex.
-/

@[expose] public section

namespace DPGraph.BendModelAmalgamationExamples

open CategoryTheory CategoryTheory.Limits BendMorphism

abbrev carrier : Graph where
  Vertex := Nat
  Edge := Bool
  source _ := 0
  target _ := 0

abbrev signature : Signature := signatureOf (fun (_ : Unit) => carrier)

def formula : Formula signature carrier.carrier := ⟨(),Prefunctor.id _⟩

abbrev common : DPGraph signature := ⟨carrier.carrier,∅⟩
abbrev side : DPGraph signature := ⟨carrier.carrier,{formula}⟩

def collapse : Map carrier carrier where
  code := ⟨fun _ => (0 : Nat),id⟩
  valid := ⟨fun _ => rfl,fun _ => rfl⟩

def collapseHom : Hom common side where
  toPrefunctor := collapse.toPrefunctor
  preserves := by intro φ h; exact h.elim

def identityHom : Hom common side where
  toPrefunctor := Prefunctor.id _
  preserves := by intro φ h; exact h.elim

def cocone : Pushout.CarrierCocone collapseHom identityHom :=
  PushoutCocone.mk (𝟙 carrier.carrier) collapse.toPrefunctor rfl

def carrierIsColimit : IsColimit cocone := by
  apply PushoutCocone.isColimitAux'
  intro d
  refine ⟨d.inl,?_,?_,?_⟩
  · exact Category.id_comp d.inl
  · exact d.condition.trans (Prefunctor.id_comp d.inr)
  · intro m hl _
    exact (Category.id_comp m).symm.trans hl

def swap : Map carrier carrier where
  code := ⟨id,Bool.not⟩
  valid := ⟨fun _ => rfl,fun _ => rfl⟩

def loop (e : Bool) : @Quiver.Hom carrier.carrier carrier.carrier.str' (0 : Nat) (0 : Nat) := ⟨e,rfl,rfl⟩

-- [impl->req~dpgraph-model-amalgamation~1]
def interpretation : Interpretation signature carrier.carrier where
  meaning _ := {b | ∀ e : Bool, (b.map (loop e)).val = !e}

def leftModel : interpretation.Model side :=
  ⟨swap.toPrefunctor,by
    intro φ h
    change φ = formula at h
    subst φ
    intro e
    rfl⟩

def rightModel : interpretation.Model side :=
  ⟨collapse.toPrefunctor.comp swap.toPrefunctor,by
    intro φ h
    change φ = formula at h
    subst φ
    intro e
    rfl⟩

-- [proof->req~dpgraph-model-amalgamation~1]
def compatible : Pushout.CompatibleModels interpretation collapseHom identityHom :=
  ⟨(leftModel,rightModel),Subtype.ext rfl⟩

abbrev unionGraph := Pushout.obj collapseHom identityHom cocone

/-- An explicit executable representative of the actual carrier mediator. -/
def wholeModel : interpretation.Model unionGraph :=
  ⟨swap.toPrefunctor,by
    intro φ h
    rcases h with ⟨ψ,hψ,rfl⟩ | ⟨ψ,hψ,rfl⟩
    all_goals
      change ψ = formula at hψ
      subst ψ
      intro e
      rfl⟩

-- [proof->req~dpgraph-model-amalgamation~1]
noncomputable def amalgamated : interpretation.Model unionGraph :=
  (Pushout.modelEquiv collapseHom identityHom cocone interpretation carrierIsColimit).symm compatible

/-- Tie the executable observations to the model returned by the equivalence. -/
-- [proof->req~dpgraph-model-amalgamation~1]
theorem amalgamated_eq : amalgamated = wholeModel := by
  apply (Pushout.modelEquiv collapseHom identityHom cocone interpretation carrierIsColimit).injective
  change (Pushout.modelEquiv collapseHom identityHom cocone interpretation carrierIsColimit) ((Pushout.modelEquiv collapseHom identityHom cocone interpretation carrierIsColimit).symm compatible) = _
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  apply Prod.ext
  · rw [Pushout.modelEquiv_fst]
    rfl
  · rw [Pushout.modelEquiv_snd]
    rfl

-- [proof->req~dpgraph-model-amalgamation~1]
theorem right_inverse :
    Pushout.modelEquiv collapseHom identityHom cocone interpretation carrierIsColimit amalgamated = compatible :=
  Equiv.apply_symm_apply _ _

-- [proof->req~dpgraph-model-amalgamation~1]
theorem left_inverse :
    (Pushout.modelEquiv collapseHom identityHom cocone interpretation carrierIsColimit).symm
      (Pushout.modelEquiv collapseHom identityHom cocone interpretation carrierIsColimit wholeModel) = wholeModel :=
  Equiv.symm_apply_apply _ _

theorem restriction_left : interpretation.reduct (Pushout.inl collapseHom identityHom cocone) amalgamated = leftModel := by
  rw [amalgamated_eq]
  rfl

theorem restriction_right : interpretation.reduct (Pushout.inr collapseHom identityHom cocone) amalgamated = rightModel := by
  rw [amalgamated_eq]
  rfl

/-- The mutation still satisfies both declaration images and preserves edge actions. -/
def wrongModel : interpretation.Model unionGraph :=
  ⟨collapse.toPrefunctor.comp swap.toPrefunctor,by
    intro φ h
    rcases h with ⟨ψ,hψ,rfl⟩ | ⟨ψ,hψ,rfl⟩
    all_goals
      change ψ = formula at hψ
      subst ψ
      intro e
      rfl⟩

-- [proof->req~dpgraph-model-amalgamation~1]
theorem wrong_reconstruction : wrongModel ≠ amalgamated := by
  rw [amalgamated_eq]
  intro h
  have bad : (0 : Nat) = 5 := congrArg (fun m => m.val.obj (5 : Nat)) h
  contradiction

-- [proof->req~dpgraph-model-amalgamation~1]
theorem incompatible : interpretation.reduct collapseHom leftModel ≠ interpretation.reduct identityHom leftModel := by
  intro h
  have bad : (0 : Nat) = 5 := congrArg (fun m => m.val.obj (5 : Nat)) h
  contradiction

theorem nonidentity : collapse.toPrefunctor ≠ Prefunctor.id carrier.carrier := by
  intro h
  have bad : (0 : Nat) = 5 := congrArg (fun m => m.obj (5 : Nat)) h
  contradiction

theorem parallel_distinct : (wholeModel.val.map (loop false)).val ≠ (wholeModel.val.map (loop true)).val := by decide

-- [proof->req~dpgraph-model-amalgamation~1]
theorem every_isolated (n : Nat) : wholeModel.val.obj n = n := rfl

def boolTag (b : Bool) : Nat := if b then 1 else 0

-- [impl->req~predicate-examples~1]
def observations : List Nat :=
  [wholeModel.val.obj (5 : Nat),boolTag (wholeModel.val.map (loop false)).val,
   boolTag (wholeModel.val.map (loop true)).val,
   (interpretation.reduct (Pushout.inl collapseHom identityHom cocone) wholeModel).val.obj (5 : Nat),
   (interpretation.reduct (Pushout.inr collapseHom identityHom cocone) wholeModel).val.obj (5 : Nat)]

-- [proof->req~dpgraph-model-amalgamation~1]
theorem observations_eq : observations = [5,1,0,5,0] := rfl

end DPGraph.BendModelAmalgamationExamples
