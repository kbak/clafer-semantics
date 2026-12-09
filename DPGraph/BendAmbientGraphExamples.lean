module

public import DPGraph.Predicates.SemanticGraph

/-!
Independent subset/span witnesses for SoSyM §6.1.1 and B.4 Definition 6.
The ambient object is retained across overlapping subsets and changes of carrier
presentation. Parallel links retain separate identities. Every graph vertex,
including an isolated one, receives an actual subset.
-/

@[expose] public section

namespace DPGraph.BendAmbientGraphExamples

open CategoryTheory

inductive OtherUnit where
  | sole

def singletonEmbedding (b : Bool) (_ : Unit) : Bool := b
def alternateEmbedding (_ : OtherUnit) : Bool := false

-- [proof->req~setmap-semantic-graph~1]
theorem singleton_injective (b : Bool) : Function.Injective (singletonEmbedding b) :=
  fun _ _ _ => Subsingleton.elim _ _

theorem alternate_injective : Function.Injective alternateEmbedding := by
  intro x y _
  cases x
  cases y
  rfl

-- [proof->req~setmap-semantic-graph~1]
theorem alternate_same_extent : Set.range (singletonEmbedding false) = Set.range alternateEmbedding := by
  ext b
  constructor
  · rintro ⟨_,rfl⟩
    exact ⟨.sole,rfl⟩
  · rintro ⟨_,rfl⟩
    exact ⟨(),rfl⟩

-- [proof->req~setmap-semantic-graph~1]
theorem overlap : false ∈ ({false} : Set Bool) ∧ false ∈ (Set.univ : Set Bool) := ⟨rfl,trivial⟩

theorem distinct_singletons : ({false} : Set Bool) ≠ {true} := by
  intro h
  have : false ∈ ({true} : Set Bool) := h ▸ (rfl : false ∈ ({false} : Set Bool))
  cases this

def relabel : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl

-- [proof->req~setmap-semantic-graph~1]
theorem relabel_preserves (b : Bool) : Bool.not (relabel b) = b := by cases b <;> rfl

theorem permuted_extent : Set.range (id : Bool → Bool) = Set.range Bool.not := by
  ext b
  constructor
  · intro _
    exact ⟨relabel b,relabel_preserves b⟩
  · intro _
    exact ⟨b,rfl⟩

-- [proof->req~setmap-semantic-graph~1]
theorem unchanged_index_moves : Bool.not false ≠ (id false : Bool) := by decide

def parallel : Span.{0,0,0} ({false} : Set Bool) (Set.univ : Set Bool) where
  Link := Bool
  source _ := ⟨false,rfl⟩
  target _ := ⟨false,trivial⟩

-- [proof->req~span-representation~1]
theorem parallel_distinct : (false : parallel.Link) ≠ true ∧
    parallel.source false = parallel.source true ∧ parallel.target false = parallel.target true :=
  ⟨Bool.false_ne_true,rfl,rfl⟩

inductive Site where
  | source
  | target
  | isolated

inductive Edge : Site → Site → Type where
  | link : Edge .source .target

instance : Quiver Site := ⟨Edge⟩

def sourceGraph : Quiv := Quiv.of Site

def vertex (b : Bool) : Site → Set Bool
  | .source => {false}
  | .target => Set.univ
  | .isolated => {b}

-- [impl->req~setmap-semantic-graph~1]
def diagram (b : Bool) : sourceGraph ⥤q Predicates.semanticGraph.{0,0} Bool where
  obj := vertex b
  map edge := match edge with | .link => parallel

-- [proof->req~setmap-semantic-graph~1]
theorem isolated_binding (b : Bool) : (diagram b).obj .isolated = ({b} : Set Bool) := rfl

theorem different_full_bindings : diagram false ≠ diagram true := by
  intro h
  exact distinct_singletons (congrArg (fun d => d.obj .isolated) h)

/-- Both bindings have exactly the same edge and endpoint actions. -/
-- [proof->req~dpgraph-core~1]
theorem same_incident_actions :
    (diagram false).obj .source = (diagram true).obj .source ∧
    (diagram false).obj .target = (diagram true).obj .target ∧
    (diagram false).map Edge.link = (diagram true).map Edge.link := ⟨rfl,rfl,rfl⟩

def presentationCarrier : Site → Type
  | .source => Unit
  | .target => Bool
  | .isolated => Bool

def invalidPresentation : (v : Site) → presentationCarrier v → Bool
  | .source => fun _ => false
  | .target => id
  | .isolated => fun _ => false

-- [proof->req~setmap-semantic-graph~1]
theorem invalid_isolated_rejected : ¬ ∀ v, Function.Injective (invalidPresentation v) := by
  intro h
  exact Bool.false_ne_true (h .isolated (a₁ := false) (a₂ := true) rfl)

-- [proof->req~setmap-semantic-graph~1]
theorem arbitrary_subset {U : Type} (A : Set U) : Function.Injective (Subtype.val : A → U) :=
  Subtype.val_injective

theorem empty_subset : IsEmpty (∅ : Set Bool) := inferInstance

def natural : Span.{0,0,0} (Set.univ : Set Nat) (Set.univ : Set Nat) := Span.ofFunction id

-- [proof->req~span-representation~1]
theorem natural_link (n : Nat) : (natural.target ⟨n,trivial⟩).val = n := rfl

def isolatedSubset (b : Bool) : Set Bool := (diagram b).obj .isolated

def isolatedValue (b : Bool) : Bool := (⟨b,rfl⟩ : isolatedSubset b).val

def boolTag (b : Bool) : Nat := if b then 1 else 0

-- [impl->req~predicate-examples~1]
def observations : List Nat :=
  [boolTag (relabel false),boolTag (Bool.not (relabel false)),
   boolTag (isolatedValue false),boolTag (isolatedValue true),
   boolTag (false : parallel.Link),boolTag (true : parallel.Link),
   (natural.target ⟨5,trivial⟩).val]

-- [proof->req~predicate-examples~1]
theorem observations_eq : observations = [1,0,0,1,0,1,5] := rfl

end DPGraph.BendAmbientGraphExamples
