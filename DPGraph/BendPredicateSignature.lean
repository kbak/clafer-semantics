module

public import DPGraph.BendMorphism
public import DPGraph.Predicates.Signature

/-!
# Typed predicate arities and full bindings

SoSyM Table 3, A.1, §6.1.1–2/Figure 21 and B.4 Definitions 6–9, with the
accepted Q8 common-target correction. These total-edge shapes model the native
constructors explicitly. Symbol and range payloads use the existing mathematical
schema unchanged; no range feasibility or positive-family-size condition is added.

The correspondence retains every vertex and edge observation of arbitrary
carrier bindings. Empty families retain their center, and distinct argument
edges may have equal images. No predicate meanings are assigned here. As with
the general total-edge correspondence, this is not a verified source translation.
-/

@[expose] public section

universe v e

namespace DPGraph.BendPredicateSignature

open CategoryTheory BendMorphism Predicates.Arity

/-- Native finite positions: no positions at zero, or first/next at successor. -/
inductive Index : Nat → Type where
  | zero {n : Nat} : Index (n + 1)
  | next {n : Nat} : Index n → Index (n + 1)

/-- The empty native carrier has exactly the zero-position interpretation. -/
-- [proof->req~predicate-arities~1]
def indexEmptyEquiv : Index 0 ≃ Empty where
  toFun x := nomatch x
  invFun := Empty.elim
  left_inv x := nomatch x
  right_inv x := Empty.elim x

/-- One native Step is exactly a first position or a position in the smaller carrier. -/
-- [proof->req~predicate-arities~1]
def indexStepEquiv (n : Nat) : Index (n + 1) ≃ Option (Index n) where
  toFun | .zero => none | .next x => some x
  invFun | none => .zero | some x => .next x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

-- [proof->req~predicate-arities~1]
noncomputable def indexEquiv : (n : Nat) → Index n ≃ Fin n
  | 0 =>
    { toFun x := nomatch x
      invFun := Fin.elim0
      left_inv x := nomatch x
      right_inv x := Fin.elim0 x }
  | n + 1 =>
    { toFun | .zero => 0 | .next i => (indexEquiv n i).succ
      invFun := Fin.cases .zero (fun i => .next ((indexEquiv n).symm i))
      left_inv x := by
        cases x with
        | zero => rfl
        | next i => exact congrArg Index.next ((indexEquiv n).left_inv i)
      right_inv := Fin.cases rfl (fun i => congrArg Fin.succ ((indexEquiv n).right_inv i)) }

def Fan (n : Nat) := Option (Index n)

inductive TriangleArrow where
  | first | second | direct

-- [impl->req~predicate-arities~1]
def unary : Graph where
  Vertex := Unary
  Edge := Unit
  source _ := .source
  target _ := .target

-- [impl->req~predicate-arities~1]
def opposite : Graph where
  Vertex := Opposite
  Edge := Bool
  source | false => .left | true => .right
  target | false => .right | true => .left

-- [impl->req~predicate-arities~1]
def triangle : Graph where
  Vertex := Triangle
  Edge := TriangleArrow
  source | .first => .first | .second => .middle | .direct => .first
  target | .first => .middle | .second => .last | .direct => .last

-- [impl->req~predicate-arities~1]
def fanOut (n : Nat) : Graph where
  Vertex := Fan n
  Edge := Index n
  source _ := none
  target i := some i

-- [impl->req~predicate-arities~1]
def fanIn (n : Nat) : Graph where
  Vertex := Fan n
  Edge := Index n
  source i := some i
  target _ := none

/-- The shared symbol schema retains every family index and range payload. -/
-- [impl->req~predicate-arities~1]
def arity : Predicates.Symbol → Graph
  | .inverse => opposite
  | .commutation => triangle
  | .key n => fanOut n
  | .cover n | .disjoint n => fanIn n
  | .setValued | .total | .singleValued | .inclusion
  | .targetMultiplicity _ | .sourceMultiplicity _ => unary

def signature : Signature := signatureOf arity

/-- Vertex and total-edge equivalences preserving their actual incidence. -/
structure GraphEquiv (G H : Graph) where
  vertex : G.Vertex ≃ H.Vertex
  edge : G.Edge ≃ H.Edge
  source_eq : ∀ x, H.source (edge x) = vertex (G.source x)
  target_eq : ∀ x, H.target (edge x) = vertex (G.target x)

namespace GraphEquiv

variable {G H : Graph}

def toMap (a : GraphEquiv G H) : Map G H :=
  ⟨⟨a.vertex,a.edge⟩,a.source_eq,a.target_eq⟩

def fromMap (a : GraphEquiv G H) : Map H G where
  code := ⟨a.vertex.symm,a.edge.symm⟩
  valid := by
    constructor
    · intro x
      apply a.vertex.injective
      simpa only [Equiv.apply_symm_apply] using (a.source_eq (a.edge.symm x)).symm
    · intro x
      apply a.vertex.injective
      simpa only [Equiv.apply_symm_apply] using (a.target_eq (a.edge.symm x)).symm

theorem left_inverse (a : GraphEquiv G H) : a.toMap.comp a.fromMap = Map.id G := by
  apply (Map.same_iff_eq _ _).mp
  exact ⟨a.vertex.left_inv,a.edge.left_inv⟩

theorem right_inverse (a : GraphEquiv G H) : a.fromMap.comp a.toMap = Map.id H := by
  apply (Map.same_iff_eq _ _).mp
  exact ⟨a.vertex.right_inv,a.edge.right_inv⟩

end GraphEquiv

-- [proof->req~predicate-arities~1]
def unaryEquiv : GraphEquiv unary (Graph.ofQuiver Predicates.Arity.unary) where
  vertex := Equiv.refl _
  edge :=
    { toFun _ := ⟨.source,.target,.arrow⟩
      invFun x := by cases x with | mk x rest => cases rest with | mk y h => cases h; exact ()
      left_inv x := by cases x; rfl
      right_inv x := by cases x with | mk x rest => cases rest with | mk y h => cases h; rfl }
  source_eq _ := rfl
  target_eq _ := rfl

-- [proof->req~predicate-arities~1]
def oppositeEquiv : GraphEquiv opposite (Graph.ofQuiver Predicates.Arity.opposite) where
  vertex := Equiv.refl _
  edge :=
    { toFun | false => ⟨.left,.right,.forward⟩ | true => ⟨.right,.left,.backward⟩
      invFun x := by
        rcases x with ⟨x,y,h⟩
        cases h with | forward => exact false | backward => exact true
      left_inv x := by cases x <;> rfl
      right_inv x := by rcases x with ⟨x,y,h⟩; cases h <;> rfl }
  source_eq x := by cases x <;> rfl
  target_eq x := by cases x <;> rfl

-- [proof->req~predicate-arities~1]
def triangleEquiv : GraphEquiv triangle (Graph.ofQuiver Predicates.Arity.triangle) where
  vertex := Equiv.refl _
  edge :=
    { toFun
        | .first => ⟨.first,.middle,.first⟩
        | .second => ⟨.middle,.last,.second⟩
        | .direct => ⟨.first,.last,.direct⟩
      invFun x := by
        rcases x with ⟨x,y,h⟩
        cases h with | first => exact .first | second => exact .second | direct => exact .direct
      left_inv x := by cases x <;> rfl
      right_inv x := by rcases x with ⟨x,y,h⟩; cases h <;> rfl }
  source_eq x := by cases x <;> rfl
  target_eq x := by cases x <;> rfl

-- [proof->req~predicate-arities~1]
noncomputable def fanOutEquiv (n : Nat) : GraphEquiv (fanOut n) (Graph.ofQuiver (Predicates.Arity.fanOut n)) where
  vertex :=
    { toFun | none => .center | some i => .member (indexEquiv n i)
      invFun | .center => none | .member i => some ((indexEquiv n).symm i)
      left_inv x := by cases x <;> simp only [Equiv.symm_apply_apply] <;> rfl
      right_inv x := by cases x <;> simp only [Equiv.apply_symm_apply] <;> rfl }
  edge :=
    { toFun i := ⟨.center,.member (indexEquiv n i),.edge (indexEquiv n i)⟩
      invFun x := by rcases x with ⟨x,y,h⟩; cases h with | edge i => exact (indexEquiv n).symm i
      left_inv x := (indexEquiv n).left_inv x
      right_inv x := by
        rcases x with ⟨x,y,h⟩
        cases h with
        | edge i => exact congrArg (fun j => (⟨FanOut.center,⟨FanOut.member j,OutEdge.edge j⟩⟩ :
            (Graph.ofQuiver (Predicates.Arity.fanOut n)).Edge)) ((indexEquiv n).right_inv i) }
  source_eq _ := rfl
  target_eq _ := rfl

-- [proof->req~predicate-arities~1]
noncomputable def fanInEquiv (n : Nat) : GraphEquiv (fanIn n) (Graph.ofQuiver (Predicates.Arity.fanIn n)) where
  vertex :=
    { toFun | none => .center | some i => .member (indexEquiv n i)
      invFun | .center => none | .member i => some ((indexEquiv n).symm i)
      left_inv x := by cases x <;> simp only [Equiv.symm_apply_apply] <;> rfl
      right_inv x := by cases x <;> simp only [Equiv.apply_symm_apply] <;> rfl }
  edge :=
    { toFun i := ⟨.member (indexEquiv n i),.center,.edge (indexEquiv n i)⟩
      invFun x := by rcases x with ⟨x,y,h⟩; cases h with | edge i => exact (indexEquiv n).symm i
      left_inv x := (indexEquiv n).left_inv x
      right_inv x := by
        rcases x with ⟨x,y,h⟩
        cases h with
        | edge i => exact congrArg (fun j => (⟨FanIn.member j,⟨FanIn.center,InEdge.edge j⟩⟩ :
            (Graph.ofQuiver (Predicates.Arity.fanIn n)).Edge)) ((indexEquiv n).right_inv i) }
  source_eq _ := rfl
  target_eq _ := rfl

-- [proof->req~predicate-arities~1]
noncomputable def arityEquiv (p : Predicates.Symbol) :
    GraphEquiv (arity p) (Graph.ofQuiver (Predicates.signature.arity p)) :=
  match p with
  | .inverse => oppositeEquiv
  | .commutation => triangleEquiv
  | .key n => fanOutEquiv n
  | .cover n | .disjoint n => fanInEquiv n
  | .setValued | .total | .singleValued | .inclusion
  | .targetMultiplicity _ | .sourceMultiplicity _ => unaryEquiv

noncomputable def toOriginal (p : Predicates.Symbol) : (arity p).carrier ⥤q Predicates.signature.arity p :=
  (arityEquiv p).toMap.toPrefunctor.comp (Graph.toOriginal _)

noncomputable def fromOriginal (p : Predicates.Symbol) : Predicates.signature.arity p ⥤q (arity p).carrier :=
  (Graph.fromOriginal _).comp (arityEquiv p).fromMap.toPrefunctor

-- [proof->req~predicate-arities~1]
theorem native_roundtrip (p : Predicates.Symbol) :
    (toOriginal p).comp (fromOriginal p) = Prefunctor.id (arity p).carrier := by
  unfold toOriginal fromOriginal
  rw [Prefunctor.comp_assoc, ← Prefunctor.comp_assoc (Graph.toOriginal _), Graph.flattened_roundtrip]
  rw [Prefunctor.id_comp, ← Map.to_comp, (arityEquiv p).left_inverse, Map.to_id]

-- [proof->req~predicate-arities~1]
theorem original_roundtrip (p : Predicates.Symbol) :
    (fromOriginal p).comp (toOriginal p) = Prefunctor.id (Predicates.signature.arity p) := by
  unfold toOriginal fromOriginal
  rw [Prefunctor.comp_assoc, ← Prefunctor.comp_assoc (arityEquiv p).fromMap.toPrefunctor]
  rw [← Map.to_comp, (arityEquiv p).right_inverse, Map.to_id, Prefunctor.id_comp, Graph.original_roundtrip]

/-- Every full graph binding corresponds, with no injectivity requirement. -/
-- [proof->req~predicate-arities~1]
-- [proof->req~dpgraph-core~1]
noncomputable def bindingEquiv (p : Predicates.Symbol) (G : Graph.{v,e}) :
    Map (arity p) G ≃ (Predicates.signature.arity p ⥤q G.carrier) where
  toFun b := (fromOriginal p).comp b.toPrefunctor
  invFun b := Map.fromPrefunctor ((toOriginal p).comp b)
  left_inv b := by
    apply Map.equivalence.injective
    change (Map.fromPrefunctor ((toOriginal p).comp ((fromOriginal p).comp b.toPrefunctor))).toPrefunctor = b.toPrefunctor
    rw [Map.to_from, ← Prefunctor.comp_assoc, native_roundtrip, Prefunctor.id_comp]
  right_inv b := by
    change (fromOriginal p).comp (Map.fromPrefunctor ((toOriginal p).comp b)).toPrefunctor = b
    rw [Map.to_from, ← Prefunctor.comp_assoc, original_roundtrip, Prefunctor.id_comp]

-- [proof->req~dpgraph-core~1]
theorem binding_full (p : Predicates.Symbol) {G : Graph.{v,e}} (b : Map (arity p) G) :
    (toOriginal p).comp (bindingEquiv p G b) = b.toPrefunctor := by
  change (toOriginal p).comp ((fromOriginal p).comp b.toPrefunctor) = _
  rw [← Prefunctor.comp_assoc,native_roundtrip,Prefunctor.id_comp]

-- [proof->req~predicate-arities~1]
theorem binding_vertex (p : Predicates.Symbol) {G : Graph.{v,e}}
    (b : Map (arity p) G) (x : (arity p).Vertex) :
    (bindingEquiv p G b).obj ((toOriginal p).obj x) = b.code.vertex x :=
  congrArg (fun f => f.obj x) (binding_full p b)

-- [proof->req~predicate-arities~1]
theorem binding_edge (p : Predicates.Symbol) {G : Graph.{v,e}}
    (b : Map (arity p) G) (x : (arity p).Edge) :
    ((bindingEquiv p G b).map ((toOriginal p).map
      (⟨x,rfl,rfl⟩ : ((arity p).source x : (arity p).carrier) ⟶ (arity p).target x))).val =
      b.code.edge x :=
  congrArg (fun f => (f.map (⟨x,rfl,rfl⟩ :
    ((arity p).source x : (arity p).carrier) ⟶ (arity p).target x)).val) (binding_full p b)

/-- Equal argument images remain equal; no edge-injectivity condition is hidden. -/
-- [proof->req~predicate-arities~1]
theorem repeated_edges (p : Predicates.Symbol) {G : Graph.{v,e}}
    (b : Map (arity p) G) (x y : (arity p).Edge) :
    ((bindingEquiv p G b).map ((toOriginal p).map
      (⟨x,rfl,rfl⟩ : ((arity p).source x : (arity p).carrier) ⟶ (arity p).target x))).val =
      ((bindingEquiv p G b).map ((toOriginal p).map
        (⟨y,rfl,rfl⟩ : ((arity p).source y : (arity p).carrier) ⟶ (arity p).target y))).val ↔
      b.code.edge x = b.code.edge y := by
  rw [binding_edge,binding_edge]

-- [proof->req~predicate-arities~1]
theorem fan_zero_center (x : Fan 0) : x = none := by
  cases x with
  | none => rfl
  | some i => cases i

-- [proof->req~predicate-arities~1]
theorem fan_zero_no_edges (x : Index 0) : False := nomatch x

-- [proof->req~predicate-arities~1]
theorem key_zero_center {G : Graph.{v,e}} (b : Map (arity (.key 0)) G) :
    (bindingEquiv (.key 0) G b).obj .center = b.code.vertex none :=
  binding_vertex (.key 0) b none

-- [proof->req~predicate-arities~1]
theorem cover_zero_center {G : Graph.{v,e}} (b : Map (arity (.cover 0)) G) :
    (bindingEquiv (.cover 0) G b).obj .center = b.code.vertex none :=
  binding_vertex (.cover 0) b none

-- [proof->req~predicate-arities~1]
theorem disjoint_zero_center {G : Graph.{v,e}} (b : Map (arity (.disjoint 0)) G) :
    (bindingEquiv (.disjoint 0) G b).obj .center = b.code.vertex none :=
  binding_vertex (.disjoint 0) b none

/-- The complete typed formula retains its original symbol, including payloads. -/
-- [proof->req~predicate-arities~1]
-- [proof->req~dpgraph-core~1]
noncomputable def formulaEquiv (G : Graph.{v,e}) :
    (Σ p : Predicates.Symbol, Map (arity p) G) ≃ DPGraph.Formula Predicates.signature G.carrier where
  toFun x := ⟨x.1,bindingEquiv x.1 G x.2⟩
  invFun x := ⟨x.symbol,(bindingEquiv x.symbol G).symm x.binding⟩
  left_inv x := by
    rcases x with ⟨p,b⟩
    exact congrArg (Sigma.mk p) ((bindingEquiv p G).left_inv b)
  right_inv x := by
    rcases x with ⟨p,b⟩
    exact congrArg (DPGraph.Formula.mk p) ((bindingEquiv p G).right_inv b)

-- [proof->req~predicate-arities~1]
theorem formula_symbol (G : Graph.{v,e}) (p : Predicates.Symbol) (b : Map (arity p) G) :
    (formulaEquiv G ⟨p,b⟩).symbol = p := rfl

-- [proof->req~predicate-arities~1]
theorem formula_inverse_symbol (G : Graph.{v,e}) (x : DPGraph.Formula Predicates.signature G.carrier) :
    ((formulaEquiv G).symm x).1 = x.symbol := rfl

end DPGraph.BendPredicateSignature
