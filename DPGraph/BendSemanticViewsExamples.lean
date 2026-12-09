module

public import DPGraph.BendAmbientGraph

/-! Independent ordinary span/full-binding examples, SoSyM B.1/B.4.
The comparison imports existing span semantics, not the new view model.
The native swap-negative witness checks the explicit reflexive head path;
Lean additionally proves inequality of the complete ordinary spans. No native
proof irrelevance or normalization of arbitrary universe paths is inferred. -/

@[expose] public section
namespace DPGraph.BendSemanticViewsExamples
open CategoryTheory BendAmbientGraph

-- A checked regression: duplicate support witnesses are not new semantic links.
def vertex : Vertex Unit := ⟨Unit,id⟩
def one : Arrow Unit := ⟨vertex,vertex,Unit,Unit,(fun _ => ⟨()⟩),(fun _ => ⟨()⟩),(fun _ => ())⟩
def two : Arrow Unit := ⟨vertex,vertex,Bool,Unit,(fun _ => ⟨()⟩),(fun _ => ⟨()⟩),(fun _ => ())⟩
theorem vertex_valid : vertex.Valid := by rintro ⟨a⟩ ⟨b⟩ _; cases a; cases b; rfl
theorem one_valid : one.Valid := ⟨vertex_valid,vertex_valid,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
theorem two_valid : two.Valid := ⟨vertex_valid,vertex_valid,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

-- [proof->req~span-representation~1]
theorem raw_descriptors_unequal : one ≠ two := by
 intro h
 have hT : Unit = Bool := congrArg Arrow.Support h
 have hs : Subsingleton Bool := hT ▸ inferInstanceAs (Subsingleton Unit)
 exact Bool.false_ne_true (hs.elim _ _)

theorem same_image : (fun i : Box Unit => ∃ _h : Box Unit, Box.mk () = i) =
    (fun i : Box Unit => ∃ _h : Box Bool, Box.mk () = i) := by
 funext i
 apply propext
 constructor
 · rintro ⟨_,h⟩; exact ⟨⟨false⟩,h⟩
 · rintro ⟨_,h⟩; exact ⟨⟨()⟩,h⟩

def constant (P : Box Unit → Prop) : Span vertex.extent vertex.extent :=
  ⟨Subtype P,fun _ => ⟨(),⟨⟨()⟩,rfl⟩⟩,fun _ => ⟨(),⟨⟨()⟩,rfl⟩⟩⟩

-- [proof->req~span-representation~1]
theorem decoded_spans_equal : one.decode one_valid = two.decode two_valid := by
  change constant (fun i : Box Unit => ∃ _h : Box Unit, Box.mk () = i) =
    constant (fun i : Box Unit => ∃ _h : Box Bool, Box.mk () = i)
  exact congrArg constant same_image

/-- Generic four-node/four-arrow shape. The distinguished formula-role vertex
is inhabited; this is not the vacuous empty-formula boundary. -/
inductive Node where | formula | signature | mapping | classifier
inductive Edge where | source | target | args | predicate

def shape : BendMorphism.Graph where
  Vertex := Node
  Edge := Edge
  source | .source | .target => .mapping | .args | .predicate => .formula
  target | .source | .target => .classifier | .args => .mapping | .predicate => .signature

def first : BendAmbientGraph.Binding shape Unit where
  map :=
    { code := ⟨fun _ => vertex,fun _ => one⟩
      valid := ⟨fun _ => rfl,fun _ => rfl⟩ }
  admitted := ⟨fun _ => vertex_valid,fun _ => one_valid⟩

def second : BendAmbientGraph.Binding shape Unit where
  map :=
    { code := ⟨fun _ => vertex,fun e => match e with | .source => two | _ => one⟩
      valid := ⟨by intro e; cases e <;> rfl,by intro e; cases e <;> rfl⟩ }
  admitted := ⟨fun _ => vertex_valid,by intro e; cases e <;> first | exact two_valid | exact one_valid⟩

-- [proof->req~dpgraph-morphisms~1]
theorem full_raw_binding_unequal : ¬ first.map.Same second.map :=
  fun same => raw_descriptors_unequal (same.2 .source)

-- [proof->req~dpgraph-morphisms~1]
theorem literal_full_decode_equal : first.decode = second.decode := by
 apply Prefunctor.ext (F := first.decode) (G := second.decode) (fun _ => rfl)
 intro x y edge
 rcases edge with ⟨e,hs,ht⟩
 subst x; subst y
 cases e with
 | source => exact decoded_spans_equal
 | target => rfl
 | args => rfl
 | predicate => rfl

-- [proof->req~setmap-semantic-graph~1]
theorem formula_extent_inhabited : Nonempty (vertex.Contains ()) ∧
    first.decode.obj .formula = vertex.extent := ⟨⟨⟨⟨()⟩,rfl⟩⟩,rfl⟩

def singleton : Span Bool Bool := ⟨Unit,fun _ => false,fun _ => false⟩
def parallel : Span Bool Bool := ⟨Bool,fun _ => false,fun _ => false⟩

-- [proof->req~span-representation~1]
theorem parallel_distinct : singleton ≠ parallel := by
  intro eq
  have hT : Unit = Bool := congrArg Span.Link eq
  have hs : Subsingleton Bool := hT ▸ inferInstanceAs (Subsingleton Unit)
  exact Bool.false_ne_true (hs.elim _ _)

/-- Only the actual target action changes. Both spans retain Bool head identities. -/
def candidate (mutated : Bool) : Span Bool Bool :=
  ⟨Bool,fun _ => false,fun x => if mutated then !x else x⟩

-- [proof->req~span-representation~1]
def swap_iso : Span.Iso (candidate false) (candidate true) where
  equiv := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  source_eq _ := rfl
  target_eq x := Bool.not_not x

-- [proof->req~span-representation~1]
theorem swap_not_literal : candidate false ≠ candidate true := by
  intro eq
  have targetEq := eq_of_heq (Span.mk.inj eq).2.2
  exact Bool.false_ne_true (congrFun targetEq false)

-- [proof->req~span-representation~1]
theorem candidate_target_exact (x : Bool) : (candidate false).target x = x := rfl

-- [proof->req~span-representation~1]
theorem candidate_mutation_rejected : ¬ (∀ x, (candidate true).target x = x) := by
  intro h
  exact Bool.false_ne_true (h false).symm

def endpoint (value : Bool) : Span Bool Bool := ⟨Unit,fun _ => false,fun _ => value⟩
-- [proof->req~span-representation~1]
theorem endpoint_changed : endpoint false ≠ endpoint true := by
  intro eq
  exact Bool.false_ne_true (congrFun (eq_of_heq (Span.mk.inj eq).2.2) ())

def isolatedShape : BendMorphism.Graph := ⟨Bool,Unit,fun _ => false,fun _ => false⟩
def loopVertex : Vertex Bool := ⟨Unit,fun _ => false⟩
def loopOne : Arrow Bool := ⟨loopVertex,loopVertex,Unit,Unit,(fun _ => ⟨()⟩),(fun _ => ⟨()⟩),(fun _ => ())⟩
def loopTwo : Arrow Bool := ⟨loopVertex,loopVertex,Bool,Unit,(fun _ => ⟨()⟩),(fun _ => ⟨()⟩),(fun _ => ())⟩
theorem loopVertex_valid : loopVertex.Valid := by rintro ⟨a⟩ ⟨b⟩ _; cases a; cases b; rfl
theorem loopOne_valid : loopOne.Valid := ⟨loopVertex_valid,loopVertex_valid,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
theorem loopTwo_valid : loopTwo.Valid := ⟨loopVertex_valid,loopVertex_valid,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

def loopConstant (P : Box Unit → Prop) : Span loopVertex.extent loopVertex.extent :=
  ⟨Subtype P,fun _ => ⟨false,⟨⟨()⟩,rfl⟩⟩,fun _ => ⟨false,⟨⟨()⟩,rfl⟩⟩⟩

theorem loop_spans_equal : loopOne.decode loopOne_valid = loopTwo.decode loopTwo_valid := by
  change loopConstant (fun i : Box Unit => ∃ _h : Box Unit, Box.mk () = i) =
    loopConstant (fun i : Box Unit => ∃ _h : Box Bool, Box.mk () = i)
  exact congrArg loopConstant same_image

def loopFirst : BendAmbientGraph.Binding isolatedShape Bool where
  map := { code := ⟨fun _ => loopVertex,fun _ => loopOne⟩, valid := ⟨fun _ => rfl,fun _ => rfl⟩ }
  admitted := ⟨fun _ => loopVertex_valid,fun _ => loopOne_valid⟩
def loopSecond : BendAmbientGraph.Binding isolatedShape Bool where
  map := { code := ⟨fun _ => loopVertex,fun _ => loopTwo⟩, valid := ⟨fun _ => rfl,fun _ => rfl⟩ }
  admitted := ⟨fun _ => loopVertex_valid,fun _ => loopTwo_valid⟩

-- [proof->req~dpgraph-morphisms~1]
theorem loop_bindings_equal : loopFirst.decode = loopSecond.decode := by
  apply Prefunctor.ext (F := loopFirst.decode) (G := loopSecond.decode) (fun _ => rfl)
  intro x y edge
  rcases edge with ⟨e,hs,ht⟩
  subst x; subst y
  exact loop_spans_equal

-- Both implementations of the fixture name the same designated Unit link.
-- Coverage and identity reflection explicitly permit the two Bool supports.
-- [proof->req~span-representation~1]
theorem duplicate_designated_identity :
    Function.Surjective (fun _ : Bool => ()) ∧
    (∀ x y : Bool, (fun _ : Bool => ()) x = (fun _ : Bool => ()) y ↔ loopTwo.key ⟨x⟩ = loopTwo.key ⟨y⟩) :=
  ⟨by intro x; cases x; exact ⟨false,rfl⟩,fun _ _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩

def isolated (changed : Bool) : isolatedShape.carrier ⥤q Predicates.semanticGraph.{0,0} Bool where
  obj x := (show Set Bool from {if changed && x then true else false})
  map edge := by
    rcases edge with ⟨edge,hs,ht⟩
    cases edge
    subst_vars
    exact ⟨Unit,fun _ => ⟨false,by simp [isolatedShape]⟩,fun _ => ⟨false,by simp [isolatedShape]⟩⟩

-- [proof->req~dpgraph-morphisms~1]
theorem isolated_changed : isolated false ≠ isolated true := by
  intro eq
  have sets : ({false} : Set Bool) = {true} := congrArg (fun d => d.obj true) eq
  have member : false ∈ ({true} : Set Bool) := sets ▸ Set.mem_singleton false
  exact Bool.false_ne_true member

def accepted {P : Prop} (_proof : P) : Nat := 1
def rejected {P : Prop} (_proof : ¬ P) : Nat := 0
def number : Bool → Nat | false => 0 | true => 1

-- [itest->req~span-representation~1]
-- [itest->req~dpgraph-morphisms~1]
def observations (mutated : Bool) : List Nat :=
  [accepted loop_bindings_equal,rejected parallel_distinct,accepted (show Nonempty (Span.Iso (candidate false) (candidate true)) from ⟨swap_iso⟩),
   rejected swap_not_literal,rejected endpoint_changed,rejected isolated_changed,
   number ((candidate mutated).target false),number ((candidate mutated).target true)]

-- [proof->req~span-representation~1]
theorem observations_expected : observations false = [1,0,1,0,0,0,0,1] := rfl
-- [proof->req~span-representation~1]
theorem mutation_observed : observations true = [1,0,1,0,0,0,1,0] := rfl

end DPGraph.BendSemanticViewsExamples
