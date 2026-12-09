module

public import DPGraph.Predicates.Signature
public import DPGraph.BendSpan

/-!
# Typed arity and binding witnesses

SoSyM Table 3, Appendix A.1 and B.4 Definitions 6–9, with the accepted Q8
common-target correction. Full bindings retain vertices even with no arguments,
and may map distinct argument arrows to one graph edge. Symbol inspection keeps
range payloads separate from arity shape and admits empty intervals.
-/

@[expose] public section

namespace DPGraph.BendPredicateSignatureExamples

open CategoryTheory Predicates

inductive TargetEdge : Nat → Nat → Type where
  | leg (i : Fin 2) : TargetEdge i.val 2

local instance : Quiver Nat := ⟨TargetEdge⟩

def targetGraph : Quiv := Quiv.of Nat

def vertex : Arity.FanIn 2 → Nat
  | .center => 2
  | .member i => i.val

-- [proof->req~predicate-arities~1]
def bound : Arity.fanIn 2 ⥤q targetGraph where
  obj := vertex
  map e := by cases e with | edge i => exact TargetEdge.leg i

def boundSource (i : Fin 2) : Nat := bound.obj (.member i)
def boundTarget : Nat := bound.obj .center

-- [proof->req~predicate-arities~1]
theorem bound_incidence (i : Fin 2) :
    Nonempty (TargetEdge (boundSource i) boundTarget) := ⟨bound.map (.edge i)⟩

inductive RepeatEdge : Bool → Bool → Type where
  | edge : RepeatEdge false true

local instance : Quiver Bool := ⟨RepeatEdge⟩

def repeatedGraph : Quiv := Quiv.of Bool

def repeatedVertex : Arity.FanIn 2 → Bool
  | .center => true
  | .member _ => false

-- [proof->req~predicate-arities~1]
def repeated : Arity.fanIn 2 ⥤q repeatedGraph where
  obj := repeatedVertex
  map e := by cases e with | edge _ => exact RepeatEdge.edge

-- [proof->req~predicate-arities~1]
theorem repeated_arguments : repeated.map (.edge (0 : Fin 2)) = repeated.map (.edge (1 : Fin 2)) := rfl

def repeatedEdgeTag {a b : Bool} : RepeatEdge a b → Nat
  | .edge => 0

inductive ZeroVertex where
  | node (value : Bool)

local instance : Quiver ZeroVertex := ⟨fun _ _ => Empty⟩

def zeroGraph : Quiv := Quiv.of ZeroVertex

def zeroVertex (b : Bool) : Arity.FanIn 0 → ZeroVertex
  | .center => .node b
  | .member i => Fin.elim0 i

-- [proof->req~predicate-arities~1]
def zeroBinding (b : Bool) : Arity.fanIn 0 ⥤q zeroGraph where
  obj := zeroVertex b
  map e := by cases e with | edge i => exact Fin.elim0 i

def zeroOutVertex (b : Bool) : Arity.FanOut 0 → ZeroVertex
  | .center => .node b
  | .member i => Fin.elim0 i

def zeroOutBinding (b : Bool) : Arity.fanOut 0 ⥤q zeroGraph where
  obj := zeroOutVertex b
  map e := by cases e with | edge i => exact Fin.elim0 i

def zeroValue : ZeroVertex → Bool
  | .node b => b

-- [proof->req~predicate-arities~1]
theorem isolated_bindings_distinct : zeroBinding false ≠ zeroBinding true := by
  intro h
  exact Bool.false_ne_true (congrArg (fun f : Arity.fanIn 0 ⥤q zeroGraph => zeroValue (f.obj (.center : Arity.FanIn 0))) h)

-- [proof->req~predicate-arities~1]
theorem zero_out_center (b : Bool) : zeroValue ((zeroOutBinding b).obj .center) = b := rfl

def upperFields : Upper → List Nat
  | .finite n => [0,n]
  | .unbounded => [1]

def rangeFields (r : Range) : List Nat := r.lower :: upperFields r.upper

def symbolFields : Symbol → List Nat
  | .inverse => [0]
  | .commutation => [1]
  | .key n => [2,n]
  | .cover n => [3,n]
  | .disjoint n => [4,n]
  | .setValued => [5]
  | .total => [6]
  | .singleValued => [7]
  | .inclusion => [8]
  | .targetMultiplicity r => 9 :: rangeFields r
  | .sourceMultiplicity r => 10 :: rangeFields r

def observations : List Nat := List.flatten
  [[boundSource 0,boundTarget,boundSource 1,boundTarget,
    repeatedEdgeTag (repeated.map (.edge (0 : Fin 2))),
    repeatedEdgeTag (repeated.map (.edge (1 : Fin 2))),
    BendSpan.Fixture.tag (zeroValue ((zeroBinding false).obj .center)),
    BendSpan.Fixture.tag (zeroValue ((zeroBinding true).obj .center))],
   symbolFields .inverse,symbolFields .commutation,
   symbolFields (.key 0),symbolFields (.key 2),symbolFields (.cover 2),symbolFields (.disjoint 2),
   symbolFields .setValued,symbolFields .total,symbolFields .singleValued,symbolFields .inclusion,
   symbolFields (.targetMultiplicity ⟨0,.finite 0⟩),symbolFields (.targetMultiplicity ⟨0,.unbounded⟩),
   symbolFields (.sourceMultiplicity ⟨0,.finite 0⟩),symbolFields (.sourceMultiplicity ⟨0,.unbounded⟩),
   symbolFields (.targetMultiplicity ⟨3,.finite 1⟩)]

-- [proof->req~predicate-examples~1]
theorem observations_eq : observations =
    [0,2,1,2,0,0,0,1,0,1,2,0,2,2,3,2,4,2,5,6,7,8,9,0,0,0,9,0,1,10,0,0,0,10,0,1,9,3,0,1] := rfl

end DPGraph.BendPredicateSignatureExamples
