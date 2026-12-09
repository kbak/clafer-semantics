module

public import FormalCD.Metamodel.InterpretationExamples

/-! Independent ordinary arity-discipline witnesses for optional candidates,
whole argument fibers, repeated argument values and unbounded occurrence carriers.
The candidate implementation changes only occurrence indices; graph admission is
unchanged. SoSyM §6.1.3, Figure 21c; the shared corrected discipline contract applies. -/

@[expose] public section
namespace FormalCD.BendArityDisciplineExamples
open CategoryTheory DPGraph DPGraph.Predicates FormalCD.Metamodel
open FormalCD.Metamodel.Examples (one point constant constantFiber singleGraph SingleVertex)

universe u
inductive LoopVertex (R : Type u) where | point
instance (R : Type u) : Quiver (LoopVertex R) := ⟨fun _ _ => R⟩
def loops (R : Type u) : Quiv := Quiv.of (LoopVertex R)
def signature (R : Type u) : Signature where
  Symbol := Unit
  arity _ := loops R

def formula (R : Type u) : Formula (signature R) singleGraph :=
  ⟨(), {obj := fun _ => .v, map := fun _ => ()}⟩

def arrows (R : Type u) : ArrowData (loops R) ≃ R where
  toFun a := a.2.2
  invFun r := ⟨.point,.point,r⟩
  left_inv := by rintro ⟨a,b,e⟩; cases a; cases b; rfl
  right_inv _ := rfl

-- [impl->req~formalcd-metamodel-examples~1]
def diagram (R : Type) : arityShape ⥤q semanticGraph String where
  obj | .formula => one "Formula" | .signature => one "Symbol"
      | .map => one "Map" | .class => one "Class"
  map | .args => constant R "Formula" "Map"
      | .pred => constant Unit "Formula" "Symbol"
      | .so | .ta => constant Unit "Map" "Class"

def context (R : Type) : ArityContext (signature R) singleGraph String where
  symbol := ⟨fun _ => "Symbol", by intro a b _; cases a; cases b; rfl⟩
  vertex := ⟨fun _ => "Class", by intro a b _; cases a; cases b; rfl⟩
  arrow := ⟨fun _ => "Map", by
    rintro ⟨a,b,e⟩ ⟨c,d,f⟩ _; cases a; cases b; cases c; cases d; cases e; cases f; rfl⟩

def descriptor (R : Type) : ArityDescriptor (σ := signature R) (G := singleGraph) (diagram R) where
  candidate _ := some (Candidate.ofFormula (formula R))
  index _ _ l := some ⟨.point,.point,l.val⟩

def fiberEquiv (R : Type) (f : objects (diagram R) .formula) :
    ((diagram R).map ArityEdge.args).toFamily.Index f ≃ ArrowData (loops R) :=
  (constantFiber R "Formula" "Map" f).trans (arrows R).symm

-- [proof->req~formalcd-metamodel-examples~1]
theorem discipline (R : Type) : ArityDiscipline (context R) (diagram R) (descriptor R) where
  classes := by
    ext x; constructor
    · intro h; exact ⟨SingleVertex.v,h.symm⟩
    · rintro ⟨_,rfl⟩; rfl
  maps := by
    ext x; constructor
    · intro h; exact ⟨⟨SingleVertex.v,SingleVertex.v,()⟩,h.symm⟩
    · rintro ⟨_,rfl⟩; rfl
  symbols := by
    ext x; constructor
    · intro h; exact ⟨(),h.symm⟩
    · rintro ⟨_,rfl⟩; rfl
  sources _ _ _ := rfl
  targets _ _ _ := rfl
  formulas f := ⟨Candidate.ofFormula (formula R),rfl,Candidate.ofFormula_valid _,
    ⟨fiberEquiv R f,fun _ => rfl,fun _ => rfl⟩,
    ⟨⟨(),Subsingleton.elim (α := one "Formula") _ _⟩⟩,fun _ => rfl⟩

-- [proof->req~formalcd-metamodel-examples~1]
theorem repeated_values : (Candidate.ofFormula (formula Bool)).argument ((arrows Bool).symm false) =
    (Candidate.ofFormula (formula Bool)).argument ((arrows Bool).symm true) := rfl

-- [proof->req~formalcd-metamodel-examples~1]
theorem repeated_links_distinct : (fiberEquiv Bool (point "Formula")).symm ((arrows Bool).symm false) ≠
    (fiberEquiv Bool (point "Formula")).symm ((arrows Bool).symm true) := by
  intro h
  have := congrArg (fun l => l.val) h
  cases this

-- [proof->req~formalcd-metamodel-examples~1]
theorem zero_accepted : ArityDiscipline (context Empty) (diagram Empty) (descriptor Empty) := discipline _

-- [proof->req~formalcd-metamodel-examples~1]
theorem zero_not_total : ¬ Total ((diagram Empty).map ArityEdge.args) := by
  intro h
  rcases h (point "Formula") with ⟨e,_⟩
  exact e.elim

-- [proof->req~formalcd-metamodel-examples~1]
theorem infinite_accepted : ArityDiscipline (context Nat) (diagram Nat) (descriptor Nat) := discipline _

-- [proof->req~formalcd-metamodel-examples~1]
theorem missing_candidate_rejected :
    ¬ (ArityDescriptor.missing (diagram Bool)).ValidAt (context Bool) (point "Formula") := by
  rintro ⟨c,h,_⟩; cases h

def missingIndex : ArityDescriptor (σ := signature Bool) (G := singleGraph) (diagram Bool) :=
  { descriptor Bool with index := fun _ _ _ => none }

def duplicateIndex : ArityDescriptor (σ := signature Bool) (G := singleGraph) (diagram Bool) :=
  { descriptor Bool with index := fun _ _ _ => some ⟨.point,.point,false⟩ }

-- [proof->req~formalcd-metamodel-examples~1]
theorem missing_index_rejected : ¬ missingIndex.ValidAt (context Bool) (point "Formula") := by
  rintro ⟨c,hc,_,⟨e,hi,_⟩,_⟩
  have h := hi ⟨false,rfl⟩
  cases h

-- [proof->req~formalcd-metamodel-examples~1]
theorem duplicate_index_rejected : ¬ duplicateIndex.ValidAt (context Bool) (point "Formula") := by
  rintro ⟨c,hc,_,⟨e,hi,_⟩,_⟩
  have hc' : Candidate.ofFormula (formula Bool) = c := Option.some.inj hc
  subst c
  have h0 := hi ⟨false,rfl⟩
  have h1 := hi ⟨true,rfl⟩
  have he := e.injective ((Option.some.inj h0).symm.trans (Option.some.inj h1))
  cases he

def wrongArgumentContext : ArityContext (signature Bool) singleGraph String :=
  { context Bool with arrow := ⟨fun _ => "Wrong", by
      rintro ⟨a,b,e⟩ ⟨c,d,f⟩ _; cases a; cases b; cases c; cases d; cases e; cases f; rfl⟩ }

def wrongPredContext : ArityContext (signature Bool) singleGraph String :=
  { context Bool with symbol := ⟨fun _ => "Wrong", by intro a b _; cases a; cases b; rfl⟩ }

-- [proof->req~formalcd-metamodel-examples~1]
theorem wrong_argument_rejected : ¬ (descriptor Bool).ValidAt wrongArgumentContext (point "Formula") := by
  rintro ⟨c,hc,_,⟨e,_,hv⟩,_⟩
  have h := hv ⟨false,rfl⟩
  change "Map" = "Wrong" at h
  exact (by decide : "Map" ≠ "Wrong") h

-- [proof->req~formalcd-metamodel-examples~1]
theorem wrong_pred_rejected : ¬ (descriptor Bool).ValidAt wrongPredContext (point "Formula") := by
  rintro ⟨c,_,_,_,⟨l⟩,hv⟩
  have h := hv l
  change "Symbol" = "Wrong" at h
  exact (by decide : "Symbol" ≠ "Wrong") h

-- [proof->req~formalcd-metamodel-examples~1]
theorem bad_endpoint_rejected : ¬ FormalCD.Metamodel.Examples.badIncidence.Valid :=
  FormalCD.Metamodel.Examples.bad_incidence_rejected

-- [impl->req~formalcd-metamodel-examples~1]
def candidateIndex (b : Bool) : Bool := b

def candidateDescriptor : ArityDescriptor (σ := signature Bool) (G := singleGraph) (diagram Bool) :=
  { descriptor Bool with index := fun _ _ l => some ⟨.point,.point,candidateIndex l.val⟩ }

-- [proof->req~formalcd-metamodel-examples~1]
theorem candidate_indexed : ArityDiscipline (context Bool) (diagram Bool) candidateDescriptor := discipline _

def indexObservation (b : Bool) : Nat :=
  match candidateDescriptor.index (point "Formula") (Candidate.ofFormula (formula Bool)) ⟨b,rfl⟩ with
  | none => 2
  | some a => if (arrows Bool) a then 1 else 0

def naturalImage (n : Nat) : Nat :=
  (arrows Nat) (fiberEquiv Nat (point "Formula") ⟨n,rfl⟩)

def observations : List Nat := [indexObservation false,indexObservation true,naturalImage 5]

-- [proof->req~formalcd-metamodel-examples~1]
theorem observations_eq : observations = [0,1,5] := rfl
end FormalCD.BendArityDisciplineExamples
