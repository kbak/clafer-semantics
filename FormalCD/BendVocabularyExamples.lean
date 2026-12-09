module

public import FormalCD.Signature

/-!
# Compatible vocabulary witnesses

Independent ordinary `Vocabulary` witnesses for B.4 Definitions 7–8. The inverse
arity exchanges both vertices and both directed arrows. Repeated arguments and
an isolated zero-family center remain part of the complete binding.
-/

@[expose] public section

namespace FormalCD.BendVocabularyExamples
open CategoryTheory DPGraph DPGraph.Predicates DPGraph.Predicates.Arity

inductive ExtraVertex where | point
instance : Quiver ExtraVertex := ⟨fun _ _ => Empty⟩
def extra : DPGraph.Signature := ⟨Unit, fun _ => Quiv.of ExtraVertex⟩

def flip : Opposite → Opposite
  | .left => .right
  | .right => .left

def swap : opposite ⥤q opposite where
  obj := flip
  map | .forward => .backward | .backward => .forward

-- [proof->req~formalcd-signature-extension~1]
theorem swap_inverse : swap.comp swap = Prefunctor.id opposite := by
  exact Prefunctor.ext (by intro x; cases x <;> rfl)
    (by intro x y e; cases e <;> rfl)

def permutation : (p : Symbol) → signature.arity p ⥤q signature.arity p
  | .inverse => swap
  | .commutation => Prefunctor.id _
  | .key _ => Prefunctor.id _
  | .cover _ => Prefunctor.id _
  | .disjoint _ => Prefunctor.id _
  | .setValued => Prefunctor.id _
  | .total => Prefunctor.id _
  | .singleValued => Prefunctor.id _
  | .inclusion => Prefunctor.id _
  | .targetMultiplicity _ => Prefunctor.id _
  | .sourceMultiplicity _ => Prefunctor.id _

theorem permutation_inverse (p : Symbol) :
    (permutation p).comp (permutation p) = Prefunctor.id _ := by
  cases p <;> first | exact swap_inverse | rfl

def vocabulary : Vocabulary where
  signature := (Vocabulary.extend extra).signature
  builtin := (Vocabulary.extend extra).builtin
  project := permutation
  lift := permutation
  lift_project := permutation_inverse
  project_lift := permutation_inverse

def inverseFormula : DPGraph.Formula signature opposite := ⟨.inverse, Prefunctor.id _⟩

-- [proof->req~formalcd-signature-extension~1]
theorem included_vertex : (vocabulary.embed inverseFormula).binding.obj .left = Opposite.right := rfl

-- [proof->req~formalcd-signature-extension~1]
theorem included_edge : (vocabulary.embed inverseFormula).binding.map .forward = OppositeEdge.backward := rfl

-- [proof->req~formalcd-signature-extension~1]
theorem actual_injective {G : Quiv} (f g : DPGraph.Formula signature G)
    (h : vocabulary.embed f = vocabulary.embed g) : f = g := vocabulary.embed_injective h

-- [proof->req~formula-translation~1]
theorem actual_translate {G H : Quiv} (f : DPGraph.Formula signature G) (F : G ⥤q H) :
    vocabulary.embed (f.translate F) = (vocabulary.embed f).translate F := vocabulary.embed_translate f F

inductive OneVertex where | point
instance : Quiver OneVertex := ⟨fun _ _ => Unit⟩
def one : Quiv := Quiv.of OneVertex

def repeated : fanIn 2 ⥤q one where
  obj _ := .point
  map _ := ()

def repeatedFormula : DPGraph.Formula signature one := ⟨.cover 2,repeated⟩

-- [proof->req~formalcd-signature-extension~1]
theorem repeated_arguments :
    (vocabulary.embed repeatedFormula).binding.map (.edge 0) =
      (vocabulary.embed repeatedFormula).binding.map (.edge 1) := rfl

inductive NumberVertex where | value (n : Nat)
instance : Quiver NumberVertex := ⟨fun _ _ => Unit⟩
def numbers : Quiv := Quiv.of NumberVertex

def isolated (n : Nat) : fanOut 0 ⥤q numbers where
  obj _ := .value n
  map e := by cases e with | edge i => exact Fin.elim0 i

def isolatedFormula (n : Nat) : DPGraph.Formula signature numbers := ⟨.key 0,isolated n⟩

-- [proof->req~formalcd-signature-extension~1]
theorem isolated_center (n : Nat) :
    (vocabulary.embed (isolatedFormula n)).binding.obj .center = NumberVertex.value n := rfl

-- [proof->req~formalcd-signature-extension~1]
theorem different_centers : vocabulary.embed (isolatedFormula 7) ≠ vocabulary.embed (isolatedFormula 8) := by
  intro h
  have h' := vocabulary.embed_injective h
  let observe : DPGraph.Formula signature numbers → Nat := fun f =>
    match f with
    | ⟨.key _,b⟩ => match b.obj .center with | .value n => n
    | _ => 0
  have centers : (7 : Nat) = 8 := congrArg observe h'
  cases centers

def original : DPGraph.Interpretation signature opposite where
  meaning
    | .inverse => {b | b.obj .left = .left}
    | .commutation | .key _ | .cover _ | .disjoint _ | .setValued | .total |
      .singleValued | .inclusion | .targetMultiplicity _ | .sourceMultiplicity _ => Set.univ

def added : DPGraph.Interpretation extra opposite where
  meaning _ := {b | b.obj ExtraVertex.point = .right}

def combined : DPGraph.Interpretation vocabulary.signature opposite :=
  Vocabulary.extendInterpretation original added

def permutedFormula : DPGraph.Formula signature opposite := ⟨.inverse,swap⟩

-- [proof->req~formalcd-signature-extension~1]
theorem satisfies_permuted : (vocabulary.restrict combined).Satisfies (Prefunctor.id opposite) permutedFormula := rfl

-- [proof->req~formalcd-signature-extension~1]
theorem satisfies_agrees (f : DPGraph.Formula signature opposite) :
    combined.Satisfies (Prefunctor.id opposite) (vocabulary.embed f) ↔
      (vocabulary.restrict combined).Satisfies (Prefunctor.id opposite) f := vocabulary.satisfies_embed combined _ f

-- [proof->req~formalcd-signature-extension~1]
theorem recovered : (Vocabulary.extend extra).restrict (Vocabulary.extendInterpretation original added) = original :=
  Vocabulary.restrict_extend original added

def extraBinding : (Quiv.of ExtraVertex) ⥤q opposite where
  obj _ := .right
  map e := Empty.elim e

-- [proof->req~formalcd-signature-extension~1]
theorem extra_satisfied : extraBinding ∈ combined.meaning (.inr ()) := rfl

def vertexNumber : Opposite → Nat | .left => 0 | .right => 1

def edgeNumber {x y : Opposite} : OppositeEdge x y → Nat | .forward => 0 | .backward => 1

def numberValue : NumberVertex → Nat | .value n => n

def unitNumber (_ : Unit) : Nat := 0

def observations : List Nat :=
  [vertexNumber ((vocabulary.embed inverseFormula).binding.obj .left),
   edgeNumber ((vocabulary.embed inverseFormula).binding.map .forward),
   unitNumber ((vocabulary.embed repeatedFormula).binding.map (.edge 1)),
   numberValue ((vocabulary.embed (isolatedFormula 7)).binding.obj .center),
   vertexNumber (extraBinding.obj .point)]

-- [proof->req~formalcd-signature-extension~1]
theorem observations_expected : observations = [1,1,0,7,1] := rfl

end FormalCD.BendVocabularyExamples
