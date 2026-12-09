module

public import FormalCD.BendCanonicalArities
public import FormalCD.Metamodel.Realization.Correctness

/-! The two independent restrictions on the actual canonical encoding.
SoSyM §6.1.3/Figure 21c, Appendix 1 occurrence-sensitive span/family semantics
and Appendix 2 Definition 8. Argument bags preserve original link identities
and may permute them; they do not identify full formulas. No finite-domain,
positive-arity, separation, selected-context or target-model premise is used
in constructing the spans or in the two characterizations.
-/

@[expose] public section
universe v e f s p h av ae
namespace FormalCD.BendCanonicalRestrictions
open CategoryTheory DPGraph DPGraph.Predicates BendAmbientGraph BendReferentImage Metamodel
open BendTaggedExtents BendRealizationArrows BendCanonicalArities

variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
  (D : CDOver.{s,av,ae,p,v,e} Voc R) {F : Type f} {H : Type h}
  (bank : F ≃ Metamodel.Realization.Declared D) (image : Image R.Id BendName.Name H)

abbrev decode (x : F) := BendEffectiveSyntax.raw (bank x).val

noncomputable abbrev args (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Span (objects (diagram D bank image valid) .formula) (objects (diagram D bank image valid) .map) :=
  (diagram D bank image valid).map ArityEdge.args
noncomputable abbrev pred (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Span (objects (diagram D bank image valid) .formula) (objects (diagram D bank image valid) .signature) :=
  (diagram D bank image valid).map ArityEdge.pred

-- The representation conditions quantify only over actual effective formulas.
-- [proof->req~formalcd-realization-boundaries~1]
theorem supported_source : BendEffectiveSyntax.Supported (decode D bank) ↔
    Metamodel.Realization.Supported D := by
  constructor
  · intro supported d
    obtain ⟨x,rfl⟩ := bank.surjective d
    exact supported x
  · intro supported x
    exact supported (bank x)

-- [proof->req~formalcd-realization-boundaries~1]
theorem sameArguments_source (x y : F) :
    BendEffectiveSyntax.SameArguments (decode D bank x) (decode D bank y) ↔
      Metamodel.Realization.SameArguments D (bank x) (bank y) :=
  BendEffectiveSyntax.sameArguments_exact _ _

-- [proof->req~formalcd-realization-boundaries~1]
theorem separated_source : BendEffectiveSyntax.Separated (decode D bank) ↔
    Metamodel.Realization.Separated D := by
  constructor
  · intro separated x y hs ha
    obtain ⟨x,rfl⟩ := bank.surjective x
    obtain ⟨y,rfl⟩ := bank.surjective y
    exact congrArg bank (separated x y hs ((sameArguments_source D bank x y).mpr ha))
  · intro separated x y hs ha
    exact bank.injective (separated (bank x) (bank y) hs ((sameArguments_source D bank x y).mp ha))

-- [proof->req~formalcd-metamodel-realization~1]
theorem total_args_iff (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Total (args D bank image valid) ↔ BendEffectiveSyntax.Supported (decode D bank) := by
  rw [total_fibers]
  constructor
  · intro total x
    have supported := (total (formulas D bank image valid x)).map
      (argumentIndex D bank image valid (formulas D bank image valid x))
    change Nonempty (Indices D bank x)
    simpa only [Equiv.symm_apply_apply] using supported
  · intro supported f
    exact (supported ((formulas D bank image valid).symm f)).map
      (argumentIndex D bank image valid f).symm

-- [proof->req~formalcd-realization-boundaries~1]
theorem total_args_source_iff (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Total (args D bank image valid) ↔ Metamodel.Realization.Supported D :=
  (total_args_iff D bank image valid).trans (supported_source D bank)

-- Actual returned indices denote the same original occurrence, including boxes.
-- [proof->req~span-representation~1]
theorem occurrence_identity (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula)
    (l m : (args D bank image valid).toFamily.Index f) :
    (⟨(formulas D bank image valid).symm f,argumentIndex D bank image valid f l⟩ : Sigma (Indices D bank)) =
      ⟨(formulas D bank image valid).symm f,argumentIndex D bank image valid f m⟩ ↔ l = m := by
  rw [BendFiberDescriptor.packed_same]
  exact (argumentIndex D bank image valid f).injective.eq_iff

-- [proof->req~span-family-correspondence~1]
theorem target_index_symm (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula)
    (a : Indices D bank ((formulas D bank image valid).symm f)) :
    ((args D bank image valid).target ((argumentIndex D bank image valid f).symm a).val).val =
      Tagged.arrow ((decode D bank ((formulas D bank image valid).symm f)).binding.edge a) := by
  have eq := argumentIndex_target D bank image valid f ((argumentIndex D bank image valid f).symm a)
  exact eq.trans (congrArg (fun a => Tagged.arrow ((decode D bank ((formulas D bank image valid).symm f)).binding.edge a))
    ((argumentIndex D bank image valid f).apply_symm_apply a))

/-- Bags compare original occurrence fibers, without preserving positions or
collapsing equal target values. -/
-- [proof->req~predicate-key~1]
theorem args_bags (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f g : objects (diagram D bank image valid) .formula) :
    Nonempty (BagEquiv (args D bank image valid) f g) ↔
      BendEffectiveSyntax.SameArguments
        (decode D bank ((formulas D bank image valid).symm f))
        (decode D bank ((formulas D bank image valid).symm g)) := by
  rw [BendEffectiveSyntax.sameArguments_exact]
  constructor
  · rintro ⟨bag⟩
    refine ⟨(argumentIndex D bank image valid f).symm.trans
      (bag.equiv.trans (argumentIndex D bank image valid g)),?_⟩
    intro a
    apply Tagged.arrow.inj (V := D.carrier) (F := F) (S := Voc.signature.Symbol)
    exact (target_index_symm D bank image valid f a).symm.trans
      ((congrArg Subtype.val (bag.target_eq ((argumentIndex D bank image valid f).symm a))).symm.trans
        (argumentIndex_target D bank image valid g (bag.equiv ((argumentIndex D bank image valid f).symm a))))
  · rintro ⟨equiv,targets⟩
    refine ⟨⟨(argumentIndex D bank image valid f).trans
      (equiv.trans (argumentIndex D bank image valid g).symm),?_⟩⟩
    intro l
    apply Subtype.ext
    exact (target_index_symm D bank image valid g (equiv (argumentIndex D bank image valid f l))).trans
      ((congrArg Tagged.arrow (targets (argumentIndex D bank image valid f l))).symm.trans
        (argumentIndex_target D bank image valid f l).symm)

-- [proof->req~span-family-correspondence~1]
theorem pred_origin (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula)
    (l : (pred D bank image valid).toFamily.Index f) :
    (linkEquiv D bank image valid ArityEdge.pred l.val).down.down = (formulas D bank image valid).symm f :=
  Tagged.formula.inj ((link_source D bank image valid ArityEdge.pred l.val).symm.trans
    ((congrArg Subtype.val l.property).trans (formula_origin D bank image valid f)))

-- [proof->req~span-family-correspondence~1]
theorem pred_fiber_singleton (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f : objects (diagram D bank image valid) .formula)
    (l m : (pred D bank image valid).toFamily.Index f) : l = m := by
  apply Subtype.ext
  apply (linkEquiv D bank image valid ArityEdge.pred).injective
  apply ULift.ext
  apply ULift.ext
  exact (pred_origin D bank image valid f l).trans (pred_origin D bank image valid f m).symm

-- [proof->req~predicate-key~1]
theorem pred_bags (valid : image.Valid (BendStructure.Registry.encode R).name)
    (f g : objects (diagram D bank image valid) .formula) :
    Nonempty (BagEquiv (pred D bank image valid) f g) ↔
      (decode D bank ((formulas D bank image valid).symm f)).symbol =
        (decode D bank ((formulas D bank image valid).symm g)).symbol := by
  constructor
  · rintro ⟨bag⟩
    apply Tagged.symbol.inj (V := D.carrier) (E := ArrowData D.carrier) (F := F)
    exact (predicate_value D bank image valid f (predicateLink D bank image valid f)).symm.trans
      ((congrArg Subtype.val (bag.target_eq (predicateLink D bank image valid f))).symm.trans
        (predicate_value D bank image valid g (bag.equiv (predicateLink D bank image valid f))))
  · intro same
    refine ⟨⟨?_,?_⟩⟩
    · exact
        { toFun := fun _ => predicateLink D bank image valid g
          invFun := fun _ => predicateLink D bank image valid f
          left_inv := fun l => pred_fiber_singleton D bank image valid f _ l
          right_inv := fun l => pred_fiber_singleton D bank image valid g _ l }
    · intro l
      apply Subtype.ext
      exact (predicate_value D bank image valid g _).trans
        ((congrArg Tagged.symbol same).symm.trans (predicate_value D bank image valid f l).symm)

/-- Decode the actual full graph binding, retaining every metadata and formula
vertex. The two restrictions below inspect only its args/pred arrows. -/
noncomputable def fullModel (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Metamodel.graph ⥤q semanticGraph.{_,max av ae} (SourceAmbient (F := F) (H := H) D) :=
  (BendMetamodelShape.Bridge.backward BendMetamodelShape.shapeEquiv).comp (binding D bank image valid).decode

-- [proof->req~formalcd-metamodel-realization~1]
theorem full_args (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (fullModel D bank image valid).map Edge.args = args D bank image valid := rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem full_pred (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (fullModel D bank image valid).map Edge.pred = pred D bank image valid := rfl

-- [proof->req~formalcd-metamodel-realization~1]
theorem full_total_args_iff (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Total ((fullModel D bank image valid).map Edge.args) ↔ Metamodel.Realization.Supported D :=
  total_args_source_iff D bank image valid

/-- This is the original fan-out binding and original generic Key predicate.
It has not been strengthened to ordered equality of arguments. -/
noncomputable def LiteralKey (valid : image.Valid (BendStructure.Registry.encode R).name) : Prop :=
  Key (fun i => (Metamodel.keyBinding.comp (fullModel D bank image valid)).map (Arity.OutEdge.edge i))

-- [proof->req~predicate-key~1]
theorem key_pair (valid : image.Valid (BendStructure.Registry.encode R).name) :
    LiteralKey D bank image valid ↔
      ∀ f g : objects (diagram D bank image valid) .formula,
        Nonempty (BagEquiv (args D bank image valid) f g) →
        Nonempty (BagEquiv (pred D bank image valid) f g) → f = g := by
  constructor
  · intro key f g ha hp
    apply key f g
    intro i
    fin_cases i
    · exact ha
    · exact hp
  · intro separated f g bags
    exact separated f g (bags 0) (bags 1)

-- [proof->req~formalcd-realization-boundaries~1]
-- [proof->req~predicate-key~1]
theorem literal_key_iff (valid : image.Valid (BendStructure.Registry.encode R).name) :
    LiteralKey D bank image valid ↔ BendEffectiveSyntax.Separated (decode D bank) := by
  rw [key_pair]
  constructor
  · intro key x y symbols arguments
    apply (formulas D bank image valid).injective
    apply key
    · apply (args_bags D bank image valid _ _).mpr
      simpa only [Equiv.symm_apply_apply] using arguments
    · apply (pred_bags D bank image valid _ _).mpr
      simpa only [Equiv.symm_apply_apply] using symbols
  · intro separated f g args pred
    apply (formulas D bank image valid).symm.injective
    exact separated _ _ ((pred_bags D bank image valid f g).mp pred)
      ((args_bags D bank image valid f g).mp args)

-- [proof->req~formalcd-metamodel-realization~1]
theorem literal_key_source_iff (valid : image.Valid (BendStructure.Registry.encode R).name) :
    LiteralKey D bank image valid ↔ Metamodel.Realization.Separated D :=
  (literal_key_iff D bank image valid).trans (separated_source D bank)

/-- Built-in satisfaction does not inspect the external descriptor selector.
Any admitted ordinary context over this ambient universe has the same key law. -/
-- [proof->req~formalcd-metamodel-realization~1]
theorem satisfies_literalKey (valid : image.Valid (BendStructure.Registry.encode R).name)
    (C : Metamodel.Context.{p,s,av,ae,v,e,_,max av ae} R Voc.signature D.carrier (SourceAmbient (F := F) (H := H) D)) :
    (Metamodel.interpretation C).Satisfies (fullModel D bank image valid) Metamodel.literalKey ↔
      Metamodel.Realization.Separated D :=
  literal_key_source_iff D bank image valid

-- These characterize this fixed encoding, not source model existence or the
-- remaining whole-metamodel declarations.
-- [proof->req~formalcd-realization-boundaries~1]
theorem restrictions_iff (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Total ((fullModel D bank image valid).map Edge.args) ∧ LiteralKey D bank image valid ↔
      Metamodel.Realization.Supported D ∧ Metamodel.Realization.Separated D :=
  and_congr (full_total_args_iff D bank image valid) (literal_key_source_iff D bank image valid)

/-- Replacing the canonical subtype with any exact effective-bank carrier does
not change either source condition. Complete formula identity stays explicit. -/
-- [proof->req~formalcd-formula-identity~1]
theorem exact_bank_restrictions
    {decoder : F → BendFormulaIdentity.Original.Raw Voc.signature D.carrier}
    (exact : BendEffectiveSyntax.Exact D.declarations F decoder)
    (valid : image.Valid (BendStructure.Registry.encode R).name) :
    (Total ((fullModel D (BendEffectiveSyntax.bankEquiv exact) image valid).map Edge.args) ↔
      BendEffectiveSyntax.Supported decoder) ∧
    (LiteralKey D (BendEffectiveSyntax.bankEquiv exact) image valid ↔
      BendEffectiveSyntax.Separated decoder) := by
  have agreement : decode D (BendEffectiveSyntax.bankEquiv exact) = decoder :=
    funext (BendEffectiveSyntax.decoded_raw exact)
  constructor
  · change Total (args D (BendEffectiveSyntax.bankEquiv exact) image valid) ↔ _
    simpa only [agreement] using total_args_iff D (BendEffectiveSyntax.bankEquiv exact) image valid
  · simpa only [agreement] using literal_key_iff D (BendEffectiveSyntax.bankEquiv exact) image valid

/-- Source observation resources and canonical arity discipline exist even
when support or bag separation fails. They are not hidden premises of either
restriction. -/
-- [proof->req~formalcd-realization-boundaries~1]
theorem resources_independent (valid : image.Valid (BendStructure.Registry.encode R).name) :
    Nonempty (BendCanonicalArities.Inputs D bank) ∧
      Nonempty (BendFiberDescriptor.Meaning
        ((BendCanonicalArities.context D).toOrdinary (BendCanonicalArities.context_valid D))
        (diagram D bank image valid) (fiberDescriptor D bank image valid)) :=
  ⟨BendCanonicalArities.inputs_exact D bank,fiber_meaning D bank image valid⟩

-- [proof->req~formalcd-realization-boundaries~1]
theorem declared_empty_rejected (valid : image.Valid (BendStructure.Registry.encode R).name)
    (x : F) (empty : IsEmpty (Indices D bank x)) :
    ¬ Total ((fullModel D bank image valid).map Edge.args) := by
  intro total
  obtain ⟨a⟩ := (total_args_iff D bank image valid).mp total x
  exact empty.false a

-- [proof->req~formalcd-realization-boundaries~1]
theorem empty_bank (valid : image.Valid (BendStructure.Registry.encode R).name) (empty : IsEmpty F) :
    Total ((fullModel D bank image valid).map Edge.args) ∧ LiteralKey D bank image valid := by
  constructor
  · exact (total_args_iff D bank image valid).mpr (fun x => (empty.false x).elim)
  · exact (literal_key_iff D bank image valid).mpr (fun x => (empty.false x).elim)

/-! The native source bag uses boxed original `(formula, occurrence)` keys.
These lemmas concern ordinary mathematical interpretations of those keys.
They do not assert a native primitive-equality eliminator or contraction of
an affine proof callback. -/
namespace Source
universe u i t
variable {Owner : Type u} (I : Owner → Type i) {E : Type t}
  (evaluate : (owner : Owner) → I owner → E)

def boxEquiv (A : Type u) : A ≃ Box A where
  toFun := Box.mk
  invFun := Box.value
  left_inv _ := rfl
  right_inv x := by cases x; rfl

-- [impl->req~formalcd-realization-boundaries~1]
def span (owner : Owner) : Span Unit (Box E) where
  Link := Box (I owner)
  source _ := ()
  target x := ⟨evaluate owner x.value⟩

-- [impl->req~span-representation~1]
def key (owner : Owner) (x : Box (I owner)) : Box (Sigma I) :=
  ⟨⟨owner,x.value⟩⟩

-- [proof->req~span-representation~1]
theorem key_exact (owner : Owner) (x y : Box (I owner)) :
    key I owner x = key I owner y ↔ x = y := by
  constructor
  · intro same
    have indices := (BendFiberDescriptor.packed_same owner x.value y.value).mp
      (congrArg Box.value same)
    cases x; cases y
    exact congrArg Box.mk indices
  · exact congrArg (key I owner)

-- [impl->req~span-representation~1]
def presentation (owner : Owner) : BendSupport.Presentation (span I evaluate owner) (Box (Sigma I)) where
  key := key I owner
  source_respects _ _ _ := rfl
  target_respects x y same := congrArg (span I evaluate owner).target ((key_exact I owner x y).mp same)

noncomputable def supportIso (owner : Owner) :
    Span.Iso (presentation I evaluate owner).toSpan (span I evaluate owner) :=
  (presentation I evaluate owner).isoOfKeyInjective (fun x y same => (key_exact I owner x y).mp same)

-- [impl->req~formalcd-realization-boundaries~1]
abbrev SameArguments (left right : Owner) :=
  BendIsomorphism.Iso (presentation I evaluate left) (presentation I evaluate right)

/-- Arbitrary occurrence permutations preserve bags exactly when they preserve
all argument values. Repeated values do not merge original occurrences. -/
-- [proof->req~predicate-key~1]
theorem same_exact (left right : Owner) :
    Nonempty (SameArguments I evaluate left right) ↔
      ∃ permutation : I left ≃ I right,
        ∀ x, evaluate left x = evaluate right (permutation x) := by
  constructor
  · rintro ⟨same⟩
    let s := ((supportIso I evaluate left).symm.trans same.toSpanIso).trans
      (supportIso I evaluate right)
    refine ⟨(boxEquiv (I left)).trans (s.equiv.trans (boxEquiv (I right)).symm),?_⟩
    intro x
    exact (congrArg Box.value (s.target_eq ⟨x⟩)).symm
  · rintro ⟨permutation,preserves⟩
    let s : Span.Iso (span I evaluate left) (span I evaluate right) :=
      { equiv := (boxEquiv (I left)).symm.trans (permutation.trans (boxEquiv (I right)))
        source_eq _ := rfl
        target_eq x := congrArg Box.mk (preserves x.value).symm }
    exact ⟨BendIsomorphism.ofSpanIso (((supportIso I evaluate left).trans s).trans
      (supportIso I evaluate right).symm)⟩
end Source

namespace Choice
universe u w z
open BendPredicateSignature

/-- Two component positions, with universe lifts only for the mathematical
encoding. Native zero chooses arguments; its successor chooses the symbol. -/
def Branch (P : Type u) (Q : Type w) : Index 2 → Type (max u w)
  | .zero => ULift.{w} P
  | .next _ => ULift.{u} Q

def Select (P : Type u) (Q : Type w) := (index : Index 2) → Branch P Q index

def ofPair {P : Type u} {Q : Type w} (pair : P × Q) : Select P Q
  | .zero => ⟨pair.1⟩
  | .next _ => ⟨pair.2⟩

def selectEquivPair (P : Type u) (Q : Type w) : Select P Q ≃ P × Q where
  toFun selected := ((selected .zero).down,(selected (.next .zero)).down)
  invFun := ofPair
  left_inv selected := by
    funext index
    cases index with
    | zero => rfl
    | next index =>
      cases index with
      | zero => rfl
      | next empty => cases empty
  right_inv pair := by cases pair; rfl

/-- Ordinary exactness of the indexed resource interface. This is a theorem
about inhabitation in Lean, not a native reuse of one affine selector. -/
-- [proof->req~predicate-key~1]
theorem law_exists_iff (P : Type u) (Q : Type w) (C : Type z) :
    Nonempty (Select P Q → C) ↔ Nonempty (P → Q → C) := by
  constructor
  · rintro ⟨law⟩
    exact ⟨fun p q => law (ofPair (p,q))⟩
  · rintro ⟨law⟩
    exact ⟨fun selected => law (selected .zero).down (selected (.next .zero)).down⟩
end Choice

namespace Source
universe u i t z
variable {Owner : Type u} (I : Owner → Type i) {E : Type t}
  (evaluate : (owner : Owner) → I owner → E) {S : Type z} (symbol : Owner → S)

-- [impl->req~formalcd-realization-boundaries~1]
abbrev Antecedent (left right : Owner) :=
  Choice.Select (SameArguments I evaluate left right) (PLift (symbol left = symbol right))

/-- Exactly the indexed source protocol used by the native literal-key law.
The earlier raw curried native `Conditions.Separated` interface is distinct;
only their ordinary mathematical meanings are identified below. -/
-- [impl->req~formalcd-realization-boundaries~1]
abbrev Separated :=
  (left right : Owner) → Antecedent I evaluate symbol left right → PLift (left = right)

-- [proof->req~formalcd-realization-boundaries~1]
theorem separated_exact : Nonempty (Separated I evaluate symbol) ↔
    ∀ left right, symbol left = symbol right →
      (∃ permutation : I left ≃ I right,
        ∀ x, evaluate left x = evaluate right (permutation x)) → left = right := by
  constructor
  · rintro ⟨separate⟩ left right sameSymbol sameArguments
    obtain ⟨same⟩ := (same_exact I evaluate left right).mpr sameArguments
    exact (separate left right (Choice.ofPair (same,⟨sameSymbol⟩))).down
  · intro separate
    refine ⟨fun left right selected => ⟨?_⟩⟩
    exact separate left right (selected (.next .zero)).down.down
      ((same_exact I evaluate left right).mp ⟨(selected .zero).down⟩)
end Source

section Decoder
universe sv av' ae' qv qe f'
variable {σ : Signature.{sv,av',ae'}} {Q : Quiv.{qe,qv}} {F' : Type f'}
  (decoder : F' → BendFormulaIdentity.Original.Raw σ Q)
  (evaluate : (x : F') → ArrowData (σ.arity (decoder x).symbol) → ArrowData Q)
  (exact : ∀ x a, evaluate x a = (decoder x).binding.edge a)

include exact

-- [proof->req~predicate-key~1]
theorem packed_sameArguments_exact (left right : F') :
    Nonempty (Source.SameArguments (fun x => ArrowData (σ.arity (decoder x).symbol)) evaluate left right) ↔
      BendEffectiveSyntax.SameArguments (decoder left) (decoder right) := by
  rw [Source.same_exact,BendEffectiveSyntax.sameArguments_exact]
  constructor <;> rintro ⟨permutation,preserves⟩ <;> refine ⟨permutation,?_⟩
  · intro x
    exact (exact left x).symm.trans ((preserves x).trans (exact right (permutation x)))
  · intro x
    exact (exact left x).trans ((preserves x).trans (exact right (permutation x)).symm)

/-- The chosen source protocol is exactly the existing semantic separation
condition when its fixed evaluation is the original full binding action. -/
-- [proof->req~formalcd-realization-boundaries~1]
theorem indexed_separated_exact :
    Nonempty (Source.Separated (fun x => ArrowData (σ.arity (decoder x).symbol)) evaluate
      (fun x => (decoder x).symbol)) ↔ BendEffectiveSyntax.Separated decoder := by
  rw [Source.separated_exact]
  constructor
  · intro separate left right sameSymbol sameArguments
    exact separate left right sameSymbol
      ((Source.same_exact _ evaluate left right).mp
        ((packed_sameArguments_exact decoder evaluate exact left right).mpr sameArguments))
  · intro separate left right sameSymbol sameArguments
    exact separate left right sameSymbol
      ((packed_sameArguments_exact decoder evaluate exact left right).mp
        ((Source.same_exact _ evaluate left right).mpr sameArguments))
end Decoder

/-- The actual native indexed source condition and the unchanged literal key
both characterize the ordinary source separation law. -/
-- [proof->req~formalcd-metamodel-realization~1]
-- [proof->req~predicate-key~1]
theorem literal_key_indexed_iff (valid : image.Valid (BendStructure.Registry.encode R).name) :
    LiteralKey D bank image valid ↔
      Nonempty (Source.Separated (Indices D bank)
        (fun x => (decode D bank x).binding.edge) (fun x => (decode D bank x).symbol)) :=
  (literal_key_iff D bank image valid).trans
    (indexed_separated_exact (decode D bank) (fun x => (decode D bank x).binding.edge)
      (fun _ _ => rfl)).symm

-- [proof->req~formalcd-realization-boundaries~1]
theorem indexed_source_exact :
    Nonempty (Source.Separated (Indices D bank)
      (fun x => (decode D bank x).binding.edge) (fun x => (decode D bank x).symbol)) ↔
        Metamodel.Realization.Separated D :=
  (indexed_separated_exact (decode D bank) (fun x => (decode D bank x).binding.edge)
      (fun _ _ => rfl)).trans (separated_source D bank)

end FormalCD.BendCanonicalRestrictions
