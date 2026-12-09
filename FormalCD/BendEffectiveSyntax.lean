module

public import FormalCD.BendFormulaIdentity
public import FormalCD.Metamodel.Realization.Encoding
public import DPGraph.BendIsomorphism

/-! Effective formula identities and original argument occurrences.
SoSyM §6.1.3 / Appendix 2 Definition 8. This models the native explicit
identity carrier and its fixed decoder; arbitrary effective banks admit the
representation. Mathematical universes remain independent. It is not a verified
translation of Bend source. Support and bag separation remain separate laws. -/

@[expose] public section
universe s av ae v e f r
namespace FormalCD.BendEffectiveSyntax
open CategoryTheory DPGraph DPGraph.Predicates DPGraph.BendMorphism FormalCD.BendVocabulary FormalCD.Metamodel

variable {σ : Signature.{s,av,ae}} {Q : Quiv.{v,e}}

local notation "Raw" => BendFormulaIdentity.Original.Raw σ Q
abbrev raw (c : Formula σ Q) : Raw := (BendFormulaIdentity.Original.formulaEquiv.symm c).val

-- Membership is extensional full-formula membership, including all vertices.
def Member (D : Set (Formula σ Q)) (c : Raw) : Prop := ∃ d ∈ D, raw d = c

-- [impl->req~formalcd-metamodel-realization~1]
structure Exact (D : Set (Formula σ Q)) (F : Type f) (decode : F → Raw) where
  live : ∀ x, {c : Raw // c = decode x}
  admitted : ∀ x, Code.Realization (decode x).binding
  declared : ∀ x, Member D (decode x)
  covers : ∀ c, c.Valid → Member D c → {x // FormulaCode.Same (decode x) c}
  unique : ∀ x y, FormulaCode.Same (decode x) (decode y) → x = y

-- [proof->req~formalcd-formula-identity~1]
theorem identity_exact {D : Set (Formula σ Q)} {F : Type f} {decode : F → Raw}
    (h : Exact D F decode) (x y : F) : FormulaCode.Same (decode x) (decode y) ↔ x = y :=
  ⟨h.unique x y, fun e => by subst y; exact (FormulaCode.same_exact _ _).mpr rfl⟩

abbrev Declared (D : Set (Formula σ Q)) := {c : Formula σ Q // c ∈ D}

-- [impl->req~formalcd-metamodel-realization~1]
def canonical (D : Set (Formula σ Q)) : Declared D → Raw := fun x => raw x.val

-- [proof->req~formalcd-metamodel-realization~1]
def canonical_exact (D : Set (Formula σ Q)) : Exact D (Declared D) (canonical D) where
  live x := ⟨canonical D x,rfl⟩
  admitted x :=
    let c := BendFormulaIdentity.Original.formulaEquiv.symm x.val
    ⟨fun a => ⟨c.val.binding.vertex a,rfl⟩,
     fun a => ⟨c.val.binding.edge a,rfl,c.property.1 a,c.property.2 a⟩⟩
  declared x := ⟨x.val,x.property,rfl⟩
  covers c hc hm := by
    have hd : BendFormulaIdentity.Original.formulaEquiv ⟨c,hc⟩ ∈ D := by
      obtain ⟨d,hd,he⟩ := hm
      have eq : (⟨c,hc⟩ : FormulaCode.Certified _ _ _) = BendFormulaIdentity.Original.formulaEquiv.symm d :=
        Subtype.ext he.symm
      simpa only [eq, Equiv.apply_symm_apply] using hd
    refine ⟨⟨BendFormulaIdentity.Original.formulaEquiv ⟨c,hc⟩,hd⟩,?_⟩
    apply (FormulaCode.same_exact _ _).mpr
    exact congrArg Subtype.val (BendFormulaIdentity.Original.formulaEquiv.symm_apply_apply ⟨c,hc⟩)
  unique x y same := Subtype.ext ((BendFormulaIdentity.Original.full_binding_identity x.val y.val).mp same)

-- [proof->req~formalcd-metamodel-realization~1]
theorem every_bank (D : Set (Formula σ Q)) :
    Nonempty (Exact D (Declared D) (canonical D)) := ⟨canonical_exact D⟩

-- [proof->req~formalcd-metamodel-realization~1]
def toDeclared {D : Set (Formula σ Q)} {F : Type f} {decode : F → Raw}
    (h : Exact D F decode) (x : F) : Declared D :=
  let hc := (Code.realization_iff_valid _).mp ⟨h.admitted x⟩
  ⟨BendFormulaIdentity.Original.formulaEquiv ⟨decode x,hc⟩,by
    obtain ⟨d,hd,he⟩ := h.declared x
    have eq : (⟨decode x,hc⟩ : FormulaCode.Certified _ _ _) = BendFormulaIdentity.Original.formulaEquiv.symm d :=
      Subtype.ext he.symm
    simpa only [eq,Equiv.apply_symm_apply] using hd⟩

-- [proof->req~formalcd-formula-identity~1]
theorem decoded_raw {D : Set (Formula σ Q)} {F : Type f} {decode : F → Raw}
    (h : Exact D F decode) (x : F) : raw (toDeclared h x).val = decode x :=
  congrArg Subtype.val (BendFormulaIdentity.Original.formulaEquiv.symm_apply_apply _)

-- [proof->req~formalcd-metamodel-realization~1]
def bankEquiv {D : Set (Formula σ Q)} {F : Type f} {decode : F → Raw}
    (h : Exact D F decode) : F ≃ Declared D where
  toFun := toDeclared h
  invFun x := (h.covers (raw x.val) (BendFormulaIdentity.Original.formulaEquiv.symm x.val).property
    ⟨x.val,x.property,rfl⟩).val
  left_inv x := by
    apply h.unique
    apply (FormulaCode.same_exact _ _).mpr
    exact ((FormulaCode.same_exact _ _).mp (h.covers _ _ _).property).trans (decoded_raw h x)
  right_inv x := by
    apply Subtype.ext
    apply (BendFormulaIdentity.Original.full_binding_identity _ _).mp
    apply (FormulaCode.same_exact _ _).mpr
    exact (decoded_raw h _).trans ((FormulaCode.same_exact _ _).mp (h.covers _ _ _).property)

-- The target action is fixed and checked against the actual arity binding.
structure Arguments {F : Type f} (decode : F → Raw)
    (evaluate : ∀ x, (BendFormulaIdentity.Original.Arities σ (decode x).symbol).Edge → (Graph.ofQuiver Q).Edge) where
  live : ∀ x a, {e // e = evaluate x a}
  target : ∀ x a, evaluate x a = (decode x).binding.edge a


-- [proof->req~formalcd-metamodel-realization~1]
def arguments_exact {F : Type f} (decode : F → Raw) :
    Arguments decode (fun x a => (decode x).binding.edge a) :=
  ⟨fun x a => ⟨(decode x).binding.edge a,rfl⟩,fun _ _ => rfl⟩

-- [impl->req~formalcd-metamodel-realization~1]
def arguments {F : Type f} (decode : F → Raw)
    (evaluate : ∀ x, (BendFormulaIdentity.Original.Arities σ (decode x).symbol).Edge → (Graph.ofQuiver Q).Edge) :
    IndexedFamily F (Graph.ofQuiver Q).Edge where
  Index x := (BendFormulaIdentity.Original.Arities σ (decode x).symbol).Edge
  eval := evaluate

-- [proof->req~span-family-correspondence~1]
def argumentIndex {F : Type f} (decode : F → Raw)
    (evaluate : ∀ x, (BendFormulaIdentity.Original.Arities σ (decode x).symbol).Edge → (Graph.ofQuiver Q).Edge) (x : F) :
    (arguments decode evaluate).toSpan.toFamily.Index x ≃
      (BendFormulaIdentity.Original.Arities σ (decode x).symbol).Edge :=
  (arguments decode evaluate).spanFamilyEquivalence.equiv x

-- [proof->req~formalcd-metamodel-realization~1]
theorem argumentIndex_target {F : Type f} {decode : F → Raw}
    {evaluate : ∀ x, (BendFormulaIdentity.Original.Arities σ (decode x).symbol).Edge → (Graph.ofQuiver Q).Edge}
    (h : Arguments decode evaluate) (x : F) (l : (arguments decode evaluate).toSpan.toFamily.Index x) :
    (arguments decode evaluate).toSpan.target l.val =
      (decode x).binding.edge (argumentIndex decode evaluate x l) :=
  ((arguments decode evaluate).spanFamilyEquivalence.eval_eq x l).symm.trans (h.target x _)

-- [proof->req~formalcd-metamodel-realization~1]
theorem canonical_argument (D : Set (Formula σ Q)) (x : Declared D)
    (a : ArrowData (σ.arity x.val.symbol)) :
    (canonical D x).binding.edge a = (Metamodel.Candidate.ofFormula x.val).argument a := rfl

-- [impl->req~formalcd-realization-boundaries~1]
def Supported {F : Type f} (decode : F → Raw) : Prop :=
  ∀ x, Nonempty (ArrowData (σ.arity (decode x).symbol))

def arrows (c : Raw) : Span Unit (ArrowData Q) where
  Link := ArrowData (σ.arity c.symbol)
  source _ := ()
  target := c.binding.edge

-- [impl->req~formalcd-realization-boundaries~1]
def SameArguments (c d : Raw) : Prop :=
  Nonempty (BendIsomorphism.Iso (BendSupport.raw (arrows c)) (BendSupport.raw (arrows d)))

-- [proof->req~predicate-key~1]
theorem sameArguments_exact (c d : Raw) : SameArguments c d ↔
    ∃ e : ArrowData (σ.arity c.symbol) ≃ ArrowData (σ.arity d.symbol),
      ∀ a, c.binding.edge a = d.binding.edge (e a) := by
  constructor
  · rintro ⟨h⟩
    let e := ((BendSupport.rawIso (arrows c)).symm.trans h.toSpanIso).trans
      (BendSupport.rawIso (arrows d))
    exact ⟨e.equiv,fun a => (e.target_eq a).symm⟩
  · rintro ⟨e,he⟩
    let h : Span.Iso (arrows c) (arrows d) := ⟨e,fun _ => rfl,fun a => (he a).symm⟩
    exact ⟨BendIsomorphism.ofSpanIso (((BendSupport.rawIso (arrows c)).trans h).trans
      (BendSupport.rawIso (arrows d)).symm)⟩

-- [impl->req~formalcd-realization-boundaries~1]
def Separated {F : Type f} (decode : F → Raw) : Prop :=
  ∀ x y, (decode x).symbol = (decode y).symbol → SameArguments (decode x) (decode y) → x = y

-- Exact correspondence with the canonical source conditions; neither is
-- required for the bank or argument-family construction.
-- [proof->req~formalcd-realization-boundaries~1]
theorem supported_canonical {V : Vocabulary.{s,av,ae}} {R : Registry.{r}}
    (D : CDOver.{s,av,ae,r,v,e} V R) :
    Supported (canonical D.declarations) ↔ Metamodel.Realization.Supported D := Iff.rfl

-- [proof->req~formalcd-realization-boundaries~1]
theorem sameArguments_canonical {V : Vocabulary.{s,av,ae}} {R : Registry.{r}}
    (D : CDOver.{s,av,ae,r,v,e} V R) (x y : Declared D.declarations) :
    SameArguments (canonical D.declarations x) (canonical D.declarations y) ↔
      Metamodel.Realization.SameArguments D x y :=
  sameArguments_exact _ _

-- [proof->req~formalcd-realization-boundaries~1]
theorem separated_canonical {V : Vocabulary.{s,av,ae}} {R : Registry.{r}}
    (D : CDOver.{s,av,ae,r,v,e} V R) :
    Separated (canonical D.declarations) ↔ Metamodel.Realization.Separated D := by
  constructor
  · intro h x y hp ha
    exact h x y hp ((sameArguments_canonical D x y).mpr ha)
  · intro h x y hp ha
    exact h x y hp ((sameArguments_canonical D x y).mp ha)


-- The source conditions are invariant under every exact bank presentation.
-- [proof->req~formalcd-realization-boundaries~1]
theorem supported_exact {D : Set (Formula σ Q)} {F : Type f} {decode : F → Raw}
    (h : Exact D F decode) : Supported decode ↔ Supported (canonical D) := by
  constructor
  · intro hs d
    obtain ⟨x,hx⟩ := (bankEquiv h).surjective d
    have hr : decode x = canonical D d := (decoded_raw h x).symm.trans
      (congrArg (fun y : Declared D => raw y.val) hx)
    simpa only [hr] using hs x
  · intro hs x
    have hr := decoded_raw h x
    simpa only [canonical,hr] using hs (toDeclared h x)

-- [proof->req~formalcd-realization-boundaries~1]
theorem separated_exact {D : Set (Formula σ Q)} {F : Type f} {decode : F → Raw}
    (h : Exact D F decode) : Separated decode ↔ Separated (canonical D) := by
  constructor
  · intro hs a b hp ha
    obtain ⟨x,rfl⟩ := (bankEquiv h).surjective a
    obtain ⟨y,rfl⟩ := (bankEquiv h).surjective b
    have hx : canonical D (bankEquiv h x) = decode x := decoded_raw h x
    have hy : canonical D (bankEquiv h y) = decode y := decoded_raw h y
    rw [hx,hy] at hp ha
    exact congrArg (bankEquiv h) (hs x y hp ha)
  · intro hs x y hp ha
    have hx : canonical D (bankEquiv h x) = decode x := decoded_raw h x
    have hy : canonical D (bankEquiv h y) = decode y := decoded_raw h y
    apply (bankEquiv h).injective
    apply hs
    · simpa only [hx,hy] using hp
    · simpa only [hx,hy] using ha

end FormalCD.BendEffectiveSyntax
