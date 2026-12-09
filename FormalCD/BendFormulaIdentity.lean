module

public import FormalCD.BendVocabulary
public import FormalCD.Metamodel.Binding

/-!
# Full candidate admission and semantic identity

SoSyM Appendix 2 Definition 8 and the accepted Figure 21c projection contract.
The native candidate is the existing symbol plus both full graph-map descriptions.
Its admission certificate supplies live evaluations and both endpoint equations.
Three independent comparisons share one symbol path when transporting admission;
these are evidence about the same fixed data, not three unrelated paths or a
copyability axiom. Their existence is exactly ordinary full-formula equality.

Arbitrary original signatures/candidates are represented by total-edge flattening.
Every vertex and indexed arrow survives, including isolated vertices and repeated
images. Mathematical universes remain independent; Bend uses its existing single
Data universe. This models the representation, not a verified source translation.
-/

@[expose] public section
universe s av ae v e
namespace FormalCD.BendFormulaIdentity
open CategoryTheory DPGraph DPGraph.BendMorphism FormalCD.BendVocabulary

variable {S : Type s} {A : S → Graph.{av,ae}} {G : Graph.{v,e}}

/-- Raw actions can be observed without assuming their incidence equations. -/
structure Actions {H : Graph.{av,ae}} (c : Code H G) where
  vertices : ∀ x, {v : G.Vertex // v = c.vertex x}
  edges : ∀ x, {e : G.Edge // e = c.edge x}

-- [proof->req~formalcd-metamodel-disciplines~1]
def actions {H : Graph.{av,ae}} (c : Code H G) : Actions c :=
  ⟨fun x => ⟨c.vertex x,rfl⟩,fun x => ⟨c.edge x,rfl⟩⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem admission_exact {H : Graph.{av,ae}} (c : Code H G) :
    Nonempty (Code.Realization c) ↔ c.Valid := Code.realization_iff_valid c

-- [impl->req~formalcd-formula-identity~1]
structure Comparisons {H : Graph.{av,ae}} (f g : Code H G) where
  evaluation : f.Same g
  source : f.Same g
  target : f.Same g

-- [proof->req~formalcd-formula-identity~1]
theorem comparisons_exact {H : Graph.{av,ae}} (f g : Code H G) :
    Nonempty (Comparisons f g) ↔ f.Same g :=
  ⟨fun ⟨h⟩ => h.evaluation,fun h => ⟨⟨h,h,h⟩⟩⟩

-- [impl->req~formalcd-formula-identity~1]
structure Agreement (f g : FormulaCode S A G) where
  path : f.symbol = g.symbol
  comparisons : Comparisons (FormulaCode.castBinding path f.binding) g.binding

-- [proof->req~formalcd-formula-identity~1]
theorem agreement_exact (f g : FormulaCode S A G) :
    Nonempty (Agreement f g) ↔ FormulaCode.Same f g := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.path,h.comparisons.evaluation⟩
  · rintro ⟨h,hb⟩
    exact ⟨⟨h,⟨hb,hb,hb⟩⟩⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem graph_transport {H : Graph.{av,ae}} {f g : Code H G}
    (same : Comparisons f g) (valid : f.Valid) : g.Valid := by
  have h := (Code.same_iff_eq f g).mp same.evaluation
  exact h ▸ valid

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem transport {f g : FormulaCode S A G} (same : Agreement f g) (valid : f.Valid) : g.Valid := by
  have h := (FormulaCode.same_exact f g).mp ((agreement_exact f g).mp ⟨same⟩)
  exact h ▸ valid

/-- The live signature observations certify only the already-fixed arity maps. -/
structure SignatureLive (A : S → Graph.{av,ae}) where
  arity : ∀ p, {H : Graph.{av,ae} // H = A p}
  source : ∀ p x, {a : (A p).Vertex // a = (A p).source x}
  target : ∀ p x, {a : (A p).Vertex // a = (A p).target x}

-- [proof->req~formalcd-metamodel-disciplines~1]
def signatureLive (A : S → Graph.{av,ae}) : SignatureLive A :=
  ⟨fun p => ⟨A p,rfl⟩,fun p x => ⟨(A p).source x,rfl⟩,fun p x => ⟨(A p).target x,rfl⟩⟩

-- [impl->req~formalcd-metamodel-disciplines~1]
structure Represents (candidate : FormulaCode S A G) where
  formula : FormulaCode S A G
  valid : Code.Realization formula.binding
  agreement : Agreement formula candidate

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem represents_exact (c : FormulaCode S A G) : Nonempty (Represents c) ↔ c.Valid := by
  constructor
  · rintro ⟨h⟩
    exact transport h.agreement ((Code.realization_iff_valid _).mp ⟨h.valid⟩)
  · intro hc
    obtain ⟨valid⟩ := (Code.realization_iff_valid _).mpr hc
    exact ⟨⟨c,valid,rfl,⟨(Code.same_iff_eq _ _).mpr rfl,
      (Code.same_iff_eq _ _).mpr rfl,(Code.same_iff_eq _ _).mpr rfl⟩⟩⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem valid_iff_represents (c : FormulaCode S A G) :
    c.Valid ↔ ∃ f : FormulaCode.Certified S A G, FormulaCode.Same f.val c := by
  constructor
  · intro h
    exact ⟨⟨c,h⟩,(FormulaCode.same_exact _ _).mpr rfl⟩
  · rintro ⟨f,h⟩
    exact (FormulaCode.same_exact _ _).mp h ▸ f.property

-- [proof->req~formalcd-formula-identity~1]
theorem full_identity (f g : FormulaCode.Certified S A G) :
    FormulaCode.Same f.val g.val ↔ FormulaCode.toFormula f = FormulaCode.toFormula g :=
  FormulaCode.full_formula_exact f g

-- [proof->req~formalcd-formula-identity~1]
theorem candidate_roundtrip (f : FormulaCode.Certified S A G) :
    FormulaCode.fromFormula (FormulaCode.toFormula f) = f := FormulaCode.from_to f

-- [proof->req~formalcd-formula-identity~1]
theorem formula_roundtrip (f : Formula (signatureOf A) G.carrier) :
    FormulaCode.toFormula (FormulaCode.fromFormula f) = f := FormulaCode.to_from f

namespace Original
variable {σ : Signature.{s,av,ae}} {Q : Quiv.{v,e}}

abbrev Arities (σ : Signature.{s,av,ae}) (p : σ.Symbol) := Graph.ofQuiver (σ.arity p)
abbrev Raw (σ : Signature.{s,av,ae}) (Q : Quiv.{v,e}) :=
  FormulaCode σ.Symbol (Arities σ) (Graph.ofQuiver Q)

-- [impl->req~formalcd-formula-identity~1]
def encode (c : Metamodel.Candidate σ Q) : Raw σ Q := ⟨c.symbol,⟨c.vertex,c.argument⟩⟩

def decode (c : Raw σ Q) : Metamodel.Candidate σ Q :=
  ⟨c.symbol,c.binding.vertex,c.binding.edge⟩

-- [proof->req~formalcd-formula-identity~1]
theorem decode_encode (c : Metamodel.Candidate σ Q) : decode (encode c) = c := by cases c; rfl

-- [proof->req~formalcd-formula-identity~1]
theorem encode_decode (c : Raw σ Q) : encode (decode c) = c := by rcases c with ⟨p,⟨v,a⟩⟩; rfl

-- [proof->req~formalcd-formula-identity~1]
def candidateEquiv : Raw σ Q ≃ Metamodel.Candidate σ Q := ⟨decode,encode,encode_decode,decode_encode⟩

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem incidence_exact (c : Raw σ Q) : c.Valid ↔ (decode c).Valid :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.source,h.target⟩⟩

-- [proof->req~formalcd-formula-identity~1]
def admittedEquiv : FormulaCode.Certified σ.Symbol (Arities σ) (Graph.ofQuiver Q) ≃
    {c : Metamodel.Candidate σ Q // c.Valid} where
  toFun c := ⟨decode c.val,(incidence_exact c.val).mp c.property⟩
  invFun c := ⟨encode c.val,(incidence_exact (encode c.val)).mpr (by simpa only [decode_encode] using c.property)⟩
  left_inv c := Subtype.ext (encode_decode c.val)
  right_inv c := Subtype.ext (decode_encode c.val)

-- [proof->req~formalcd-formula-identity~1]
def formulaEquiv : FormulaCode.Certified σ.Symbol (Arities σ) (Graph.ofQuiver Q) ≃ Formula σ Q :=
  admittedEquiv.trans Metamodel.Candidate.formulaEquiv

-- [proof->req~formalcd-formula-identity~1]
theorem toFormula_exact (c : FormulaCode.Certified σ.Symbol (Arities σ) (Graph.ofQuiver Q)) :
    formulaEquiv c = (decode c.val).toFormula ((incidence_exact c.val).mp c.property) := rfl

-- [proof->req~formalcd-metamodel-disciplines~1]
theorem valid_iff_represents (c : Raw σ Q) :
    c.Valid ↔ ∃ f : Formula σ Q, Metamodel.Candidate.ofFormula f = decode c := by
  rw [incidence_exact,Metamodel.Candidate.valid_iff_represents]

-- [proof->req~formalcd-formula-identity~1]
theorem fromFormula_exact (f : Formula σ Q) :
    (formulaEquiv.symm f).val = encode (Metamodel.Candidate.ofFormula f) := rfl

-- [proof->req~formalcd-formula-identity~1]
theorem full_binding_identity (f g : Formula σ Q) :
    FormulaCode.Same (formulaEquiv.symm f).val (formulaEquiv.symm g).val ↔ f = g := by
  rw [FormulaCode.same_exact]
  constructor
  · intro h
    exact formulaEquiv.symm.injective (Subtype.ext h)
  · rintro rfl
    rfl

-- [proof->req~formalcd-formula-identity~1]
theorem full_binding_identity_original (f g : Formula σ Q) :
    FormulaCode.Same (formulaEquiv.symm f).val (formulaEquiv.symm g).val ↔
      Metamodel.Candidate.ofFormula f = Metamodel.Candidate.ofFormula g := by
  rw [full_binding_identity,Metamodel.full_binding_identity]

end Original
end FormalCD.BendFormulaIdentity
