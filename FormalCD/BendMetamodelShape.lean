module

public import FormalCD.Metamodel.Basic
public import FormalCD.BendStructure

/-!
# Figure 21c total-edge presentation

SoSyM §§6.1.1–3/Figure 21c and Appendix 2 Definitions 6–9. The nd/ad arities
are the accepted inferred full subgraphs recorded in the source map. This
correspondence retains every arrow identity and every full formula binding.
It establishes syntactic well-formedness, not satisfaction or self-instantiation.
The finite enumerations are this particular diagram; the reused full-binding
and supported-vocabulary interfaces retain their arbitrary-carrier contracts.
Native Bend has its established single universe; these concrete source graphs
and the ordinary metamodel lie in Type 0. The existing Node/NameNode/ArityNode
and Discipline enumerations model the identical native constructors (StringClass
is the spelling of the String node). Flat edge enums below model native identities
independently of typed endpoint certificates. This is a mathematical representation
correspondence, not a verified translation of Bend source.
-/

@[expose] public section
namespace FormalCD.BendMetamodelShape
open CategoryTheory DPGraph DPGraph.BendMorphism
open FormalCD.BendVocabulary
open FormalCD
open DPGraph.BendPredicateSignature
open FormalCD.BendStructure

-- [impl->req~formalcd-metamodel-shape~1]
inductive Edge where
  | predefStrIn | classIn | mapIn | predefIn | singIn | domIn | inclIn | name | predefName | so | ta | args | pred
  deriving DecidableEq

instance : Fintype Edge where
  elems := {.predefStrIn,.classIn,.mapIn,.predefIn,.singIn,.domIn,.inclIn,.name,.predefName,.so,.ta,.args,.pred}
  complete e := by cases e <;> simp

def source : Edge → Metamodel.Node
  | .predefStrIn => .predefStr
  | .classIn => .class
  | .mapIn => .map
  | .predefIn => .predef
  | .singIn => .sing
  | .domIn => .dom
  | .inclIn => .incl
  | .name => .classifier
  | .predefName => .predef
  | .so => .map
  | .ta => .map
  | .args => .formula
  | .pred => .formula

def target : Edge → Metamodel.Node
  | .predefStrIn => .string
  | .classIn => .classifier
  | .mapIn => .classifier
  | .predefIn => .class
  | .singIn => .predef
  | .domIn => .predef
  | .inclIn => .map
  | .name => .string
  | .predefName => .predefStr
  | .so => .class
  | .ta => .class
  | .args => .map
  | .pred => .signature

def shape : Graph := ⟨Metamodel.Node,Edge,source,target⟩

-- [proof->req~formalcd-metamodel-shape~1]
def shapeEquiv : GraphEquiv shape (Graph.ofQuiver Metamodel.graph) where
  vertex := Equiv.refl _
  edge :=
    { toFun
        | .predefStrIn => ⟨.predefStr,.string,.predefStrIn⟩
        | .classIn => ⟨.class,.classifier,.classIn⟩
        | .mapIn => ⟨.map,.classifier,.mapIn⟩
        | .predefIn => ⟨.predef,.class,.predefIn⟩
        | .singIn => ⟨.sing,.predef,.singIn⟩
        | .domIn => ⟨.dom,.predef,.domIn⟩
        | .inclIn => ⟨.incl,.map,.inclIn⟩
        | .name => ⟨.classifier,.string,.name⟩
        | .predefName => ⟨.predef,.predefStr,.predefName⟩
        | .so => ⟨.map,.class,.so⟩
        | .ta => ⟨.map,.class,.ta⟩
        | .args => ⟨.formula,.map,.args⟩
        | .pred => ⟨.formula,.signature,.pred⟩
      invFun x := by
        rcases x with ⟨a,b,e⟩
        cases e with
        | predefStrIn => exact .predefStrIn
        | classIn => exact .classIn
        | mapIn => exact .mapIn
        | predefIn => exact .predefIn
        | singIn => exact .singIn
        | domIn => exact .domIn
        | inclIn => exact .inclIn
        | name => exact .name
        | predefName => exact .predefName
        | so => exact .so
        | ta => exact .ta
        | args => exact .args
        | pred => exact .pred
      left_inv e := by cases e <;> rfl
      right_inv e := by rcases e with ⟨a,b,e⟩; cases e <;> rfl }
  source_eq e := by cases e <;> rfl
  target_eq e := by cases e <;> rfl

-- [impl->req~formalcd-metamodel-shape~1]
inductive NameEdge where
  | predefStrIn | classIn | mapIn | predefIn | singIn | domIn | inclIn | name | predefName
  deriving DecidableEq

instance : Fintype NameEdge where
  elems := {.predefStrIn,.classIn,.mapIn,.predefIn,.singIn,.domIn,.inclIn,.name,.predefName}
  complete e := by cases e <;> simp

def nameSource : NameEdge → Metamodel.NameNode
  | .predefStrIn => .predefStr
  | .classIn => .class
  | .mapIn => .map
  | .predefIn => .predef
  | .singIn => .sing
  | .domIn => .dom
  | .inclIn => .incl
  | .name => .classifier
  | .predefName => .predef

def nameTarget : NameEdge → Metamodel.NameNode
  | .predefStrIn => .string
  | .classIn => .classifier
  | .mapIn => .classifier
  | .predefIn => .class
  | .singIn => .predef
  | .domIn => .predef
  | .inclIn => .map
  | .name => .string
  | .predefName => .predefStr

def nameShape : Graph := ⟨Metamodel.NameNode,NameEdge,nameSource,nameTarget⟩

-- [proof->req~formalcd-metamodel-shape~1]
def nameEquiv : GraphEquiv nameShape (Graph.ofQuiver Metamodel.nameShape) where
  vertex := Equiv.refl _
  edge :=
    { toFun
        | .predefStrIn => ⟨.predefStr,.string,.predefStrIn⟩
        | .classIn => ⟨.class,.classifier,.classIn⟩
        | .mapIn => ⟨.map,.classifier,.mapIn⟩
        | .predefIn => ⟨.predef,.class,.predefIn⟩
        | .singIn => ⟨.sing,.predef,.singIn⟩
        | .domIn => ⟨.dom,.predef,.domIn⟩
        | .inclIn => ⟨.incl,.map,.inclIn⟩
        | .name => ⟨.classifier,.string,.name⟩
        | .predefName => ⟨.predef,.predefStr,.predefName⟩
      invFun x := by
        rcases x with ⟨a,b,e⟩
        cases e with
        | predefStrIn => exact .predefStrIn
        | classIn => exact .classIn
        | mapIn => exact .mapIn
        | predefIn => exact .predefIn
        | singIn => exact .singIn
        | domIn => exact .domIn
        | inclIn => exact .inclIn
        | name => exact .name
        | predefName => exact .predefName
      left_inv e := by cases e <;> rfl
      right_inv e := by rcases e with ⟨a,b,e⟩; cases e <;> rfl }
  source_eq e := by cases e <;> rfl
  target_eq e := by cases e <;> rfl

-- [impl->req~formalcd-metamodel-shape~1]
inductive ArityEdge where
  | so | ta | args | pred
  deriving DecidableEq

instance : Fintype ArityEdge where
  elems := {.so,.ta,.args,.pred}
  complete e := by cases e <;> simp

def aritySource : ArityEdge → Metamodel.ArityNode
  | .so => .map
  | .ta => .map
  | .args => .formula
  | .pred => .formula

def arityTarget : ArityEdge → Metamodel.ArityNode
  | .so => .class
  | .ta => .class
  | .args => .map
  | .pred => .signature

def arityShape : Graph := ⟨Metamodel.ArityNode,ArityEdge,aritySource,arityTarget⟩

-- [proof->req~formalcd-metamodel-shape~1]
def arityEquiv : GraphEquiv arityShape (Graph.ofQuiver Metamodel.arityShape) where
  vertex := Equiv.refl _
  edge :=
    { toFun
        | .so => ⟨.map,.class,.so⟩
        | .ta => ⟨.map,.class,.ta⟩
        | .args => ⟨.formula,.map,.args⟩
        | .pred => ⟨.formula,.signature,.pred⟩
      invFun x := by
        rcases x with ⟨a,b,e⟩
        cases e with
        | so => exact .so
        | ta => exact .ta
        | args => exact .args
        | pred => exact .pred
      left_inv e := by cases e <;> rfl
      right_inv e := by rcases e with ⟨a,b,e⟩; cases e <;> rfl }
  source_eq e := by cases e <;> rfl
  target_eq e := by cases e <;> rfl

/- A reusable exact bridge from a flat inventory to its original typed graph. -/
namespace Bridge
variable {G : Graph} {Q : Quiv} (e : GraphEquiv G (Graph.ofQuiver Q))
def forward : G.carrier ⥤q Q := e.toMap.toPrefunctor.comp (Graph.toOriginal Q)
def backward : Q ⥤q G.carrier := (Graph.fromOriginal Q).comp e.fromMap.toPrefunctor
-- [proof->req~formalcd-metamodel-shape~1]
theorem native_roundtrip : (forward e).comp (backward e) = Prefunctor.id G.carrier := by
  unfold forward backward
  rw [Prefunctor.comp_assoc,← Prefunctor.comp_assoc (Graph.toOriginal Q),Graph.flattened_roundtrip,
    Prefunctor.id_comp,← Map.to_comp,e.left_inverse,Map.to_id]
-- [proof->req~formalcd-metamodel-shape~1]
theorem original_roundtrip : (backward e).comp (forward e) = Prefunctor.id Q := by
  unfold forward backward
  rw [Prefunctor.comp_assoc,← Prefunctor.comp_assoc e.fromMap.toPrefunctor,
    ← Map.to_comp,e.right_inverse,Map.to_id,Prefunctor.id_comp,Graph.original_roundtrip]
end Bridge

abbrev graphTo := Bridge.forward shapeEquiv
abbrev graphFrom := Bridge.backward shapeEquiv
abbrev nameTo := Bridge.forward nameEquiv
abbrev nameFrom := Bridge.backward nameEquiv
abbrev arityTo := Bridge.forward arityEquiv
abbrev arityFrom := Bridge.backward arityEquiv

-- [impl->req~formalcd-metamodel-shape~1]
def nameMap : Map nameShape shape where
  code.vertex := Metamodel.nameBinding.obj
  code.edge
    | .predefStrIn => .predefStrIn
    | .classIn => .classIn
    | .mapIn => .mapIn
    | .predefIn => .predefIn
    | .singIn => .singIn
    | .domIn => .domIn
    | .inclIn => .inclIn
    | .name => .name
    | .predefName => .predefName
  valid := ⟨by intro e; cases e <;> rfl,by intro e; cases e <;> rfl⟩

-- [proof->req~formalcd-metamodel-shape~1]
theorem name_binding : nameMap.toPrefunctor.comp graphTo =
    nameTo.comp Metamodel.nameBinding := by
  apply Prefunctor.ext (by intro v; cases v <;> rfl)
  rintro a b ⟨e,hs,ht⟩
  cases hs; cases ht
  cases e <;> rfl

-- [impl->req~formalcd-metamodel-shape~1]
def arityMap : Map arityShape shape where
  code.vertex := Metamodel.arityBinding.obj
  code.edge
    | .so => .so
    | .ta => .ta
    | .args => .args
    | .pred => .pred
  valid := ⟨by intro e; cases e <;> rfl,by intro e; cases e <;> rfl⟩

-- [proof->req~formalcd-metamodel-shape~1]
theorem arity_binding : arityMap.toPrefunctor.comp graphTo =
    arityTo.comp Metamodel.arityBinding := by
  apply Prefunctor.ext (by intro v; cases v <;> rfl)
  rintro a b ⟨e,hs,ht⟩
  cases hs; cases ht
  cases e <;> rfl

abbrev Symbol := Sum Predicates.Symbol Metamodel.Discipline

def extraArity : Metamodel.Discipline → Graph
  | .nd => nameShape
  | .ad => arityShape

abbrev arities := extensionArity extraArity
def description : Description Symbol arities := extension extraArity
-- [proof->req~formalcd-signature-extension~1]
theorem description_valid : description.Valid := extension_valid extraArity
noncomputable def vocabulary : FormalCD.Vocabulary := description.toVocabulary description_valid

noncomputable def symbolTo : (p : Symbol) → (arities p).carrier ⥤q Metamodel.vocabulary.signature.arity p
  | .inl p => BendPredicateSignature.toOriginal p
  | .inr .nd => nameTo
  | .inr .ad => arityTo
noncomputable def symbolFrom : (p : Symbol) → Metamodel.vocabulary.signature.arity p ⥤q (arities p).carrier
  | .inl p => BendPredicateSignature.fromOriginal p
  | .inr .nd => nameFrom
  | .inr .ad => arityFrom

-- [proof->req~formalcd-signature-extension~1]
theorem symbol_native (p : Symbol) : (symbolTo p).comp (symbolFrom p) = Prefunctor.id (arities p).carrier := by
  cases p with
  | inl p => exact BendPredicateSignature.native_roundtrip p
  | inr p => cases p <;> exact Bridge.native_roundtrip _
-- [proof->req~formalcd-signature-extension~1]
theorem symbol_original (p : Symbol) : (symbolFrom p).comp (symbolTo p) = Prefunctor.id (Metamodel.vocabulary.signature.arity p) := by
  cases p with
  | inl p => exact BendPredicateSignature.original_roundtrip p
  | inr p => cases p <;> exact Bridge.original_roundtrip _

/-- Every full binding corresponds, rather than only the authored formula table. -/
-- [proof->req~formula-translation~1]
noncomputable def bindingEquivalence (p : Symbol) :
    Map (arities p) shape ≃ (Metamodel.vocabulary.signature.arity p ⥤q Metamodel.graph) where
  toFun b := ((symbolFrom p).comp b.toPrefunctor).comp graphTo
  invFun b := Map.fromPrefunctor (((symbolTo p).comp b).comp graphFrom)
  left_inv b := by
    apply Map.equivalence.injective
    change (Map.fromPrefunctor _).toPrefunctor = b.toPrefunctor
    rw [Map.to_from]
    simp only [Prefunctor.comp_assoc]
    rw [show graphTo.comp graphFrom = Prefunctor.id shape.carrier from Bridge.native_roundtrip shapeEquiv,
      Prefunctor.comp_id,← Prefunctor.comp_assoc,symbol_native,Prefunctor.id_comp]
  right_inv b := by
    change ((symbolFrom p).comp (Map.fromPrefunctor _).toPrefunctor).comp graphTo = b
    rw [Map.to_from]
    simp only [Prefunctor.comp_assoc]
    rw [show graphFrom.comp graphTo = Prefunctor.id Metamodel.graph from Bridge.original_roundtrip shapeEquiv,
      Prefunctor.comp_id,← Prefunctor.comp_assoc,symbol_original,Prefunctor.id_comp]

abbrev Certified := FormulaCode.Certified Symbol arities shape
abbrev Ordinary := Formula Metamodel.vocabulary.signature Metamodel.graph

noncomputable def decode (f : Certified) : Ordinary :=
  ⟨f.val.symbol,bindingEquivalence f.val.symbol ⟨f.val.binding,f.property⟩⟩
noncomputable def encode (f : Ordinary) : Certified :=
  let b := (bindingEquivalence f.symbol).symm f.binding
  ⟨⟨f.symbol,b.code⟩,b.valid⟩
-- [proof->req~formalcd-metamodel-shape~1]
theorem decode_encode (f : Ordinary) : decode (encode f) = f := by
  cases f with
  | mk p b => exact congrArg (Formula.mk p) ((bindingEquivalence p).apply_symm_apply b)
-- [proof->req~formalcd-metamodel-shape~1]
theorem encode_decode (f : Certified) : encode (decode f) = f := by
  rcases f with ⟨⟨p,b⟩,h⟩
  apply Subtype.ext
  exact congrArg (fun m : Map (arities p) shape => (⟨p,m.code⟩ : FormulaCode Symbol arities shape))
    ((bindingEquivalence p).symm_apply_apply ⟨b,h⟩)
noncomputable def formulaEquivalence : Certified ≃ Ordinary :=
  ⟨decode,encode,encode_decode,decode_encode⟩

/-- Whole formula equality includes the symbol and every vertex/arrow action. -/
-- [proof->req~formalcd-metamodel-shape~1]
theorem formula_exact (f g : Certified) : FormulaCode.Same f.val g.val ↔ decode f = decode g := by
  rw [FormulaCode.same_exact]
  constructor
  · exact fun h => congrArg decode (Subtype.ext h)
  · exact fun h => congrArg Subtype.val (formulaEquivalence.injective h)

/-- Full observation equation; neither isolated vertices nor repeated argument
positions are quotiented out by the representation. -/
-- [proof->req~formula-translation~1]
theorem binding_actions (p : Symbol) (b : Map (arities p) shape) :
    (symbolTo p).comp (bindingEquivalence p b) = b.toPrefunctor.comp graphTo := by
  change (symbolTo p).comp (((symbolFrom p).comp b.toPrefunctor).comp graphTo) = _
  rw [← Prefunctor.comp_assoc,← Prefunctor.comp_assoc,symbol_native,Prefunctor.id_comp]

def select2 {A : Type} (first second : A) : Index 2 → A
  | .zero => first
  | .next .zero => second

-- [impl->req~formalcd-metamodel-shape~1]
def classifiers : Map (fanIn 2) shape where
  code.vertex | none => .classifier | some i => select2 .class .map i
  code.edge := select2 .classIn .mapIn
  valid := by
    constructor <;> intro i <;> cases i with
    | zero => rfl
    | next i => cases i with
      | zero => rfl
      | next i => exact nomatch i

def predefinedKinds : Map (fanIn 2) shape where
  code.vertex | none => .predef | some i => select2 .sing .dom i
  code.edge := select2 .singIn .domIn
  valid := by
    constructor <;> intro i <;> cases i with
    | zero => rfl
    | next i => cases i with
      | zero => rfl
      | next i => exact nomatch i

def keyBinding : Map (fanOut 2) shape where
  code.vertex | none => .formula | some i => select2 .map .signature i
  code.edge := select2 .args .pred
  valid := by
    constructor <;> intro i <;> cases i with
    | zero => rfl
    | next i => cases i with
      | zero => rfl
      | next i => exact nomatch i

-- [proof->req~formalcd-metamodel-shape~1]
theorem classifiers_binding : bindingEquivalence (.inl (.cover 2)) classifiers = Metamodel.classifiers := by
  apply Prefunctor.ext (by intro v; cases v with
    | center => rfl
    | member i => fin_cases i <;> rfl)
  intro a b e
  cases e with | edge i => fin_cases i <;> rfl
-- [proof->req~formalcd-metamodel-shape~1]
theorem predefined_binding : bindingEquivalence (.inl (.cover 2)) predefinedKinds = Metamodel.predefinedKinds := by
  apply Prefunctor.ext (by intro v; cases v with
    | center => rfl
    | member i => fin_cases i <;> rfl)
  intro a b e
  cases e with | edge i => fin_cases i <;> rfl
-- [proof->req~formalcd-metamodel-shape~1]
theorem key_binding : bindingEquivalence (.inl (.key 2)) keyBinding = Metamodel.keyBinding := by
  apply Prefunctor.ext (by intro v; cases v with
    | center => rfl
    | member i => fin_cases i <;> rfl)
  intro a b e
  cases e with | edge i => fin_cases i <;> rfl

-- [proof->req~formalcd-metamodel-shape~1]
theorem nd_binding : bindingEquivalence (.inr .nd) nameMap = Metamodel.nameBinding := by
  change (nameFrom.comp nameMap.toPrefunctor).comp graphTo = _
  rw [Prefunctor.comp_assoc,name_binding,← Prefunctor.comp_assoc,
    show nameFrom.comp nameTo = Prefunctor.id Metamodel.nameShape from Bridge.original_roundtrip nameEquiv,
    Prefunctor.id_comp]
-- [proof->req~formalcd-metamodel-shape~1]
theorem ad_binding : bindingEquivalence (.inr .ad) arityMap = Metamodel.arityBinding := by
  change (arityFrom.comp arityMap.toPrefunctor).comp graphTo = _
  rw [Prefunctor.comp_assoc,arity_binding,← Prefunctor.comp_assoc,
    show arityFrom.comp arityTo = Prefunctor.id Metamodel.arityShape from Bridge.original_roundtrip arityEquiv,
    Prefunctor.id_comp]

/-- Explicit complete native declaration table. Constructor identities agree
with the ordinary table; LiteralKey is the native spelling of `key`. -/
abbrev Declaration := Metamodel.Declaration

def inclusion (e : Edge) : Certified :=
  ⟨⟨.inl .inclusion,(Supported.unaryMap shape e).code⟩,(Supported.unaryMap shape e).valid⟩
def setValued (e : Edge) : Certified :=
  ⟨⟨.inl .setValued,(Supported.unaryMap shape e).code⟩,(Supported.unaryMap shape e).valid⟩
def total (e : Edge) : Certified :=
  ⟨⟨.inl .total,(Supported.unaryMap shape e).code⟩,(Supported.unaryMap shape e).valid⟩
def singleValued (e : Edge) : Certified :=
  ⟨⟨.inl .singleValued,(Supported.unaryMap shape e).code⟩,(Supported.unaryMap shape e).valid⟩
def argsFormula (selected : Bool) : Certified := if selected then total .args else setValued .args

def declaration : Declaration → Certified
  | .predefStrIn => inclusion .predefStrIn
  | .classIn => inclusion .classIn
  | .mapIn => inclusion .mapIn
  | .predefIn => inclusion .predefIn
  | .singIn => inclusion .singIn
  | .domIn => inclusion .domIn
  | .inclIn => inclusion .inclIn
  | .nameSet => setValued .name
  | .predefNameSet => setValued .predefName
  | .soSet => setValued .so
  | .taSet => setValued .ta
  | .predSet => setValued .pred
  | .nameTotal => total .name
  | .nameSingle => singleValued .name
  | .predefNameTotal => total .predefName
  | .predefNameSingle => singleValued .predefName
  | .soTotal => total .so
  | .soSingle => singleValued .so
  | .taTotal => total .ta
  | .taSingle => singleValued .ta
  | .argsTotal => argsFormula true
  | .predTotal => total .pred
  | .predSingle => singleValued .pred
  | .classifiersCover => ⟨⟨.inl (.cover 2),classifiers.code⟩,classifiers.valid⟩
  | .classifiersDisjoint => ⟨⟨.inl (.disjoint 2),classifiers.code⟩,classifiers.valid⟩
  | .predefinedCover => ⟨⟨.inl (.cover 2),predefinedKinds.code⟩,predefinedKinds.valid⟩
  | .predefinedDisjoint => ⟨⟨.inl (.disjoint 2),predefinedKinds.code⟩,predefinedKinds.valid⟩
  | .key => ⟨⟨.inl (.key 2),keyBinding.code⟩,keyBinding.valid⟩
  | .nd => ⟨⟨.inr .nd,nameMap.code⟩,nameMap.valid⟩
  | .ad => ⟨⟨.inr .ad,arityMap.code⟩,arityMap.valid⟩

-- [proof->req~formalcd-metamodel-shape~1]
theorem declaration_exact (d : Declaration) : decode (declaration d) = Metamodel.declaration d := by
  cases d <;> first
  | exact congrArg (Formula.mk _) classifiers_binding
  | exact congrArg (Formula.mk _) predefined_binding
  | exact congrArg (Formula.mk _) key_binding
  | exact congrArg (Formula.mk _) nd_binding
  | exact congrArg (Formula.mk _) ad_binding
  | (apply congrArg (Formula.mk _)
     apply Prefunctor.ext (by intro v; cases v <;> rfl)
     intro a b e
     cases e
     rfl)

/-- Native Entry owns an actual declaration index and whole formula equality. -/
-- [impl->req~formalcd-declarations~1]
structure Entry (f : FormulaCode Symbol arities shape) where
  item : Declaration
  same : FormulaCode.Same (declaration item).val f

-- [proof->req~formalcd-declarations~1]
theorem entry_exact (f : Certified) : Nonempty (Entry f.val) ↔ decode f ∈ Metamodel.raw.declarations := by
  constructor
  · rintro ⟨⟨i,h⟩⟩
    exact ⟨i,(declaration_exact i).symm.trans ((formula_exact _ _).mp h)⟩
  · rintro ⟨i,h⟩
    exact ⟨⟨i,(formula_exact _ _).mpr ((declaration_exact i).trans h)⟩⟩

-- [proof->req~formalcd-declarations~1]
theorem entry_respects (f g : FormulaCode Symbol arities shape)
    (same : FormulaCode.Same f g) : Nonempty (Entry f) ↔ Nonempty (Entry g) := by
  rw [(FormulaCode.same_exact _ _).mp same]

-- [proof->req~formalcd-metamodel-shape~1]
theorem declared (d : Declaration) : Nonempty (Entry (declaration d).val) :=
  ⟨⟨d,(FormulaCode.same_exact _ _).mpr rfl⟩⟩

-- [proof->req~formalcd-metamodel-shape~1]
theorem args_no_setValued : ¬ Nonempty (Entry (setValued .args).val) := by
  rw [entry_exact]
  have h : decode (setValued .args) = Metamodel.vocabulary.embed (setValuedFormula Metamodel.Edge.args) := by
    apply congrArg (Formula.mk _)
    apply Prefunctor.ext (by intro v; cases v <;> rfl)
    intro a b e; cases e; rfl
  rw [h]
  exact Metamodel.args_no_setValued

-- [proof->req~formalcd-metamodel-shape~1]
theorem args_total : Nonempty (Entry (total .args).val) := declared .argsTotal

-- [proof->req~formalcd-metamodel-shape~1]
theorem exact_effective_bank : decode '' Set.range declaration = Metamodel.raw.declarations := by
  ext f
  constructor
  · rintro ⟨g,⟨d,rfl⟩,rfl⟩
    exact ⟨d,(declaration_exact d).symm⟩
  · rintro ⟨d,rfl⟩
    exact ⟨declaration d,⟨d,rfl⟩,declaration_exact d⟩

def registry : BendStructure.Registry Unit := ⟨fun _ => BendName.encode "SING",fun _ => .singleton⟩
def registryEquiv : Unit ≃ Metamodel.MetaPredefined :=
  ⟨fun _ => .sing,fun _ => (),by intro x; cases x; rfl,by intro x; cases x; rfl⟩
-- [proof->req~formalcd-metamodel-shape~1]
theorem registry_exact (i : Unit) :
    BendName.decode (registry.name i) = Metamodel.registry.name (registryEquiv i) ∧
    registry.kind i = Metamodel.registry.kind (registryEquiv i) :=
  ⟨BendName.decode_encode _,rfl⟩

-- [impl->req~formalcd-metamodel-shape~1]
def className : Metamodel.Node → BendName.Name
  | .classifier => BendName.encode "Classifier"
  | .class => BendName.encode "Class"
  | .map => BendName.encode "Map"
  | .incl => BendName.encode "Incl"
  | .predef => BendName.encode "Predef"
  | .sing => BendName.encode "SING"
  | .dom => BendName.encode "Dom"
  | .string => BendName.encode "String"
  | .predefStr => BendName.encode "PredefStr"
  | .formula => BendName.encode "Formula"
  | .signature => BendName.encode "Signature"

def mapName : Edge → BendName.Name
  | .predefStrIn | .classIn | .mapIn | .predefIn | .singIn | .domIn | .inclIn => BendName.encode "isA"
  | .name | .predefName => BendName.encode "name"
  | .so => BendName.encode "so"
  | .ta => BendName.encode "ta"
  | .args => BendName.encode "args"
  | .pred => BendName.encode "pred"

def mode : Edge → MapMode
  | .predefStrIn | .classIn | .mapIn | .predefIn | .singIn | .domIn | .inclIn => .inclusion
  | .name | .predefName | .so | .ta | .pred => .ordinary
  | .args => .bag

def predefined : Metamodel.Node → Option Unit
  | .sing => some ()
  | _ => none

def metadata : Total.Metadata shape Unit := ⟨className,mapName,predefined,mode⟩

-- [proof->req~formalcd-metamodel-shape~1]
theorem class_name_exact (v : Metamodel.Node) : BendName.decode (className v) = Metamodel.nodeName v := by
  cases v <;> exact BendName.decode_encode _
-- [proof->req~formalcd-metamodel-shape~1]
theorem map_name_exact (e : Edge) : BendName.decode (mapName e) =
    Metamodel.edgeName (graphTo.map (Total.arrow shape e)) := by
  cases e <;> exact BendName.decode_encode _
-- [proof->req~formalcd-metamodel-shape~1]
theorem mode_exact (e : Edge) : mode e = Metamodel.edgeMode (graphTo.map (Total.arrow shape e)) := by
  cases e <;> rfl
-- [proof->req~formalcd-metamodel-shape~1]
theorem predefined_exact (v : Metamodel.Node) : Option.map registryEquiv (predefined v) = Metamodel.raw.predefined v := by
  cases v <;> rfl

/-- The semantic declaration set is exactly the full equality closure of the
actual native table. No completion or implicit bag default is inserted. -/
def declarations : Set (Formula (signatureOf arities) shape.carrier) :=
  Set.range (fun d => FormulaCode.toFormula (declaration d))

-- [proof->req~formalcd-declarations~1]
theorem declarations_exact (f : Certified) : FormulaCode.toFormula f ∈ declarations ↔ Nonempty (Entry f.val) := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨⟨d,(FormulaCode.full_formula_exact _ _).mpr h⟩⟩
  · rintro ⟨⟨d,h⟩⟩
    exact ⟨d,(FormulaCode.full_formula_exact _ _).mp h⟩

-- [impl->req~formalcd-metamodel-shape~1]
noncomputable def raw : BendStructure.Raw vocabulary Unit := Total.raw vocabulary shape declarations metadata

-- [proof->req~formalcd-naming~1]
theorem naming : raw.Naming registry where
  predefined_name := by
    intro c i h
    change predefined c = some i at h
    cases c <;> cases h
    rfl
  user_name := by
    intro c h ⟨i,hi⟩
    change predefined c = none at h
    have eq := (BendName.same_exact _ _).mp hi
    change BendName.decode (registry.name i) = BendName.decode (className c) at eq
    have nameEq : "SING" = Metamodel.nodeName c :=
      (BendName.decode_encode "SING").symm.trans (eq.trans (class_name_exact c))
    cases c <;> simp_all [predefined,Metamodel.nodeName]
  unique_predefined := by
    intro c d i hc hd
    change predefined c = some i at hc
    change predefined d = some i at hd
    cases c <;> cases hc
    cases d <;> cases hd
    rfl
  inclusion_name := by
    intro a b e h
    rcases e with ⟨e,hs,ht⟩
    change mode e = .inclusion at h
    change BendName.Same (mapName e) (BendName.encode "isA")
    cases e <;> simp only [mode] at h <;> cases h <;> rfl

-- [proof->req~formalcd-declarations~1]
theorem defaults : raw.Defaults := by
  apply (Supported.defaults_exact description description_valid shape declarations metadata).mpr
  constructor
  · intro e h
    change mode e = .inclusion at h
    cases e <;> simp only [mode] at h <;> cases h
    · exact ⟨.predefStrIn,rfl⟩
    · exact ⟨.classIn,rfl⟩
    · exact ⟨.mapIn,rfl⟩
    · exact ⟨.predefIn,rfl⟩
    · exact ⟨.singIn,rfl⟩
    · exact ⟨.domIn,rfl⟩
    · exact ⟨.inclIn,rfl⟩
  · intro e h
    change mode e = .ordinary at h
    cases e <;> simp only [mode] at h <;> cases h
    · exact ⟨.nameSet,rfl⟩
    · exact ⟨.predefNameSet,rfl⟩
    · exact ⟨.soSet,rfl⟩
    · exact ⟨.taSet,rfl⟩
    · exact ⟨.predSet,rfl⟩

-- [proof->req~formalcd-structure~1]
theorem wellFormed : raw.WellFormed registry := ⟨naming,defaults⟩
noncomputable def vocabularyLive : description.Live := Classical.choice (extension_live extraArity)

-- [impl->req~formalcd-metamodel-shape~1]
noncomputable def diagram : Supported.CD description registry :=
  ⟨vocabularyLive,⟨raw,wellFormed⟩⟩

-- [proof->req~formalcd-metamodel-shape~1]
theorem diagram_raw : diagram.diagram.raw = raw := rfl
-- [proof->req~formalcd-metamodel-shape~1]
theorem diagram_supported : description.Valid := diagram.valid

/-- Decode the actual supported object's full declaration set and actual
metadata, changing registry identities by the explicit singleton equivalence. -/
noncomputable def decodedRaw : RawOver Metamodel.vocabulary Metamodel.registry where
  carrier := Metamodel.graph
  declarations := (fun f => decode (FormulaCode.fromFormula f)) '' raw.object.declarations
  className c := BendName.decode (raw.className c)
  mapName e := BendName.decode (raw.mapName (graphFrom.map e))
  predefined c := Option.map registryEquiv (raw.predefined c)
  mode e := raw.mode (graphFrom.map e)

-- [proof->req~formalcd-metamodel-shape~1]
theorem decoded_declarations : decodedRaw.declarations = Metamodel.raw.declarations := by
  ext f
  constructor
  · rintro ⟨g,⟨d,rfl⟩,rfl⟩
    exact ⟨d,(declaration_exact d).symm⟩
  · rintro ⟨d,rfl⟩
    exact ⟨FormulaCode.toFormula (declaration d),⟨d,rfl⟩,declaration_exact d⟩

-- [proof->req~formalcd-metamodel-shape~1]
theorem decodedRaw_exact : decodedRaw = Metamodel.raw := by
  have names : decodedRaw.className = Metamodel.raw.className := funext class_name_exact
  have predef : decodedRaw.predefined = Metamodel.raw.predefined := funext predefined_exact
  have arrows : @decodedRaw.mapName = @Metamodel.raw.mapName := by
    funext a b e
    cases e <;> exact BendName.decode_encode _
  have modes : @decodedRaw.mode = @Metamodel.raw.mode := by
    funext a b e
    cases e <;> rfl
  let assemble (ds : Set Ordinary) (cn : Metamodel.Node → String)
      (mn : ∀ {a b : Metamodel.graph}, (a ⟶ b) → String)
      (pr : Metamodel.Node → Option Metamodel.MetaPredefined)
      (mo : ∀ {a b : Metamodel.graph}, (a ⟶ b) → MapMode) :
      RawOver Metamodel.vocabulary Metamodel.registry :=
    ⟨⟨Metamodel.graph,ds⟩,cn,mn,pr,mo⟩
  exact (congrArg (fun ds => assemble ds decodedRaw.className (@decodedRaw.mapName)
      decodedRaw.predefined (@decodedRaw.mode)) decoded_declarations).trans
    ((congrArg (fun cn => assemble Metamodel.raw.declarations cn (@decodedRaw.mapName)
      decodedRaw.predefined (@decodedRaw.mode)) names).trans
    ((congrArg (fun mn => assemble Metamodel.raw.declarations Metamodel.raw.className mn
      decodedRaw.predefined (@decodedRaw.mode)) arrows).trans
    ((congrArg (fun pr => assemble Metamodel.raw.declarations Metamodel.raw.className
      (@Metamodel.raw.mapName) pr (@decodedRaw.mode)) predef).trans
    (congrArg (fun mo => assemble Metamodel.raw.declarations Metamodel.raw.className
      (@Metamodel.raw.mapName) Metamodel.raw.predefined mo) modes))))

-- [proof->req~formalcd-metamodel-shape~1]
theorem decoded_wellFormed : decodedRaw.WellFormed := decodedRaw_exact.symm ▸ Metamodel.wellFormed
noncomputable def decodedDiagram : CDOver Metamodel.vocabulary Metamodel.registry :=
  ⟨decodedRaw,decoded_wellFormed⟩
-- [proof->req~formalcd-metamodel-shape~1]
theorem decodedDiagram_exact : decodedDiagram = Metamodel.diagram := by
  have ext (a b : CDOver Metamodel.vocabulary Metamodel.registry)
      (h : a.toRawOver = b.toRawOver) : a = b := by
    cases a; cases b; cases h; rfl
  exact ext _ _ decodedRaw_exact

/-- Finite counts describe this figure only; formula and binding equality above
still quantify all complete candidates. -/
instance declarationFintype : Fintype Declaration where
  elems := {.predefStrIn,.classIn,.mapIn,.predefIn,.singIn,.domIn,.inclIn,.nameSet,.predefNameSet,.soSet,.taSet,.predSet,.nameTotal,.nameSingle,.predefNameTotal,.predefNameSingle,.soTotal,.soSingle,.taTotal,.taSingle,.argsTotal,.predTotal,.predSingle,.classifiersCover,.classifiersDisjoint,.predefinedCover,.predefinedDisjoint,.key,.nd,.ad}
  complete d := by cases d <;> simp
instance nameNodeFintype : Fintype Metamodel.NameNode where
  elems := {.classifier,.class,.map,.incl,.predef,.sing,.dom,.string,.predefStr}
  complete v := by cases v <;> simp
instance arityNodeFintype : Fintype Metamodel.ArityNode where
  elems := {.formula,.signature,.map,.class}
  complete v := by cases v <;> simp

-- [proof->req~formalcd-metamodel-shape~1]
theorem inventories : Fintype.card Metamodel.Node = 11 ∧ Fintype.card Edge = 13 ∧
    Fintype.card Metamodel.NameNode = 9 ∧ Fintype.card NameEdge = 9 ∧
    Fintype.card Metamodel.ArityNode = 4 ∧ Fintype.card ArityEdge = 4 ∧
    Fintype.card Declaration = 30 := by decide

def edgeCode : Edge → Nat
  | .predefStrIn => 0
  | .classIn => 1
  | .mapIn => 2
  | .predefIn => 3
  | .singIn => 4
  | .domIn => 5
  | .inclIn => 6
  | .name => 7
  | .predefName => 8
  | .so => 9
  | .ta => 10
  | .args => 11
  | .pred => 12

/-- A discriminator of actual full formula observations, used only to establish
that the 30 authored entries are distinct. It does not define formula equality. -/
def fingerprint : FormulaCode Symbol arities shape → Nat
  | ⟨.inl .inclusion,b⟩ => edgeCode (b.edge ())
  | ⟨.inl .setValued,b⟩ => 100 + edgeCode (b.edge ())
  | ⟨.inl .total,b⟩ => 200 + edgeCode (b.edge ())
  | ⟨.inl .singleValued,b⟩ => 300 + edgeCode (b.edge ())
  | ⟨.inl (.cover (_ + 1)),b⟩ => 400 + edgeCode (b.edge .zero)
  | ⟨.inl (.disjoint (_ + 1)),b⟩ => 500 + edgeCode (b.edge .zero)
  | ⟨.inl (.key _),_⟩ => 600
  | ⟨.inr .nd,_⟩ => 700
  | ⟨.inr .ad,_⟩ => 701
  | _ => 1000

-- [proof->req~formalcd-metamodel-shape~1]
theorem declaration_injective : Function.Injective declaration := by
  have discriminates : Function.Injective (fun d => fingerprint (declaration d).val) := by decide
  intro a b h
  exact discriminates (congrArg (fun f : Certified => fingerprint f.val) h)

-- [proof->req~formalcd-metamodel-shape~1]
theorem declaration_identity (a b : Declaration) :
    FormulaCode.Same (declaration a).val (declaration b).val ↔ a = b := by
  rw [FormulaCode.same_exact]
  constructor
  · exact fun h => declaration_injective (Subtype.ext h)
  · rintro rfl; rfl

-- [proof->req~formalcd-metamodel-shape~1]
theorem distinct_shared_name : Edge.name ≠ Edge.predefName ∧
    mapName .name = mapName .predefName := ⟨by decide,rfl⟩

/-- These source identities inhabit separate carriers, as in native Shape. -/
abbrev SingletonClass := Metamodel.SingletonClass
abbrev SingletonObject := Metamodel.SingletonObject
def objectClass : SingletonObject → SingletonClass := fun _ => .sing
-- [proof->req~formalcd-metamodel-shape~1]
theorem singleton_identity : objectClass .star = Metamodel.modeledSing ∧
    predefined .sing = some () ∧ registry.kind () = .singleton := ⟨rfl,rfl,rfl⟩

-- [proof->req~formalcd-metamodel-shape~1]
theorem mutation_changes_meaning : decode (argsFormula false) ≠ decode (argsFormula true) := by
  intro h
  have eq := congrArg (fun f => f.val.symbol) (formulaEquivalence.injective h)
  cases eq

-- [proof->req~formalcd-metamodel-shape~1]
theorem mutation_retains_binding : (argsFormula false).val.binding = (argsFormula true).val.binding := rfl

end FormalCD.BendMetamodelShape
