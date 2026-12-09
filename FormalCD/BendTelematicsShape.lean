module

public import FormalCD.BendVC
public import FormalCD.BendStructure

/-! The complete Figure 21b native presentation, SoSyM §6.1.1–3 and the
PDF p.21 twelve-formula inventory. Full formula equality includes every vertex
and arrow; shared names do not identify roles. This module models the actual
native construction and decodes its supported diagram to the ordinary one.
Finite enumerations describe this figure only. Whole-model semantics is separate.
This is a mathematical representation correspondence, not a verified translation
of Bend source. -/
@[expose] public section
namespace FormalCD.BendTelematicsShape
open CategoryTheory DPGraph DPGraph.BendMorphism
open FormalCD.BendVocabulary FormalCD.BendStructure DPGraph.BendPredicateSignature
open FormalCD.BendVC (DiagramEdge diagramShape diagramToOriginal diagramFromOriginal arities vocabulary description description_valid)

abbrev Certified := FormulaCode.Certified BendVC.Symbol arities diagramShape
abbrev Ordinary := Formula Telematics.vocabulary.signature Telematics.graph

noncomputable def decode (f : Certified) : Ordinary := BendVC.formulaToOriginal (FormulaCode.toFormula f)
noncomputable def encode (f : Ordinary) : Certified := FormulaCode.fromFormula (BendVC.formulaFromOriginal f)

-- [proof->req~formalcd-figure21-example~1]
noncomputable def formulaEquivalence : Certified ≃ Ordinary :=
  FormulaCode.equivalence.trans BendVC.formulaEquiv

-- [proof->req~formalcd-figure21-example~1]
theorem decode_encode (f : Ordinary) : decode (encode f) = f := formulaEquivalence.apply_symm_apply f
-- [proof->req~formalcd-figure21-example~1]
theorem encode_decode (f : Certified) : encode (decode f) = f := formulaEquivalence.symm_apply_apply f
-- [proof->req~formalcd-figure21-example~1]
theorem formula_exact (f g : Certified) : FormulaCode.Same f.val g.val ↔ decode f = decode g := by
  rw [FormulaCode.same_exact]
  constructor
  · exact fun h => congrArg decode (Subtype.ext h)
  · exact fun h => congrArg Subtype.val (formulaEquivalence.injective h)

def select2 {A : Type} (first second : A) : Index 2 → A
  | .zero => first
  | .next .zero => second

-- [impl->req~formalcd-figure21-example~1]
def inclusions : Map (fanIn 2) diagramShape where
  code.vertex | none => .comp | some i => select2 .ecu .display i
  code.edge := select2 .i1 .i2
  valid := by
    constructor <;> intro i <;> cases i with
    | zero => rfl
    | next i => cases i with
      | zero => rfl
      | next i => exact nomatch i

def opposite : Map BendPredicateSignature.opposite diagramShape where
  code.vertex | .left => .display | .right => .ecu
  code.edge | false => .server | true => .display
  valid := ⟨by intro e; cases e <;> rfl,by intro e; cases e <;> rfl⟩

abbrev Declaration := Telematics.Declaration

def inclusion (e : DiagramEdge) : Certified :=
  ⟨⟨.inl .inclusion,(Supported.unaryMap diagramShape e).code⟩,(Supported.unaryMap diagramShape e).valid⟩
def setValued (e : DiagramEdge) : Certified :=
  ⟨⟨.inl .setValued,(Supported.unaryMap diagramShape e).code⟩,(Supported.unaryMap diagramShape e).valid⟩
def multiplicity (e : DiagramEdge) (lower upper : Nat) : Certified :=
  ⟨⟨.inl (.targetMultiplicity ⟨lower,.finite upper⟩),(Supported.unaryMap diagramShape e).code⟩,
    (Supported.unaryMap diagramShape e).valid⟩

-- [impl->req~formalcd-figure21-example~1]
def declaration : Declaration → Certified
  | .disjoint => ⟨⟨.inl (.disjoint 2),inclusions.code⟩,inclusions.valid⟩
  | .cover => ⟨⟨.inl (.cover 2),inclusions.code⟩,inclusions.valid⟩
  | .inverse => ⟨⟨.inl .inverse,opposite.code⟩,opposite.valid⟩
  | .i1 => inclusion .i1
  | .i2 => inclusion .i2
  | .displayMult => multiplicity .display 0 5
  | .versionMult => multiplicity .version 1 1
  | .serverMult => multiplicity .server 0 1
  | .vc => FormulaCode.fromFormula BendVC.formula
  | .versionSet => setValued .version
  | .serverSet => setValued .server
  | .displaySet => setValued .display

-- [proof->req~formalcd-figure21-example~1]
theorem inclusions_binding :
    (BendVC.arityFromOriginal (.inl (.cover 2))).comp
      (inclusions.toPrefunctor.comp diagramToOriginal) = Telematics.inclusions := by
  apply Prefunctor.ext (by intro v; cases v with
    | center => rfl
    | member i => fin_cases i <;> rfl)
  intro a b e
  cases e with | edge i => fin_cases i <;> rfl

-- [proof->req~formalcd-figure21-example~1]
theorem declaration_exact (d : Declaration) : decode (declaration d) = Telematics.declaration d := by
  cases d with
  | vc => exact BendVC.formula_exact
  | cover => exact congrArg (Formula.mk _) inclusions_binding
  | disjoint => exact congrArg (Formula.mk _) inclusions_binding
  | inverse =>
    apply congrArg (Formula.mk _)
    apply Prefunctor.ext (by intro v; cases v <;> rfl)
    intro a b e; cases e <;> rfl
  | _ =>
    apply congrArg (Formula.mk _)
    apply Prefunctor.ext (by intro v; cases v <;> rfl)
    intro a b e; cases e; rfl

-- [impl->req~formalcd-declarations~1]
structure Entry (f : FormulaCode BendVC.Symbol arities diagramShape) where
  item : Declaration
  same : FormulaCode.Same (declaration item).val f

-- [proof->req~formalcd-declarations~1]
theorem entry_exact (f : Certified) : Nonempty (Entry f.val) ↔ decode f ∈ Telematics.raw.declarations := by
  constructor
  · rintro ⟨⟨i,h⟩⟩
    exact ⟨i,(declaration_exact i).symm.trans ((formula_exact _ _).mp h)⟩
  · rintro ⟨i,h⟩
    exact ⟨⟨i,(formula_exact _ _).mpr ((declaration_exact i).trans h)⟩⟩

-- [proof->req~formalcd-declarations~1]
theorem entry_respects (f g : FormulaCode BendVC.Symbol arities diagramShape)
    (same : FormulaCode.Same f g) : Nonempty (Entry f) ↔ Nonempty (Entry g) := by
  rw [(FormulaCode.same_exact _ _).mp same]

-- [proof->req~formalcd-figure21-example~1]
theorem declared (d : Declaration) : Nonempty (Entry (declaration d).val) :=
  ⟨⟨d,(FormulaCode.same_exact _ _).mpr rfl⟩⟩

-- [proof->req~formalcd-figure21-example~1]
theorem declaration_injective {a b : Declaration} (same : FormulaCode.Same (declaration a).val (declaration b).val) : a = b := by
  apply Telematics.declaration_injective
  rw [← declaration_exact a,← declaration_exact b]
  exact (formula_exact _ _).mp same

def registry : BendStructure.Registry Unit := ⟨fun _ => BendName.encode "Int",fun _ => .primitive⟩
def registryEquiv : Unit ≃ Telematics.Predefined :=
  ⟨fun _ => .int,fun _ => (),by intro x; cases x; rfl,by intro x; cases x; rfl⟩

-- [proof->req~formalcd-figure21-example~1]
theorem registry_exact (i : Unit) :
    BendName.decode (registry.name i) = Telematics.registry.name (registryEquiv i) ∧
    registry.kind i = Telematics.registry.kind (registryEquiv i) :=
  ⟨BendName.decode_encode _,rfl⟩

-- [impl->req~formalcd-figure21-example~1]
def className : Telematics.Node → BendName.Name
  | .comp => BendName.encode "Comp"
  | .ecu => BendName.encode "ECU"
  | .display => BendName.encode "Display"
  | .int => BendName.encode "Int"
def mapName : DiagramEdge → BendName.Name
  | .i1 | .i2 => BendName.encode "isA"
  | .server => BendName.encode "server"
  | .display => BendName.encode "display"
  | .version => BendName.encode "version"
def mode : DiagramEdge → MapMode
  | .i1 | .i2 => .inclusion
  | .server | .display | .version => .ordinary
def predefined : Telematics.Node → Option Unit
  | .int => some ()
  | _ => none

def metadata : Total.Metadata diagramShape Unit := ⟨className,mapName,predefined,mode⟩
-- [proof->req~formalcd-figure21-example~1]
theorem class_name_exact (v : Telematics.Node) : BendName.decode (className v) = Telematics.nodeName v := by
  cases v <;> exact BendName.decode_encode _
-- [proof->req~formalcd-figure21-example~1]
theorem map_name_exact (e : DiagramEdge) : BendName.decode (mapName e) =
    Telematics.edgeName (diagramToOriginal.map (Total.arrow diagramShape e)) := by
  cases e <;> exact BendName.decode_encode _
-- [proof->req~formalcd-figure21-example~1]
theorem mode_exact (e : DiagramEdge) : mode e = Telematics.edgeMode (diagramToOriginal.map (Total.arrow diagramShape e)) := by
  cases e <;> rfl
-- [proof->req~formalcd-figure21-example~1]
theorem predefined_exact (v : Telematics.Node) : Option.map registryEquiv (predefined v) = Telematics.raw.predefined v := by
  cases v <;> rfl

def declarations : Set (Formula (signatureOf arities) diagramShape.carrier) :=
  Set.range (fun d => FormulaCode.toFormula (declaration d))
-- [proof->req~formalcd-declarations~1]
theorem declarations_exact (f : Certified) : FormulaCode.toFormula f ∈ declarations ↔ Nonempty (Entry f.val) := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨⟨d,(FormulaCode.full_formula_exact _ _).mpr h⟩⟩
  · rintro ⟨⟨d,h⟩⟩
    exact ⟨d,(FormulaCode.full_formula_exact _ _).mp h⟩

-- [impl->req~formalcd-figure21-example~1]
noncomputable def raw : BendStructure.Raw vocabulary Unit := Total.raw vocabulary diagramShape declarations metadata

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
    have nameEq : "Int" = Telematics.nodeName c :=
      (BendName.decode_encode "Int").symm.trans (eq.trans (class_name_exact c))
    cases c <;> simp_all [predefined,Telematics.nodeName]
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
  apply (Supported.defaults_exact description description_valid diagramShape declarations metadata).mpr
  constructor
  · intro e h
    change mode e = .inclusion at h
    cases e <;> simp only [mode] at h <;> cases h
    · exact ⟨.i1,rfl⟩
    · exact ⟨.i2,rfl⟩
  · intro e h
    change mode e = .ordinary at h
    cases e <;> simp only [mode] at h <;> cases h
    · exact ⟨.serverSet,rfl⟩
    · exact ⟨.displaySet,rfl⟩
    · exact ⟨.versionSet,rfl⟩

-- [proof->req~formalcd-structure~1]
theorem wellFormed : raw.WellFormed registry := ⟨naming,defaults⟩
noncomputable def vocabularyLive : description.Live := Classical.choice (extension_live (fun _ : Telematics.Extra => BendVC.shape))
-- [impl->req~formalcd-figure21-example~1]
noncomputable def diagram : Supported.CD description registry := ⟨vocabularyLive,⟨raw,wellFormed⟩⟩
-- [proof->req~formalcd-figure21-example~1]
theorem diagram_raw : diagram.diagram.raw = raw := rfl

/-- Decode the actual supported object's full declaration set and actual
metadata, changing registry identities by the explicit singleton equivalence. -/
noncomputable def decodedRaw : RawOver Telematics.vocabulary Telematics.registry where
  carrier := Telematics.graph
  declarations := (fun f => decode (FormulaCode.fromFormula f)) '' raw.object.declarations
  className c := BendName.decode (raw.className c)
  mapName e := BendName.decode (raw.mapName (diagramFromOriginal.map e))
  predefined c := Option.map registryEquiv (raw.predefined c)
  mode e := raw.mode (diagramFromOriginal.map e)

-- [proof->req~formalcd-figure21-example~1]
theorem decoded_declarations : decodedRaw.declarations = Telematics.raw.declarations := by
  ext f
  constructor
  · rintro ⟨g,⟨d,rfl⟩,rfl⟩
    exact ⟨d,(declaration_exact d).symm⟩
  · rintro ⟨d,rfl⟩
    exact ⟨FormulaCode.toFormula (declaration d),⟨d,rfl⟩,declaration_exact d⟩

-- [proof->req~formalcd-figure21-example~1]
theorem decodedRaw_exact : decodedRaw = Telematics.raw := by
  have names : decodedRaw.className = Telematics.raw.className := funext class_name_exact
  have predef : decodedRaw.predefined = Telematics.raw.predefined := funext predefined_exact
  have arrows : @decodedRaw.mapName = @Telematics.raw.mapName := by
    funext a b e
    cases e <;> exact BendName.decode_encode _
  have modes : @decodedRaw.mode = @Telematics.raw.mode := by
    funext a b e
    cases e <;> rfl
  let assemble (ds : Set Ordinary) (cn : Telematics.Node → String)
      (mn : ∀ {a b : Telematics.graph}, (a ⟶ b) → String)
      (pr : Telematics.Node → Option Telematics.Predefined)
      (mo : ∀ {a b : Telematics.graph}, (a ⟶ b) → MapMode) :
      RawOver Telematics.vocabulary Telematics.registry :=
    ⟨⟨Telematics.graph,ds⟩,cn,mn,pr,mo⟩
  exact (congrArg (fun ds => assemble ds decodedRaw.className (@decodedRaw.mapName)
      decodedRaw.predefined (@decodedRaw.mode)) decoded_declarations).trans
    ((congrArg (fun cn => assemble Telematics.raw.declarations cn (@decodedRaw.mapName)
      decodedRaw.predefined (@decodedRaw.mode)) names).trans
    ((congrArg (fun mn => assemble Telematics.raw.declarations Telematics.raw.className mn
      decodedRaw.predefined (@decodedRaw.mode)) arrows).trans
    ((congrArg (fun pr => assemble Telematics.raw.declarations Telematics.raw.className
      (@Telematics.raw.mapName) pr (@decodedRaw.mode)) predef).trans
    (congrArg (fun mo => assemble Telematics.raw.declarations Telematics.raw.className
      (@Telematics.raw.mapName) Telematics.raw.predefined mo) modes))))

-- [proof->req~formalcd-figure21-example~1]
theorem decoded_wellFormed : decodedRaw.WellFormed := decodedRaw_exact.symm ▸ Telematics.wellFormed
noncomputable def decodedDiagram : CDOver Telematics.vocabulary Telematics.registry :=
  ⟨decodedRaw,decoded_wellFormed⟩
-- [proof->req~formalcd-figure21-example~1]
theorem decodedDiagram_exact : decodedDiagram = Telematics.diagram := by
  have ext (a b : CDOver Telematics.vocabulary Telematics.registry)
      (h : a.toRawOver = b.toRawOver) : a = b := by
    cases a; cases b; cases h; rfl
  exact ext _ _ decodedRaw_exact


-- [proof->req~formalcd-figure21-example~1]
noncomputable def effectiveFormulasEquiv : {f // f ∈ raw.object.declarations} ≃
    {f // f ∈ Telematics.raw.declarations} where
  toFun f := ⟨BendVC.formulaToOriginal f.val,by
    rw [← decoded_declarations]
    exact ⟨f.val,f.property,congrArg BendVC.formulaToOriginal (FormulaCode.to_from f.val)⟩⟩
  invFun f := ⟨BendVC.formulaFromOriginal f.val,by
    obtain ⟨d,hd⟩ := f.property
    refine ⟨d,?_⟩
    apply BendVC.formulaEquiv.injective
    exact (declaration_exact d).trans (hd.trans (BendVC.formula_original_roundtrip f.val).symm)⟩
  left_inv f := Subtype.ext (BendVC.formula_native_roundtrip f.val)
  right_inv f := Subtype.ext (BendVC.formula_original_roundtrip f.val)

noncomputable instance : Fintype {f // f ∈ raw.object.declarations} :=
  Fintype.ofEquiv {f // f ∈ Telematics.raw.declarations} effectiveFormulasEquiv.symm

-- [proof->req~formalcd-figure21-example~1]
theorem twelve_effective_formulas : Fintype.card {f // f ∈ raw.object.declarations} = 12 :=
  (Fintype.card_congr effectiveFormulasEquiv).trans Telematics.twelve_effective_formulas

-- [proof->req~formalcd-figure21-example~1]
theorem no_singleton_required (i : Unit) : registry.kind i ≠ .singleton := by
  cases i
  intro h
  cases h

end FormalCD.BendTelematicsShape
