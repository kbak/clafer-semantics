module
public import Clafer.MCS.Metamodel
public import FormalCD.BendMetamodelShape

/-! Figure 23, SoSyM §6.2.3 and the accepted seven-association source-bound
correction. This is the exact supported syntactic diagram, not its structural
interpretation, realization, or semantic self-instance. All formula equality
retains the complete binding. Finite inventories describe this figure only. -/
@[expose] public section
namespace Clafer.BendMCSMetamodel
open CategoryTheory DPGraph DPGraph.BendMorphism
open FormalCD FormalCD.BendVocabulary FormalCD.BendStructure
open DPGraph.BendPredicateSignature

abbrev Node := MCS.Metamodel.Node
abbrev Discipline := MCS.Metamodel.Discipline
-- [impl->req~clafer-mcs-metamodel~1]
inductive Edge where
  | classIn
  | mapIn
  | inclIn
  | predefStrIn
  | label
  | so
  | ta
  | args
  | pred
  | headClass
  | sourceClass
  | targetClass
  | headMap
  | parentMap
  | drefMap
  | targetMap
  | superS
  | superH
  | superT
  | formulas
  deriving DecidableEq

def source : Edge → Node
  | .classIn => .classRole
  | .mapIn => .mapRole
  | .inclIn => .inclRole
  | .predefStrIn => .predefStr
  | .label => .role
  | .so => .mapRole
  | .ta => .mapRole
  | .args => .formula
  | .pred => .formula
  | .headClass => .clafer
  | .sourceClass => .clafer
  | .targetClass => .clafer
  | .headMap => .clafer
  | .parentMap => .clafer
  | .drefMap => .clafer
  | .targetMap => .clafer
  | .superS => .clafer
  | .superH => .clafer
  | .superT => .clafer
  | .formulas => .clafer
def target : Edge → Node
  | .classIn => .role
  | .mapIn => .role
  | .inclIn => .mapRole
  | .predefStrIn => .string
  | .label => .string
  | .so => .classRole
  | .ta => .classRole
  | .args => .mapRole
  | .pred => .signature
  | .headClass => .classRole
  | .sourceClass => .classRole
  | .targetClass => .classRole
  | .headMap => .mapRole
  | .parentMap => .mapRole
  | .drefMap => .mapRole
  | .targetMap => .mapRole
  | .superS => .inclRole
  | .superH => .inclRole
  | .superT => .inclRole
  | .formulas => .formula
def shape : Graph := ⟨Node,Edge,source,target⟩
-- [proof->req~clafer-mcs-metamodel~1]
def shapeEquiv : GraphEquiv shape (Graph.ofQuiver MCS.Metamodel.graph) where
  vertex := Equiv.refl _
  edge :=
    { toFun
        | .classIn => ⟨.classRole,.role,.classIn⟩
        | .mapIn => ⟨.mapRole,.role,.mapIn⟩
        | .inclIn => ⟨.inclRole,.mapRole,.inclIn⟩
        | .predefStrIn => ⟨.predefStr,.string,.predefStrIn⟩
        | .label => ⟨.role,.string,.label⟩
        | .so => ⟨.mapRole,.classRole,.so⟩
        | .ta => ⟨.mapRole,.classRole,.ta⟩
        | .args => ⟨.formula,.mapRole,.args⟩
        | .pred => ⟨.formula,.signature,.pred⟩
        | .headClass => ⟨.clafer,.classRole,.headClass⟩
        | .sourceClass => ⟨.clafer,.classRole,.sourceClass⟩
        | .targetClass => ⟨.clafer,.classRole,.targetClass⟩
        | .headMap => ⟨.clafer,.mapRole,.headMap⟩
        | .parentMap => ⟨.clafer,.mapRole,.parentMap⟩
        | .drefMap => ⟨.clafer,.mapRole,.drefMap⟩
        | .targetMap => ⟨.clafer,.mapRole,.targetMap⟩
        | .superS => ⟨.clafer,.inclRole,.superS⟩
        | .superH => ⟨.clafer,.inclRole,.superH⟩
        | .superT => ⟨.clafer,.inclRole,.superT⟩
        | .formulas => ⟨.clafer,.formula,.formulas⟩
      invFun x := by
        rcases x with ⟨a,b,e⟩
        cases e with
        | classIn => exact .classIn
        | mapIn => exact .mapIn
        | inclIn => exact .inclIn
        | predefStrIn => exact .predefStrIn
        | label => exact .label
        | so => exact .so
        | ta => exact .ta
        | args => exact .args
        | pred => exact .pred
        | headClass => exact .headClass
        | sourceClass => exact .sourceClass
        | targetClass => exact .targetClass
        | headMap => exact .headMap
        | parentMap => exact .parentMap
        | drefMap => exact .drefMap
        | targetMap => exact .targetMap
        | superS => exact .superS
        | superH => exact .superH
        | superT => exact .superT
        | formulas => exact .formulas
      left_inv e := by cases e <;> rfl
      right_inv e := by rcases e with ⟨a,b,e⟩;cases e <;> rfl }
  source_eq e := by cases e <;> rfl
  target_eq e := by cases e <;> rfl
abbrev graphTo := FormalCD.BendMetamodelShape.Bridge.forward shapeEquiv
abbrev graphFrom := FormalCD.BendMetamodelShape.Bridge.backward shapeEquiv

def nodeAt (i : Fin 9) : Node := ([.clafer,.role,.classRole,.mapRole,.inclRole,.string,.predefStr,.formula,.signature] : List Node).get ⟨i.val,i.isLt⟩
def nodeIndex : Node → Fin 9
  | .clafer => 0
  | .role => 1
  | .classRole => 2
  | .mapRole => 3
  | .inclRole => 4
  | .string => 5
  | .predefStr => 6
  | .formula => 7
  | .signature => 8
-- [proof->req~clafer-mcs-metamodel~1]
def nodeEquiv : Node ≃ Fin 9 where
  toFun := nodeIndex
  invFun := nodeAt
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

noncomputable def nodeNativeIndex := nodeEquiv.trans (indexEquiv 9).symm
-- [proof->req~clafer-mcs-metamodel~1]
theorem node_native_inverse (x : Node) : nodeNativeIndex.symm (nodeNativeIndex x) = x := nodeNativeIndex.symm_apply_apply x

def nodes : List Node := List.ofFn nodeAt
-- [proof->req~clafer-mcs-metamodel~1]
theorem nodes_complete (x : Node) : x ∈ nodes := List.mem_ofFn.mpr ⟨nodeIndex x,nodeEquiv.symm_apply_apply x⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem nodes_nodup : nodes.Nodup := List.nodup_ofFn.mpr nodeEquiv.symm.injective
-- [proof->req~clafer-mcs-metamodel~1]
theorem nodes_length : nodes.length = 9 := List.length_ofFn

def edgeAt (i : Fin 20) : Edge := ([.classIn,.mapIn,.inclIn,.predefStrIn,.label,.so,.ta,.args,.pred,.headClass,.sourceClass,.targetClass,.headMap,.parentMap,.drefMap,.targetMap,.superS,.superH,.superT,.formulas] : List Edge).get ⟨i.val,i.isLt⟩
def edgeIndex : Edge → Fin 20
  | .classIn => 0
  | .mapIn => 1
  | .inclIn => 2
  | .predefStrIn => 3
  | .label => 4
  | .so => 5
  | .ta => 6
  | .args => 7
  | .pred => 8
  | .headClass => 9
  | .sourceClass => 10
  | .targetClass => 11
  | .headMap => 12
  | .parentMap => 13
  | .drefMap => 14
  | .targetMap => 15
  | .superS => 16
  | .superH => 17
  | .superT => 18
  | .formulas => 19
-- [proof->req~clafer-mcs-metamodel~1]
def edgeEquiv : Edge ≃ Fin 20 where
  toFun := edgeIndex
  invFun := edgeAt
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

noncomputable def edgeNativeIndex := edgeEquiv.trans (indexEquiv 20).symm
-- [proof->req~clafer-mcs-metamodel~1]
theorem edge_native_inverse (x : Edge) : edgeNativeIndex.symm (edgeNativeIndex x) = x := edgeNativeIndex.symm_apply_apply x

def edges : List Edge := List.ofFn edgeAt
-- [proof->req~clafer-mcs-metamodel~1]
theorem edges_complete (x : Edge) : x ∈ edges := List.mem_ofFn.mpr ⟨edgeIndex x,edgeEquiv.symm_apply_apply x⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem edges_nodup : edges.Nodup := List.nodup_ofFn.mpr edgeEquiv.symm.injective
-- [proof->req~clafer-mcs-metamodel~1]
theorem edges_length : edges.length = 20 := List.length_ofFn

def extraArity (_ : Discipline) : Graph := shape
abbrev Symbol := Predicates.Symbol ⊕ Discipline
abbrev arities := extensionArity extraArity
def description : Description Symbol arities := extension extraArity
-- [proof->req~formalcd-signature-extension~1]
theorem description_valid : description.Valid := extension_valid extraArity
noncomputable def vocabulary := description.toVocabulary description_valid

noncomputable def symbolTo : (p : Symbol) → (arities p).carrier ⥤q MCS.Metamodel.vocabulary.signature.arity p
  | .inl p => BendPredicateSignature.toOriginal p
  | .inr _ => graphTo
noncomputable def symbolFrom : (p : Symbol) → MCS.Metamodel.vocabulary.signature.arity p ⥤q (arities p).carrier
  | .inl p => BendPredicateSignature.fromOriginal p
  | .inr _ => graphFrom
-- [proof->req~clafer-mcs-metamodel~1]
theorem symbol_native (p : Symbol) : (symbolTo p).comp (symbolFrom p) = Prefunctor.id (arities p).carrier := by
  cases p with
  | inl p => exact BendPredicateSignature.native_roundtrip p
  | inr _ => exact FormalCD.BendMetamodelShape.Bridge.native_roundtrip _
-- [proof->req~clafer-mcs-metamodel~1]
theorem symbol_original (p : Symbol) : (symbolFrom p).comp (symbolTo p) = Prefunctor.id (MCS.Metamodel.vocabulary.signature.arity p) := by
  cases p with
  | inl p => exact BendPredicateSignature.original_roundtrip p
  | inr _ => exact FormalCD.BendMetamodelShape.Bridge.original_roundtrip _
/-- Every full binding corresponds, rather than only the authored formula table. -/
-- [proof->req~formula-translation~1]
noncomputable def bindingEquivalence (p : Symbol) :
    Map (arities p) shape ≃ (MCS.Metamodel.vocabulary.signature.arity p ⥤q MCS.Metamodel.graph) where
  toFun b := ((symbolFrom p).comp b.toPrefunctor).comp graphTo
  invFun b := Map.fromPrefunctor (((symbolTo p).comp b).comp graphFrom)
  left_inv b := by
    apply Map.equivalence.injective
    change (Map.fromPrefunctor _).toPrefunctor = b.toPrefunctor
    rw [Map.to_from]
    simp only [Prefunctor.comp_assoc]
    rw [show graphTo.comp graphFrom = Prefunctor.id shape.carrier from FormalCD.BendMetamodelShape.Bridge.native_roundtrip shapeEquiv,
      Prefunctor.comp_id,← Prefunctor.comp_assoc,symbol_native,Prefunctor.id_comp]
  right_inv b := by
    change ((symbolFrom p).comp (Map.fromPrefunctor _).toPrefunctor).comp graphTo = b
    rw [Map.to_from]
    simp only [Prefunctor.comp_assoc]
    rw [show graphFrom.comp graphTo = Prefunctor.id MCS.Metamodel.graph from FormalCD.BendMetamodelShape.Bridge.original_roundtrip shapeEquiv,
      Prefunctor.comp_id,← Prefunctor.comp_assoc,symbol_original,Prefunctor.id_comp]

abbrev Certified := FormulaCode.Certified Symbol arities shape
abbrev Ordinary := Formula MCS.Metamodel.vocabulary.signature MCS.Metamodel.graph

noncomputable def decode (f : Certified) : Ordinary :=
  ⟨f.val.symbol,bindingEquivalence f.val.symbol ⟨f.val.binding,f.property⟩⟩
noncomputable def encode (f : Ordinary) : Certified :=
  let b := (bindingEquivalence f.symbol).symm f.binding
  ⟨⟨f.symbol,b.code⟩,b.valid⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem decode_encode (f : Ordinary) : decode (encode f) = f := by
  cases f with
  | mk p b => exact congrArg (Formula.mk p) ((bindingEquivalence p).apply_symm_apply b)
-- [proof->req~clafer-mcs-metamodel~1]
theorem encode_decode (f : Certified) : encode (decode f) = f := by
  rcases f with ⟨⟨p,b⟩,h⟩
  apply Subtype.ext
  exact congrArg (fun m : Map (arities p) shape => (⟨p,m.code⟩ : FormulaCode Symbol arities shape))
    ((bindingEquivalence p).symm_apply_apply ⟨b,h⟩)
noncomputable def formulaEquivalence : Certified ≃ Ordinary :=
  ⟨decode,encode,encode_decode,decode_encode⟩

/-- Whole formula equality includes the symbol and every vertex/arrow action. -/
-- [proof->req~clafer-mcs-metamodel~1]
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



def original : (e : Edge) → MCS.Metamodel.Edge (source e) (target e)
  | .classIn => .classIn
  | .mapIn => .mapIn
  | .inclIn => .inclIn
  | .predefStrIn => .predefStrIn
  | .label => .label
  | .so => .so
  | .ta => .ta
  | .args => .args
  | .pred => .pred
  | .headClass => .headClass
  | .sourceClass => .sourceClass
  | .targetClass => .targetClass
  | .headMap => .headMap
  | .parentMap => .parentMap
  | .drefMap => .drefMap
  | .targetMap => .targetMap
  | .superS => .superS
  | .superH => .superH
  | .superT => .superT
  | .formulas => .formulas
-- [proof->req~clafer-mcs-metamodel~1]
theorem original_exact (e : Edge) : graphTo.map (Total.arrow shape e) = original e := by cases e <;> rfl
def isTotal : Edge → Bool
  | .classIn => false
  | .mapIn => false
  | .inclIn => false
  | .predefStrIn => false
  | .label => true
  | .so => true
  | .ta => true
  | .args => true
  | .pred => true
  | .headClass => true
  | .sourceClass => false
  | .targetClass => false
  | .headMap => false
  | .parentMap => false
  | .drefMap => false
  | .targetMap => false
  | .superS => false
  | .superH => false
  | .superT => false
  | .formulas => false
-- [proof->req~clafer-mcs-metamodel~1]
theorem isTotal_exact (e : Edge) : isTotal e = MCS.Metamodel.isTotal (original e) := by cases e <;> rfl
def isSingle : Edge → Bool
  | .classIn => false
  | .mapIn => false
  | .inclIn => false
  | .predefStrIn => false
  | .label => true
  | .so => true
  | .ta => true
  | .args => false
  | .pred => true
  | .headClass => true
  | .sourceClass => true
  | .targetClass => true
  | .headMap => true
  | .parentMap => true
  | .drefMap => true
  | .targetMap => true
  | .superS => true
  | .superH => true
  | .superT => true
  | .formulas => false
-- [proof->req~clafer-mcs-metamodel~1]
theorem isSingle_exact (e : Edge) : isSingle e = MCS.Metamodel.isSingle (original e) := by cases e <;> rfl
def isOwned : Edge → Bool
  | .classIn => false
  | .mapIn => false
  | .inclIn => false
  | .predefStrIn => false
  | .label => false
  | .so => false
  | .ta => false
  | .args => false
  | .pred => false
  | .headClass => true
  | .sourceClass => false
  | .targetClass => false
  | .headMap => false
  | .parentMap => false
  | .drefMap => false
  | .targetMap => false
  | .superS => false
  | .superH => false
  | .superT => false
  | .formulas => true
-- [proof->req~clafer-mcs-metamodel~1]
theorem isOwned_exact (e : Edge) : isOwned e = MCS.Metamodel.isOwned (original e) := by cases e <;> rfl
def corrected : Edge → Bool
  | .classIn => false
  | .mapIn => false
  | .inclIn => false
  | .predefStrIn => false
  | .label => false
  | .so => false
  | .ta => false
  | .args => false
  | .pred => false
  | .headClass => false
  | .sourceClass => false
  | .targetClass => false
  | .headMap => true
  | .parentMap => true
  | .drefMap => true
  | .targetMap => true
  | .superS => true
  | .superH => true
  | .superT => true
  | .formulas => false
-- [proof->req~clafer-mcs-metamodel~1]
theorem corrected_exact (e : Edge) : corrected e = MCS.Metamodel.corrected (original e) := by cases e <;> rfl
def mode : Edge → MapMode
  | .classIn => .inclusion
  | .mapIn => .inclusion
  | .inclIn => .inclusion
  | .predefStrIn => .inclusion
  | .label => .ordinary
  | .so => .ordinary
  | .ta => .ordinary
  | .args => .bag
  | .pred => .ordinary
  | .headClass => .ordinary
  | .sourceClass => .ordinary
  | .targetClass => .ordinary
  | .headMap => .ordinary
  | .parentMap => .ordinary
  | .drefMap => .ordinary
  | .targetMap => .ordinary
  | .superS => .ordinary
  | .superH => .ordinary
  | .superT => .ordinary
  | .formulas => .ordinary
-- [proof->req~clafer-mcs-metamodel~1]
theorem mode_exact (e : Edge) : mode e = MCS.Metamodel.edgeMode (original e) := by cases e <;> rfl

def nodeName (n : Node) : BendName.Name := BendName.encode (MCS.Metamodel.nodeName n)
def edgeName : Edge → BendName.Name
  | .classIn => BendName.encode "isA"
  | .mapIn => BendName.encode "isA"
  | .inclIn => BendName.encode "isA"
  | .predefStrIn => BendName.encode "isA"
  | .label => BendName.encode "label"
  | .so => BendName.encode "so"
  | .ta => BendName.encode "ta"
  | .args => BendName.encode "args"
  | .pred => BendName.encode "pred"
  | .headClass => BendName.encode "head"
  | .sourceClass => BendName.encode "source"
  | .targetClass => BendName.encode "target"
  | .headMap => BendName.encode "head"
  | .parentMap => BendName.encode "parent"
  | .drefMap => BendName.encode "dref"
  | .targetMap => BendName.encode "target"
  | .superS => BendName.encode "super_s"
  | .superH => BendName.encode "super_h"
  | .superT => BendName.encode "super_t"
  | .formulas => BendName.encode "formulas"
-- [proof->req~clafer-mcs-metamodel~1]
theorem node_name_exact (n : Node) : BendName.decode (nodeName n) = MCS.Metamodel.nodeName n := BendName.decode_encode _
-- [proof->req~clafer-mcs-metamodel~1]
theorem edge_name_exact (e : Edge) : BendName.decode (edgeName e) = MCS.Metamodel.edgeName (original e) := by cases e <;> exact BendName.decode_encode _

def select2 {A : Type} (first second : A) : Index 2 → A
  | .zero => first
  | .next .zero => second

def partition : Map (fanIn 2) shape where
  code.vertex | none => .role | some i => select2 .classRole .mapRole i
  code.edge := select2 .classIn .mapIn
  valid := by
    constructor <;> intro i <;> cases i with
    | zero => rfl
    | next i => cases i with
      | zero => rfl
      | next i => exact nomatch i

def keyBinding : Map (fanOut 2) shape where
  code.vertex | none => .formula | some i => select2 .mapRole .signature i
  code.edge := select2 .args .pred
  valid := by
    constructor <;> intro i <;> cases i with
    | zero => rfl
    | next i => cases i with
      | zero => rfl
      | next i => exact nomatch i
-- [proof->req~clafer-mcs-metamodel~1]
theorem partition_binding : bindingEquivalence (.inl (.cover 2)) partition = MCS.Metamodel.partition := by
  apply Prefunctor.ext (by intro v;cases v with
    | center => rfl
    | member i => fin_cases i <;> rfl)
  intro a b e
  cases e with | edge i => fin_cases i <;> rfl
-- [proof->req~clafer-mcs-metamodel~1]
theorem key_binding : bindingEquivalence (.inl (.key 2)) keyBinding = MCS.Metamodel.keyBinding := by
  apply Prefunctor.ext (by intro v;cases v with
    | center => rfl
    | member i => fin_cases i <;> rfl)
  intro a b e
  cases e with | edge i => fin_cases i <;> rfl

def discipline (d : Discipline) : Certified := ⟨⟨.inr d,(Map.id shape).code⟩,(Map.id shape).valid⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem discipline_exact (d : Discipline) : decode (discipline d) = MCS.Metamodel.discipline d := by
  apply congrArg (Formula.mk (σ := MCS.Metamodel.vocabulary.signature) (.inr d))
  change (graphFrom.comp (Map.id shape).toPrefunctor).comp graphTo = Prefunctor.id _
  rw [Map.to_id,Prefunctor.comp_id]
  exact FormalCD.BendMetamodelShape.Bridge.original_roundtrip shapeEquiv

def inclusion (e : Edge) : Certified :=
  ⟨⟨.inl (.inclusion),(Supported.unaryMap shape e).code⟩,(Supported.unaryMap shape e).valid⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem inclusion_exact (e : Edge) : decode (inclusion e) =
    MCS.Metamodel.vocabulary.embed ⟨.inclusion,FormalCD.arrowBinding (original e)⟩ := by
  apply congrArg (Formula.mk (σ := MCS.Metamodel.vocabulary.signature) (.inl (.inclusion)))
  apply Prefunctor.ext (by intro x;cases x <;> rfl)
  intro a b ae
  cases ae
  cases e <;> rfl
def setValued (e : Edge) : Certified :=
  ⟨⟨.inl (.setValued),(Supported.unaryMap shape e).code⟩,(Supported.unaryMap shape e).valid⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem setValued_exact (e : Edge) : decode (setValued e) =
    MCS.Metamodel.vocabulary.embed ⟨.setValued,FormalCD.arrowBinding (original e)⟩ := by
  apply congrArg (Formula.mk (σ := MCS.Metamodel.vocabulary.signature) (.inl (.setValued)))
  apply Prefunctor.ext (by intro x;cases x <;> rfl)
  intro a b ae
  cases ae
  cases e <;> rfl
def total (e : Edge) : Certified :=
  ⟨⟨.inl (.total),(Supported.unaryMap shape e).code⟩,(Supported.unaryMap shape e).valid⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem total_exact (e : Edge) : decode (total e) =
    MCS.Metamodel.vocabulary.embed ⟨.total,FormalCD.arrowBinding (original e)⟩ := by
  apply congrArg (Formula.mk (σ := MCS.Metamodel.vocabulary.signature) (.inl (.total)))
  apply Prefunctor.ext (by intro x;cases x <;> rfl)
  intro a b ae
  cases ae
  cases e <;> rfl
def singleValued (e : Edge) : Certified :=
  ⟨⟨.inl (.singleValued),(Supported.unaryMap shape e).code⟩,(Supported.unaryMap shape e).valid⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem singleValued_exact (e : Edge) : decode (singleValued e) =
    MCS.Metamodel.vocabulary.embed ⟨.singleValued,FormalCD.arrowBinding (original e)⟩ := by
  apply congrArg (Formula.mk (σ := MCS.Metamodel.vocabulary.signature) (.inl (.singleValued)))
  apply Prefunctor.ext (by intro x;cases x <;> rfl)
  intro a b ae
  cases ae
  cases e <;> rfl
def owned (e : Edge) : Certified :=
  ⟨⟨.inl (.sourceMultiplicity Clafer.one),(Supported.unaryMap shape e).code⟩,(Supported.unaryMap shape e).valid⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem owned_exact (e : Edge) : decode (owned e) =
    MCS.Metamodel.vocabulary.embed ⟨.sourceMultiplicity Clafer.one,FormalCD.arrowBinding (original e)⟩ := by
  apply congrArg (Formula.mk (σ := MCS.Metamodel.vocabulary.signature) (.inl (.sourceMultiplicity Clafer.one)))
  apply Prefunctor.ext (by intro x;cases x <;> rfl)
  intro a b ae
  cases ae
  cases e <;> rfl
def correctedFormula (e : Edge) : Certified :=
  ⟨⟨.inl (.sourceMultiplicity Clafer.optional),(Supported.unaryMap shape e).code⟩,(Supported.unaryMap shape e).valid⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem correctedFormula_exact (e : Edge) : decode (correctedFormula e) =
    MCS.Metamodel.vocabulary.embed ⟨.sourceMultiplicity Clafer.optional,FormalCD.arrowBinding (original e)⟩ := by
  apply congrArg (Formula.mk (σ := MCS.Metamodel.vocabulary.signature) (.inl (.sourceMultiplicity Clafer.optional)))
  apply Prefunctor.ext (by intro x;cases x <;> rfl)
  intro a b ae
  cases ae
  cases e <;> rfl

-- [impl->req~clafer-mcs-metamodel~1]
inductive Item where
  | inclusion (edge : Edge) (enabled : mode edge = .inclusion)
  | ordinary (edge : Edge) (enabled : mode edge = .ordinary)
  | total (edge : Edge) (enabled : isTotal edge = true)
  | single (edge : Edge) (enabled : isSingle edge = true)
  | owned (edge : Edge) (enabled : isOwned edge = true)
  | corrected (edge : Edge) (enabled : corrected edge = true)
  | cover | disjoint | key | nd | ad

-- [impl->req~clafer-mcs-metamodel~1]
def declaration : Item → Certified
  | .inclusion edge _ => inclusion edge
  | .ordinary edge _ => setValued edge
  | .total edge _ => total edge
  | .single edge _ => singleValued edge
  | .owned edge _ => owned edge
  | .corrected edge _ => correctedFormula edge
  | .cover => ⟨⟨.inl (.cover 2),partition.code⟩,partition.valid⟩
  | .disjoint => ⟨⟨.inl (.disjoint 2),partition.code⟩,partition.valid⟩
  | .key => ⟨⟨.inl (.key 2),keyBinding.code⟩,keyBinding.valid⟩
  | .nd => discipline .nd
  | .ad => discipline .ad

-- [proof->req~clafer-mcs-metamodel~1]
theorem cover_exact : decode (declaration .cover) = MCS.Metamodel.vocabulary.embed ⟨.cover 2,MCS.Metamodel.partition⟩ :=
  congrArg (Formula.mk (σ := MCS.Metamodel.vocabulary.signature) (.inl (.cover 2))) partition_binding
-- [proof->req~clafer-mcs-metamodel~1]
theorem disjoint_exact : decode (declaration .disjoint) = MCS.Metamodel.vocabulary.embed ⟨.disjoint 2,MCS.Metamodel.partition⟩ :=
  congrArg (Formula.mk (σ := MCS.Metamodel.vocabulary.signature) (.inl (.disjoint 2))) partition_binding
-- [proof->req~clafer-mcs-metamodel~1]
theorem key_exact : decode (declaration .key) = MCS.Metamodel.vocabulary.embed ⟨.key 2,MCS.Metamodel.keyBinding⟩ :=
  congrArg (Formula.mk (σ := MCS.Metamodel.vocabulary.signature) (.inl (.key 2))) key_binding

-- [proof->req~clafer-mcs-metamodel~1]
theorem indexed_sound (i : Item) : decode (declaration i) ∈ MCS.Metamodel.declarations := by
  cases i with
  | inclusion e h =>
    change decode (inclusion e) ∈ _
    rw [inclusion_exact]
    exact Or.inl ⟨_,_,original e,(mode_exact e).symm.trans h,rfl⟩
  | ordinary e h =>
    change decode (setValued e) ∈ _
    rw [setValued_exact]
    exact Or.inr (Or.inl ⟨_,_,original e,(mode_exact e).symm.trans h,rfl⟩)
  | total e h =>
    change decode (total e) ∈ _
    rw [total_exact]
    exact Or.inr (Or.inr (Or.inl ⟨_,_,original e,(isTotal_exact e).symm.trans h,rfl⟩))
  | single e h =>
    change decode (singleValued e) ∈ _
    rw [singleValued_exact]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,_,original e,(isSingle_exact e).symm.trans h,rfl⟩)))
  | owned e h =>
    change decode (owned e) ∈ _
    rw [owned_exact]
    exact MCS.Metamodel.ownership_declared (original e) ((isOwned_exact e).symm.trans h)
  | corrected e h =>
    change decode (correctedFormula e) ∈ _
    rw [correctedFormula_exact]
    exact MCS.Metamodel.corrected_declared (original e) ((corrected_exact e).symm.trans h)
  | cover => rw [cover_exact];right;right;right;right;right;right;left;rfl
  | disjoint => rw [disjoint_exact];right;right;right;right;right;right;right;left;rfl
  | key => rw [key_exact];exact MCS.Metamodel.literal_key_declared
  | nd => rw [show declaration .nd = discipline .nd from rfl,discipline_exact];right;right;right;right;right;right;right;right;right;left;rfl
  | ad => rw [show declaration .ad = discipline .ad from rfl,discipline_exact];right;right;right;right;right;right;right;right;right;right;rfl

-- [proof->req~clafer-mcs-metamodel~1]
theorem indexed_complete (f : Ordinary) (member : f ∈ MCS.Metamodel.declarations) :
    ∃ i,decode (declaration i) = f := by
  rcases member with incl | ordinary | total | single | owned | corrected | cover | disjoint | key | nd | ad
  · rcases incl with ⟨a,b,e,h,rfl⟩
    cases e
    case classIn => exact ⟨.inclusion .classIn rfl,inclusion_exact .classIn⟩
    case mapIn => exact ⟨.inclusion .mapIn rfl,inclusion_exact .mapIn⟩
    case inclIn => exact ⟨.inclusion .inclIn rfl,inclusion_exact .inclIn⟩
    case predefStrIn => exact ⟨.inclusion .predefStrIn rfl,inclusion_exact .predefStrIn⟩
    case label => contradiction
    case so => contradiction
    case ta => contradiction
    case args => contradiction
    case pred => contradiction
    case headClass => contradiction
    case sourceClass => contradiction
    case targetClass => contradiction
    case headMap => contradiction
    case parentMap => contradiction
    case drefMap => contradiction
    case targetMap => contradiction
    case superS => contradiction
    case superH => contradiction
    case superT => contradiction
    case formulas => contradiction
  · rcases ordinary with ⟨a,b,e,h,rfl⟩
    cases e
    case classIn => contradiction
    case mapIn => contradiction
    case inclIn => contradiction
    case predefStrIn => contradiction
    case label => exact ⟨.ordinary .label rfl,setValued_exact .label⟩
    case so => exact ⟨.ordinary .so rfl,setValued_exact .so⟩
    case ta => exact ⟨.ordinary .ta rfl,setValued_exact .ta⟩
    case args => contradiction
    case pred => exact ⟨.ordinary .pred rfl,setValued_exact .pred⟩
    case headClass => exact ⟨.ordinary .headClass rfl,setValued_exact .headClass⟩
    case sourceClass => exact ⟨.ordinary .sourceClass rfl,setValued_exact .sourceClass⟩
    case targetClass => exact ⟨.ordinary .targetClass rfl,setValued_exact .targetClass⟩
    case headMap => exact ⟨.ordinary .headMap rfl,setValued_exact .headMap⟩
    case parentMap => exact ⟨.ordinary .parentMap rfl,setValued_exact .parentMap⟩
    case drefMap => exact ⟨.ordinary .drefMap rfl,setValued_exact .drefMap⟩
    case targetMap => exact ⟨.ordinary .targetMap rfl,setValued_exact .targetMap⟩
    case superS => exact ⟨.ordinary .superS rfl,setValued_exact .superS⟩
    case superH => exact ⟨.ordinary .superH rfl,setValued_exact .superH⟩
    case superT => exact ⟨.ordinary .superT rfl,setValued_exact .superT⟩
    case formulas => exact ⟨.ordinary .formulas rfl,setValued_exact .formulas⟩
  · rcases total with ⟨a,b,e,h,rfl⟩
    cases e
    case classIn => contradiction
    case mapIn => contradiction
    case inclIn => contradiction
    case predefStrIn => contradiction
    case label => exact ⟨.total .label rfl,total_exact .label⟩
    case so => exact ⟨.total .so rfl,total_exact .so⟩
    case ta => exact ⟨.total .ta rfl,total_exact .ta⟩
    case args => exact ⟨.total .args rfl,total_exact .args⟩
    case pred => exact ⟨.total .pred rfl,total_exact .pred⟩
    case headClass => exact ⟨.total .headClass rfl,total_exact .headClass⟩
    case sourceClass => contradiction
    case targetClass => contradiction
    case headMap => contradiction
    case parentMap => contradiction
    case drefMap => contradiction
    case targetMap => contradiction
    case superS => contradiction
    case superH => contradiction
    case superT => contradiction
    case formulas => contradiction
  · rcases single with ⟨a,b,e,h,rfl⟩
    cases e
    case classIn => contradiction
    case mapIn => contradiction
    case inclIn => contradiction
    case predefStrIn => contradiction
    case label => exact ⟨.single .label rfl,singleValued_exact .label⟩
    case so => exact ⟨.single .so rfl,singleValued_exact .so⟩
    case ta => exact ⟨.single .ta rfl,singleValued_exact .ta⟩
    case args => contradiction
    case pred => exact ⟨.single .pred rfl,singleValued_exact .pred⟩
    case headClass => exact ⟨.single .headClass rfl,singleValued_exact .headClass⟩
    case sourceClass => exact ⟨.single .sourceClass rfl,singleValued_exact .sourceClass⟩
    case targetClass => exact ⟨.single .targetClass rfl,singleValued_exact .targetClass⟩
    case headMap => exact ⟨.single .headMap rfl,singleValued_exact .headMap⟩
    case parentMap => exact ⟨.single .parentMap rfl,singleValued_exact .parentMap⟩
    case drefMap => exact ⟨.single .drefMap rfl,singleValued_exact .drefMap⟩
    case targetMap => exact ⟨.single .targetMap rfl,singleValued_exact .targetMap⟩
    case superS => exact ⟨.single .superS rfl,singleValued_exact .superS⟩
    case superH => exact ⟨.single .superH rfl,singleValued_exact .superH⟩
    case superT => exact ⟨.single .superT rfl,singleValued_exact .superT⟩
    case formulas => contradiction
  · rcases owned with ⟨a,b,e,h,rfl⟩
    cases e
    case classIn => contradiction
    case mapIn => contradiction
    case inclIn => contradiction
    case predefStrIn => contradiction
    case label => contradiction
    case so => contradiction
    case ta => contradiction
    case args => contradiction
    case pred => contradiction
    case headClass => exact ⟨.owned .headClass rfl,owned_exact .headClass⟩
    case sourceClass => contradiction
    case targetClass => contradiction
    case headMap => contradiction
    case parentMap => contradiction
    case drefMap => contradiction
    case targetMap => contradiction
    case superS => contradiction
    case superH => contradiction
    case superT => contradiction
    case formulas => exact ⟨.owned .formulas rfl,owned_exact .formulas⟩
  · rcases corrected with ⟨a,b,e,h,rfl⟩
    cases e
    case classIn => contradiction
    case mapIn => contradiction
    case inclIn => contradiction
    case predefStrIn => contradiction
    case label => contradiction
    case so => contradiction
    case ta => contradiction
    case args => contradiction
    case pred => contradiction
    case headClass => contradiction
    case sourceClass => contradiction
    case targetClass => contradiction
    case headMap => exact ⟨.corrected .headMap rfl,correctedFormula_exact .headMap⟩
    case parentMap => exact ⟨.corrected .parentMap rfl,correctedFormula_exact .parentMap⟩
    case drefMap => exact ⟨.corrected .drefMap rfl,correctedFormula_exact .drefMap⟩
    case targetMap => exact ⟨.corrected .targetMap rfl,correctedFormula_exact .targetMap⟩
    case superS => exact ⟨.corrected .superS rfl,correctedFormula_exact .superS⟩
    case superH => exact ⟨.corrected .superH rfl,correctedFormula_exact .superH⟩
    case superT => exact ⟨.corrected .superT rfl,correctedFormula_exact .superT⟩
    case formulas => contradiction
  · exact ⟨.cover,cover_exact.trans cover.symm⟩
  · exact ⟨.disjoint,disjoint_exact.trans disjoint.symm⟩
  · exact ⟨.key,key_exact.trans key.symm⟩
  · exact ⟨.nd,(discipline_exact .nd).trans nd.symm⟩
  · exact ⟨.ad,(discipline_exact .ad).trans ad.symm⟩

structure Entry (f : FormulaCode Symbol arities shape) where
  item : Item
  same : FormulaCode.Same (declaration item).val f
-- [proof->req~clafer-mcs-metamodel~1]
theorem entry_exact (f : Certified) : Nonempty (Entry f.val) ↔ decode f ∈ MCS.Metamodel.declarations := by
  constructor
  · rintro ⟨⟨i,h⟩⟩
    exact (formula_exact _ _).mp h ▸ indexed_sound i
  · intro h
    obtain ⟨i,h⟩ := indexed_complete (decode f) h
    exact ⟨⟨i,(formula_exact _ _).mpr h⟩⟩
-- [proof->req~formalcd-formula-identity~1]
theorem raw_entry_exact (f : FormulaCode Symbol arities shape) : Nonempty (Entry f) ↔
    ∃ h : f.Valid,decode ⟨f,h⟩ ∈ MCS.Metamodel.declarations := by
  constructor
  · rintro ⟨⟨i,h⟩⟩
    have eq := (FormulaCode.same_exact _ _).mp h
    subst f
    exact ⟨(declaration i).property,indexed_sound i⟩
  · rintro ⟨h,declared⟩
    exact (entry_exact ⟨f,h⟩).mpr declared



def registry : BendStructure.Registry Empty := ⟨Empty.elim,Empty.elim⟩
def metadata : Total.Metadata shape Empty := ⟨nodeName,edgeName,fun _ => none,mode⟩
def declarations : Set (Formula (signatureOf arities) shape.carrier) :=
  Set.range (fun i => FormulaCode.toFormula (declaration i))
-- [proof->req~formalcd-declarations~1]
theorem declarations_exact (f : Certified) : FormulaCode.toFormula f ∈ declarations ↔ Nonempty (Entry f.val) := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨⟨i,(FormulaCode.full_formula_exact _ _).mpr h⟩⟩
  · rintro ⟨⟨i,h⟩⟩
    exact ⟨i,(FormulaCode.full_formula_exact _ _).mp h⟩

-- [impl->req~clafer-mcs-metamodel~1]
noncomputable def raw : BendStructure.Raw vocabulary Empty := Total.raw vocabulary shape declarations metadata
-- [proof->req~clafer-mcs-metamodel~1]
theorem naming : raw.Naming registry where
  predefined_name := by intro c i;exact i.elim
  user_name := by intro c h ⟨i,hi⟩;exact i.elim
  unique_predefined := by intro c d i;exact i.elim
  inclusion_name := by
    intro a b e h
    rcases e with ⟨e,hs,ht⟩
    change mode e = .inclusion at h
    change BendName.Same (edgeName e) (BendName.encode "isA")
    cases e <;> simp only [mode] at h <;> cases h <;> rfl
-- [proof->req~clafer-mcs-metamodel~1]
theorem defaults : raw.Defaults := by
  apply (Supported.defaults_exact description description_valid shape declarations metadata).mpr
  constructor
  · intro e h
    exact ⟨.inclusion e h,rfl⟩
  · intro e h
    exact ⟨.ordinary e h,rfl⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem wellFormed : raw.WellFormed registry := ⟨naming,defaults⟩
noncomputable def vocabularyLive : description.Live := Classical.choice (extension_live extraArity)
-- [impl->req~clafer-mcs-metamodel~1]
noncomputable def diagram : Supported.CD description registry := ⟨vocabularyLive,⟨raw,wellFormed⟩⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem diagram_raw : diagram.diagram.raw = raw := rfl
-- [proof->req~clafer-mcs-metamodel~1]
theorem diagram_supported : description.Valid := diagram.valid

/-- Decode the actual supported diagram's full image bank and metadata. -/
noncomputable def decodedRaw : RawOver MCS.Metamodel.vocabulary Shape.roleRegistry where
  carrier := MCS.Metamodel.graph
  declarations := (fun f => decode (FormulaCode.fromFormula f)) '' raw.object.declarations
  className c := BendName.decode (raw.className c)
  mapName e := BendName.decode (raw.mapName (graphFrom.map e))
  predefined c := raw.predefined c
  mode e := raw.mode (graphFrom.map e)
-- [proof->req~clafer-mcs-metamodel~1]
theorem decoded_declarations : decodedRaw.declarations = MCS.Metamodel.raw.declarations := by
  ext f
  constructor
  · rintro ⟨g,⟨i,rfl⟩,rfl⟩
    exact indexed_sound i
  · intro h
    obtain ⟨i,rfl⟩ := indexed_complete f h
    exact ⟨FormulaCode.toFormula (declaration i),⟨i,rfl⟩,rfl⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem decodedRaw_exact : decodedRaw = MCS.Metamodel.raw := by
  have names : decodedRaw.className = MCS.Metamodel.raw.className := funext node_name_exact
  have predef : decodedRaw.predefined = MCS.Metamodel.raw.predefined := rfl
  have arrows : @decodedRaw.mapName = @MCS.Metamodel.raw.mapName := by
    funext a b e
    cases e <;> exact BendName.decode_encode _
  have modes : @decodedRaw.mode = @MCS.Metamodel.raw.mode := by
    funext a b e
    cases e <;> rfl
  let assemble (ds : Set Ordinary) (cn : Node → String)
      (mn : ∀ {a b : MCS.Metamodel.graph}, (a ⟶ b) → String)
      (pr : Node → Option Empty)
      (mo : ∀ {a b : MCS.Metamodel.graph}, (a ⟶ b) → MapMode) :
      RawOver MCS.Metamodel.vocabulary Shape.roleRegistry :=
    ⟨⟨MCS.Metamodel.graph,ds⟩,cn,mn,pr,mo⟩
  exact (congrArg (fun ds => assemble ds decodedRaw.className (@decodedRaw.mapName)
      decodedRaw.predefined (@decodedRaw.mode)) decoded_declarations).trans
    ((congrArg (fun cn => assemble MCS.Metamodel.raw.declarations cn (@decodedRaw.mapName)
      decodedRaw.predefined (@decodedRaw.mode)) names).trans
    ((congrArg (fun mn => assemble MCS.Metamodel.raw.declarations MCS.Metamodel.raw.className mn
      decodedRaw.predefined (@decodedRaw.mode)) arrows).trans
    ((congrArg (fun pr => assemble MCS.Metamodel.raw.declarations MCS.Metamodel.raw.className
      (@MCS.Metamodel.raw.mapName) pr (@decodedRaw.mode)) predef).trans
    (congrArg (fun mo => assemble MCS.Metamodel.raw.declarations MCS.Metamodel.raw.className
      (@MCS.Metamodel.raw.mapName) MCS.Metamodel.raw.predefined mo) modes))))
-- [proof->req~clafer-mcs-metamodel~1]
theorem decoded_wellFormed : decodedRaw.WellFormed := decodedRaw_exact.symm ▸ MCS.Metamodel.wellFormed
noncomputable def decodedDiagram : CDOver MCS.Metamodel.vocabulary Shape.roleRegistry :=
  ⟨decodedRaw,decoded_wellFormed⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem decodedDiagram_exact : decodedDiagram = MCS.Metamodel.diagram := by
  have ext (a b : CDOver MCS.Metamodel.vocabulary Shape.roleRegistry)
      (h : a.toRawOver = b.toRawOver) : a = b := by
    cases a;cases b;cases h;rfl
  exact ext _ _ decodedRaw_exact

-- [proof->req~clafer-mcs-metamodel~1]
theorem correction_boundary : corrected .headClass = false ∧ corrected .formulas = false ∧
    corrected .parentMap = true ∧ corrected .superH = true ∧ isTotal .headClass = true := by decide
-- [proof->req~clafer-mcs-metamodel~1]
theorem corrected_inventory : edges.filter corrected = [.headMap,.parentMap,.drefMap,.targetMap,.superS,.superH,.superT] := rfl
-- [proof->req~clafer-mcs-metamodel~1]
theorem args_total_bag_key : Nonempty (Entry (total .args).val) ∧ mode .args = .bag ∧
    Nonempty (Entry (declaration .key).val) := ⟨⟨⟨.total .args rfl,(FormulaCode.same_exact _ _).mpr rfl⟩⟩,rfl,
      ⟨⟨.key,(FormulaCode.same_exact _ _).mpr rfl⟩⟩⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem repeated_names_distinct : Edge.headClass ≠ .headMap ∧ BendName.Same (edgeName .headClass) (edgeName .headMap) :=
  by
    constructor
    · intro h;cases h
    · rfl

-- [proof->req~clafer-mcs-metamodel~1]
theorem nodes_native_position (i : Index 9) : nodeNativeIndex (nodeNativeIndex.symm i) = i := nodeNativeIndex.apply_symm_apply i
-- [proof->req~clafer-mcs-metamodel~1]
theorem edges_native_position (i : Index 20) : edgeNativeIndex (edgeNativeIndex.symm i) = i := edgeNativeIndex.apply_symm_apply i
-- [proof->req~clafer-mcs-metamodel~1]
theorem edges_original : edges.map shapeEquiv.edge = MCS.Metamodel.edges := rfl
-- [proof->req~clafer-mcs-metamodel~1]
theorem metadata_predefined (n : Node) : metadata.predefined n = none := rfl

end Clafer.BendMCSMetamodel
