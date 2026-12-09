module

public import Clafer.BendShapeRoles
public import Clafer.Shape.Diagram
public import FormalCD.BendFormulaIdentity

/-! Local effective predicate banks, SoSyM Figure 16/Table 4 and §6.2.3.
The complete formula (symbol and every vertex/arrow assignment) is retained.
Local CD validity supplies no model, compilation or gluing conclusion. -/

@[expose] public section
namespace Clafer.BendShapeDiagrams
open CategoryTheory DPGraph DPGraph.BendMorphism BendShapeRoles

abbrev Formula (s : Recipe) := Σ p : Predicates.Symbol,Map (BendPredicateSignature.arity p) (graph s.kind s.parent)

-- [proof->req~clafer-individual-shapes~1]
noncomputable def formulaEquiv (s : Recipe) : Formula s ≃ DPGraph.Formula Predicates.signature s.decode.carrier where
  toFun f := (BendPredicateSignature.formulaEquiv _ f).translate (toOriginal s.kind s.parent)
  invFun f := (BendPredicateSignature.formulaEquiv _).symm (f.translate (fromOriginal s.kind s.parent))
  left_inv f := by
    apply (BendPredicateSignature.formulaEquiv _).injective
    change BendPredicateSignature.formulaEquiv _ ((BendPredicateSignature.formulaEquiv _).symm _) = _
    rw [Equiv.apply_symm_apply,DPGraph.Formula.translate_comp,native_roundtrip,DPGraph.Formula.translate_id]
  right_inv f := by
    change (BendPredicateSignature.formulaEquiv _ ((BendPredicateSignature.formulaEquiv _).symm _)).translate _ = _
    rw [Equiv.apply_symm_apply,DPGraph.Formula.translate_comp,original_roundtrip,DPGraph.Formula.translate_id]

def code (s : Recipe) (f : Formula s) : FormalCD.BendVocabulary.FormulaCode Predicates.Symbol BendPredicateSignature.arity (graph s.kind s.parent) :=
  ⟨f.1,f.2.code⟩
-- [proof->req~formalcd-formula-identity~1]
theorem code_valid (s : Recipe) (f : Formula s) : (code s f).Valid := f.2.valid
-- [proof->req~formalcd-formula-identity~1]
theorem code_injective (s : Recipe) : Function.Injective (code s) := by
  rintro ⟨p,⟨a,ha⟩⟩ ⟨q,⟨b,hb⟩⟩ h
  change FormalCD.BendVocabulary.FormulaCode.mk p a = FormalCD.BendVocabulary.FormulaCode.mk q b at h
  cases h
  rfl
-- [proof->req~formalcd-formula-identity~1]
theorem code_same (s : Recipe) (a b : Formula s) : FormalCD.BendVocabulary.FormulaCode.Same (code s a) (code s b) ↔ a = b :=
  (FormalCD.BendVocabulary.FormulaCode.same_exact _ _).trans (code_injective s).eq_iff

-- [impl->req~clafer-individual-shapes~1]
def unary (s : Recipe) (m : Maps s.kind s.parent) : Map BendPredicateSignature.unary (graph s.kind s.parent) where
  code := ⟨(fun v => match v with | .source => slotSource m | .target => slotTarget m),fun _ => m⟩
  valid := ⟨fun _ => rfl,fun _ => rfl⟩

def inverse (s : Recipe) (parent : Enabled s.parent) : Map BendPredicateSignature.opposite (graph s.kind s.parent) where
  code := ⟨(fun v => match v with | .left => .source parent | .right => .head),
    (fun e => match (e : Bool) with | false => .head parent | true => .parent parent)⟩
  valid := by constructor <;> intro e <;> cases e <;> rfl

def triangle (s : Recipe) (parent : Enabled s.parent) (reference : Enabled (reference s.kind)) :
    Map BendPredicateSignature.triangle (graph s.kind s.parent) where
  code := ⟨(fun v => match v with | .first => .source parent | .middle => .head | .last => .target reference),
    (fun e => match e with | .first => .head parent | .second => .dereference reference | .direct => .target parent reference)⟩
  valid := by constructor <;> intro e <;> cases e <;> rfl

def keyMember (s : Recipe) (parent : Enabled s.parent) (reference : Enabled (reference s.kind)) :
    BendPredicateSignature.Index 2 → Class s.kind s.parent
  | .zero => .source parent
  | .next .zero => .target reference

def keyEdge (s : Recipe) (parent : Enabled s.parent) (reference : Enabled (reference s.kind)) :
    BendPredicateSignature.Index 2 → Maps s.kind s.parent
  | .zero => .parent parent
  | .next .zero => .dereference reference

def key (s : Recipe) (parent : Enabled s.parent) (reference : Enabled (reference s.kind)) :
    Map (BendPredicateSignature.fanOut 2) (graph s.kind s.parent) where
  code := ⟨(fun v => match v with | none => .head | some i => keyMember s parent reference i),keyEdge s parent reference⟩
  valid := by
    constructor <;> intro i
    all_goals cases i with
    | zero => rfl
    | next i => cases i with
      | zero => rfl
      | next i => cases i

-- [proof->req~clafer-individual-shapes~1]
theorem reference_present (k : Kind) (r : Enabled (reference k)) : k ≠ .basic := by
  cases k with
  | basic => exact r.elim
  | referenceSet | referenceBag => intro bad; cases bad

def setValued (s : Recipe) (m : Maps s.kind s.parent) : Formula s := ⟨.setValued,unary s m⟩
def multiplicity (s : Recipe) (r : Predicates.Range) (m : Maps s.kind s.parent) : Formula s :=
  ⟨.targetMultiplicity r,unary s m⟩
def inverseFormula (s : Recipe) (p : Enabled s.parent) : Formula s := ⟨.inverse,inverse s p⟩
def triangleFormula (s : Recipe) (p : Enabled s.parent) (r : Enabled (reference s.kind)) : Formula s :=
  ⟨.commutation,triangle s p r⟩
def keyFormula (s : Recipe) (p : Enabled s.parent) (r : Enabled (reference s.kind)) : Formula s :=
  ⟨.key 2,key s p r⟩

-- [proof->req~clafer-individual-shapes~1]
theorem unary_binding (s : Recipe) (m : Maps s.kind s.parent) :
    (BendPredicateSignature.bindingEquiv .setValued _ (unary s m)).comp (toOriginal s.kind s.parent) =
      FormalCD.arrowBinding (Roles.arrow (mapEquiv s.kind s.parent m)) := by
  apply Prefunctor.ext (by intro x; cases x with
    | source => exact source_exact s.kind s.parent m
    | target => exact target_exact s.kind s.parent m)
  intro a b e
  cases e
  cases m <;> rfl
-- [proof->req~clafer-individual-shapes~1]
theorem setValued_exact (s : Recipe) (m : Maps s.kind s.parent) :
    formulaEquiv s (setValued s m) = FormalCD.setValuedFormula (Roles.arrow (mapEquiv s.kind s.parent m)) :=
  congrArg (DPGraph.Formula.mk (σ := Predicates.signature) .setValued) (unary_binding s m)
-- [proof->req~clafer-individual-shapes~1]
theorem multiplicity_exact (s : Recipe) (r : Predicates.Range) (m : Maps s.kind s.parent) :
    formulaEquiv s (multiplicity s r m) =
      ⟨.targetMultiplicity r,FormalCD.arrowBinding (Roles.arrow (mapEquiv s.kind s.parent m))⟩ :=
  congrArg (DPGraph.Formula.mk (σ := Predicates.signature) (.targetMultiplicity r)) (unary_binding s m)

-- [proof->req~clafer-individual-shapes~1]
theorem inverse_exact (s : Recipe) (p : Enabled s.parent) :
    formulaEquiv s (inverseFormula s p) = ⟨.inverse,Shape.inverseBinding s.decode (enabled_true p)⟩ := by
  apply congrArg (DPGraph.Formula.mk (σ := Predicates.signature) .inverse)
  apply Prefunctor.ext (by intro x; cases x <;> rfl)
  intro a b e
  cases e <;> rfl
-- [proof->req~clafer-individual-shapes~1]
theorem triangle_exact (s : Recipe) (p : Enabled s.parent) (r : Enabled (reference s.kind)) :
    formulaEquiv s (triangleFormula s p r) =
      ⟨.commutation,Shape.triangleBinding s.decode (enabled_true p) (reference_present s.kind r)⟩ := by
  apply congrArg (DPGraph.Formula.mk (σ := Predicates.signature) .commutation)
  apply Prefunctor.ext (by intro x; cases x <;> rfl)
  intro a b e
  cases e <;> rfl
-- [proof->req~clafer-individual-shapes~1]
theorem key_exact (s : Recipe) (p : Enabled s.parent) (r : Enabled (reference s.kind)) :
    formulaEquiv s (keyFormula s p r) =
      ⟨.key 2,Shape.keyBinding s.decode (enabled_true p) (reference_present s.kind r)⟩ := by
  apply congrArg (DPGraph.Formula.mk (σ := Predicates.signature) (.key 2))
  apply Prefunctor.ext (by
    intro x
    cases x with
    | center => rfl
    | member i => fin_cases i <;> rfl)
  intro a b e
  cases e with
  | edge i => fin_cases i <;> rfl



def isSet : Kind → Bool
  | .referenceSet => true
  | .basic | .referenceBag => false

def setReference (k : Kind) (set : Enabled (isSet k)) : Enabled (reference k) := by
  cases k with
  | basic | referenceBag => exact set.elim
  | referenceSet => exact set
-- [proof->req~clafer-individual-shapes~1]
theorem set_kind (k : Kind) (set : Enabled (isSet k)) : k = .referenceSet := by
  cases k with
  | basic | referenceBag => exact set.elim
  | referenceSet => rfl

def referenceOf (k : Kind) (h : k ≠ .basic) : Enabled (reference k) := by
  cases k with
  | basic => exact False.elim (h rfl)
  | referenceSet | referenceBag => exact ()

-- [impl->req~clafer-individual-shapes~1]
inductive Item (s : Recipe) where
  | ordinary (edge : Maps s.kind s.parent) (mode : Roles.mode s.kind (mapRole edge) = .ordinary)
  | headMultiplicity (parent : Enabled s.parent)
  | targetMultiplicity (parent : Enabled s.parent) (reference : Enabled (reference s.kind))
  | parentMultiplicity (parent : Enabled s.parent)
  | dereferenceMultiplicity (reference : Enabled (reference s.kind))
  | inverse (parent : Enabled s.parent)
  | triangle (parent : Enabled s.parent) (reference : Enabled (reference s.kind))
  | key (set : Enabled (isSet s.kind)) (parent : Enabled s.parent)

-- [impl->req~clafer-individual-shapes~1]
def declaration (s : Recipe) : Item s → Formula s
  | .ordinary edge _ => setValued s edge
  | .headMultiplicity parent => multiplicity s s.multiplicity (.head parent)
  | .targetMultiplicity parent reference => multiplicity s s.multiplicity (.target parent reference)
  | .parentMultiplicity parent => multiplicity s Clafer.one (.parent parent)
  | .dereferenceMultiplicity reference => multiplicity s Clafer.one (.dereference reference)
  | .inverse parent => inverseFormula s parent
  | .triangle parent reference => triangleFormula s parent reference
  | .key set parent => keyFormula s parent (setReference s.kind set)

/-- Full identity closes the image bank; item/proof identity is irrelevant. -/
def Member (s : Recipe) (f : Formula s) : Prop := ∃ item,declaration s item = f

def RawMember (s : Recipe)
    (f : FormalCD.BendVocabulary.FormulaCode Predicates.Symbol BendPredicateSignature.arity (graph s.kind s.parent)) : Prop :=
  ∃ item,FormalCD.BendVocabulary.FormulaCode.Same (code s (declaration s item)) f

-- [proof->req~formalcd-formula-identity~1]
theorem member_raw (s : Recipe) (f : Formula s) : RawMember s (code s f) ↔ Member s f := by
  simp only [RawMember,Member,code_same]

-- [proof->req~clafer-individual-shapes~1]
theorem indexed_sound (s : Recipe) (item : Item s) : formulaEquiv s (declaration s item) ∈ s.decode.declarations := by
  cases item with
  | ordinary edge mode =>
    rw [show declaration s (.ordinary edge mode) = setValued s edge from rfl,setValued_exact]
    exact Or.inl ⟨_,_,Roles.arrow (mapEquiv s.kind s.parent edge),mode,rfl⟩
  | headMultiplicity parent =>
    rw [show declaration s (.headMultiplicity parent) = multiplicity s s.multiplicity (.head parent) from rfl,multiplicity_exact]
    exact Or.inr (Or.inl ⟨mapEquiv s.kind s.parent (.head parent),Or.inl rfl,rfl⟩)
  | targetMultiplicity parent reference =>
    rw [show declaration s (.targetMultiplicity parent reference) = multiplicity s s.multiplicity (.target parent reference) from rfl,multiplicity_exact]
    exact Or.inr (Or.inl ⟨mapEquiv s.kind s.parent (.target parent reference),Or.inr rfl,rfl⟩)
  | parentMultiplicity parent =>
    rw [show declaration s (.parentMultiplicity parent) = multiplicity s Clafer.one (.parent parent) from rfl,multiplicity_exact]
    exact Or.inr (Or.inr (Or.inl ⟨mapEquiv s.kind s.parent (.parent parent),Or.inl rfl,rfl⟩))
  | dereferenceMultiplicity reference =>
    rw [show declaration s (.dereferenceMultiplicity reference) = multiplicity s Clafer.one (.dereference reference) from rfl,multiplicity_exact]
    exact Or.inr (Or.inr (Or.inl ⟨mapEquiv s.kind s.parent (.dereference reference),Or.inr rfl,rfl⟩))
  | inverse parent => exact (inverse_exact s parent).symm ▸ Shape.inverse_declared s.decode (enabled_true parent)
  | triangle parent reference =>
    rw [show declaration s (.triangle parent reference) = triangleFormula s parent reference from rfl,triangle_exact]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,_,rfl⟩))))
  | key set parent =>
    rw [show declaration s (.key set parent) = keyFormula s parent (setReference s.kind set) from rfl,key_exact]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨set_kind s.kind set,_,_,rfl⟩))))

-- [proof->req~clafer-individual-shapes~1]
theorem ordinary_arrow_binding (k : Kind) (parent : Bool) {a b : Roles.Class k parent} (e : a ⟶ b) :
    FormalCD.arrowBinding (G := Roles.graph k parent) e =
      FormalCD.arrowBinding (G := Roles.graph k parent) (Roles.arrow (⟨e.val,e.property.1⟩ : Roles.Map k parent)) := by
  rcases e with ⟨r,hp,hs,ht⟩
  have aeq : Roles.mapSource (⟨r,hp⟩ : Roles.Map k parent) = a := Subtype.ext hs
  have beq : Roles.mapTarget (⟨r,hp⟩ : Roles.Map k parent) = b := Subtype.ext ht
  cases aeq; cases beq; rfl

-- [proof->req~clafer-individual-shapes~1]
theorem indexed_complete (s : Recipe) (f : DPGraph.Formula Predicates.signature s.decode.carrier)
    (member : f ∈ s.decode.declarations) : ∃ item,formulaEquiv s (declaration s item) = f := by
  rcases member with ordinary | effective | one | inv | triangle | key
  · rcases ordinary with ⟨a,b,e,mode,rfl⟩
    let m : Maps s.kind s.parent := (mapEquiv s.kind s.parent).symm ⟨e.val,e.property.1⟩
    have role : mapRole m = e.val := congrArg Subtype.val ((mapEquiv s.kind s.parent).apply_symm_apply ⟨e.val,e.property.1⟩)
    refine ⟨.ordinary m ((congrArg (Roles.mode s.kind) role).trans mode),?_⟩
    change formulaEquiv s (setValued s m) = _
    rw [setValued_exact]
    change DPGraph.Formula.mk _ _ = DPGraph.Formula.mk _ _
    apply congrArg (DPGraph.Formula.mk (σ := Predicates.signature) .setValued)
    have normalized := ordinary_arrow_binding s.kind s.parent e
    have same := (mapEquiv s.kind s.parent).apply_symm_apply ⟨e.val,e.property.1⟩
    exact (congrArg (fun q : Roles.Map s.kind s.parent =>
      FormalCD.arrowBinding (G := s.decode.carrier) (Roles.arrow q)) same).trans normalized.symm
  · rcases effective with ⟨m,role,rfl⟩
    obtain ⟨native,rfl⟩ := (mapEquiv s.kind s.parent).surjective m
    change mapRole native = .head ∨ mapRole native = .target at role
    cases native with
    | head parent => exact ⟨.headMultiplicity parent,multiplicity_exact s s.multiplicity (.head parent)⟩
    | parent parent => cases role <;> contradiction
    | dereference reference => cases role <;> contradiction
    | target parent reference => exact ⟨.targetMultiplicity parent reference,multiplicity_exact s s.multiplicity (.target parent reference)⟩
  · rcases one with ⟨m,role,rfl⟩
    obtain ⟨native,rfl⟩ := (mapEquiv s.kind s.parent).surjective m
    change mapRole native = .parent ∨ mapRole native = .dereference at role
    cases native with
    | head parent => cases role <;> contradiction
    | parent parent => exact ⟨.parentMultiplicity parent,multiplicity_exact s Clafer.one (.parent parent)⟩
    | dereference reference => exact ⟨.dereferenceMultiplicity reference,multiplicity_exact s Clafer.one (.dereference reference)⟩
    | target parent reference => cases role <;> contradiction
  · rcases inv with ⟨hp,rfl⟩
    exact ⟨.inverse (enable s.parent hp),inverse_exact s _⟩
  · rcases triangle with ⟨hp,hr,rfl⟩
    exact ⟨.triangle (enable s.parent hp) (referenceOf s.kind hr),triangle_exact s _ _⟩
  · rcases key with ⟨hk,hp,hr,rfl⟩
    change s.kind = .referenceSet at hk
    have hs : isSet s.kind = true := by rw [hk]; rfl
    exact ⟨.key (enable _ hs) (enable s.parent hp),key_exact s _ _⟩

-- [proof->req~clafer-individual-shapes~1]
theorem member_exact (s : Recipe) (f : Formula s) : Member s f ↔ formulaEquiv s f ∈ s.decode.declarations := by
  constructor
  · rintro ⟨item,rfl⟩; exact indexed_sound s item
  · intro h
    obtain ⟨item,equal⟩ := indexed_complete s _ h
    exact ⟨item,(formulaEquiv s).injective equal⟩

-- [proof->req~formalcd-formula-identity~1]
theorem raw_member_exact (s : Recipe) (f) : RawMember s f ↔
    ∃ typed : Formula s, code s typed = f ∧ formulaEquiv s typed ∈ s.decode.declarations := by
  constructor
  · rintro ⟨item,equal⟩
    exact ⟨declaration s item,(FormalCD.BendVocabulary.FormulaCode.same_exact _ _).mp equal,indexed_sound s item⟩
  · rintro ⟨typed,rfl,h⟩
    exact (member_raw s typed).mpr ((member_exact s typed).mpr h)

/-- Any raw member is admitted, rather than only matching a symbol or edge list. -/
-- [proof->req~formalcd-formula-identity~1]
theorem raw_member_valid (s : Recipe) (f) (h : RawMember s f) : f.Valid := by
  obtain ⟨typed,rfl,_⟩ := (raw_member_exact s f).mp h
  exact code_valid s typed

namespace Names
open FormalCD.BendName
-- [proof->req~formalcd-naming~1]
theorem append_valid (a b : Name) : valid (a.text ++ b.text) = true := by
  rw [valid_exact]
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact (valid_exact _).mp a.admitted c h
  · exact (valid_exact _).mp b.admitted c h

def append (a b : Name) : Name := ⟨a.text ++ b.text,append_valid a b⟩
-- [proof->req~formalcd-naming~1]
theorem append_decode (a b : Name) : decode (append a b) = decode a ++ decode b := by
  apply stringEquiv.symm.injective
  change encode (decode (append a b)) = encode (decode a ++ decode b)
  rw [encode_decode]
  apply (show Function.Injective Name.text from by intro x y h; cases x; cases y; cases h; rfl)
  simp [append,encode,String.toList_append,decode,chars_codes]

end Names

def className (s : Recipe) : Class s.kind s.parent → FormalCD.BendName.Name
  | .head => s.name
  | .source _ => FormalCD.BendName.encode "source"
  | .target _ => FormalCD.BendName.encode "target"
def mapName (s : Recipe) : Maps s.kind s.parent → FormalCD.BendName.Name
  | .head _ => s.name
  | .parent _ => FormalCD.BendName.encode "parent"
  | .dereference _ => FormalCD.BendName.encode "dref"
  | .target _ _ => Names.append s.name (FormalCD.BendName.encode "*")

-- [proof->req~clafer-individual-shapes~1]
theorem class_name_exact (s : Recipe) (c : Class s.kind s.parent) :
    FormalCD.BendName.decode (className s c) = (Shape.raw s.decode).className (classEquiv s.kind s.parent c) := by
  cases c <;> simp [className,Shape.raw,Recipe.decode,classEquiv,classDecode,classRole]
-- [proof->req~clafer-individual-shapes~1]
theorem map_name_exact (s : Recipe) (m : Maps s.kind s.parent) :
    FormalCD.BendName.decode (mapName s m) = (Shape.raw s.decode).mapName (Roles.arrow (mapEquiv s.kind s.parent m)) := by
  cases m <;> simp [mapName,Names.append_decode,Shape.raw,Recipe.decode,mapEquiv,mapDecode,mapRole,Roles.arrow]

/-- The decoded native image bank on the corresponding role carrier. Every
metadata action is obtained from its native role action, not from a supplied CD. -/
-- [impl->req~clafer-individual-shapes~1]
noncomputable def raw (s : Recipe) : FormalCD.Raw Shape.roleRegistry where
  carrier := s.decode.carrier
  declarations := {f | ∃ item,formulaEquiv s (declaration s item) = f}
  className c := FormalCD.BendName.decode (className s ((classEquiv s.kind s.parent).symm c))
  mapName e := FormalCD.BendName.decode (mapName s ((mapEquiv s.kind s.parent).symm ⟨e.val,e.property.1⟩))
  predefined _ := none
  mode e := mode s.kind (mapRole ((mapEquiv s.kind s.parent).symm ⟨e.val,e.property.1⟩))

-- [proof->req~clafer-individual-shapes~1]
theorem declarations_exact (s : Recipe) : (raw s).declarations = s.decode.declarations := by
  ext f
  exact ⟨by rintro ⟨i,rfl⟩;exact indexed_sound s i,indexed_complete s f⟩
-- [proof->req~clafer-individual-shapes~1]
theorem raw_class_exact (s : Recipe) : (raw s).className = (Shape.raw s.decode).className := by
  funext c
  exact (class_name_exact s _).trans (congrArg (Shape.raw s.decode).className ((classEquiv s.kind s.parent).apply_symm_apply c))
-- [proof->req~clafer-individual-shapes~1]
theorem raw_map_exact (s : Recipe) : @(raw s).mapName = @(Shape.raw s.decode).mapName := by
  funext a b e
  have h := map_name_exact s ((mapEquiv s.kind s.parent).symm ⟨e.val,e.property.1⟩)
  have role := congrArg Subtype.val ((mapEquiv s.kind s.parent).apply_symm_apply ⟨e.val,e.property.1⟩)
  exact h.trans (congrArg (fun r => match r with | Roles.MapRole.head => s.decode.name | .parent => "parent" | .dereference => "dref" | .target => s.decode.name ++ "*") role)
-- [proof->req~clafer-individual-shapes~1]
theorem raw_mode_exact (s : Recipe) : @(raw s).mode = @(Shape.raw s.decode).mode := by
  funext a b e
  exact (mode_exact s.kind _).trans (congrArg (Roles.mode s.kind) (congrArg Subtype.val ((mapEquiv s.kind s.parent).apply_symm_apply ⟨e.val,e.property.1⟩)))
-- [proof->req~clafer-individual-shapes~1]
theorem raw_exact (s : Recipe) : raw s = Shape.raw s.decode := by
  have hd := declarations_exact s
  have hc := raw_class_exact s
  have hm := raw_map_exact s
  have ho := raw_mode_exact s
  cases s with | mk kind parent name multiplicity =>
    simp only [raw,Shape.raw] at hd hc hm ho ⊢
    rw [hd,hc,hm,ho]

-- [proof->req~clafer-individual-shapes~1]
theorem wellFormed (s : Recipe) : (raw s).WellFormed := (raw_exact s).symm ▸ Shape.raw_wellFormed s.decode
noncomputable def diagram (s : Recipe) : FormalCD.CD Shape.roleRegistry := ⟨raw s,wellFormed s⟩
-- [proof->req~clafer-individual-shapes~1]
theorem diagram_exact (s : Recipe) : diagram s = Shape.diagram s.decode := by
  apply (show Function.Injective (FormalCD.CD.toRaw (R := Shape.roleRegistry)) from by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ h;cases h;rfl)
  exact raw_exact s

/-- The native identity realization includes the entire valid binding and mode
law; its ordinary action is the role-carrier identity after the graph bridge. -/
def identityRealization (s : Recipe) : Realization s (graph s.kind s.parent)
    (fun m => mode s.kind (mapRole m)) where
  binding := Map.id _
  modes := by intro m;exact mode_exact s.kind (mapRole m)

-- [proof->req~clafer-individual-shapes~1]
theorem inverse_member_exact (s : Recipe) (f : Formula s) (symbol : f.1 = .inverse) :
    Member s f ↔ ∃ p,declaration s (.inverse p) = f := by
  constructor
  · rintro ⟨item,equal⟩
    have selected := (congrArg Sigma.fst equal).trans symbol
    cases item <;> try { cases selected }
    exact ⟨_,equal⟩
  · rintro ⟨p,h⟩;exact ⟨.inverse p,h⟩
-- [proof->req~clafer-individual-shapes~1]
theorem key_member_exact (s : Recipe) (f : Formula s) (symbol : f.1 = .key 2) :
    Member s f ↔ ∃ set parent,declaration s (.key set parent) = f := by
  constructor
  · rintro ⟨item,equal⟩
    have selected := (congrArg Sigma.fst equal).trans symbol
    cases item <;> try { cases selected }
    exact ⟨_,_,equal⟩
  · rintro ⟨set,parent,h⟩;exact ⟨.key set parent,h⟩

end Clafer.BendShapeDiagrams
