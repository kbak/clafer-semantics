module
public import Clafer.Compile.Local
public import Clafer.BendMCSFormulas

/-! SoSyM Figure 16/Table 4, §5.5 and §6.2.4: generated local declaration bank
and permutation-invariant literal keys over arbitrary MCS owner carriers.
Ordinary map roles and super inclusion slots stay distinct; guard certificates
do not create duplicate semantic identities; positive argument support and the
literal bag key are proved without extra semantic premises. -/
@[expose] public section
namespace Clafer.BendCompileLocal
open CategoryTheory DPGraph DPGraph.BendMorphism FormalCD.BendVocabulary
open BendShapeRoles BendMCSFamilies BendMCSFormulas

section LocalBank
variable {C : Type} (f : BendMCSFamilies.Code C)

-- [impl->req~clafer-compile-formulas~1]
inductive LocalId where
  | setValued (c : C) (map : MapBox f c)
      (ordinary : BendMCSFamilies.mode (.ordinary c map) = .ordinary)
  | multiplicity (c : C) (map : MapBox f c)
  | inclusion (c : C) (slot : SelectedBox f c)
  | inverse (c : C) (parent : (f.recipe c).parent = true)
  | commutation (c : C) (parent : (f.recipe c).parent = true)
      (reference : BendShapeRoles.reference (f.recipe c).kind = true)
  | literalKey (c : C) (set : (f.recipe c).kind = .referenceSet)
      (parent : (f.recipe c).parent = true)

namespace LocalId
variable {f}

-- [impl->req~clafer-compile-formulas~1]
def owner : LocalId f → C
  | .setValued c _ _ | .multiplicity c _ | .inclusion c _
  | .inverse c _ | .commutation c _ _ | .literalKey c _ _ => c

-- [proof->req~clafer-compile-formulas~1]
theorem same_setValued (c : C) (m : MapBox f c)
    (p q : BendMCSFamilies.mode (.ordinary c m) = .ordinary) :
    LocalId.setValued c m p = LocalId.setValued c m q := rfl

-- [proof->req~clafer-compile-formulas~1]
theorem same_inverse (c : C) (p q : (f.recipe c).parent = true) :
    LocalId.inverse (f := f) c p = LocalId.inverse c q := rfl

-- [proof->req~clafer-compile-formulas~1]
theorem same_commutation (c : C) (p1 p2 : (f.recipe c).parent = true)
    (r1 r2 : BendShapeRoles.reference (f.recipe c).kind = true) :
    LocalId.commutation (f := f) c p1 r1 = LocalId.commutation c p2 r2 := rfl

-- [proof->req~clafer-compile-formulas~1]
theorem same_key (c : C) (s1 s2 : (f.recipe c).kind = .referenceSet)
    (p1 p2 : (f.recipe c).parent = true) :
    LocalId.literalKey (f := f) c s1 p1 = LocalId.literalKey c s2 p2 := rfl

-- [proof->req~clafer-compile-formulas~1]
theorem empty_owner_no_local (r : C)
    (hp : (f.recipe r).parent = false)
    (hr : BendShapeRoles.reference (f.recipe r).kind = false)
    (hs : (f.rows r).super = none)
    (i : LocalId f) (at_r : i.owner = r) : False := by
  cases i with
  | setValued c m _ | multiplicity c m =>
    dsimp [owner] at at_r
    subst at_r
    rcases m with ⟨slot⟩
    cases slot with
    | head p | target p _ | parent p => rw [hp] at p; exact p.elim
    | dereference ref => rw [hr] at ref; exact ref.elim
  | inclusion c s =>
    dsimp [owner] at at_r
    subst at_r
    exact (no_super_no_inclusion f c hs).false s
  | inverse c p | commutation c p _ | literalKey c _ p =>
    dsimp [owner] at at_r
    subst at_r
    rw [hp] at p
    cases p

end LocalId

theorem reference_true_iff (k : Kind) :
    BendShapeRoles.reference k = true ↔ k ≠ .basic := by
  cases k <;> decide

theorem set_has_reference {k : Kind} (hs : k = .referenceSet) :
    BendShapeRoles.reference k = true := by
  subst hs; rfl

theorem set_isSet {k : Kind} (hs : k = .referenceSet) :
    BendShapeDiagrams.isSet k = true := by
  subst hs; rfl

private theorem enabled_unique {b : Bool} (x y : Enabled b) : x = y := by
  cases b
  · exact x.elim
  · rfl

theorem mapBox_mode (c : C) (m : MapBox f c) :
    Clafer.Roles.mode (f.decode.shape c).kind (mapBoxEquiv f c m).val =
      BendMCSFamilies.mode (.ordinary c m) :=
  mode_exact f (.ordinary c m)

private theorem setValued_ext {c : C} {m1 m2 : MapBox f c} (hm : m1 = m2)
    (p1 : BendMCSFamilies.mode (.ordinary c m1) = .ordinary)
    (p2 : BendMCSFamilies.mode (.ordinary c m2) = .ordinary) :
    LocalId.setValued c m1 p1 = LocalId.setValued c m2 p2 := by
  subst hm; rfl

private theorem compile_setValued_ext {c : C}
    {m1 m2 : Clafer.Roles.Map (f.decode.shape c).kind (f.decode.shape c).hasParent} (hm : m1 = m2)
    (p1 : Clafer.Roles.mode (f.decode.shape c).kind m1.val = .ordinary)
    (p2 : Clafer.Roles.mode (f.decode.shape c).kind m2.val = .ordinary) :
    Compile.LocalId.setValued (f := f.decode) c m1 p1 =
      Compile.LocalId.setValued (f := f.decode) c m2 p2 := by
  subst hm; rfl

def decodeId : LocalId f → Compile.LocalId f.decode
  | .setValued c m ho => .setValued c (mapBoxEquiv f c m) ((mapBox_mode f c m).trans ho)
  | .multiplicity c m => .multiplicity c (mapBoxEquiv f c m)
  | .inclusion c s => .inclusion (inclusionEquiv f ⟨c, s⟩)
  | .inverse c hp => .inverse c hp
  | .commutation c hp hr => .commutation c hp ((reference_true_iff _).mp hr)
  | .literalKey c hs hp => .key c hs hp

def encodeId : Compile.LocalId f.decode → LocalId f
  | .setValued c m ho =>
      .setValued c ((mapBoxEquiv f c).symm m) (by
        have h := mapBox_mode f c ((mapBoxEquiv f c).symm m)
        rw [Equiv.apply_symm_apply] at h
        exact h.symm.trans ho)
  | .multiplicity c m => .multiplicity c ((mapBoxEquiv f c).symm m)
  | .inclusion i =>
      let r := (inclusionEquiv f).symm i
      .inclusion r.1 r.2
  | .inverse c hp => .inverse c hp
  | .commutation c hp hr => .commutation c hp ((reference_true_iff _).mpr hr)
  | .key c hs hp => .literalKey c hs hp

-- [proof->req~clafer-compile-formulas~1]
def idEquiv : LocalId f ≃ Compile.LocalId f.decode where
  toFun := decodeId f
  invFun := encodeId f
  left_inv i := by
    cases i with
    | setValued c m ho =>
      exact setValued_ext f ((mapBoxEquiv f c).symm_apply_apply m) _ _
    | multiplicity c m =>
      exact congrArg (LocalId.multiplicity c) ((mapBoxEquiv f c).symm_apply_apply m)
    | inclusion c s =>
      exact congrArg (fun r : Σ c, SelectedBox f c => LocalId.inclusion r.1 r.2)
        ((inclusionEquiv f).symm_apply_apply ⟨c, s⟩)
    | inverse _ _ | commutation _ _ _ | literalKey _ _ _ => rfl
  right_inv i := by
    cases i with
    | setValued c m ho =>
      exact compile_setValued_ext f ((mapBoxEquiv f c).apply_symm_apply m) _ _
    | multiplicity c m =>
      exact congrArg (Compile.LocalId.multiplicity c) ((mapBoxEquiv f c).apply_symm_apply m)
    | inclusion i =>
      exact congrArg Compile.LocalId.inclusion ((inclusionEquiv f).apply_symm_apply i)
    | inverse _ _ | commutation _ _ _ | key _ _ _ => rfl

-- [proof->req~clafer-compile-formulas~1]
@[simp] theorem owner_exact (i : LocalId f) : (idEquiv f i).owner = i.owner := by
  cases i <;> rfl

def slotRange (c : C) (m : MapBox f c) : Predicates.Range :=
  match m.slot with
  | .head _ | .target _ _ => (f.rows c).multiplicity
  | .parent _ | .dereference _ => Clafer.one

@[simp] theorem slotRange_exact (c : C) (m : MapBox f c) :
    Compile.LocalId.range c (mapBoxEquiv f c m) = slotRange f c m := by
  rcases m with ⟨slot⟩
  cases slot <;> rfl

def roleUnary (m : MapId f) : Map BendPredicateSignature.unary (canonical f).graph where
  code := ⟨(fun v => match v with | .source => (canonical f).source m | .target => (canonical f).target m),
           fun _ => m⟩
  valid := ⟨fun _ => rfl, fun _ => rfl⟩

-- [impl->req~clafer-compile-formulas~1]
def formula : LocalId f → BendMCSFormulas.Local.Formula (canonical f).graph
  | .setValued c m _ => ⟨.setValued, roleUnary f (.ordinary c m)⟩
  | .multiplicity c m => ⟨.targetMultiplicity (slotRange f c m), roleUnary f (.ordinary c m)⟩
  | .inclusion c s => ⟨.inclusion, roleUnary f (.inclusion c s)⟩
  | .inverse c hp =>
      BendMCSFormulas.Local.translate (canonical f) c
        (BendShapeDiagrams.inverseFormula (f.recipe c) (enable _ hp))
  | .commutation c hp hr =>
      BendMCSFormulas.Local.translate (canonical f) c
        (BendShapeDiagrams.triangleFormula (f.recipe c) (enable _ hp) (enable _ hr))
  | .literalKey c hs hp =>
      BendMCSFormulas.Local.translate (canonical f) c
        (BendShapeDiagrams.keyFormula (f.recipe c) (enable _ hp)
          (enable _ (set_has_reference hs)))

-- [impl->req~clafer-compile-formulas~1]
def bank : BendMCSFormulas.Bank (canonical f) (LocalId f) Predicates.Symbol BendPredicateSignature.arity where
  code.owner := LocalId.owner
  code.formula i := BendMCSFormulas.Local.formulaCode (formula f i)
  bindings i := (formula f i).2.valid

-- [proof->req~clafer-compile-formulas~1]
theorem resources_available : Nonempty (f.Live × (canonical f).Endpoints) :=
  ⟨f.live, (canonical f).endpoints⟩

-- [proof->req~clafer-compile-formulas~1]
theorem admission_available : Nonempty (bank f).code.Admission :=
  (bank f).admission_available

def canonicalToDecode : (canonical f).decode.graph ⥤q f.decode.canonicalRoles.graph where
  obj v := v
  map {a b} e := ⟨e.val,
    (by rw [← canonical_decode f]; exact e.property.1),
    (by rw [← canonical_decode f]; exact e.property.2)⟩

def decodeToCanonical : f.decode.canonicalRoles.graph ⥤q (canonical f).decode.graph where
  obj v := v
  map {a b} e := ⟨e.val,
    (by rw [canonical_decode f]; exact e.property.1),
    (by rw [canonical_decode f]; exact e.property.2)⟩

theorem canonical_decode_roundtrip :
    (canonicalToDecode f).comp (decodeToCanonical f) = Prefunctor.id _ := by
  apply Prefunctor.ext (fun _ => rfl)
  intro _ _ _
  rfl

theorem decode_canonical_roundtrip :
    (decodeToCanonical f).comp (canonicalToDecode f) = Prefunctor.id _ := by
  apply Prefunctor.ext (fun _ => rfl)
  intro _ _ _
  rfl

noncomputable def canonicalFormulaEquiv :
    BendMCSFormulas.Local.Formula (canonical f).graph ≃
      DPGraph.Formula Predicates.signature f.decode.canonicalRoles.graph :=
  (BendMCSFormulas.Local.formulaEquiv (canonical f)).trans
    { toFun φ := φ.translate (canonicalToDecode f)
      invFun φ := φ.translate (decodeToCanonical f)
      left_inv φ := by
        change (φ.translate (canonicalToDecode f)).translate (decodeToCanonical f) = φ
        rw [DPGraph.Formula.translate_comp, canonical_decode_roundtrip, DPGraph.Formula.translate_id]
      right_inv φ := by
        change (φ.translate (decodeToCanonical f)).translate (canonicalToDecode f) = φ
        rw [DPGraph.Formula.translate_comp, decode_canonical_roundtrip, DPGraph.Formula.translate_id] }

private theorem canonical_cast_val {a b a2 b2 : f.decode.canonicalRoles.graph}
    (m : a ⟶ b) (ha : a = a2) (hb : b = b2) :
    (Quiver.homOfEq m ha hb).val = m.val := by
  cases ha; cases hb; rfl

private theorem unary_role_binding (m : MapId f) :
    (((BendPredicateSignature.fromOriginal .setValued).comp (roleUnary f m).toPrefunctor).comp
      (canonical f).toOriginal).comp (canonicalToDecode f) =
      FormalCD.arrowBinding (G := f.decode.canonicalRoles.graph)
        (Compile.LocalId.edge (mapIdentityEquiv f m)) := by
  apply Prefunctor.ext' (by
    intro x
    cases x with
    | source =>
      change (canonical f).source m = f.decode.canonicalRoles.source (mapIdentityEquiv f m)
      rw [← canonical_decode f]
      exact (canonical f).source_exact m
    | target =>
      change (canonical f).target m = f.decode.canonicalRoles.target (mapIdentityEquiv f m)
      rw [← canonical_decode f]
      exact (canonical f).target_exact m)
  intro a b e
  cases e
  apply Subtype.ext
  rw [canonical_cast_val]
  rfl

private theorem local_binding_canonical (c : C) :
    ((canonical f).decode.binding c).comp (canonicalToDecode f) =
      f.decode.canonicalRoles.binding c := by
  apply Prefunctor.ext' (by
    intro v
    change (canonical f).decode.vertex c v = f.decode.canonicalRoles.vertex c v
    rw [canonical_decode f])
  intro _ _ _
  apply Subtype.ext
  rw [canonical_cast_val]
  rfl

private theorem translate_canonical (c : C) (φ : BendShapeDiagrams.Formula (f.recipe c)) :
    canonicalFormulaEquiv f (BendMCSFormulas.Local.translate (canonical f) c φ) =
      (BendShapeDiagrams.formulaEquiv (f.recipe c) φ).translate (f.decode.canonicalRoles.binding c) := by
  change (BendMCSFormulas.Local.formulaEquiv (canonical f)
    (BendMCSFormulas.Local.translate (canonical f) c φ)).translate (canonicalToDecode f) = _
  rw [BendMCSFormulas.Local.translate_exact]
  erw [DPGraph.Formula.translate_comp, local_binding_canonical]

-- [proof->req~clafer-compile-formulas~1]
theorem formula_exact (i : LocalId f) :
    canonicalFormulaEquiv f (formula f i) = (Compile.localFormulas f.decode).formula (idEquiv f i) := by
  cases i with
  | setValued c m ho =>
    apply congrArg (DPGraph.Formula.mk (σ := Predicates.signature) .setValued)
    exact unary_role_binding f (.ordinary c m)
  | multiplicity c m =>
    dsimp [idEquiv, decodeId, Compile.localFormulas, Compile.LocalId.formula]
    rw [slotRange_exact]
    apply congrArg (DPGraph.Formula.mk (σ := Predicates.signature) (.targetMultiplicity (slotRange f c m)))
    exact unary_role_binding f (.ordinary c m)
  | inclusion c s =>
    apply congrArg (DPGraph.Formula.mk (σ := Predicates.signature) .inclusion)
    exact unary_role_binding f (.inclusion c s)
  | inverse c hp =>
    change canonicalFormulaEquiv f (BendMCSFormulas.Local.translate (canonical f) c _) = _
    rw [translate_canonical, BendShapeDiagrams.inverse_exact]
    rfl
  | commutation c hp hr =>
    change canonicalFormulaEquiv f (BendMCSFormulas.Local.translate (canonical f) c _) = _
    rw [translate_canonical, BendShapeDiagrams.triangle_exact]
    rfl
  | literalKey c hs hp =>
    change canonicalFormulaEquiv f (BendMCSFormulas.Local.translate (canonical f) c _) = _
    rw [translate_canonical, BendShapeDiagrams.key_exact]
    rfl

-- [proof->req~clafer-compile-formulas~1]
theorem declared_exact (query : BendMCSFormulas.Local.Formula (canonical f).graph) :
    Nonempty ((bank f).code.Member (BendMCSFormulas.Local.formulaCode query)) ↔
      canonicalFormulaEquiv f query ∈ (Compile.localFormulas f.decode).diagram.declarations := by
  rw [BendMCSFormulas.Code.member_exact]
  constructor
  · rintro ⟨i, h⟩
    have hq : formula f i = query := BendMCSFormulas.Local.formulaCode_injective h
    exact ⟨idEquiv f i, (formula_exact f i).symm.trans (congrArg (canonicalFormulaEquiv f) hq)⟩
  · rintro ⟨j, h⟩
    change Compile.LocalId f.decode at j
    refine ⟨(idEquiv f).symm j, congrArg BendMCSFormulas.Local.formulaCode
      ((canonicalFormulaEquiv f).injective ?_)⟩
    rw [formula_exact, Equiv.apply_symm_apply]
    exact h

-- [impl->req~clafer-compile-formulas~1]
def arg (i : LocalId f) : (bank f).Arg i :=
  match i with
  | .setValued _ _ _ | .multiplicity _ _ | .inclusion _ _ => ⟨()⟩
  | .inverse _ _ => ⟨false⟩
  | .commutation _ _ _ => ⟨.first⟩
  | .literalKey _ _ _ => ⟨.zero⟩

-- [proof->req~clafer-compile-formulas~1]
theorem argument_owner (i : LocalId f) (a : (bank f).Arg i) :
    BendMCSFamilies.owner ((bank f).argument i a) = i.owner := by
  cases i with
  | setValued _ _ _ | multiplicity _ _ | inclusion _ _ =>
    rcases a with ⟨⟨⟩⟩; rfl
  | inverse _ _ =>
    rcases a with ⟨b⟩; cases b <;> rfl
  | commutation _ _ _ =>
    rcases a with ⟨e⟩; cases e <;> rfl
  | literalKey _ _ _ =>
    rcases a with ⟨i⟩
    cases i with
    | zero => rfl
    | next i =>
      cases i with
      | zero => rfl
      | next i => cases i

-- [proof->req~clafer-compile-formulas~1]
theorem sameBag_owner (i j : LocalId f) (bag : (bank f).SameBag i j) :
    i.owner = j.owner := by
  have h := congrArg BendMCSFamilies.owner (bag.action (arg f i))
  simpa only [argument_owner] using h.symm

-- [proof->req~clafer-compile-formulas~1]
theorem key_unique (i j : LocalId f)
    (hs : ((bank f).code.formula i).symbol = ((bank f).code.formula j).symbol)
    (hb : (bank f).SameBag i j) : i = j := by
  have ho := sameBag_owner f i j hb
  have hm := hb.action (arg f i)
  cases i <;> cases j <;> try { cases hs }
  all_goals
    try (rcases (hb.equiv (arg f _)) with ⟨⟨⟩⟩; change MapId.ordinary _ _ = MapId.ordinary _ _ at hm; cases hm; rfl)
  all_goals
    try (rcases (hb.equiv (arg f _)) with ⟨⟨⟩⟩; change MapId.inclusion _ _ = MapId.inclusion _ _ at hm; cases hm; rfl)
  all_goals
    (cases ho; rfl)

-- [proof->req~clafer-compile-formulas~1]
def wellFormedData : (bank f).WellFormed where
  total_args := arg f
  literal_key := key_unique f

-- [proof->req~clafer-compile-formulas~1]
theorem wellFormed_available : Nonempty (bank f).WellFormed :=
  ⟨wellFormedData f⟩

-- [proof->req~clafer-compile-formulas~1]
theorem decode_wellFormed : (bank f).decode.WellFormed :=
  (bank f).wellFormed_exact.mp (wellFormed_available f)

-- Both directions of the generated inventory.
-- [proof->req~clafer-compile-formulas~1]
theorem inclusion_complete (c : C) (slot : SelectedBox f c) :
    ∃ i : LocalId f, i.owner = c ∧
      (bank f).code.formula i =
        BendMCSFormulas.Local.formulaCode ⟨.inclusion, roleUnary f (.inclusion c slot)⟩ :=
  ⟨.inclusion c slot, rfl, rfl⟩

-- [proof->req~clafer-compile-formulas~1]
theorem local_complete (c : C) (row : Row C) (same : row = f.rows c)
    (source : FormulaCode Predicates.Symbol BendPredicateSignature.arity
      (BendShapeRoles.graph (BendMCSFormulas.Local.rowRecipe row).kind (BendMCSFormulas.Local.rowRecipe row).parent))
    (member : BendShapeDiagrams.RawMember (BendMCSFormulas.Local.rowRecipe row) source) :
    ∃ i : LocalId f, i.owner = c ∧
      FormulaCode.Same ((bank f).code.formula i)
        (BendMCSFormulas.Local.rawTranslate (canonical f) c row same source) := by
  cases same
  obtain ⟨typed, rfl, declared⟩ := (BendShapeDiagrams.raw_member_exact (f.recipe c) source).mp member
  obtain ⟨j, hj, hform⟩ := Compile.local_complete f.decode c
    (BendShapeDiagrams.formulaEquiv (f.recipe c) typed) declared
  refine ⟨(idEquiv f).symm j, ?_, ?_⟩
  · rw [← owner_exact, Equiv.apply_symm_apply]; exact hj
  · rw [FormulaCode.same_exact]
    change BendMCSFormulas.Local.formulaCode (formula f ((idEquiv f).symm j)) =
      BendMCSFormulas.Local.formulaCode (BendMCSFormulas.Local.translate (canonical f) c typed)
    apply congrArg BendMCSFormulas.Local.formulaCode
    apply (canonicalFormulaEquiv f).injective
    rw [formula_exact, Equiv.apply_symm_apply, translate_canonical]
    exact hform

-- [impl->req~clafer-compile-formulas~1]
inductive Origin (i : LocalId f) (row : Row C) (same : row = f.rows i.owner) : Prop where
  | superInclusion (c : C) (slot : SelectedBox f c) (eq : i = .inclusion c slot)
  | localShape (entry : BendMCSFormulas.Local.Entry (canonical f) i.owner row same ((bank f).code.formula i))

-- [proof->req~clafer-compile-formulas~1]
theorem classify (i : LocalId f) (row : Row C) (same : row = f.rows i.owner) :
    Origin f i row same := by
  cases i with
  | inclusion c slot =>
    exact .superInclusion c slot rfl
  | setValued c m ho =>
    apply Origin.localShape
    dsimp [LocalId.owner] at same ⊢
    subst same
    rw [BendMCSFormulas.Local.entry_exact]
    refine ⟨BendShapeDiagrams.declaration (f.recipe c) (.ordinary m.slot ho),
      ⟨.ordinary m.slot ho, rfl⟩, (FormulaCode.same_exact _ _).mpr ?_⟩
    apply congrArg BendMCSFormulas.Local.formulaCode
    apply (canonicalFormulaEquiv f).injective
    dsimp only [BendShapeDiagrams.declaration]
    rw [translate_canonical, formula_exact]
    erw [BendShapeDiagrams.setValued_exact]
    dsimp [idEquiv, decodeId, Compile.localFormulas, Compile.LocalId.formula]
    erw [FormalCD.setValuedFormula_translate]
    rfl
  | multiplicity c m =>
    apply Origin.localShape
    dsimp [LocalId.owner] at same ⊢
    subst same
    rw [BendMCSFormulas.Local.entry_exact]
    rcases m with ⟨slot⟩
    cases slot with
    | head p =>
      refine ⟨BendShapeDiagrams.declaration (f.recipe c) (.headMultiplicity p),
        ⟨.headMultiplicity p, rfl⟩, (FormulaCode.same_exact _ _).mpr ?_⟩
      apply congrArg BendMCSFormulas.Local.formulaCode
      apply (canonicalFormulaEquiv f).injective
      dsimp only [BendShapeDiagrams.declaration]
      rw [translate_canonical, formula_exact]
      erw [BendShapeDiagrams.multiplicity_exact]
      dsimp [idEquiv, decodeId, Compile.localFormulas, Compile.LocalId.formula, DPGraph.Formula.translate]
      erw [FormalCD.arrowBinding_comp]; rfl
    | target p r =>
      refine ⟨BendShapeDiagrams.declaration (f.recipe c) (.targetMultiplicity p r),
        ⟨.targetMultiplicity p r, rfl⟩, (FormulaCode.same_exact _ _).mpr ?_⟩
      apply congrArg BendMCSFormulas.Local.formulaCode
      apply (canonicalFormulaEquiv f).injective
      dsimp only [BendShapeDiagrams.declaration]
      rw [translate_canonical, formula_exact]
      erw [BendShapeDiagrams.multiplicity_exact]
      dsimp [idEquiv, decodeId, Compile.localFormulas, Compile.LocalId.formula, DPGraph.Formula.translate]
      erw [FormalCD.arrowBinding_comp]; rfl
    | parent p =>
      refine ⟨BendShapeDiagrams.declaration (f.recipe c) (.parentMultiplicity p),
        ⟨.parentMultiplicity p, rfl⟩, (FormulaCode.same_exact _ _).mpr ?_⟩
      apply congrArg BendMCSFormulas.Local.formulaCode
      apply (canonicalFormulaEquiv f).injective
      dsimp only [BendShapeDiagrams.declaration]
      rw [translate_canonical, formula_exact]
      erw [BendShapeDiagrams.multiplicity_exact]
      dsimp [idEquiv, decodeId, Compile.localFormulas, Compile.LocalId.formula, DPGraph.Formula.translate]
      erw [FormalCD.arrowBinding_comp]; rfl
    | dereference r =>
      refine ⟨BendShapeDiagrams.declaration (f.recipe c) (.dereferenceMultiplicity r),
        ⟨.dereferenceMultiplicity r, rfl⟩, (FormulaCode.same_exact _ _).mpr ?_⟩
      apply congrArg BendMCSFormulas.Local.formulaCode
      apply (canonicalFormulaEquiv f).injective
      dsimp only [BendShapeDiagrams.declaration]
      rw [translate_canonical, formula_exact]
      erw [BendShapeDiagrams.multiplicity_exact]
      dsimp [idEquiv, decodeId, Compile.localFormulas, Compile.LocalId.formula, DPGraph.Formula.translate]
      erw [FormalCD.arrowBinding_comp]; rfl
  | inverse c hp =>
    apply Origin.localShape
    dsimp [LocalId.owner] at same ⊢
    subst same
    rw [BendMCSFormulas.Local.entry_exact]
    exact ⟨BendShapeDiagrams.declaration (f.recipe c) (.inverse (enable _ hp)),
      ⟨.inverse (enable _ hp), rfl⟩, (FormulaCode.same_exact _ _).mpr rfl⟩
  | commutation c hp hr =>
    apply Origin.localShape
    dsimp [LocalId.owner] at same ⊢
    subst same
    rw [BendMCSFormulas.Local.entry_exact]
    exact ⟨BendShapeDiagrams.declaration (f.recipe c) (.triangle (enable _ hp) (enable _ hr)),
      ⟨.triangle (enable _ hp) (enable _ hr), rfl⟩, (FormulaCode.same_exact _ _).mpr rfl⟩
  | literalKey c hs hp =>
    apply Origin.localShape
    dsimp [LocalId.owner] at same ⊢
    subst same
    rw [BendMCSFormulas.Local.entry_exact]
    have hset : Enabled (BendShapeDiagrams.isSet (f.recipe c).kind) := enable _ (set_isSet hs)
    refine ⟨BendShapeDiagrams.declaration (f.recipe c) (.key hset (enable _ hp)),
      ⟨.key hset (enable _ hp), rfl⟩, (FormulaCode.same_exact _ _).mpr ?_⟩
    dsimp [bank, formula, BendShapeDiagrams.declaration]
    rw [enabled_unique (BendShapeDiagrams.setReference (f.recipe c).kind hset)
      (enable (BendShapeRoles.reference (f.recipe c).kind) (set_has_reference hs))]

end LocalBank

end Clafer.BendCompileLocal
