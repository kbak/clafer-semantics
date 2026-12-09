module
public import Clafer.BendMCSLabels
public import Clafer.BendShapeDiagrams
public import FormalCD.BendFormulaIdentity
public import FormalCD.BendCanonicalRestrictions

/-! SoSyM §6.2.3/Figure 23 and Appendix 5. Full formula bindings, occurrence
bags and argument totality are separate. This is structural MCS validity, not
formula generation, a compiler or a semantic realization of the metamodel. -/
@[expose] public section
namespace Clafer.BendMCSFormulas
open CategoryTheory DPGraph DPGraph.BendMorphism FormalCD.BendVocabulary
open BendMCSFamilies

variable {C V F S : Type} {f : BendMCSFamilies.Code C} {r : BendMCSFamilies.Roles f V}
variable {A : S → Graph.{0,0}}

/-- Inverse to the complete role-graph translation, preserving original MapId. -/
def fromOriginal (r : BendMCSFamilies.Roles f V) : r.decode.graph ⥤q r.graph.carrier where
  obj v := v
  map m := ⟨(mapIdentityEquiv f).symm m.val,
    (r.source_exact _).trans ((congrArg r.decode.source ((mapIdentityEquiv f).apply_symm_apply _)).trans m.property.1),
    (r.target_exact _).trans ((congrArg r.decode.target ((mapIdentityEquiv f).apply_symm_apply _)).trans m.property.2)⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem role_graph_roundtrip (r : BendMCSFamilies.Roles f V) :
    r.toOriginal.comp (fromOriginal r) = Prefunctor.id _ := by
  apply Prefunctor.ext (F := r.toOriginal.comp (fromOriginal r)) (G := Prefunctor.id _) (fun _ => rfl)
  intro a b e
  exact Subtype.ext ((mapIdentityEquiv f).symm_apply_apply e.val)
-- [proof->req~clafer-mcs-formulas~1]
theorem ordinary_graph_roundtrip (r : BendMCSFamilies.Roles f V) :
    (fromOriginal r).comp r.toOriginal = Prefunctor.id _ := by
  apply Prefunctor.ext (F := (fromOriginal r).comp r.toOriginal) (G := Prefunctor.id _) (fun _ => rfl)
  intro a b e
  exact Subtype.ext ((mapIdentityEquiv f).apply_symm_apply e.val)

/-- Both directions preserve the complete map, including isolated arity vertices. -/
-- [proof->req~clafer-mcs-formulas~1]
def formulaEquiv (r : BendMCSFamilies.Roles f V) :
    FormulaCode.Certified S A r.graph ≃ Formula (signatureOf A) r.decode.graph :=
  FormulaCode.equivalence.trans
    { toFun φ := φ.translate r.toOriginal
      invFun φ := φ.translate (fromOriginal r)
      left_inv φ := by
        change (φ.translate r.toOriginal).translate (fromOriginal r) = φ
        rw [Formula.translate_comp,role_graph_roundtrip,Formula.translate_id]
      right_inv φ := by
        change (φ.translate (fromOriginal r)).translate r.toOriginal = φ
        rw [Formula.translate_comp,ordinary_graph_roundtrip,Formula.translate_id] }

-- [impl->req~clafer-mcs-formulas~1]
structure Code (C F S : Type) (A : S → Graph.{0,0}) (G : Graph.{0,0}) where
  owner : F → C
  formula : F → FormulaCode S A G
namespace Code
variable {G : Graph.{0,0}}
def Bindings (d : Code C F S A G) := ∀ i,DPGraph.BendMorphism.Code.Realization (d.formula i).binding
-- [proof->req~clafer-mcs-formulas~1]
theorem bindings_exact (d : Code C F S A G) : Nonempty d.Bindings ↔ ∀ i,(d.formula i).Valid := by
  constructor
  · rintro ⟨h⟩ i;exact (DPGraph.BendMorphism.Code.realization_iff_valid _).mp ⟨h i⟩
  · intro h
    classical
    exact ⟨fun i => Classical.choice ((DPGraph.BendMorphism.Code.realization_iff_valid _).mpr (h i))⟩
def Member (d : Code C F S A G) (query : FormulaCode S A G) :=
  Σ i : F,{actual : FormulaCode S A G // actual = d.formula i ∧ FormulaCode.Same actual query}
-- [proof->req~clafer-mcs-formulas~1]
theorem member_exact (d : Code C F S A G) (query : FormulaCode S A G) :
    Nonempty (d.Member query) ↔ ∃ i,d.formula i = query := by
  constructor
  · rintro ⟨i,actual,observed,same⟩;exact ⟨i,observed.symm.trans ((FormulaCode.same_exact _ _).mp same)⟩
  · rintro ⟨i,rfl⟩;exact ⟨i,d.formula i,rfl,(FormulaCode.same_exact _ _).mpr rfl⟩
-- [proof->req~clafer-mcs-formulas~1]
def observed (d : Code C F S A G) : ∀ i,{actual : FormulaCode S A G // actual = d.formula i} := fun i => ⟨d.formula i,rfl⟩
-- [proof->req~clafer-mcs-formulas~1]
def contains (d : Code C F S A G) (i : F) : d.Member (d.formula i) := ⟨i,d.formula i,rfl,(FormulaCode.same_exact _ _).mpr rfl⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem member_admitted (d : Code C F S A G) (h : ∀ i,(d.formula i).Valid)
    (query : FormulaCode S A G) (member : d.Member query) : query.Valid := by
  obtain ⟨i,rfl⟩ := (member_exact d query).mp ⟨member⟩
  exact h i
-- [proof->req~clafer-mcs-formulas~1]
def respects (d : Code C F S A G) {query other : FormulaCode S A G}
    (same : FormulaCode.Same query other) (member : d.Member query) : d.Member other :=
  (FormulaCode.same_exact _ _).mp same ▸ member
structure ObservedFormula (desired : FormulaCode S A G) where
  actual : FormulaCode S A G
  same : actual = desired
  valid : DPGraph.BendMorphism.Code.Realization actual.binding
def Admission (d : Code C F S A G) := ∀ i,ObservedFormula (d.formula i)
-- [proof->req~clafer-mcs-formulas~1]
theorem admission_exact (d : Code C F S A G) : Nonempty d.Admission ↔ ∀ i,(d.formula i).Valid := by
  constructor
  · rintro ⟨h⟩ i
    have valid := (DPGraph.BendMorphism.Code.realization_iff_valid _).mp ⟨(h i).valid⟩
    exact (h i).same ▸ valid
  · intro h
    classical
    exact ⟨fun i => ⟨d.formula i,rfl,Classical.choice ((DPGraph.BendMorphism.Code.realization_iff_valid _).mpr (h i))⟩⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem admission_bindings (d : Code C F S A G) : Nonempty d.Admission ↔ Nonempty d.Bindings :=
  (admission_exact d).trans (bindings_exact d).symm
end Code

/-- A fixed relation on original occurrences, with actual live directions and
single-valued inverse actions. The preserving equation is a separate resource. -/
structure Bijection {L K E : Type} (left : L → E) (right : K → E) where
  relation : L → K → Prop
  forth : ∀ x,{y : K // relation x y}
  back : ∀ y,{x : L // relation x y}
  out : ∀ x y z,relation x y → relation x z → y = z
  into : ∀ x y z,relation x z → relation y z → x = y
  preserves : ∀ x y,relation x y → right y = left x
namespace Bijection
variable {L K E : Type} {left : L → E} {right : K → E}
def equiv (b : Bijection left right) : L ≃ K where
  toFun x := (b.forth x).val
  invFun y := (b.back y).val
  left_inv x := b.into _ _ _ (b.back _).property (b.forth x).property
  right_inv y := b.out _ _ _ (b.forth _).property (b.back y).property
-- [proof->req~clafer-mcs-formulas~1]
theorem action (b : Bijection left right) (x : L) : right (b.equiv x) = left x := b.preserves x _ (b.forth x).property

def ofEquiv (e : L ≃ K) (h : ∀ x,right (e x) = left x) : Bijection left right where
  relation x y := e x = y
  forth x := ⟨e x,rfl⟩
  back y := ⟨e.symm y,e.apply_symm_apply y⟩
  out _ _ _ h k := h.symm.trans k
  into _ _ _ h k := e.injective (h.trans k.symm)
  preserves x _ same := same ▸ h x
-- [proof->req~clafer-mcs-formulas~1]
theorem exact_iff : Nonempty (Bijection left right) ↔ ∃ e : L ≃ K,∀ x,right (e x) = left x :=
  ⟨fun ⟨b⟩ => ⟨b.equiv,b.action⟩,fun ⟨e,h⟩ => ⟨ofEquiv e h⟩⟩
end Bijection

namespace Raw
variable {G : Graph.{0,0}}
abbrev Args (φ : FormulaCode S A G) := BendAmbientGraph.Box (A φ.symbol).Edge
def evaluation (φ : FormulaCode S A G) (a : Args φ) : G.Edge := φ.binding.edge a.value
def SameBag (φ ψ : FormulaCode S A G) := Bijection (evaluation φ) (evaluation ψ)
-- [proof->req~clafer-mcs-formulas~1]
def of_formula_same (φ ψ : FormulaCode S A G) (same : FormulaCode.Same φ ψ) :
    PLift (φ.symbol = ψ.symbol) × SameBag φ ψ := by
  have equal := (FormulaCode.same_exact φ ψ).mp same
  subst ψ
  exact ⟨⟨rfl⟩,Bijection.ofEquiv (Equiv.refl _) (fun _ => rfl)⟩
end Raw

namespace Code
variable {G : Graph.{0,0}}
def LiteralKey (d : Code C F S A G) : Prop :=
  ∀ i j,(d.formula i).symbol = (d.formula j).symbol → Raw.SameBag (d.formula i) (d.formula j) → i = j
-- [proof->req~clafer-mcs-formulas~1]
theorem formula_injective (d : Code C F S A G) (key : d.LiteralKey) : Function.Injective d.formula := by
  intro i j same
  let evidence := Raw.of_formula_same (d.formula i) (d.formula j) ((FormulaCode.same_exact _ _).mpr same)
  exact key i j evidence.1.down evidence.2
end Code

structure Bank (r : BendMCSFamilies.Roles f V) (F S : Type) (A : S → Graph.{0,0}) where
  code : Code C F S A r.graph
  bindings : ∀ i,(code.formula i).Valid
namespace Bank
variable (d : Bank r F S A)
abbrev decode : MCS.Formulas r.decode (signatureOf A) where
  Id := F
  owner := d.code.owner
  formula i := formulaEquiv r ⟨d.code.formula i,d.bindings i⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem owner_exact (i : F) : d.decode.owner i = d.code.owner i := rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem full_formula_exact (i j : F) : FormulaCode.Same (d.code.formula i) (d.code.formula j) ↔ d.decode.formula i = d.decode.formula j := by
  rw [FormulaCode.same_exact]
  exact ⟨fun h => congrArg (formulaEquiv r) (Subtype.ext h),fun h => congrArg Subtype.val ((formulaEquiv r).injective h)⟩

abbrev Arg (i : F) := Raw.Args (d.code.formula i)
def argument (i : F) (a : d.Arg i) : MapId f := (d.code.formula i).binding.edge a.value
/-- Total edges are exactly original typed-arrow occurrences, without collapsing
parallel occurrences with equal images. -/
def argumentEquiv (i : F) : d.Arg i ≃ d.decode.Arg i where
  toFun a := ⟨(A (d.code.formula i).symbol).source a.value,(A (d.code.formula i).symbol).target a.value,a.value,rfl,rfl⟩
  invFun a := ⟨a.2.2.val⟩
  left_inv a := by cases a;rfl
  right_inv a := by rcases a with ⟨s,t,e,hs,ht⟩;cases hs;cases ht;rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem argument_action (i : F) (a : d.Arg i) :
    (d.decode.argument i (d.argumentEquiv i a)).2.2.val = mapIdentityEquiv f (d.argument i a) := rfl

def span (i : F) : Span Unit (MapId f) := ⟨d.Arg i,fun _ => (),d.argument i⟩
-- [impl->req~clafer-mcs-formulas~1]
def SameBag (i j : F) := Bijection (d.argument i) (d.argument j)
-- [proof->req~clafer-mcs-formulas~1]
theorem bag_bijection (i j : F) : Nonempty (d.SameBag i j) ↔
    ∃ e : d.Arg i ≃ d.Arg j,∀ a,d.argument j (e a) = d.argument i a := Bijection.exact_iff
-- [proof->req~clafer-mcs-formulas~1]
theorem packed_bag_exact (i j : F) : Nonempty (d.SameBag i j) ↔
    Nonempty (FormalCD.BendCanonicalRestrictions.Source.SameArguments
      (fun k => (A (d.code.formula k).symbol).Edge) (fun k => (d.code.formula k).binding.edge) i j) := by
  rw [bag_bijection,FormalCD.BendCanonicalRestrictions.Source.same_exact]
  let left := FormalCD.BendCanonicalRestrictions.Source.boxEquiv (A (d.code.formula i).symbol).Edge
  let right := FormalCD.BendCanonicalRestrictions.Source.boxEquiv (A (d.code.formula j).symbol).Edge
  constructor
  · rintro ⟨e,h⟩
    exact ⟨left.trans (e.trans right.symm),fun x => (h (left x)).symm⟩
  · rintro ⟨e,h⟩
    exact ⟨left.symm.trans (e.trans right),fun x => (h x.value).symm⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem sameBag_exact (i j : F) : Nonempty (d.SameBag i j) ↔ d.decode.SameBag i j := by
  rw [bag_bijection,MCS.Formulas.sameBag_iff_map_roles]
  constructor
  · rintro ⟨e,h⟩
    refine ⟨(d.argumentEquiv i).symm.trans (e.trans (d.argumentEquiv j)),?_⟩
    intro a
    obtain ⟨a,rfl⟩ := (d.argumentEquiv i).surjective a
    simpa only [Equiv.trans_apply,Equiv.symm_apply_apply,argument_action] using congrArg (mapIdentityEquiv f) (h a)
  · rintro ⟨e,h⟩
    refine ⟨(d.argumentEquiv i).trans (e.trans (d.argumentEquiv j).symm),?_⟩
    intro a
    apply (mapIdentityEquiv f).injective
    have eq := h (d.argumentEquiv i a)
    have reached := (d.argumentEquiv j).apply_symm_apply (e (d.argumentEquiv i a))
    rw [← reached,argument_action,argument_action] at eq
    exact eq

def TotalArgs := ∀ i,d.Arg i
-- [proof->req~clafer-mcs-formulas~1]
theorem total_args_exact : Nonempty d.TotalArgs ↔ ∀ i,Nonempty (d.decode.Arg i) := by
  constructor
  · rintro ⟨h⟩ i;exact ⟨d.argumentEquiv i (h i)⟩
  · intro h
    classical
    exact ⟨fun i => (d.argumentEquiv i).symm (Classical.choice (h i))⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem literal_key_exact : d.code.LiteralKey ↔
    ∀ i j,(d.decode.formula i).symbol = (d.decode.formula j).symbol → d.decode.SameBag i j → i = j := by
  constructor
  · intro h i j same bag
    obtain ⟨bag⟩ := (d.sameBag_exact i j).mpr bag
    exact h i j same bag
  · intro h i j same bag
    exact h i j same ((d.sameBag_exact i j).mp ⟨bag⟩)

-- [impl->req~clafer-mcs-formulas~1]
structure WellFormed where
  total_args : ∀ i,d.Arg i
  literal_key : ∀ i j,(d.code.formula i).symbol = (d.code.formula j).symbol → d.SameBag i j → i = j
-- [proof->req~clafer-mcs-formulas~1]
theorem wellFormed_exact : Nonempty d.WellFormed ↔ d.decode.WellFormed := by
  constructor
  · rintro ⟨h⟩
    refine ⟨fun i => ⟨d.argumentEquiv i (h.total_args i)⟩,?_⟩
    intro i j hs bag
    obtain ⟨bag⟩ := (d.sameBag_exact i j).mpr bag
    exact h.literal_key i j hs bag
  · intro h
    classical
    exact ⟨⟨fun i => (d.argumentEquiv i).symm (Classical.choice (h.total_args i)),
      fun i j hs bag => h.literal_key i j hs ((d.sameBag_exact i j).mp ⟨bag⟩)⟩⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem no_zero_arrow (h : d.WellFormed) (i : F) [IsEmpty (d.Arg i)] : False := isEmptyElim (h.total_args i)
-- [proof->req~clafer-mcs-formulas~1]
theorem formula_injective (key : ∀ i j,(d.code.formula i).symbol = (d.code.formula j).symbol → d.SameBag i j → i = j) :
    Function.Injective d.code.formula := by
  intro i j same
  let evidence := Raw.of_formula_same (d.code.formula i) (d.code.formula j) ((FormulaCode.same_exact _ _).mpr same)
  exact key i j evidence.1.down evidence.2
-- [proof->req~clafer-mcs-formulas~1]
theorem declared_exact (φ : Formula (signatureOf A) r.decode.graph) :
    φ ∈ d.decode.diagram.declarations ↔ ∃ i,d.decode.formula i = φ := Iff.rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem member_declared (query : FormulaCode.Certified S A r.graph) :
    Nonempty (d.code.Member query.val) ↔ formulaEquiv r query ∈ d.decode.diagram.declarations := by
  rw [Code.member_exact,declared_exact]
  constructor
  · rintro ⟨i,h⟩;exact ⟨i,congrArg (formulaEquiv r) (Subtype.ext h)⟩
  · rintro ⟨i,h⟩;exact ⟨i,congrArg Subtype.val ((formulaEquiv r).injective h)⟩
/-- Every ordinary typed bank over these arities has this exact code presentation. -/
def encode (ordinary : MCS.Formulas r.decode (signatureOf A)) : Bank r ordinary.Id S A where
  code.owner := ordinary.owner
  code.formula i := ((formulaEquiv r).symm (ordinary.formula i)).val
  bindings i := ((formulaEquiv r).symm (ordinary.formula i)).property
-- [proof->req~clafer-mcs-formulas~1]
theorem decode_encode (ordinary : MCS.Formulas r.decode (signatureOf A)) : (encode ordinary).decode = ordinary := by
  cases ordinary with
  | mk Id owner formula =>
    apply congrArg (MCS.Formulas.mk Id owner)
    funext i
    exact (formulaEquiv r).apply_symm_apply (formula i)
-- [proof->req~clafer-mcs-formulas~1]
theorem admission_available : Nonempty d.code.Admission := (Code.admission_exact d.code).mpr d.bindings
end Bank

-- [impl->req~clafer-mcs-disciplines~1]
structure Valid {CR MR : Type} (labels : BendMCSLabels.Labels f V CR MR) (d : Bank r F S A) where
  family : BendMCSFamilies.WellFormed f
  cojoining : r.Cojoining
  naming : BendMCSLabels.Naming r labels
  formulas : d.WellFormed
-- [proof->req~clafer-mcs-disciplines~1]
theorem valid_exact {CR MR : Type} (labels : BendMCSLabels.Labels f V CR MR) (d : Bank r F S A) :
    Nonempty (Valid labels d) ↔ MCS.Valid (BendMCSLabels.decode labels) d.decode := by
  constructor
  · rintro ⟨h⟩
    exact ⟨(BendMCSFamilies.wellFormed_exact f).mp ⟨h.family⟩,(Roles.cojoining_exact r).mp ⟨h.cojoining⟩,
      (BendMCSLabels.naming_exact r labels).mp ⟨h.naming⟩,(d.wellFormed_exact).mp ⟨h.formulas⟩⟩
  · intro h
    obtain ⟨family⟩ := (BendMCSFamilies.wellFormed_exact f).mpr h.family
    obtain ⟨cojoining⟩ := (Roles.cojoining_exact r).mpr h.cojoining
    obtain ⟨naming⟩ := (BendMCSLabels.naming_exact r labels).mpr h.naming
    obtain ⟨formulas⟩ := d.wellFormed_exact.mpr h.formulas
    exact ⟨⟨family,cojoining,naming,formulas⟩⟩

/-- Execution certificates concern the same fixed graph and formula function;
only Valid carries the four independent structural disciplines. -/
structure Model {CR MR : Type} (labels : BendMCSLabels.Labels f V CR MR) (d : Bank r F S A) where
  admission : d.code.Admission
  endpoints : r.Endpoints
  valid : Valid labels d
-- [proof->req~clafer-mcs-metamodel~1]
theorem model_exact {CR MR : Type} (labels : BendMCSLabels.Labels f V CR MR) (d : Bank r F S A) :
    Nonempty (Model labels d) ↔ MCS.Valid (BendMCSLabels.decode labels) d.decode := by
  constructor
  · rintro ⟨h⟩;exact (valid_exact labels d).mp ⟨h.valid⟩
  · intro h
    obtain ⟨valid⟩ := (valid_exact labels d).mpr h
    obtain ⟨admission⟩ := d.admission_available
    exact ⟨⟨admission,r.endpoints,valid⟩⟩
def Model.decode {CR MR : Type} {labels : BendMCSLabels.Labels f V CR MR} {d : Bank r F S A}
    (model : Model labels d) : MCS.Model C V (signatureOf A) :=
  ⟨f.decode,r.decode,BendMCSLabels.decode labels,d.decode,(valid_exact labels d).mp ⟨model.valid⟩⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem model_data {CR MR : Type} {labels : BendMCSLabels.Labels f V CR MR} {d : Bank r F S A}
    (model : Model labels d) : model.decode.family = f.decode ∧ model.decode.roles = r.decode ∧
      model.decode.labels = BendMCSLabels.decode labels ∧ model.decode.formulas = d.decode := ⟨rfl,rfl,rfl,rfl⟩

namespace Local
open BendShapeRoles

/-- The executable native transport first observes this same row, then wraps
its unchanged class and map slots at their owner. -/
def rowRecipe (row : Row C) : Recipe :=
  ⟨row.reference.kind,row.parent.isSome,row.name,row.multiplicity⟩
def binding (r : BendMCSFamilies.Roles f V) (c : C) :
    Map (BendShapeRoles.graph (f.recipe c).kind (f.recipe c).parent) r.graph where
  code := ⟨fun slot => r.vertex c ⟨slot⟩,fun slot => MapId.ordinary c ⟨slot⟩⟩
  valid := ⟨fun _ => rfl,fun _ => rfl⟩
def observedBinding (r : BendMCSFamilies.Roles f V) (c : C) (row : Row C) (same : row = f.rows c) :
    Map (BendShapeRoles.graph (rowRecipe row).kind (rowRecipe row).parent) r.graph := same ▸ binding r c
-- [proof->req~clafer-mcs-formulas~1]
theorem observed_binding (r : BendMCSFamilies.Roles f V) (c : C) :
    observedBinding r c (f.rows c) rfl = binding r c := rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem actual_edge (r : BendMCSFamilies.Roles f V) (c : C)
    (m : Maps (f.recipe c).kind (f.recipe c).parent) :
    (binding r c).code.edge m = MapId.ordinary c ⟨m⟩ := rfl
-- [proof->req~clafer-mcs-formulas~1]
def observation_available (r : BendMCSFamilies.Roles f V) (c : C) :
    Σ observed : {row : Row C // row = f.rows c},DPGraph.BendMorphism.Code.Realization (observedBinding r c observed.val observed.property).code :=
  ⟨⟨f.rows c,rfl⟩,⟨fun _x => ⟨_,rfl⟩,fun m => ⟨_,rfl,(binding r c).valid.1 m,(binding r c).valid.2 m⟩⟩⟩

theorem original_map_val (k : Kind) (p : Bool)
    {a b : (Graph.ofQuiver (Clafer.Roles.graph k p)).carrier} (m : a ⟶ b) :
    ((Graph.toOriginal _).map m).val = m.val.2.2.val := by
  rcases m with ⟨⟨a,b,m⟩,hs,ht⟩
  cases hs;cases ht;rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem binding_exact (r : BendMCSFamilies.Roles f V) (c : C) :
    (binding r c).toPrefunctor.comp r.toOriginal =
      (BendShapeRoles.toOriginal (f.recipe c).kind (f.recipe c).parent).comp (r.decode.binding c) := by
  apply Prefunctor.ext' (by
    intro slot
    exact congrArg (r.vertex c) ((classBoxEquiv f c).symm_apply_apply ⟨slot⟩).symm)
  rintro a b ⟨m,hs,ht⟩
  cases hs;cases ht
  apply Subtype.ext
  rw [BendMCSFamilies.cast_arrow_val]
  change MCS.Family.MapId.ordinary c (mapBoxEquiv f c ⟨m⟩) = MCS.Family.MapId.ordinary c _
  apply congrArg (MCS.Family.MapId.ordinary c)
  apply Subtype.ext
  change _ = ((Graph.toOriginal _).map ((BendShapeRoles.graphEquiv _ _).toMap.toPrefunctor.map _)).val
  rw [original_map_val]
  rfl

abbrev Formula (G : Graph.{0,0}) := Σ p : Predicates.Symbol,Map (BendPredicateSignature.arity p) G
def formulaCode {G : Graph.{0,0}} (φ : Formula G) : FormulaCode Predicates.Symbol BendPredicateSignature.arity G := ⟨φ.1,φ.2.code⟩
-- [proof->req~formalcd-formula-identity~1]
theorem formulaCode_injective {G : Graph.{0,0}} : Function.Injective (formulaCode (G := G)) := by
  rintro ⟨p,⟨a,ha⟩⟩ ⟨q,⟨b,hb⟩⟩ h
  change FormulaCode.mk p a = FormulaCode.mk q b at h
  cases h;rfl
noncomputable def formulaEquiv (r : BendMCSFamilies.Roles f V) :
    Formula r.graph ≃ DPGraph.Formula Predicates.signature r.decode.graph :=
  (BendPredicateSignature.formulaEquiv r.graph).trans
    { toFun φ := φ.translate r.toOriginal
      invFun φ := φ.translate (fromOriginal r)
      left_inv φ := by
        change (φ.translate r.toOriginal).translate (fromOriginal r) = φ
        rw [DPGraph.Formula.translate_comp,role_graph_roundtrip,DPGraph.Formula.translate_id]
      right_inv φ := by
        change (φ.translate (fromOriginal r)).translate r.toOriginal = φ
        rw [DPGraph.Formula.translate_comp,ordinary_graph_roundtrip,DPGraph.Formula.translate_id] }
def translate (r : BendMCSFamilies.Roles f V) (c : C) (φ : BendShapeDiagrams.Formula (f.recipe c)) : Formula r.graph :=
  ⟨φ.1,φ.2.comp (binding r c)⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem translate_exact (r : BendMCSFamilies.Roles f V) (c : C) (φ : BendShapeDiagrams.Formula (f.recipe c)) :
    formulaEquiv r (translate r c φ) = (BendShapeDiagrams.formulaEquiv (f.recipe c) φ).translate (r.decode.binding c) := by
  rcases φ with ⟨p,b⟩
  apply congrArg (DPGraph.Formula.mk (σ := Predicates.signature) p)
  change ((BendPredicateSignature.fromOriginal p).comp (b.comp (binding r c)).toPrefunctor).comp r.toOriginal =
    (((BendPredicateSignature.fromOriginal p).comp b.toPrefunctor).comp (BendShapeRoles.toOriginal _ _)).comp (r.decode.binding c)
  rw [Map.to_comp]
  simp only [Prefunctor.comp_assoc]
  rw [binding_exact]
  rfl

/-- Full image of the existing local declaration bank, independently of any
chosen global formula bank. -/
def Member (r : BendMCSFamilies.Roles f V) (c : C) (query : FormulaCode Predicates.Symbol BendPredicateSignature.arity r.graph) : Prop :=
  ∃ source : BendShapeDiagrams.Formula (f.recipe c),BendShapeDiagrams.Member (f.recipe c) source ∧
    FormulaCode.Same (formulaCode (translate r c source)) query
-- [proof->req~clafer-mcs-formulas~1]
theorem member_exact (r : BendMCSFamilies.Roles f V) (c : C) (query : Formula r.graph) :
    Member r c (formulaCode query) ↔ formulaEquiv r query ∈ (r.decode.localDiagram c).declarations := by
  constructor
  · rintro ⟨source,member,same⟩
    have equal := formulaCode_injective ((FormulaCode.same_exact _ _).mp same)
    refine ⟨BendShapeDiagrams.formulaEquiv (f.recipe c) source,
      (BendShapeDiagrams.member_exact _ _).mp member,?_⟩
    rw [← equal,translate_exact]
    rfl
  · rintro ⟨source,member,same⟩
    let preimage := (BendShapeDiagrams.formulaEquiv (f.recipe c)).symm source
    have observed : BendShapeDiagrams.formulaEquiv (f.recipe c) preimage = source := (BendShapeDiagrams.formulaEquiv (f.recipe c)).apply_symm_apply source
    have original := (BendShapeDiagrams.member_exact (f.recipe c) preimage).mpr (observed.symm ▸ member)
    refine ⟨preimage,original,(FormulaCode.same_exact _ _).mpr (congrArg formulaCode ((formulaEquiv r).injective ?_))⟩
    rw [translate_exact,observed]
    exact same.symm
-- [proof->req~clafer-mcs-formulas~1]
theorem raw_member_exact (r : BendMCSFamilies.Roles f V) (c : C) (query : FormulaCode Predicates.Symbol BendPredicateSignature.arity r.graph) :
    Member r c query ↔ ∃ typed : Formula r.graph,formulaCode typed = query ∧
      formulaEquiv r typed ∈ (r.decode.localDiagram c).declarations := by
  constructor
  · rintro ⟨source,member,same⟩
    refine ⟨translate r c source,(FormulaCode.same_exact _ _).mp same,?_⟩
    exact (member_exact r c _).mp ⟨source,member,(FormulaCode.same_exact _ _).mpr rfl⟩
  · rintro ⟨typed,rfl,h⟩;exact (member_exact r c typed).mpr h
-- [proof->req~clafer-mcs-formulas~1]
theorem member_valid (r : BendMCSFamilies.Roles f V) (c : C) (query : FormulaCode Predicates.Symbol BendPredicateSignature.arity r.graph)
    (member : Member r c query) : query.Valid := by
  obtain ⟨typed,rfl,_⟩ := (raw_member_exact r c query).mp member
  exact typed.2.valid

def rawTranslate (r : BendMCSFamilies.Roles f V) (c : C) (row : Row C) (same : row = f.rows c)
    (source : FormulaCode Predicates.Symbol BendPredicateSignature.arity (BendShapeRoles.graph (rowRecipe row).kind (rowRecipe row).parent)) :
    FormulaCode Predicates.Symbol BendPredicateSignature.arity r.graph :=
  ⟨source.symbol,DPGraph.BendMorphism.Code.comp source.binding (observedBinding r c row same).code⟩
/-- Exact native Entry: its original source formula and the selected row remain
fixed throughout the complete equality envelope. -/
def Entry (r : BendMCSFamilies.Roles f V) (c : C) (row : Row C) (same : row = f.rows c)
    (query : FormulaCode Predicates.Symbol BendPredicateSignature.arity r.graph) : Prop :=
  ∃ source,BendShapeDiagrams.RawMember (rowRecipe row) source ∧ FormulaCode.Same (rawTranslate r c row same source) query
-- [proof->req~clafer-mcs-formulas~1]
theorem entry_exact (r : BendMCSFamilies.Roles f V) (c : C) (row : Row C) (same : row = f.rows c)
    (query : FormulaCode Predicates.Symbol BendPredicateSignature.arity r.graph) :
    Entry r c row same query ↔ Member r c query := by
  cases same
  constructor
  · rintro ⟨source,member,equal⟩
    obtain ⟨typed,rfl,declared⟩ := (BendShapeDiagrams.raw_member_exact (f.recipe c) source).mp member
    exact ⟨typed,(BendShapeDiagrams.member_exact (f.recipe c) typed).mpr declared,equal⟩
  · rintro ⟨source,member,equal⟩
    exact ⟨BendShapeDiagrams.code (f.recipe c) source,(BendShapeDiagrams.member_raw (f.recipe c) source).mpr member,equal⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem entry_declared (r : BendMCSFamilies.Roles f V) (c : C) (row : Row C) (same : row = f.rows c)
    (query : Formula r.graph) :
    Entry r c row same (formulaCode query) ↔ formulaEquiv r query ∈ (r.decode.localDiagram c).declarations :=
  (entry_exact r c row same _).trans (member_exact r c query)
-- [proof->req~clafer-mcs-formulas~1]
theorem all_source_observations (r : BendMCSFamilies.Roles f V) : Nonempty (f.Live × r.Live × r.Endpoints) :=
  ⟨f.live,r.live,r.endpoints⟩

end Local

namespace Original
variable {σ : Signature.{0,0,0}} {Q : Quiv.{0,0}}
abbrev Arities (σ : Signature.{0,0,0}) (p : σ.Symbol) := Graph.ofQuiver (σ.arity p)
/-- An arbitrary ordinary signature is presented by its total-edge graphs;
this changes no symbol, occurrence, vertex assignment or formula identity. -/
def flatten (φ : DPGraph.Formula σ Q) : DPGraph.Formula (signatureOf (Arities σ)) Q :=
  ⟨φ.symbol,(Graph.toOriginal _).comp φ.binding⟩
def unflatten (φ : DPGraph.Formula (signatureOf (Arities σ)) Q) : DPGraph.Formula σ Q :=
  ⟨φ.symbol,(Graph.fromOriginal _).comp φ.binding⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem flatten_unflatten (φ : DPGraph.Formula (signatureOf (Arities σ)) Q) : flatten (unflatten φ) = φ := by
  cases φ with
  | mk p b =>
    apply congrArg (DPGraph.Formula.mk p)
    change (Graph.toOriginal _).comp ((Graph.fromOriginal _).comp b) = b
    exact congrArg (fun k => k.comp b) (Graph.flattened_roundtrip (σ.arity p))
-- [proof->req~clafer-mcs-formulas~1]
theorem unflatten_flatten (φ : DPGraph.Formula σ Q) : unflatten (flatten φ) = φ := by
  cases φ with
  | mk p b =>
    apply congrArg (DPGraph.Formula.mk p)
    change (Graph.fromOriginal _).comp ((Graph.toOriginal _).comp b) = b
    exact congrArg (fun k => k.comp b) (Graph.original_roundtrip (σ.arity p))
def formulaEquiv : DPGraph.Formula σ Q ≃ DPGraph.Formula (signatureOf (Arities σ)) Q :=
  ⟨flatten,unflatten,unflatten_flatten,flatten_unflatten⟩

variable {family : MCS.Family C} {roles : MCS.Roles C V family}
abbrev bank (d : MCS.Formulas roles σ) : MCS.Formulas roles (signatureOf (Arities σ)) :=
  ⟨d.Id,d.owner,fun i => flatten (d.formula i)⟩
def occurrenceEquiv (d : MCS.Formulas roles σ) (i : d.Id) : d.Arg i ≃ (bank d).Arg i where
  toFun a := ⟨a.1,a.2.1,a,rfl,rfl⟩
  invFun a := a.2.2.val
  left_inv _ := rfl
  right_inv a := by rcases a with ⟨a,b,e,hs,ht⟩;cases hs;cases ht;rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem argument_action (d : MCS.Formulas roles σ) (i : d.Id) (a : d.Arg i) :
    (bank d).argument i (occurrenceEquiv d i a) = d.argument i a := by
  rcases a with ⟨a,b,e⟩;rfl
-- [proof->req~clafer-mcs-formulas~1]
theorem sameBag_exact (d : MCS.Formulas roles σ) (i j : d.Id) : (bank d).SameBag i j ↔ d.SameBag i j := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨(occurrenceEquiv d i).trans (e.trans (occurrenceEquiv d j).symm),?_⟩
    intro a
    have same := h (occurrenceEquiv d i a)
    have reached := (occurrenceEquiv d j).apply_symm_apply (e (occurrenceEquiv d i a))
    rw [← reached,argument_action,argument_action] at same
    exact same
  · rintro ⟨e,h⟩
    refine ⟨(occurrenceEquiv d i).symm.trans (e.trans (occurrenceEquiv d j)),?_⟩
    intro a
    obtain ⟨a,rfl⟩ := (occurrenceEquiv d i).surjective a
    simpa only [Equiv.trans_apply,Equiv.symm_apply_apply,argument_action] using h a
-- [proof->req~clafer-mcs-formulas~1]
theorem wellFormed_exact (d : MCS.Formulas roles σ) : (bank d).WellFormed ↔ d.WellFormed := by
  constructor
  · intro h
    exact ⟨fun i => (h.total_args i).map (occurrenceEquiv d i).symm,
      fun i j same bag => h.literal_key i j same ((sameBag_exact d i j).mpr bag)⟩
  · intro h
    exact ⟨fun i => (h.total_args i).map (occurrenceEquiv d i),
      fun i j same bag => h.literal_key i j same ((sameBag_exact d i j).mp bag)⟩
-- [proof->req~clafer-mcs-formulas~1]
theorem declared_exact (d : MCS.Formulas roles σ) (query : DPGraph.Formula σ roles.graph) :
    flatten query ∈ (bank d).diagram.declarations ↔ query ∈ d.diagram.declarations := by
  constructor
  · rintro ⟨i,h⟩;exact ⟨i,formulaEquiv.injective h⟩
  · rintro ⟨i,h⟩;exact ⟨i,congrArg flatten h⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem valid_exact (labels : MCS.Labels (V := V) family) (d : MCS.Formulas roles σ) :
    MCS.Valid labels (bank d) ↔ MCS.Valid labels d :=
  ⟨fun h => ⟨h.family,h.cojoining,h.naming,(wellFormed_exact d).mp h.formulas⟩,
   fun h => ⟨h.family,h.cojoining,h.naming,(wellFormed_exact d).mpr h.formulas⟩⟩
/-- Existence for every ordinary typed formula bank, not only a particular
shape or a finite list of formulas. -/
-- [proof->req~clafer-mcs-formulas~1]
theorem presentation_available (d : MCS.Formulas r.decode σ) :
    ∃ native : Bank r d.Id σ.Symbol (Arities σ),native.decode = bank d ∧
      (Nonempty native.WellFormed ↔ d.WellFormed) := by
  refine ⟨Bank.encode (bank d),Bank.decode_encode _,?_⟩
  rw [Bank.wellFormed_exact,Bank.decode_encode,wellFormed_exact]
end Original

end Clafer.BendMCSFormulas
