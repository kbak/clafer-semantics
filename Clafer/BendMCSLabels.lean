module
public import Clafer.BendMCSFamilies

/-! SoSyM §6.2.3/Table 8. Displayed Unicode names, original role identities and
class/map referents are distinct data. Four guarded ordinary-name resources
express precisely the existing finite role cases, without restricting carriers. -/
@[expose] public section
namespace Clafer.BendMCSLabels
open CategoryTheory DPGraph FormalCD BendMCSFamilies BendShapeRoles

-- [impl->req~clafer-mcs-disciplines~1]
structure Code (V E CR MR : Type) where
  class_referent : V → CR
  map_referent : E → MR
  class_name : V → BendName.Name
  map_name : E → BendName.Name
namespace Code
variable {V E CR MR : Type}
def label (l : Code V E CR MR) : V ⊕ E → BendName.Name
  | .inl v => l.class_name v | .inr e => l.map_name e
-- [proof->req~clafer-mcs-metamodel~1]
theorem role_cover (role : V ⊕ E) : (∃ v,role = Sum.inl v) ∨ (∃ e,role = Sum.inr e) := by
  cases role with
  | inl v => exact Or.inl ⟨v,rfl⟩
  | inr e => exact Or.inr ⟨e,rfl⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem role_disjoint (v : V) (e : E) : (Sum.inl v : V ⊕ E) ≠ Sum.inr e := by intro h;cases h
-- [proof->req~clafer-mcs-disciplines~1]
theorem class_label (l : Code V E CR MR) (v : V) : l.label (.inl v) = l.class_name v := rfl
-- [proof->req~clafer-mcs-disciplines~1]
theorem map_label (l : Code V E CR MR) (e : E) : l.label (.inr e) = l.map_name e := rfl

def Live (l : Code V E CR MR) :=
  (∀ v,{r : CR // r = l.class_referent v}) ×
  (∀ e,{r : MR // r = l.map_referent e}) ×
  (∀ v,{name : BendName.Name // name = l.class_name v}) ×
  (∀ e,{name : BendName.Name // name = l.map_name e})
-- [proof->req~clafer-mcs-disciplines~1]
def live (l : Code V E CR MR) : l.Live :=
  ⟨fun v => ⟨l.class_referent v,rfl⟩,fun e => ⟨l.map_referent e,rfl⟩,
   fun v => ⟨l.class_name v,rfl⟩,fun e => ⟨l.map_name e,rfl⟩⟩
-- [proof->req~clafer-mcs-disciplines~1]
def label_live (l : Code V E CR MR) : ∀ r,{name : BendName.Name // name = l.label r} := fun r => ⟨l.label r,rfl⟩
end Code

variable {C V CR MR : Type} {f : BendMCSFamilies.Code C}
abbrev Labels (f : BendMCSFamilies.Code C) (V CR MR : Type) := Code V (MapId f) CR MR

def decode (l : Labels f V CR MR) : MCS.Labels (V := V) f.decode where
  ClassRef := CR
  MapRef := MR
  classReferent := l.class_referent
  mapReferent m := l.map_referent ((mapIdentityEquiv f).symm m)
  className v := BendName.decode (l.class_name v)
  mapName m := BendName.decode (l.map_name ((mapIdentityEquiv f).symm m))
def encode (l : MCS.Labels (V := V) f.decode) : Labels f V l.ClassRef l.MapRef where
  class_referent := l.classReferent
  map_referent m := l.mapReferent (mapIdentityEquiv f m)
  class_name v := BendName.encode (l.className v)
  map_name m := BendName.encode (l.mapName (mapIdentityEquiv f m))
-- [proof->req~clafer-mcs-disciplines~1]
theorem decode_encode (l : MCS.Labels (V := V) f.decode) : decode (encode l) = l := by
  cases l with
  | mk ClassRef MapRef cr mr cn mn =>
    simp only [encode,decode,BendName.decode_encode,Equiv.apply_symm_apply]
-- [proof->req~clafer-mcs-disciplines~1]
theorem encode_decode (l : Labels f V CR MR) : encode (decode l) = l := by
  cases l with
  | mk cr mr cn mn =>
    simp only [encode,decode,BendName.encode_decode,Equiv.symm_apply_apply]

-- [proof->req~clafer-mcs-disciplines~1]
theorem class_referent_exact (l : Labels f V CR MR) (v : V) : (decode l).classReferent v = l.class_referent v := rfl
-- [proof->req~clafer-mcs-disciplines~1]
theorem map_referent_exact (l : Labels f V CR MR) (m : MapId f) : (decode l).mapReferent (mapIdentityEquiv f m) = l.map_referent m :=
  congrArg l.map_referent ((mapIdentityEquiv f).symm_apply_apply m)
-- [proof->req~clafer-mcs-disciplines~1]
theorem map_name_exact (l : Labels f V CR MR) (m : MapId f) :
    (decode l).mapName (mapIdentityEquiv f m) = BendName.decode (l.map_name m) :=
  congrArg (fun m => BendName.decode (l.map_name m)) ((mapIdentityEquiv f).symm_apply_apply m)
-- [proof->req~clafer-mcs-disciplines~1]
theorem label_exact (l : Labels f V CR MR) (x : V ⊕ MapId f) :
    (decode l).label (Sum.map id (mapIdentityEquiv f) x) = BendName.decode (l.label x) := by
  cases x with
  | inl v => rfl
  | inr m => exact map_name_exact l m

-- [impl->req~clafer-mcs-disciplines~1]
def expected (tag : Clafer.Roles.MapRole) (name : String) : String :=
  match tag with
  | .head => name
  | .parent => "parent"
  | .dereference => "dref"
  | .target => name ++ "*"
def headName (r : BendMCSFamilies.Roles f V) (l : Labels f V CR MR) (c : C) :=
  BendName.decode (l.class_name (r.head c))
def OrdinaryAt (r : BendMCSFamilies.Roles f V) (l : Labels f V CR MR) (c : C) (m : MapBox f c) (tag : Clafer.Roles.MapRole) : Prop :=
  BendName.decode (l.map_name (.ordinary c m)) = expected tag (headName r l c)

-- [impl->req~clafer-mcs-disciplines~1]
structure Ordinary (r : BendMCSFamilies.Roles f V) (l : Labels f V CR MR) (c : C) where
  head : ∀ m : MapBox f c,mapRole m.slot = .head → OrdinaryAt r l c m .head
  parent : ∀ m : MapBox f c,mapRole m.slot = .parent → OrdinaryAt r l c m .parent
  dereference : ∀ m : MapBox f c,mapRole m.slot = .dereference → OrdinaryAt r l c m .dereference
  target : ∀ m : MapBox f c,mapRole m.slot = .target → OrdinaryAt r l c m .target
-- [proof->req~clafer-mcs-disciplines~1]
theorem ordinary_exact (r : BendMCSFamilies.Roles f V) (l : Labels f V CR MR) (c : C) :
    Nonempty (Ordinary r l c) ↔ ∀ m : MapBox f c,OrdinaryAt r l c m (mapRole m.slot) := by
  constructor
  · rintro ⟨h⟩ m
    cases e : mapRole m.slot with
    | head => exact h.head m e
    | parent => exact h.parent m e
    | dereference => exact h.dereference m e
    | target => exact h.target m e
  · intro h
    exact ⟨⟨fun m e => e ▸ h m,fun m e => e ▸ h m,fun m e => e ▸ h m,fun m e => e ▸ h m⟩⟩

-- [impl->req~clafer-mcs-disciplines~1]
structure Naming (r : BendMCSFamilies.Roles f V) (l : Labels f V CR MR) where
  head_name : ∀ c,headName r l c = BendName.decode (f.rows c).name
  ordinary_name : ∀ c,Ordinary r l c
  inclusion_name : ∀ c (slot : SelectedBox f c),BendName.decode (l.map_name (.inclusion c slot)) = "isA"
  sing_iff : ∀ c,((f.rows c).origin = .syntheticRoot → headName r l c = "Sing") ∧
    (headName r l c = "Sing" → (f.rows c).origin = .syntheticRoot)
  primitive_iff : ∀ c d,((f.rows c).origin = .primitive d → headName r l c = d.name) ∧
    (headName r l c = d.name → (f.rows c).origin = .primitive d)

-- [proof->req~clafer-mcs-disciplines~1]
theorem ordinary_decoded (r : BendMCSFamilies.Roles f V) (l : Labels f V CR MR) (c : C) :
    (∀ m : MapBox f c,OrdinaryAt r l c m (mapRole m.slot)) ↔
    ∀ m : Clafer.Roles.Map (f.decode.shape c).kind (f.decode.shape c).hasParent,
      (decode l).mapName (.ordinary c m) = expected m.val ((decode l).className (r.decode.head c)) := by
  constructor
  · intro h m
    have exact := h ((mapBoxEquiv f c).symm m)
    have tag : mapRole ((mapBoxEquiv f c).symm m).slot = m.val :=
      congrArg Subtype.val ((mapBoxEquiv f c).apply_symm_apply m)
    unfold OrdinaryAt at exact
    rw [tag] at exact
    exact exact
  · intro h m
    have exact := h (mapBoxEquiv f c m)
    change (decode l).mapName (mapIdentityEquiv f (.ordinary c m)) = _ at exact
    rw [map_name_exact] at exact
    exact exact

-- [proof->req~clafer-mcs-disciplines~1]
theorem naming_exact (r : BendMCSFamilies.Roles f V) (l : Labels f V CR MR) :
    Nonempty (Naming r l) ↔ (decode l).WellFormed r.decode := by
  constructor
  · rintro ⟨h⟩
    refine ⟨h.head_name,?_,?_,fun c => ⟨(h.sing_iff c).1,(h.sing_iff c).2⟩,
      fun c d => ⟨(h.primitive_iff c d).1,(h.primitive_iff c d).2⟩⟩
    · intro c m
      exact (ordinary_decoded r l c).mp ((ordinary_exact r l c).mp ⟨h.ordinary_name c⟩) m
    · intro slot
      let pair := (inclusionEquiv f).symm slot
      have hi : inclusionEquiv f pair = slot := (inclusionEquiv f).apply_symm_apply slot
      have hn := map_name_exact l (.inclusion pair.1 pair.2)
      change (decode l).mapName (.inclusion (inclusionEquiv f pair)) = _ at hn
      rw [hi] at hn
      exact hn.trans (h.inclusion_name pair.1 pair.2)
  · intro h
    classical
    refine ⟨⟨h.head_name,fun c => Classical.choice ((ordinary_exact r l c).mpr ((ordinary_decoded r l c).mpr (h.ordinary_name c))),?_,
      fun c => ⟨(h.sing_iff c).mp,(h.sing_iff c).mpr⟩,fun c d => ⟨(h.primitive_iff c d).mp,(h.primitive_iff c d).mpr⟩⟩⟩
    · intro c slot
      have exact := h.inclusion_name (inclusionEquiv f ⟨c,slot⟩)
      change (decode l).mapName (mapIdentityEquiv f (.inclusion c slot)) = _ at exact
      rw [map_name_exact] at exact
      exact exact

/-- Referent carrier types are retained as part of the ordinary label record. -/
structure Packed (f : BendMCSFamilies.Code C) (V : Type) where
  ClassRef : Type
  MapRef : Type
  code : Labels f V ClassRef MapRef
-- [proof->req~clafer-mcs-disciplines~1]
def equivalence : Packed f V ≃ MCS.Labels (V := V) f.decode where
  toFun l := decode l.code
  invFun l := ⟨l.ClassRef,l.MapRef,encode l⟩
  left_inv l := by cases l with | mk cr mr code => simp only [encode_decode];rfl
  right_inv := decode_encode

-- [proof->req~clafer-mcs-disciplines~1]
theorem target_name_via_head (r : BendMCSFamilies.Roles f V) (l : Labels f V CR MR)
    (h : Naming r l) (c : C) (target head : MapBox f c)
    (ht : mapRole target.slot = .target) (hh : mapRole head.slot = .head) :
    BendName.decode (l.map_name (.ordinary c target)) = BendName.decode (l.map_name (.ordinary c head)) ++ "*" := by
  have targetLaw := (h.ordinary_name c).target target ht
  have headLaw := (h.ordinary_name c).head head hh
  change _ = headName r l c ++ "*" at targetLaw
  change _ = headName r l c at headLaw
  exact targetLaw.trans (congrArg (fun text => text ++ "*") headLaw.symm)

-- [proof->req~clafer-mcs-disciplines~1]
theorem target_has_head (r : BendMCSFamilies.Roles f V) (l : Labels f V CR MR)
    (h : Naming r l) (c : C) (target : MapBox f c) (ht : mapRole target.slot = .target) :
    ∃ head : MapBox f c,mapRole head.slot = .head ∧
      BendName.decode (l.map_name (.ordinary c target)) = BendName.decode (l.map_name (.ordinary c head)) ++ "*" := by
  rcases target with ⟨slot⟩
  cases slot with
  | head p => cases ht
  | parent p => cases ht
  | dereference q => cases ht
  | target p q => exact ⟨⟨.head p⟩,rfl,target_name_via_head r l h c ⟨.target p q⟩ ⟨.head p⟩ rfl rfl⟩

-- [proof->req~clafer-mcs-disciplines~1]
theorem users_exclude_reserved (r : BendMCSFamilies.Roles f V) (l : Labels f V CR MR)
    (h : Naming r l) (c : C) (hc : (f.rows c).origin = .user) :
    headName r l c ≠ "Sing" ∧ ∀ d : PrimitiveDomain,headName r l c ≠ d.name :=
  MCS.reserved_names_exclude_users ((naming_exact r l).mp ⟨h⟩) hc

/-- The native reserved-name union has exactly these alternatives. -/
def Reserved (text : String) : Prop := text = "Sing" ∨ ∃ d : PrimitiveDomain,text = d.name
inductive ReservedWitness (text : String) where
  | sing (same : text = "Sing")
  | primitive (domain : PrimitiveDomain) (same : text = domain.name)
-- [proof->req~clafer-mcs-disciplines~1]
theorem reserved_witness_exact (text : String) : Nonempty (ReservedWitness text) ↔ Reserved text := by
  constructor
  · rintro ⟨h⟩
    cases h with
    | sing same => exact Or.inl same
    | primitive d same => exact Or.inr ⟨d,same⟩
  · rintro (same | ⟨d,same⟩)
    · exact ⟨.sing same⟩
    · exact ⟨.primitive d same⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem reserved_exact (text : String) : Reserved text ↔ text ∈ MCS.predefinedStrings := Iff.rfl
-- [proof->req~clafer-mcs-disciplines~1]
theorem user_not_reserved (r : BendMCSFamilies.Roles f V) (l : Labels f V CR MR)
    (h : Naming r l) (c : C) (hc : (f.rows c).origin = .user) : ¬ Reserved (headName r l c) := by
  rintro (sing | ⟨d,primitive⟩)
  · exact (users_exclude_reserved r l h c hc).1 sing
  · exact (users_exclude_reserved r l h c hc).2 d primitive

def withReferents {CR2 MR2 : Type} (l : Labels f V CR MR) (cr : V → CR2) (mr : MapId f → MR2) : Labels f V CR2 MR2 :=
  ⟨cr,mr,l.class_name,l.map_name⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem naming_referents_independent {CR2 MR2 : Type} (r : BendMCSFamilies.Roles f V)
    (l : Labels f V CR MR) (cr : V → CR2) (mr : MapId f → MR2) :
    Nonempty (Naming r (withReferents l cr mr)) ↔ Nonempty (Naming r l) := by
  constructor <;> rintro ⟨h⟩
  all_goals exact ⟨⟨h.head_name,fun c => ⟨(h.ordinary_name c).head,(h.ordinary_name c).parent,
    (h.ordinary_name c).dereference,(h.ordinary_name c).target⟩,h.inclusion_name,h.sing_iff,h.primitive_iff⟩⟩
-- [proof->req~clafer-mcs-disciplines~1]
theorem live_available (l : Labels f V CR MR) : Nonempty l.Live := ⟨l.live⟩

end Clafer.BendMCSLabels
