module

public import Clafer.Compile.Structure
public import Clafer.BendConstraintTyping
public import Clafer.BendMCSLabels
public import Clafer.BendMCSOrigins

/-!
# Structural Compile correspondence

SoSyM §6.2.4 and Tables 5–8 (see Appendix 5), mirroring
`bend/Clafer/compile_structure/`. Terminating finite preorder lookup without
recursive reference traversal, occurrence-indexed copyable constraint
attachments, the `Compile.Input` contract, the pure `Data` resolved MCS family,
group metadata preservation, direct-child head maps, canonical roles and labels,
complete Table 8 `Naming`, and identity/sharing laws correspond constructively
to `Clafer.Compile`.
-/

@[expose] public noncomputable section
universe u

namespace Clafer.BendCompileStructure
open CategoryTheory DPGraph DPGraph.BendMorphism DPGraph.BendPredicateSignature
open FormalCD FormalCD.BendName
open Clafer.BendConstraintSupport Clafer.BendConstraintTyping
open Clafer.BendShapeRoles Clafer.BendMCSFamilies Clafer.BendMCSLabels

/-! ## Preorder occurrence carrier and terminating finite lookup (`Lookup.bend`) -/

abbrev Occ (a : BendResolvedSyntax.AST) := Index a.entries.length

def occToDecode (a : BendResolvedSyntax.AST) : Occ a ≃ a.decode.Occurrence :=
  (finEquiv a.entries.length).trans a.occurrencesEquiv

theorem listAt_entries_decode (a : BendResolvedSyntax.AST) (c : Occ a) :
    (listAt a.entries c).decode = a.decode.at (occToDecode a c) := by
  have h1 : listAt a.entries c = a.lookup (indexToFin c) :=
    listAt_eq_getElem a.entries c
  rw [h1]
  exact a.lookup_exact (indexToFin c)

-- [impl->req~clafer-compile-structure~1]
-- [impl->req~clafer-finite-traversal~1]
noncomputable def findOption :
    (xs : List BendResolvedSyntax.Located) → DeclId → Option (Index xs.length)
  | [], _ => none
  | x :: rest, id =>
    if x.declaration.id == id then some .zero
    else (findOption rest id).map Index.next

def findOr (xs : List BendResolvedSyntax.Located) (id : DeclId)
    (fallback : Index xs.length) : Index xs.length :=
  (findOption xs id).getD fallback

-- [proof->req~clafer-compile-structure~1]
theorem findOption_some_id :
    (xs : List BendResolvedSyntax.Located) → (id : DeclId) → (i : Index xs.length) →
      findOption xs id = some i → (listAt xs i).declaration.id = id
  | [], _, i, _ => nomatch i
  | x :: rest, id, i, h => by
    unfold findOption at h
    by_cases hx : x.declaration.id = id
    · have hbeq : (x.declaration.id == id) = true := beq_iff_eq.mpr hx
      simp only [hbeq, ↓reduceIte] at h
      cases Option.some.inj h
      exact hx
    · have hbeq : (x.declaration.id == id) = false := beq_eq_false_iff_ne.mpr hx
      rw [hbeq] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      rcases h with ⟨j, hj, rfl⟩
      exact findOption_some_id rest id j hj

-- [proof->req~clafer-compile-structure~1]
theorem findOption_at :
    (xs : List BendResolvedSyntax.Located) →
      (xs.map (fun d => d.declaration.id)).Nodup →
      (i : Index xs.length) →
      findOption xs (listAt xs i).declaration.id = some i
  | [], _, i => nomatch i
  | x :: rest, _, .zero => by
    unfold findOption
    change (if (x.declaration.id == x.declaration.id) = true then some Index.zero else _) = some .zero
    simp
  | x :: rest, hnodup, .next j => by
    rcases List.nodup_cons.mp hnodup with ⟨hnotmem, htail⟩
    have hmem : (listAt rest j).declaration.id ∈ rest.map (fun d => d.declaration.id) := by
      rw [listAt_eq_getElem]
      exact List.mem_map_of_mem (List.getElem_mem _)
    have hne : x.declaration.id ≠ (listAt rest j).declaration.id := by
      intro heq
      rw [← heq] at hmem
      exact hnotmem hmem
    have hbeq : (x.declaration.id == (listAt rest j).declaration.id) = false :=
      beq_eq_false_iff_ne.mpr hne
    change (if (x.declaration.id == (listAt rest j).declaration.id) = true then some Index.zero
      else (findOption rest (listAt rest j).declaration.id).map Index.next) = some (.next j)
    rw [hbeq, findOption_at rest htail j]
    rfl

theorem findOption_exists :
    (xs : List BendResolvedSyntax.Located) → (id : DeclId) →
      (w : Index xs.length) → (listAt xs w).declaration.id = id →
      ∃ k : Index xs.length, findOption xs id = some k
  | [], _, w, _ => nomatch w
  | x :: rest, id, .zero, hw => by
    have hbeq : (x.declaration.id == id) = true := beq_iff_eq.mpr hw
    refine ⟨.zero, ?_⟩
    unfold findOption
    rw [hbeq]
    simp
  | x :: rest, id, .next w2, hw => by
    unfold findOption
    by_cases hx : (x.declaration.id == id) = true
    · exact ⟨.zero, by simp [hx]⟩
    · obtain ⟨k, hk⟩ := findOption_exists rest id w2 hw
      exact ⟨.next k, by simp [hx, hk]⟩

theorem findOr_known_id (xs : List BendResolvedSyntax.Located) (id : DeclId)
    (fallback w : Index xs.length) (hw : (listAt xs w).declaration.id = id) :
    (listAt xs (findOr xs id fallback)).declaration.id = id := by
  obtain ⟨k, hk⟩ := findOption_exists xs id w hw
  unfold findOr
  rw [hk]
  exact findOption_some_id xs id k hk

theorem findOption_eq_compile_find :
    (xs : List BendResolvedSyntax.Located) → (id : DeclId) →
      (h : ∃ d ∈ xs.map BendResolvedSyntax.Located.decode, d.declaration.id = id) →
      ∃ k : Index xs.length,
        findOption xs id = some k ∧
        (indexToFin k).val = (Clafer.Compile.find (xs.map BendResolvedSyntax.Located.decode) id h).val
  | [], _, h => by simp at h
  | x :: rest, id, h => by
    unfold findOption Clafer.Compile.find
    by_cases hx : x.declaration.id = id
    · have hbeq : (x.declaration.id == id) = true := beq_iff_eq.mpr hx
      have hdec : x.decode.declaration.id = id := hx
      refine ⟨.zero, ?_, ?_⟩
      · simp [hbeq]
      · simp [List.map, hdec, indexToFin]
    · have hbeq : (x.declaration.id == id) = false := beq_eq_false_iff_ne.mpr hx
      have hdec : x.decode.declaration.id ≠ id := hx
      have hrest : ∃ d ∈ rest.map BendResolvedSyntax.Located.decode, d.declaration.id = id := by
        rcases h with ⟨d, hd, he⟩
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact (hdec he).elim
        · exact ⟨d, hd', he⟩
      obtain ⟨k, hk, hval⟩ := findOption_eq_compile_find rest id hrest
      refine ⟨.next k, ?_, ?_⟩
      · simp [hbeq, hk]
      · simp [List.map, hdec, indexToFin, hval]

-- [impl->req~clafer-compile-structure~1]
def resolve (a : BendResolvedSyntax.AST) (id : DeclId) (k : KnownAt a id) : Occ a :=
  findOr a.entries id k.atIdx

-- [proof->req~clafer-compile-structure~1]
@[simp] theorem resolve_id (a : BendResolvedSyntax.AST) (id : DeclId) (k : KnownAt a id) :
    (listAt a.entries (resolve a id k)).declaration.id = id :=
  findOr_known_id a.entries id k.atIdx k.atIdx k.id_eq

theorem find_congr_list {xs ys : List Clafer.Located} (he : xs = ys) (id : DeclId)
    (hx : ∃ d ∈ xs, d.declaration.id = id)
    (hy : ∃ d ∈ ys, d.declaration.id = id) :
    (Clafer.Compile.find xs id hx).val = (Clafer.Compile.find ys id hy).val := by
  subst he
  rfl

theorem resolve_decode_eq (a : BendResolvedSyntax.AST) (id : DeclId) (k : KnownAt a id) :
    occToDecode a (resolve a id k) =
      Clafer.Compile.resolve a.decode id ((knownAt_exact a id).mp ⟨k⟩) := by
  have hmem : ∃ d ∈ a.entries.map BendResolvedSyntax.Located.decode, d.declaration.id = id := by
    rw [a.entries_exact]
    exact (knownAt_exact a id).mp ⟨k⟩
  obtain ⟨idx, hfind, hval⟩ := findOption_eq_compile_find a.entries id hmem
  apply Fin.ext
  have hr : resolve a id k = idx := by
    unfold resolve findOr
    rw [hfind]
    rfl
  rw [hr]
  have hlhs : (occToDecode a idx).val = (indexToFin idx).val := rfl
  rw [hlhs, hval]
  exact find_congr_list a.entries_exact id hmem ((knownAt_exact a id).mp ⟨k⟩)

def sourceId (a : BendResolvedSyntax.AST) (c : Occ a) : DeclId :=
  (listAt a.entries c).declaration.id

@[simp] theorem sourceId_decode (a : BendResolvedSyntax.AST) (c : Occ a) :
    sourceId a c = Clafer.Compile.sourceId a.decode (occToDecode a c) := by
  unfold sourceId Clafer.Compile.sourceId
  rw [← listAt_entries_decode a c]
  rfl

-- [proof->req~clafer-compile-structure~1]
theorem sourceId_injective {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode) :
    Function.Injective (sourceId a) := by
  have hw : a.decode.WellFormed := (BendInputValidity.native_exact a).mp ⟨valid⟩
  intro c d h
  rw [sourceId_decode, sourceId_decode] at h
  exact (occToDecode a).injective (Clafer.Compile.sourceId_injective hw h)

@[simp] theorem resolve_sourceId {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode) (c : Occ a)
    (k : KnownAt a (sourceId a c)) :
    resolve a (sourceId a c) k = c :=
  sourceId_injective valid (resolve_id a (sourceId a c) k)

-- [impl->req~clafer-compile-structure~1]
def resolveOption (a : BendResolvedSyntax.AST) : Option DeclId → Option (Occ a)
  | none => none
  | some id => findOption a.entries id

-- [proof->req~clafer-compile-structure~1]
theorem resolveOption_some_to_id (a : BendResolvedSyntax.AST) (o : Option DeclId) (c : Occ a)
    (h : resolveOption a o = some c) : o = some (sourceId a c) := by
  cases o with
  | none => cases h
  | some id =>
    exact congrArg some (findOption_some_id a.entries id c h).symm

-- [proof->req~clafer-compile-structure~1]
theorem resolveOption_id_to_some {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode) (o : Option DeclId) (c : Occ a)
    (h : o = some (sourceId a c)) : resolveOption a o = some c := by
  subst h
  have hw : a.decode.WellFormed := (BendInputValidity.native_exact a).mp ⟨valid⟩
  have hnodup : (a.entries.map (fun d => d.declaration.id)).Nodup := by
    have hmap : a.entries.map (fun d => d.declaration.id) =
        a.decode.entries.map (fun d => d.declaration.id) := by
      rw [← a.entries_exact, List.map_map]
      rfl
    rw [hmap]
    exact hw.unique_ids
  exact findOption_at a.entries hnodup c

theorem resolveOption_decode (a : BendResolvedSyntax.AST) (o : Option DeclId)
    (ho : ∀ id, o = some id → a.decode.Known id) :
    (resolveOption a o).map (occToDecode a) = Clafer.Compile.resolveOption a.decode o ho := by
  cases o with
  | none => rfl
  | some id =>
    obtain ⟨k⟩ := (knownAt_exact a id).mpr (ho id rfl)
    obtain ⟨idx, hfind⟩ := findOption_exists a.entries id k.atIdx k.id_eq
    have hr : resolve a id k = idx := by
      unfold resolve findOr
      rw [hfind]
      rfl
    change (findOption a.entries id).map (occToDecode a) =
      some (Clafer.Compile.resolve a.decode id (ho id rfl))
    rw [hfind, Option.map_some, ← hr, resolve_decode_eq]

-- [impl->req~clafer-compile-structure~1]
def reference (a : BendResolvedSyntax.AST) (fallback : Occ a) :
    Clafer.Reference → MCS.ReferenceTo (Occ a)
  | .basic => .basic
  | .set id => .set (findOr a.entries id fallback)
  | .bag id => .bag (findOr a.entries id fallback)

theorem compile_reference_irrel {a' : Clafer.AST} (r : Clafer.Reference)
    (h₁ h₂ : ∀ id, r.target = some id → a'.Known id) :
    Clafer.Compile.reference a' r h₁ = Clafer.Compile.reference a' r h₂ := by
  cases r <;> rfl

-- [proof->req~clafer-compile-structure~1]
@[simp] theorem reference_kind (a : BendResolvedSyntax.AST) (fallback : Occ a)
    (r : Clafer.Reference) : (reference a fallback r).kind = r.kind := by
  cases r <;> rfl

def mapReferenceTo {C₁ C₂ : Type} (e : C₁ ≃ C₂) :
    MCS.ReferenceTo C₁ → MCS.ReferenceTo C₂
  | .basic => .basic
  | .set t => .set (e t)
  | .bag t => .bag (e t)

theorem reference_decode (a : BendResolvedSyntax.AST) (fallback : Occ a)
    (r : Clafer.Reference) (hr : ∀ id, r.target = some id → a.decode.Known id) :
    mapReferenceTo (occToDecode a) (reference a fallback r) =
      Clafer.Compile.reference a.decode r hr := by
  cases r with
  | basic => rfl
  | set id =>
    obtain ⟨k⟩ := (knownAt_exact a id).mpr (hr id rfl)
    obtain ⟨idx, hfind⟩ := findOption_exists a.entries id k.atIdx k.id_eq
    have h1 : findOr a.entries id fallback = idx := by unfold findOr; rw [hfind]; rfl
    have h2 : resolve a id k = idx := by unfold resolve findOr; rw [hfind]; rfl
    change MCS.ReferenceTo.set (occToDecode a (findOr a.entries id fallback)) =
      MCS.ReferenceTo.set (Clafer.Compile.resolve a.decode id (hr id rfl))
    rw [h1, ← h2, resolve_decode_eq]
  | bag id =>
    obtain ⟨k⟩ := (knownAt_exact a id).mpr (hr id rfl)
    obtain ⟨idx, hfind⟩ := findOption_exists a.entries id k.atIdx k.id_eq
    have h1 : findOr a.entries id fallback = idx := by unfold findOr; rw [hfind]; rfl
    have h2 : resolve a id k = idx := by unfold resolve findOr; rw [hfind]; rfl
    change MCS.ReferenceTo.bag (occToDecode a (findOr a.entries id fallback)) =
      MCS.ReferenceTo.bag (Clafer.Compile.resolve a.decode id (hr id rfl))
    rw [h1, ← h2, resolve_decode_eq]

/-! ## Occurrence-indexed attachments and `Compile.Input` (`Input.bend`) -/

structure ConstraintId (a : BendResolvedSyntax.AST) where
  owner : Occ a
  index : Index (listAt a.entries owner).declaration.constraints.length

namespace ConstraintId

def decode {a : BendResolvedSyntax.AST} (q : ConstraintId a) :
    Clafer.Compile.ConstraintId a.decode := by
  refine ⟨occToDecode a q.owner, (indexToFin q.index).cast ?_⟩
  have he := congrArg (fun d : Clafer.Located => d.declaration.constraints.length)
    (listAt_entries_decode a q.owner)
  simpa [BendResolvedSyntax.Located.decode, BendResolvedSyntax.Declaration.decode] using he

def encode {a : BendResolvedSyntax.AST} (q' : Clafer.Compile.ConstraintId a.decode) :
    ConstraintId a := by
  let owner : Occ a := (occToDecode a).symm q'.1
  refine ⟨owner, indexOfFin (q'.2.cast ?_)⟩
  have he := congrArg (fun d : Clafer.Located => d.declaration.constraints.length)
    (listAt_entries_decode a owner)
  have hsymm : occToDecode a owner = q'.1 := (occToDecode a).apply_symm_apply q'.1
  rw [hsymm] at he
  simpa [BendResolvedSyntax.Located.decode, BendResolvedSyntax.Declaration.decode] using he.symm

theorem ext {a : BendResolvedSyntax.AST} {q₁ q₂ : ConstraintId a}
    (ho : q₁.owner = q₂.owner)
    (hi : (indexToFin q₁.index).val = (indexToFin q₂.index).val) : q₁ = q₂ := by
  rcases q₁ with ⟨o₁, i₁⟩
  rcases q₂ with ⟨o₂, i₂⟩
  cases ho
  have hfin : indexToFin i₁ = indexToFin i₂ := Fin.ext hi
  cases indexToFin_injective hfin
  rfl

theorem sigma_ext {a' : Clafer.AST} {q₁ q₂ : Clafer.Compile.ConstraintId a'}
    (ho : q₁.1 = q₂.1) (hi : q₁.2.val = q₂.2.val) : q₁ = q₂ := by
  rcases q₁ with ⟨o₁, i₁⟩
  rcases q₂ with ⟨o₂, i₂⟩
  cases ho
  exact congrArg (Sigma.mk o₁) (Fin.ext hi)

@[simp] theorem encode_decode {a : BendResolvedSyntax.AST} (q : ConstraintId a) :
    encode (decode q) = q := by
  apply ext ((occToDecode a).symm_apply_apply q.owner)
  simp [decode, encode]

@[simp] theorem decode_encode {a : BendResolvedSyntax.AST}
    (q' : Clafer.Compile.ConstraintId a.decode) :
    decode (encode q') = q' := by
  apply sigma_ext ((occToDecode a).apply_symm_apply q'.1)
  simp [decode, encode]

def equiv (a : BendResolvedSyntax.AST) :
    ConstraintId a ≃ Clafer.Compile.ConstraintId a.decode :=
  ⟨decode, encode, encode_decode, decode_encode⟩

end ConstraintId

def boundary (a : BendResolvedSyntax.AST) (q : ConstraintId a) :
    BendResolvedSyntax.Constraint :=
  listAt (listAt a.entries q.owner).declaration.constraints q.index

@[simp] theorem boundary_decode (a : BendResolvedSyntax.AST) (q : ConstraintId a) :
    (boundary a q).decode = Clafer.Compile.boundary a.decode q.decode := by
  unfold boundary Clafer.Compile.boundary
  rw [listAt_eq_getElem]
  have hloc := listAt_entries_decode a q.owner
  have hcs : ((listAt a.entries q.owner).declaration.constraints.map
      BendResolvedSyntax.Constraint.decode) =
      (a.decode.at (occToDecode a q.owner)).declaration.constraints := by
    rw [← hloc]
    rfl
  have hlen : (indexToFin q.index).val <
      (a.decode.at (occToDecode a q.owner)).declaration.constraints.length :=
    q.decode.2.isLt
  have hget := congrArg (fun xs => xs[(indexToFin q.index).val]?) hcs
  rw [List.getElem?_map, List.getElem?_eq_getElem (indexToFin q.index).isLt, Option.map_some,
    List.getElem?_eq_getElem hlen] at hget
  exact Option.some.inj hget

def ReservedName (name : Name) : Type :=
  Σ id : BendMCSOrigins.Id, PLift (FormalCD.BendName.decode name = MCS.Gluing.registry.name id)

theorem reservedName_exact (name : Name) :
    Nonempty (ReservedName name) ↔ FormalCD.BendName.decode name ∈ MCS.predefinedStrings := by
  constructor
  · rintro ⟨⟨id, ⟨h⟩⟩⟩
    cases id with
    | sing => exact Or.inl h
    | primitive d => exact Or.inr ⟨d, h⟩
  · rintro (h | ⟨d, h⟩)
    · exact ⟨⟨.sing, ⟨h⟩⟩⟩
    · exact ⟨⟨.primitive d, ⟨h⟩⟩⟩

structure Attachment (a : BendResolvedSyntax.AST) (c : BendResolvedSyntax.Constraint) where
  body : BendConstraintTyping.Constraint
  resolved : Resolved a body.support
  boundary : Boundary body.support c
  locals_match :
    (body.locals.reverse.map (fun b => (b.id, FormalCD.BendName.decode b.name))) =
      (c.binders.map (fun b => (b.id, FormalCD.BendName.decode b.name)))
  domains : Domains body.support body.locals
  positive_support : 1 ≤ body.support.mapCount

abbrev EntryAttachments (a : BendResolvedSyntax.AST) (entry : BendResolvedSyntax.Located) :=
  AllD (Attachment a) entry.declaration.constraints

abbrev Attachments (a : BendResolvedSyntax.AST) :=
  AllD (EntryAttachments a) a.entries

def attachmentAt {a : BendResolvedSyntax.AST} (att : Attachments a) (q : ConstraintId a) :
    Attachment a (boundary a q) :=
  allDAt q.index (allDAt q.owner att)

def constraintAt {a : BendResolvedSyntax.AST} (att : Attachments a) (q : ConstraintId a) :
    BendConstraintTyping.Constraint :=
  (attachmentAt att q).body

theorem positiveSupportAt {a : BendResolvedSyntax.AST} (att : Attachments a) (q : ConstraintId a) :
    1 ≤ (constraintAt att q).support.mapCount :=
  (attachmentAt att q).positive_support

def attachmentToTypingInput {a : BendResolvedSyntax.AST} {c : BendResolvedSyntax.Constraint}
    (valid : BendInputValidity.WellFormed a.decode)
    (bRes : BendResolvedSyntax.ResolvedEvidence (fun id => KnownAt a id) c)
    (att : Attachment a c) :
    att.body.Input a c :=
  ⟨valid, att.resolved, bRes, att.boundary, att.locals_match, att.domains⟩

-- [impl->req~clafer-compile-contract~1]
structure Input (a : BendResolvedSyntax.AST) where
  astValid : BendInputValidity.WellFormed a.decode
  rootName : ∀ c : Occ a,
    (listAt a.entries c).declaration.origin = .syntheticRoot →
    FormalCD.BendName.decode (listAt a.entries c).declaration.name = "Sing"
  userNames : ∀ c : Occ a,
    (listAt a.entries c).declaration.origin = .user →
    ReservedName (listAt a.entries c).declaration.name → Empty
  attachments : Attachments a

-- [proof->req~clafer-compile-contract~1]
def reserved_user_rejected {a : BendResolvedSyntax.AST} (c : Occ a)
    (hu : (listAt a.entries c).declaration.origin = .user)
    (hr : ReservedName (listAt a.entries c).declaration.name)
    (inp : Input a) : Empty :=
  inp.userNames c hu hr

-- [proof->req~clafer-compile-contract~1]
theorem zero_map_rejected {a : BendResolvedSyntax.AST} (q : ConstraintId a) (inp : Input a)
    (hz : (constraintAt inp.attachments q).support.mapCount = 0) : False := by
  have hp := positiveSupportAt inp.attachments q
  omega

def decodeInput {a : BendResolvedSyntax.AST} (inp : Input a) :
    Clafer.Compile.Input a.decode where
  ast := (BendInputValidity.native_exact a).mp ⟨inp.astValid⟩
  root_name := by
    intro d hd horig
    obtain ⟨c', hc'⟩ := a.decode.every_entry_indexed d hd
    let c : Occ a := (occToDecode a).symm c'
    have hloc : (listAt a.entries c).decode = d := by
      rw [listAt_entries_decode, (occToDecode a).apply_symm_apply, hc']
    have horig' : (listAt a.entries c).declaration.origin = .syntheticRoot := by
      rw [← hloc] at horig; exact horig
    have hn := inp.rootName c horig'
    rw [← hloc]
    exact hn
  user_names := by
    intro d hd horig hmem
    obtain ⟨c', hc'⟩ := a.decode.every_entry_indexed d hd
    let c : Occ a := (occToDecode a).symm c'
    have hloc : (listAt a.entries c).decode = d := by
      rw [listAt_entries_decode, (occToDecode a).apply_symm_apply, hc']
    have horig' : (listAt a.entries c).declaration.origin = .user := by
      rw [← hloc] at horig; exact horig
    have hmem' : FormalCD.BendName.decode (listAt a.entries c).declaration.name ∈
        MCS.predefinedStrings := by
      rw [← hloc] at hmem; exact hmem
    obtain ⟨res⟩ := (reservedName_exact _).mpr hmem'
    exact (inp.userNames c horig' res).elim
  constraint q' := (constraintAt inp.attachments (ConstraintId.encode q')).decode
  typed q' := by
    let q := ConstraintId.encode q'
    have hq : q.decode = q' := ConstraintId.decode_encode q'
    have hast : a.decode.WellFormed := (BendInputValidity.native_exact a).mp ⟨inp.astValid⟩
    have hb_dec : (boundary a q).decode.Resolved a.decode.Known := by
      rw [boundary_decode]
      exact (hast.constraints_resolved (a.decode.at q.decode.1) (List.getElem_mem _)
        (Clafer.Compile.boundary a.decode q.decode) (List.getElem_mem _)).2
    have hb_res' : (boundary a q).decode.Resolved (fun id => Nonempty (KnownAt a id)) := by
      rcases hb_dec with ⟨hctx, hscope, huniq, hdom⟩
      refine ⟨(knownAt_exact a _).mpr hctx, ?_, huniq, ?_⟩
      · intro id hid; exact (knownAt_exact a _).mpr (hscope id hid)
      · intro b hbm id hid; exact (knownAt_exact a _).mpr (hdom b hbm id hid)
    obtain ⟨bEv⟩ := (BendResolvedSyntax.resolution_evidence_exact (fun id => KnownAt a id)
      (boundary a q)).mpr hb_res'
    have hti := (BendConstraintTyping.Constraint.input_exact a
      (constraintAt inp.attachments q) (boundary a q)).mp
      ⟨attachmentToTypingInput inp.astValid bEv (attachmentAt inp.attachments q)⟩
    rw [boundary_decode, hq] at hti
    exact hti
  positive_support q' := by
    let q := ConstraintId.encode q'
    have hp := positiveSupportAt inp.attachments q
    change 0 < (constraintAt inp.attachments q).decode.support.mapCount
    have hmc : (constraintAt inp.attachments q).decode.support.mapCount =
        (constraintAt inp.attachments q).support.mapCount := rfl
    omega

-- [proof->req~clafer-compile-contract~1]
theorem input_exact (a : BendResolvedSyntax.AST) :
    Nonempty (Input a) ↔ Nonempty (Clafer.Compile.Input a.decode) := by
  constructor
  · rintro ⟨inp⟩
    exact ⟨decodeInput inp⟩
  · classical
    rintro ⟨inp'⟩
    have hastValid := Classical.choice ((BendInputValidity.native_exact a).mpr inp'.ast)
    have hroot : ∀ c : Occ a,
        (listAt a.entries c).declaration.origin = .syntheticRoot →
        FormalCD.BendName.decode (listAt a.entries c).declaration.name = "Sing" := by
      intro c horig
      have hloc := listAt_entries_decode a c
      have hmem : (listAt a.entries c).decode ∈ a.decode.entries := by
        rw [hloc]; exact List.getElem_mem _
      exact inp'.root_name _ hmem horig
    have huser : ∀ c : Occ a,
        (listAt a.entries c).declaration.origin = .user →
        ReservedName (listAt a.entries c).declaration.name → Empty := by
      intro c horig res
      have hloc := listAt_entries_decode a c
      have hmem : (listAt a.entries c).decode ∈ a.decode.entries := by
        rw [hloc]; exact List.getElem_mem _
      have hpre := (reservedName_exact _).mp ⟨res⟩
      exact (inp'.user_names _ hmem horig hpre).elim
    let mkAtt : ∀ q : ConstraintId a, Attachment a (boundary a q) := fun q =>
      let body := BendConstraintTyping.Constraint.encode (inp'.constraint q.decode)
      have hbody : body.decode = inp'.constraint q.decode :=
        BendConstraintTyping.Constraint.decode_encode _
      have htyped : body.decode.Input a.decode (boundary a q).decode := by
        rw [hbody, boundary_decode]
        exact inp'.typed q.decode
      let ti := Classical.choice
        ((BendConstraintTyping.Constraint.input_exact a body (boundary a q)).mpr htyped)
      have hpos : 1 ≤ body.support.mapCount := by
        have hp := inp'.positive_support q.decode
        rw [← hbody] at hp
        exact hp
      ⟨body, ti.resolved, ti.boundary, ti.locals_match, ti.domains, hpos⟩
    let att : Attachments a :=
      allDOfFn a.entries (fun owner =>
        allDOfFn (listAt a.entries owner).declaration.constraints (fun idx =>
          mkAtt ⟨owner, idx⟩))
    exact ⟨⟨hastValid, hroot, huser, att⟩⟩

/-! ## Pure `Data` resolved MCS family, group data & direct-child head maps (`Family.bend`) -/

def rowAt (a : BendResolvedSyntax.AST) (c : Occ a) : BendMCSFamilies.Row (Occ a) :=
  let entry := listAt a.entries c
  let decl := entry.declaration
  { parent := resolveOption a entry.parent
    reference := reference a c decl.reference
    super := resolveOption a decl.super
    origin := decl.origin
    isAbstract := decl.isAbstract
    name := decl.name
    multiplicity := decl.multiplicity.effective
    group := decl.group }

def rootAt (a : BendResolvedSyntax.AST) (rootFallback : Occ a) : Occ a :=
  findOr a.entries a.root rootFallback

-- [impl->req~clafer-compile-group-data~1]
-- [impl->req~clafer-compile-structure~1]
def familyCode (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :
    BendMCSFamilies.Code (Occ a) where
  root := rootAt a rootFallback
  rows := rowAt a

def familyLive (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :
    (familyCode a rootFallback).Live :=
  (familyCode a rootFallback).live

-- [impl->req~clafer-compile-structure~1]
def rolesCode (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :
    BendMCSFamilies.Roles (familyCode a rootFallback) (Occ a) :=
  BendMCSFamilies.canonical (familyCode a rootFallback)

def reindexFamily {C₁ C₂ : Type} (e : C₁ ≃ C₂) (f : MCS.Family C₁) : MCS.Family C₂ where
  parent c := (f.parent (e.symm c)).map e
  reference c := mapReferenceTo e (f.reference (e.symm c))
  super c := (f.super (e.symm c)).map e
  origin c := f.origin (e.symm c)
  isAbstract c := f.isAbstract (e.symm c)
  name c := f.name (e.symm c)
  multiplicity c := f.multiplicity (e.symm c)
  root := e f.root
  group c := f.group (e.symm c)

theorem family_ext {C : Type} {f g : MCS.Family C}
    (hparent : f.parent = g.parent)
    (href : f.reference = g.reference)
    (hsuper : f.super = g.super)
    (horig : f.origin = g.origin)
    (habs : f.isAbstract = g.isAbstract)
    (hname : f.name = g.name)
    (hmult : f.multiplicity = g.multiplicity)
    (hroot : f.root = g.root)
    (hgrp : f.group = g.group) : f = g := by
  cases f
  cases g
  simp_all

-- [proof->req~clafer-compile-structure~1]
theorem familyCode_decode_eq {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (i' : Clafer.Compile.Input a.decode) :
    reindexFamily (occToDecode a) (familyCode a rootFallback).decode =
      Clafer.Compile.family i' := by
  have hroot : occToDecode a (rootAt a rootFallback) =
      Clafer.Compile.resolve a.decode a.decode.root i'.ast.root_exists := by
    obtain ⟨k⟩ := (knownAt_exact a a.root).mpr i'.ast.root_exists
    obtain ⟨idx, hfind⟩ := findOption_exists a.entries a.root k.atIdx k.id_eq
    have h1 : rootAt a rootFallback = idx := by unfold rootAt findOr; rw [hfind]; rfl
    have h2 : resolve a a.root k = idx := by unfold resolve findOr; rw [hfind]; rfl
    rw [h1, ← h2]
    exact resolve_decode_eq a a.root k
  apply family_ext
  · funext c'
    let c := (occToDecode a).symm c'
    have hc : occToDecode a c = c' := (occToDecode a).apply_symm_apply c'
    have hloc := listAt_entries_decode a c
    change (resolveOption a (listAt a.entries c).parent).map (occToDecode a) =
      Clafer.Compile.resolveOption a.decode (a.decode.at c').parent _
    have hp : (listAt a.entries c).parent = (a.decode.at c').parent := by
      rw [← hc, ← hloc]; rfl
    simp only [hp]
    exact resolveOption_decode a (a.decode.at c').parent _
  · funext c'
    have hc : occToDecode a ((occToDecode a).symm c') = c' := (occToDecode a).apply_symm_apply c'
    have hloc := listAt_entries_decode a ((occToDecode a).symm c')
    rw [hc] at hloc
    have hr : (listAt a.entries ((occToDecode a).symm c')).declaration.reference =
        (a.decode.at c').declaration.reference := by
      rw [← hloc]; rfl
    dsimp only [reindexFamily, BendMCSFamilies.Code.decode, familyCode, rowAt,
      Clafer.Compile.family]
    simp only [hr]
    exact reference_decode a ((occToDecode a).symm c') (a.decode.at c').declaration.reference _
  · funext c'
    let c := (occToDecode a).symm c'
    have hc : occToDecode a c = c' := (occToDecode a).apply_symm_apply c'
    have hloc := listAt_entries_decode a c
    have hs : (listAt a.entries c).declaration.super =
        (a.decode.at c').declaration.super := by
      rw [← hc, ← hloc]; rfl
    change (resolveOption a (listAt a.entries c).declaration.super).map (occToDecode a) =
      Clafer.Compile.resolveOption a.decode (a.decode.at c').declaration.super _
    simp only [hs]
    exact resolveOption_decode a (a.decode.at c').declaration.super _
  · funext c'
    have hloc := listAt_entries_decode a ((occToDecode a).symm c')
    rw [(occToDecode a).apply_symm_apply] at hloc
    change (listAt a.entries ((occToDecode a).symm c')).declaration.origin =
      (a.decode.at c').declaration.origin
    rw [← hloc]; rfl
  · funext c'
    have hloc := listAt_entries_decode a ((occToDecode a).symm c')
    rw [(occToDecode a).apply_symm_apply] at hloc
    change (listAt a.entries ((occToDecode a).symm c')).declaration.isAbstract =
      (a.decode.at c').declaration.isAbstract
    rw [← hloc]; rfl
  · funext c'
    have hloc := listAt_entries_decode a ((occToDecode a).symm c')
    rw [(occToDecode a).apply_symm_apply] at hloc
    change FormalCD.BendName.decode (listAt a.entries ((occToDecode a).symm c')).declaration.name =
      (a.decode.at c').declaration.name
    rw [← hloc]; rfl
  · funext c'
    have hloc := listAt_entries_decode a ((occToDecode a).symm c')
    rw [(occToDecode a).apply_symm_apply] at hloc
    change (listAt a.entries ((occToDecode a).symm c')).declaration.multiplicity.effective =
      (a.decode.at c').declaration.multiplicity.effective
    rw [← hloc]; rfl
  · exact hroot
  · funext c'
    have hloc := listAt_entries_decode a ((occToDecode a).symm c')
    rw [(occToDecode a).apply_symm_apply] at hloc
    change (listAt a.entries ((occToDecode a).symm c')).declaration.group =
      (a.decode.at c').declaration.group
    rw [← hloc]; rfl

-- [proof->req~clafer-compile-group-data~1]
@[simp] theorem group_preserved (a : BendResolvedSyntax.AST) (c : Occ a) :
    (rowAt a c).group = (listAt a.entries c).declaration.group := rfl

-- [proof->req~clafer-compile-group-data~1]
theorem group_bounds_valid {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode) (c : Occ a) :
    ValidRange (rowAt a c).group.effective.range := by
  have hw : a.decode.WellFormed := (BendInputValidity.native_exact a).mp ⟨valid⟩
  have hloc := listAt_entries_decode a c
  have hmem : (a.decode.at (occToDecode a c)) ∈ a.decode.entries := List.getElem_mem _
  have hvb := (hw.valid_bounds _ hmem).2
  rw [← hloc] at hvb
  exact hvb

-- [proof->req~clafer-compile-structure~1]
theorem shape_preserved {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (valid : BendInputValidity.WellFormed a.decode) (c : Occ a) :
    ((familyCode a rootFallback).recipe c).decode =
      (a.decode.at (occToDecode a c)).shape := by
  have hw : a.decode.WellFormed := (BendInputValidity.native_exact a).mp ⟨valid⟩
  have hloc := listAt_entries_decode a c
  have hp_known : ∀ id, (a.decode.at (occToDecode a c)).parent = some id → a.decode.Known id :=
    hw.parent_exists _ (List.getElem_mem _)
  have hp_eq : (listAt a.entries c).parent = (a.decode.at (occToDecode a c)).parent := by
    rw [← hloc]; rfl
  have hres := resolveOption_decode a (a.decode.at (occToDecode a c)).parent hp_known
  have hisSome : (resolveOption a (listAt a.entries c).parent).isSome =
      (a.decode.at (occToDecode a c)).parent.isSome := by
    rw [hp_eq]
    have h1 : ((resolveOption a (a.decode.at (occToDecode a c)).parent).map (occToDecode a)).isSome =
        (resolveOption a (a.decode.at (occToDecode a c)).parent).isSome := Option.isSome_map
    rw [← h1, hres]
    have hids := Clafer.Compile.resolveOption_ids
      (a := a.decode) (a.decode.at (occToDecode a c)).parent hp_known
    have h2 := congrArg Option.isSome hids
    rw [Option.isSome_map] at h2
    exact h2
  rw [BendMCSFamilies.Code.recipe_exact]
  simp only [MCS.Family.shape, BendMCSFamilies.Code.decode, familyCode, rowAt,
    reference_kind, hisSome, Clafer.Located.shape]
  rw [← hloc]
  rfl

-- [impl->req~clafer-compile-group-data~1]
structure DirectChild (a : BendResolvedSyntax.AST) (rootFallback p : Occ a) where
  child : Occ a
  parent_eq : ((familyCode a rootFallback).rows child).parent = some p

-- [impl->req~clafer-compile-group-data~1]
def directChildHead {a : BendResolvedSyntax.AST} {rootFallback p : Occ a}
    (dc : DirectChild a rootFallback p) :
    MapId (familyCode a rootFallback) :=
  have hp : ((familyCode a rootFallback).recipe dc.child).parent = true := by
    change ((familyCode a rootFallback).rows dc.child).parent.isSome = true
    rw [dc.parent_eq]
    rfl
  .ordinary dc.child ⟨.head (enable _ hp)⟩

@[simp] theorem directChildHead_owner {a : BendResolvedSyntax.AST} {rootFallback p : Occ a}
    (dc : DirectChild a rootFallback p) :
    BendMCSFamilies.owner (directChildHead dc) = dc.child := rfl

@[simp] theorem directChildHead_source {a : BendResolvedSyntax.AST} {rootFallback p : Occ a}
    (dc : DirectChild a rootFallback p) :
    (rolesCode a rootFallback).source (directChildHead dc) = p := by
  change ((familyCode a rootFallback).rows dc.child).parent.getD dc.child = p
  rw [dc.parent_eq]
  rfl

@[simp] theorem directChildHead_target {a : BendResolvedSyntax.AST} {rootFallback p : Occ a}
    (dc : DirectChild a rootFallback p) :
    (rolesCode a rootFallback).target (directChildHead dc) = dc.child := rfl

-- [proof->req~clafer-compile-group-data~1]
theorem directChildHead_injective (a : BendResolvedSyntax.AST) (rootFallback p : Occ a) :
    Function.Injective (@directChildHead a rootFallback p) := by
  intro d1 d2 h
  have hown := congrArg BendMCSFamilies.owner h
  cases d1
  cases d2
  cases hown
  rfl

theorem reindexFamily_wellFormed {C₁ C₂ : Type} (e : C₁ ≃ C₂) (f : MCS.Family C₁)
    (hw : (reindexFamily e f).WellFormed) : f.WellFormed := by
  let g := reindexFamily e f
  have hparent : ∀ c p, f.parent c = some p ↔ g.parent (e c) = some (e p) := by
    intro c p
    change f.parent c = some p ↔ (f.parent (e.symm (e c))).map e = some (e p)
    rw [e.symm_apply_apply]
    constructor
    · intro h; simp [h]
    · intro h
      rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
      cases e.injective heq
      exact hq
  have hsuper : ∀ c s, f.super c = some s ↔ g.super (e c) = some (e s) := by
    intro c s
    change f.super c = some s ↔ (f.super (e.symm (e c))).map e = some (e s)
    rw [e.symm_apply_apply]
    constructor
    · intro h; simp [h]
    · intro h
      rcases Option.map_eq_some_iff.mp h with ⟨q, hq, heq⟩
      cases e.injective heq
      exact hq
  have hparent_none : ∀ c, f.parent c = none ↔ g.parent (e c) = none := by
    intro c
    change f.parent c = none ↔ (f.parent (e.symm (e c))).map e = none
    rw [e.symm_apply_apply]
    simp
  have hsuper_none : ∀ c, f.super c = none ↔ g.super (e c) = none := by
    intro c
    change f.super c = none ↔ (f.super (e.symm (e c))).map e = none
    rw [e.symm_apply_apply]
    simp
  have href_basic : ∀ c, f.reference c = .basic ↔ g.reference (e c) = .basic := by
    intro c
    change f.reference c = .basic ↔ mapReferenceTo e (f.reference (e.symm (e c))) = .basic
    rw [e.symm_apply_apply]
    cases f.reference c <;> simp [mapReferenceTo]
  have href_kind : ∀ c, (g.reference (e c)).kind = (f.reference c).kind := by
    intro c
    change (mapReferenceTo e (f.reference (e.symm (e c)))).kind = (f.reference c).kind
    rw [e.symm_apply_apply]
    cases f.reference c <;> rfl
  refine
    { root_origin := fun c => by
        have h := hw.root_origin (e c)
        change f.origin (e.symm (e c)) = .syntheticRoot ↔ e c = e f.root at h
        rw [e.symm_apply_apply] at h
        exact h.trans e.apply_eq_iff_eq
      root_shape := by
        have h := hw.root_shape
        refine ⟨(hparent_none f.root).mpr h.1, (href_basic f.root).mpr h.2.1,
          (hsuper_none f.root).mpr h.2.2.1, ?_⟩
        have ha : g.isAbstract (e f.root) = false := h.2.2.2
        change f.isAbstract (e.symm (e f.root)) = false at ha
        simpa using ha
      primitive_shape := fun c d hd => by
        have hd' : g.origin (e c) = .primitive d := by
          change f.origin (e.symm (e c)) = .primitive d
          simpa using hd
        have h := hw.primitive_shape (e c) d hd'
        exact ⟨(hparent c f.root).mpr h.1, (href_basic c).mpr h.2.1,
          (hsuper_none c).mpr h.2.2⟩
      unique_primitive := fun c c' d hc hc' => by
        apply e.injective
        apply hw.unique_primitive (e c) (e c') d
        · change f.origin (e.symm (e c)) = .primitive d; simpa using hc
        · change f.origin (e.symm (e c')) = .primitive d; simpa using hc'
      parentless_abstract := fun c hp hne => by
        have ha := hw.parentless_abstract (e c) ((hparent_none c).mp hp)
          (fun he => hne (e.injective he))
        change f.isAbstract (e.symm (e c)) = true at ha
        simpa using ha
      nested_abstract := fun c p hp hc => by
        have hc' : g.isAbstract (e c) = true := by
          change f.isAbstract (e.symm (e c)) = true; simpa using hc
        have ha := hw.nested_abstract (e c) (e p) ((hparent c p).mp hp) hc'
        change f.isAbstract (e.symm (e p)) = true at ha
        simpa using ha
      inheritance_kind := fun c s hs => by
        have hk := hw.inheritance_kind (e c) (e s) ((hsuper c s).mp hs)
        rw [href_kind c, href_kind s] at hk
        exact hk
      inheritance_parent := fun c s hs hsp => by
        have hp' := hw.inheritance_parent (e c) (e s) ((hsuper c s).mp hs)
          (fun hnone => hsp ((hparent_none s).mpr hnone))
        change (f.parent (e.symm (e c))).map e = (f.parent (e.symm (e s))).map e at hp'
        rw [e.symm_apply_apply, e.symm_apply_apply] at hp'
        exact Option.map_injective e.injective hp'
      parent_rank := by
        obtain ⟨rk, hrk⟩ := hw.parent_rank
        exact ⟨fun c => rk (e c), fun c p hp => hrk (e c) (e p) ((hparent c p).mp hp)⟩
      super_rank := by
        obtain ⟨rk, hrk⟩ := hw.super_rank
        exact ⟨fun c => rk (e c), fun c s hs => hrk (e c) (e s) ((hsuper c s).mp hs)⟩
      valid_bounds := fun c => by
        have hv := hw.valid_bounds (e c)
        change ValidRange (f.multiplicity (e.symm (e c))) at hv
        simpa using hv }

-- [proof->req~clafer-compile-contract~1]
theorem family_wellFormed_nonempty {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (inp : Input a) :
    Nonempty (BendMCSFamilies.WellFormed (familyCode a rootFallback)) := by
  rw [BendMCSFamilies.wellFormed_exact]
  apply reindexFamily_wellFormed (occToDecode a)
  rw [familyCode_decode_eq rootFallback (decodeInput inp)]
  exact Clafer.Compile.family_wellFormed (decodeInput inp)

/-! ## Canonical labels, complete `Naming` discipline & identity/sharing laws (`Labels.bend`) -/

def ordinaryMapName (a : BendResolvedSyntax.AST) (c : Occ a) :
    Clafer.Roles.MapRole → Name
  | .head => (listAt a.entries c).declaration.name
  | .parent => FormalCD.BendName.encode "parent"
  | .dereference => FormalCD.BendName.encode "dref"
  | .target =>
      FormalCD.BendName.encode
        (FormalCD.BendName.decode (listAt a.entries c).declaration.name ++ "*")

def mapNameAt (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :
    MapId (familyCode a rootFallback) → Name
  | .ordinary c m => ordinaryMapName a c (mapRole m.slot)
  | .inclusion _ _ => FormalCD.BendName.encode "isA"

-- [impl->req~clafer-compile-structure~1]
def labelsCode (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :
    BendMCSLabels.Labels (familyCode a rootFallback) (Occ a) DeclId
      (MapId (familyCode a rootFallback)) where
  class_referent := sourceId a
  map_referent := id
  class_name c := (listAt a.entries c).declaration.name
  map_name := mapNameAt a rootFallback

def labelsLive (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :
    (labelsCode a rootFallback).Live :=
  (labelsCode a rootFallback).live

-- [proof->req~clafer-compile-contract~1]
-- [proof->req~clafer-compile-structure~1]
-- [proof->req~clafer-mcs-disciplines~1]
theorem naming {a : BendResolvedSyntax.AST} (rootFallback : Occ a) (inp : Input a) :
    BendMCSLabels.Naming (rolesCode a rootFallback) (labelsCode a rootFallback) where
  head_name _ := rfl
  ordinary_name c :=
    { head := fun m hr => by
        dsimp only [BendMCSLabels.OrdinaryAt, labelsCode, mapNameAt]
        rw [hr]
        rfl
      parent := fun m hr => by
        dsimp only [BendMCSLabels.OrdinaryAt, labelsCode, mapNameAt]
        rw [hr]
        simp [ordinaryMapName, BendMCSLabels.expected]
      dereference := fun m hr => by
        dsimp only [BendMCSLabels.OrdinaryAt, labelsCode, mapNameAt]
        rw [hr]
        simp [ordinaryMapName, BendMCSLabels.expected]
      target := fun m hr => by
        dsimp only [BendMCSLabels.OrdinaryAt, labelsCode, mapNameAt]
        rw [hr]
        simp [ordinaryMapName, BendMCSLabels.expected,
          BendMCSLabels.headName, rolesCode, BendMCSFamilies.canonical,
          BendMCSFamilies.Roles.head] }
  inclusion_name _ _ := by
    simp [labelsCode, mapNameAt]
  sing_iff c := by
    have hw : a.decode.WellFormed := (BendInputValidity.native_exact a).mp ⟨inp.astValid⟩
    constructor
    · exact inp.rootName c
    · intro hn
      change FormalCD.BendName.decode (listAt a.entries c).declaration.name = "Sing" at hn
      change (listAt a.entries c).declaration.origin = .syntheticRoot
      cases ho : (listAt a.entries c).declaration.origin with
      | syntheticRoot => rfl
      | primitive d =>
        have hloc := listAt_entries_decode a c
        have hmem : (a.decode.at (occToDecode a c)) ∈ a.decode.entries := List.getElem_mem _
        have ho' : (a.decode.at (occToDecode a c)).declaration.origin = .primitive d := by
          rw [← hloc]; exact ho
        have hp := (hw.primitive_shape _ hmem d ho').2.2.2
        rw [← hloc] at hp
        change FormalCD.BendName.decode (listAt a.entries c).declaration.name = d.name at hp
        have hbad : d.name = "Sing" := hp.symm.trans hn
        cases d <;> simp [PrimitiveDomain.name] at hbad
      | user =>
        exact (inp.userNames c ho ⟨.sing, ⟨hn⟩⟩).elim
  primitive_iff c d := by
    have hw : a.decode.WellFormed := (BendInputValidity.native_exact a).mp ⟨inp.astValid⟩
    have hloc := listAt_entries_decode a c
    have hmem : (a.decode.at (occToDecode a c)) ∈ a.decode.entries := List.getElem_mem _
    constructor
    · intro ho
      have ho' : (a.decode.at (occToDecode a c)).declaration.origin = .primitive d := by
        rw [← hloc]; exact ho
      have hp := (hw.primitive_shape _ hmem d ho').2.2.2
      rw [← hloc] at hp
      exact hp
    · intro hn
      change FormalCD.BendName.decode (listAt a.entries c).declaration.name = d.name at hn
      change (listAt a.entries c).declaration.origin = .primitive d
      cases ho : (listAt a.entries c).declaration.origin with
      | syntheticRoot =>
        have hr := inp.rootName c ho
        have hbad : d.name = "Sing" := hn.symm.trans hr
        cases d <;> simp [PrimitiveDomain.name] at hbad
      | primitive e =>
        have ho' : (a.decode.at (occToDecode a c)).declaration.origin = .primitive e := by
          rw [← hloc]; exact ho
        have hp := (hw.primitive_shape _ hmem e ho').2.2.2
        rw [← hloc] at hp
        change FormalCD.BendName.decode (listAt a.entries c).declaration.name = e.name at hp
        have hed : e.name = d.name := hp.symm.trans hn
        have heq : e = d := by
          cases e <;> cases d <;> simp_all [PrimitiveDomain.name]
        exact congrArg Origin.primitive heq
      | user =>
        exact (inp.userNames c ho ⟨.primitive d, ⟨hn⟩⟩).elim

-- [proof->req~clafer-compile-structure~1]
theorem naming_decoded {a : BendResolvedSyntax.AST} (rootFallback : Occ a) (inp : Input a) :
    (BendMCSLabels.decode (labelsCode a rootFallback)).WellFormed
      (rolesCode a rootFallback).decode :=
  (BendMCSLabels.naming_exact (rolesCode a rootFallback) (labelsCode a rootFallback)).mp
    ⟨naming rootFallback inp⟩

-- [proof->req~clafer-compile-structure~1]
theorem heads_injective (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :
    Function.Injective (rolesCode a rootFallback).head :=
  fun _ _ h => h

def heads_surjective (a : BendResolvedSyntax.AST) (rootFallback : Occ a) (v : Occ a) :
    {c : Occ a // v = (rolesCode a rootFallback).head c} :=
  ⟨v, rfl⟩

-- [proof->req~clafer-compile-structure~1]
theorem fresh_heads (a : BendResolvedSyntax.AST) (rootFallback : Occ a) {c d : Occ a}
    (hne : c ≠ d) :
    (rolesCode a rootFallback).head c ≠ (rolesCode a rootFallback).head d :=
  fun h => hne (heads_injective a rootFallback h)

-- [proof->req~clafer-compile-structure~1]
theorem fresh_maps (a : BendResolvedSyntax.AST) (rootFallback : Occ a) {c d : Occ a}
    (hne : c ≠ d)
    (m : MapBox (familyCode a rootFallback) c)
    (n : MapBox (familyCode a rootFallback) d) :
    (MapId.ordinary c m : MapId (familyCode a rootFallback)) ≠ MapId.ordinary d n :=
  fun h => hne (BendMCSFamilies.owner_unique h)

-- [proof->req~clafer-compile-structure~1]
@[simp] theorem names_preserved (a : BendResolvedSyntax.AST) (rootFallback : Occ a) (c : Occ a) :
    (labelsCode a rootFallback).class_name ((rolesCode a rootFallback).head c) =
      (listAt a.entries c).declaration.name := rfl

-- [proof->req~clafer-compile-structure~1]
@[simp] theorem referents_preserved (a : BendResolvedSyntax.AST) (rootFallback : Occ a) (c : Occ a) :
    (labelsCode a rootFallback).class_referent ((rolesCode a rootFallback).head c) =
      sourceId a c := rfl

-- [proof->req~clafer-compile-structure~1]
theorem shared_target {a : BendResolvedSyntax.AST} (rootFallback : Occ a)
    (valid : BendInputValidity.WellFormed a.decode)
    {c d t : Occ a}
    (hc : (listAt a.entries c).declaration.reference.target = some (sourceId a t))
    (hd : (listAt a.entries d).declaration.reference.target = some (sourceId a t))
    (sc : ClassBox (familyCode a rootFallback) c)
    (sd : ClassBox (familyCode a rootFallback) d)
    (rc : classRole sc.slot = .target)
    (rd : classRole sd.slot = .target) :
    (rolesCode a rootFallback).vertex c sc = (rolesCode a rootFallback).vertex d sd := by
  obtain ⟨coj⟩ := BendMCSFamilies.canonical_cojoining (familyCode a rootFallback)
  have hw : a.decode.WellFormed := (BendInputValidity.native_exact a).mp ⟨valid⟩
  have hnodup : (a.entries.map (fun x => x.declaration.id)).Nodup := by
    have hmap : a.entries.map (fun x => x.declaration.id) =
        a.decode.entries.map (fun x => x.declaration.id) := by
      rw [← a.entries_exact, List.map_map]
      rfl
    rw [hmap]
    exact hw.unique_ids
  have htarget_eq : ∀ u : Occ a,
      (listAt a.entries u).declaration.reference.target = some (sourceId a t) →
      ((familyCode a rootFallback).rows u).reference.target = some t := by
    intro u hu
    change (reference a u (listAt a.entries u).declaration.reference).target = some t
    cases hr : (listAt a.entries u).declaration.reference with
    | basic =>
      rw [hr] at hu
      cases hu
    | set id =>
      rw [hr] at hu
      have hid : id = sourceId a t := Option.some.inj hu
      subst hid
      have hfind := findOption_at a.entries hnodup t
      change some (findOr a.entries (listAt a.entries t).declaration.id u) = some t
      unfold findOr
      rw [hfind]
      rfl
    | bag id =>
      rw [hr] at hu
      have hid : id = sourceId a t := Option.some.inj hu
      subst hid
      have hfind := findOption_at a.entries hnodup t
      change some (findOr a.entries (listAt a.entries t).declaration.id u) = some t
      unfold findOr
      rw [hfind]
      rfl
  exact (coj.target c t (htarget_eq c hc) sc rc).trans
    (coj.target d t (htarget_eq d hd) sd rd).symm

end Clafer.BendCompileStructure
