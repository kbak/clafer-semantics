module

public import Clafer.Constraints.Support
public import Clafer.BendResolvedSyntax
public import DPGraph.BendMorphism

/-!
# Resolved constraint support correspondence

SoSyM §6.2.2/Figure 22 and D.2–D.3.2. Finite copyable class-occurrence and
map-reference tables carry support graphs, declaration-checked map roles,
explicit inheritance widening paths, and constraint-boundary occurrence
mappings. Repeated resolved IDs, repeated map references, isolated vertices,
and zero-arrow supports retain their distinct occurrence positions.
-/

@[expose] public noncomputable section
universe u v

namespace Clafer.BendConstraintSupport
open CategoryTheory DPGraph DPGraph.BendMorphism DPGraph.BendPredicateSignature

/-- Copyable finite dependent tables modeling `Support.AllD` (`Unit` / `PairD`). -/
inductive AllD {α : Type u} (P : α → Type v) : List α → Type (max u v) where
  | nil : AllD P []
  | cons {x : α} {xs : List α} (head : P x) (tail : AllD P xs) : AllD P (x :: xs)

noncomputable def listAt {α : Type u} : (xs : List α) → Index xs.length → α
  | x :: _, .zero => x
  | _ :: xs, .next i => listAt xs i

noncomputable def allDAt {α : Type u} {P : α → Type v} :
    {xs : List α} → (i : Index xs.length) → AllD P xs → P (listAt xs i)
  | _ :: _, .zero, .cons head _ => head
  | _ :: _, .next j, .cons _ tail => allDAt j tail

noncomputable def allDOfFn {α : Type u} {P : α → Type v} :
    (xs : List α) → (∀ i : Index xs.length, P (listAt xs i)) → AllD P xs
  | [], _ => .nil
  | _ :: xs, f => .cons (f .zero) (allDOfFn xs (fun j => f (.next j)))

theorem allDOfFn_allDAt {α : Type u} {P : α → Type v} :
    {xs : List α} → (h : AllD P xs) → allDOfFn xs (fun i => allDAt i h) = h
  | [], .nil => rfl
  | _ :: _, .cons head tail => congrArg (AllD.cons head) (allDOfFn_allDAt tail)

theorem allDAt_allDOfFn {α : Type u} {P : α → Type v} :
    (xs : List α) → (f : ∀ i : Index xs.length, P (listAt xs i)) →
      (i : Index xs.length) → allDAt i (allDOfFn xs f) = f i
  | _ :: _, _, .zero => rfl
  | _ :: xs, f, .next j => allDAt_allDOfFn xs (fun k => f (.next k)) j

def allDEquiv {α : Type u} (P : α → Type v) (xs : List α) :
    AllD P xs ≃ (∀ i : Index xs.length, P (listAt xs i)) where
  toFun h i := allDAt i h
  invFun := allDOfFn xs
  left_inv := allDOfFn_allDAt
  right_inv f := funext (allDAt_allDOfFn xs f)

noncomputable def indexToFin : {n : Nat} → Index n → Fin n
  | _ + 1, .zero => ⟨0, Nat.zero_lt_succ _⟩
  | _ + 1, .next i => (indexToFin i).succ

noncomputable def indexOfFin : {n : Nat} → Fin n → Index n
  | 0, i => i.elim0
  | _ + 1, ⟨0, _⟩ => .zero
  | _ + 1, ⟨k + 1, hk⟩ => .next (indexOfFin ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

@[simp] theorem indexOfFin_toFin : {n : Nat} → (i : Index n) → indexOfFin (indexToFin i) = i
  | _ + 1, .zero => rfl
  | _ + 1, .next i => congrArg Index.next (indexOfFin_toFin i)

@[simp] theorem indexToFin_ofFin : {n : Nat} → (i : Fin n) → indexToFin (indexOfFin i) = i
  | 0, i => i.elim0
  | _ + 1, ⟨0, _⟩ => rfl
  | _ + 1, ⟨k + 1, hk⟩ => by
      apply Fin.ext
      exact congrArg (· + 1) (congrArg Fin.val (indexToFin_ofFin ⟨k, Nat.lt_of_succ_lt_succ hk⟩))

def finEquiv (n : Nat) : Index n ≃ Fin n :=
  ⟨indexToFin, indexOfFin, indexOfFin_toFin, indexToFin_ofFin⟩

theorem indexToFin_injective {n : Nat} : Function.Injective (@indexToFin n) :=
  (finEquiv n).injective

def indexValue {n : Nat} (i : Index n) : Nat := (indexToFin i).val

def indexCast {m n : Nat} (h : m = n) (i : Index m) : Index n :=
  indexOfFin ((indexToFin i).cast h)

@[simp] theorem indexToFin_indexCast {m n : Nat} (h : m = n) (i : Index m) :
    indexToFin (indexCast h i) = (indexToFin i).cast h :=
  indexToFin_ofFin _

@[simp] theorem indexCast_rfl {n : Nat} (i : Index n) : indexCast rfl i = i :=
  indexOfFin_toFin i

theorem listAt_eq_getElem {α : Type u} :
    (xs : List α) → (i : Index xs.length) →
      listAt xs i = xs[indexToFin i]
  | _ :: _, .zero => rfl
  | _ :: xs, .next i => listAt_eq_getElem xs i

@[simp] theorem listAt_indexOfFin {α : Type u} (xs : List α) (i : Fin xs.length) :
    listAt xs (indexOfFin i) = xs[i] := by
  rw [listAt_eq_getElem]
  simp

abbrev MapKind := Clafer.Constraints.MapKind

structure MapRef (n : Nat) where
  owner : DeclId
  kind : MapKind
  source : Index n
  target : Index n
  name : FormalCD.BendName.Name

namespace MapRef

def cast {m n : Nat} (h : m = n) (r : MapRef m) : MapRef n where
  owner := r.owner
  kind := r.kind
  source := indexCast h r.source
  target := indexCast h r.target
  name := r.name

@[simp] theorem cast_rfl {n : Nat} (r : MapRef n) : r.cast rfl = r := by
  cases r
  simp [cast]

def decode {n : Nat} (r : MapRef n) : Clafer.Constraints.MapRef n where
  owner := r.owner
  kind := r.kind
  source := indexToFin r.source
  target := indexToFin r.target
  name := FormalCD.BendName.decode r.name

def encode {n : Nat} (r : Clafer.Constraints.MapRef n) : MapRef n where
  owner := r.owner
  kind := r.kind
  source := indexOfFin r.source
  target := indexOfFin r.target
  name := FormalCD.BendName.encode r.name

@[simp] theorem decode_encode {n : Nat} (r : Clafer.Constraints.MapRef n) :
    decode (encode r) = r := by
  cases r
  simp [decode, encode]

@[simp] theorem encode_decode {n : Nat} (r : MapRef n) :
    encode (decode r) = r := by
  cases r
  simp [decode, encode]

def equiv (n : Nat) : MapRef n ≃ Clafer.Constraints.MapRef n :=
  ⟨decode, encode, encode_decode, decode_encode⟩

end MapRef

-- [impl->req~clafer-integer-extraction~1]
structure ClassNode where
  id : DeclId
  integer : Bool
  deriving DecidableEq

-- [impl->req~clafer-core-support~1]
structure Support where
  classes : List ClassNode
  maps : List (MapRef classes.length)
  context : Index classes.length

namespace Support

abbrev classCount (s : Support) : Nat := s.classes.length
abbrev mapCount (s : Support) : Nat := s.maps.length

abbrev Vertex (s : Support) := Index s.classCount
abbrev Edge (s : Support) := Index s.mapCount

def vertexEquiv (s : Support) : s.Vertex ≃ Fin s.classCount := finEquiv s.classCount
def edgeEquiv (s : Support) : s.Edge ≃ Fin s.mapCount := finEquiv s.mapCount

def nodeAt (s : Support) (v : s.Vertex) : ClassNode := listAt s.classes v
def classId (s : Support) (v : s.Vertex) : DeclId := (s.nodeAt v).id
def isInteger (s : Support) (v : s.Vertex) : Bool := (s.nodeAt v).integer

def mapRef (s : Support) (e : s.Edge) : MapRef s.classCount := listAt s.maps e
def mapOwner (s : Support) (e : s.Edge) : DeclId := (s.mapRef e).owner
def mapKind (s : Support) (e : s.Edge) : MapKind := (s.mapRef e).kind
def mapSource (s : Support) (e : s.Edge) : s.Vertex := (s.mapRef e).source
def mapTarget (s : Support) (e : s.Edge) : s.Vertex := (s.mapRef e).target
def mapName (s : Support) (e : s.Edge) : FormalCD.BendName.Name := (s.mapRef e).name

@[reducible] def graph (s : Support) : Graph where
  Vertex := s.Vertex
  Edge := s.Edge
  source := s.mapSource
  target := s.mapTarget

-- [proof->req~clafer-core-support~1]
def shapeRealization (s : Support) : (Code.id s.graph).Realization where
  vertex x := ⟨x, rfl⟩
  edge e := ⟨e, rfl, rfl, rfl⟩

structure Arrow (s : Support) (x y : s.Vertex) where
  edge : s.Edge
  source_eq : s.mapSource edge = x
  target_eq : s.mapTarget edge = y

def arrow (s : Support) (e : s.Edge) : s.Arrow (s.mapSource e) (s.mapTarget e) :=
  ⟨e, rfl, rfl⟩

-- [proof->req~clafer-core-support~1]
theorem incidence (s : Support) {x y : s.Vertex} (a : s.Arrow x y) :
    s.mapSource a.edge = x ∧ s.mapTarget a.edge = y :=
  ⟨a.source_eq, a.target_eq⟩

def decode (s : Support) : Clafer.Constraints.Support where
  classCount := s.classCount
  mapCount := s.mapCount
  classId v := s.classId (indexOfFin v)
  mapRef e := (s.mapRef (indexOfFin e)).decode
  context := indexToFin s.context
  integer v := s.isInteger (indexOfFin v)

def encode (s : Clafer.Constraints.Support) : Support :=
  let classes := List.ofFn (fun v : Fin s.classCount => ClassNode.mk (s.classId v) (s.integer v))
  have hlen : s.classCount = classes.length := List.length_ofFn.symm
  { classes := classes
    maps := List.ofFn (fun e : Fin s.mapCount => (MapRef.encode (s.mapRef e)).cast hlen)
    context := indexOfFin (s.context.cast hlen) }

private theorem map_cast_rfl {n : Nat} : (ms : List (MapRef n)) → ms.map (MapRef.cast rfl) = ms
  | [] => rfl
  | r :: rs => by rw [List.map_cons, MapRef.cast_rfl, map_cast_rfl rs]

theorem ext' {s₁ s₂ : Support}
    (hcs : s₁.classes = s₂.classes)
    (hms : s₁.maps.map (MapRef.cast (congrArg List.length hcs)) = s₂.maps)
    (hctx : indexCast (congrArg List.length hcs) s₁.context = s₂.context) :
    s₁ = s₂ := by
  rcases s₁ with ⟨cs₁, ms₁, ctx₁⟩
  rcases s₂ with ⟨cs₂, ms₂, ctx₂⟩
  dsimp at hcs hms hctx
  subst hcs
  have hms' : ms₁ = ms₂ := (map_cast_rfl ms₁).symm.trans hms
  have hctx' : ctx₁ = ctx₂ := (indexCast_rfl ctx₁).symm.trans hctx
  subst hms' hctx'
  rfl

private theorem constraintsSupport_ext {s₁ s₂ : Clafer.Constraints.Support}
    (hc : s₁.classCount = s₂.classCount)
    (hm : s₁.mapCount = s₂.mapCount)
    (hid : ∀ v : Fin s₁.classCount, s₁.classId v = s₂.classId (v.cast hc))
    (href : ∀ e : Fin s₁.mapCount,
      (s₁.mapRef e).owner = (s₂.mapRef (e.cast hm)).owner ∧
      (s₁.mapRef e).kind = (s₂.mapRef (e.cast hm)).kind ∧
      (s₁.mapRef e).source.cast hc = (s₂.mapRef (e.cast hm)).source ∧
      (s₁.mapRef e).target.cast hc = (s₂.mapRef (e.cast hm)).target ∧
      (s₁.mapRef e).name = (s₂.mapRef (e.cast hm)).name)
    (hctx : s₁.context.cast hc = s₂.context)
    (hint : ∀ v : Fin s₁.classCount, s₁.integer v = s₂.integer (v.cast hc)) :
    s₁ = s₂ := by
  cases s₁ with
  | mk cc₁ mc₁ cid₁ mref₁ ctx₁ int₁ =>
    cases s₂ with
    | mk cc₂ mc₂ cid₂ mref₂ ctx₂ int₂ =>
      dsimp at hc hm hid href hctx hint
      subst hc
      subst hm
      have hcid : cid₁ = cid₂ := funext hid
      have hmref : mref₁ = mref₂ := by
        funext e
        obtain ⟨ho, hk, hs, ht, hn⟩ := href e
        rcases hr₁ : mref₁ e with ⟨o₁, k₁, s₁', t₁', n₁⟩
        rcases hr₂ : mref₂ e with ⟨o₂, k₂, s₂', t₂', n₂⟩
        simp only [hr₁, hr₂, Fin.cast_refl, id_eq] at ho hk hs ht hn
        subst ho hk hs ht hn
        rfl
      have hctx' : ctx₁ = ctx₂ := hctx
      have hint' : int₁ = int₂ := funext hint
      subst hcid hmref hctx' hint'
      rfl

-- [proof->req~clafer-core-support~1]
@[simp] theorem encode_decode (s : Support) : encode (decode s) = s := by
  have hcs : (encode (decode s)).classes = s.classes := by
    apply List.ext_getElem (by simp [encode, decode])
    intro i hi₁ hi₂
    dsimp [encode, decode, classId, isInteger, nodeAt]
    erw [List.getElem_ofFn]
    have hfin : (⟨i, by simpa [encode, decode] using hi₁⟩ : Fin s.classes.length) = ⟨i, hi₂⟩ := rfl
    rw [hfin, listAt_indexOfFin]
    change ClassNode.mk s.classes[i].id s.classes[i].integer = s.classes[i]
    cases s.classes[i]
    rfl
  apply ext' hcs
  · apply List.ext_getElem (by simp [encode, decode])
    intro i hi₁ hi₂
    rw [List.getElem_map]
    dsimp [encode, decode, mapRef]
    erw [List.getElem_ofFn]
    have hfin : (⟨i, by simpa [encode, decode] using hi₁⟩ : Fin s.maps.length) = ⟨i, hi₂⟩ := rfl
    rw [hfin, listAt_indexOfFin]
    change MapRef.cast _ (MapRef.cast _ (MapRef.encode s.maps[i].decode)) = s.maps[i]
    rcases s.maps[i] with ⟨o, k, src, dst, nm⟩
    dsimp [MapRef.decode, MapRef.encode, MapRef.cast, indexCast]
    congr 1
    · apply indexToFin_injective; apply Fin.ext; rw [indexToFin_ofFin, indexToFin_ofFin, indexToFin_ofFin]; rfl
    · apply indexToFin_injective; apply Fin.ext; rw [indexToFin_ofFin, indexToFin_ofFin, indexToFin_ofFin]; rfl
    · simp
  · apply indexToFin_injective
    apply Fin.ext
    dsimp [encode, decode, indexCast]
    rw [indexToFin_ofFin, indexToFin_ofFin]
    rfl

-- [proof->req~clafer-core-support~1]
@[simp] theorem decode_encode (s : Clafer.Constraints.Support) : decode (encode s) = s := by
  apply constraintsSupport_ext (by dsimp [decode, encode]; exact List.length_ofFn)
    (by dsimp [decode, encode]; exact List.length_ofFn)
  · intro v
    dsimp [decode, encode, classId, nodeAt]
    erw [listAt_indexOfFin, List.getElem_ofFn]
    rfl
  · intro e
    dsimp [decode, encode, mapRef, MapRef.decode, MapRef.encode, MapRef.cast]
    erw [listAt_indexOfFin, List.getElem_ofFn]
    have hm_eq : (encode s).decode.mapCount = s.mapCount := by
      dsimp [decode, encode]; exact List.length_ofFn
    have he : (⟨e.val, (e.cast hm_eq).isLt⟩ : Fin s.mapCount) = e.cast hm_eq := rfl
    rw [he]
    refine ⟨rfl, rfl, ?_, ?_, FormalCD.BendName.decode_encode _⟩
    · apply Fin.ext; dsimp [indexCast]; rw [indexToFin_ofFin, indexToFin_ofFin]; rfl
    · apply Fin.ext; dsimp [indexCast]; rw [indexToFin_ofFin, indexToFin_ofFin]; rfl
  · ext
    dsimp [decode, encode]
    rw [indexToFin_ofFin]
    rfl
  · intro v
    dsimp [decode, encode, isInteger, nodeAt]
    erw [listAt_indexOfFin, List.getElem_ofFn]
    rfl

-- [proof->req~clafer-core-support~1]
def equiv : Support ≃ Clafer.Constraints.Support :=
  ⟨decode, encode, encode_decode, decode_encode⟩

@[simp] theorem decode_classId (s : Support) (v : s.Vertex) :
    s.decode.classId (indexToFin v) = s.classId v := by
  simp [decode]

theorem classId_indexOfFin (s : Support) (v : Fin s.classCount) :
    s.classId (indexOfFin v) = s.decode.classId v := rfl

@[simp] theorem decode_integer (s : Support) (v : s.Vertex) :
    s.decode.integer (indexToFin v) = s.isInteger v := by
  simp [decode]

@[simp] theorem decode_mapOwner (s : Support) (e : s.Edge) :
    (s.decode.mapRef (indexToFin e)).owner = s.mapOwner e := by
  simp [decode, mapOwner, MapRef.decode]

@[simp] theorem decode_mapKind (s : Support) (e : s.Edge) :
    (s.decode.mapRef (indexToFin e)).kind = s.mapKind e := by
  simp [decode, mapKind, MapRef.decode]

@[simp] theorem decode_mapSource (s : Support) (e : s.Edge) :
    (s.decode.mapRef (indexToFin e)).source = indexToFin (s.mapSource e) := by
  simp [decode, mapSource, MapRef.decode]

@[simp] theorem decode_mapTarget (s : Support) (e : s.Edge) :
    (s.decode.mapRef (indexToFin e)).target = indexToFin (s.mapTarget e) := by
  simp [decode, mapTarget, MapRef.decode]

@[simp] theorem decode_mapName (s : Support) (e : s.Edge) :
    (s.decode.mapRef (indexToFin e)).name = FormalCD.BendName.decode (s.mapName e) := by
  simp [decode, mapName, MapRef.decode]

-- [proof->req~clafer-core-support~1]
def arrowEquiv (s : Support) (x y : s.Vertex) :
    s.Arrow x y ≃ s.decode.Arrow (indexToFin x) (indexToFin y) where
  toFun a := ⟨indexToFin a.edge,
    by
      change indexToFin (s.mapSource (indexOfFin (indexToFin a.edge))) = indexToFin x
      rw [indexOfFin_toFin, a.source_eq],
    by
      change indexToFin (s.mapTarget (indexOfFin (indexToFin a.edge))) = indexToFin y
      rw [indexOfFin_toFin, a.target_eq]⟩
  invFun a := ⟨indexOfFin a.val,
    indexToFin_injective a.property.1,
    indexToFin_injective a.property.2⟩
  left_inv a := by
    cases a
    dsimp
    congr 1
    exact indexOfFin_toFin _
  right_inv a := by
    apply Subtype.ext
    exact indexToFin_ofFin a.val

def toDecodeGraph (s : Support) : s.graph.carrier ⥤q s.decode.graph where
  obj := indexToFin
  map {a b} e := ⟨indexToFin e.val,
    by
      change indexToFin (s.mapSource (indexOfFin (indexToFin e.val))) = indexToFin a
      rw [indexOfFin_toFin]
      exact congrArg indexToFin e.property.1,
    by
      change indexToFin (s.mapTarget (indexOfFin (indexToFin e.val))) = indexToFin b
      rw [indexOfFin_toFin]
      exact congrArg indexToFin e.property.2⟩

def fromDecodeGraph (s : Support) : s.decode.graph ⥤q s.graph.carrier where
  obj := indexOfFin
  map {a b} e := ⟨indexOfFin e.val,
    indexToFin_injective (by
      change (s.decode.mapRef e.val).source = indexToFin (indexOfFin a)
      rw [indexToFin_ofFin]
      exact e.property.1),
    indexToFin_injective (by
      change (s.decode.mapRef e.val).target = indexToFin (indexOfFin b)
      rw [indexToFin_ofFin]
      exact e.property.2)⟩

private theorem carrier_homOfEq_val (s : Support) {a b a' b' : s.graph.carrier}
    (m : a ⟶ b) (ha : a = a') (hb : b = b') :
    (Quiver.homOfEq m ha hb).val = m.val := by
  cases ha
  cases hb
  rfl

private theorem decodeGraph_homOfEq_val (s : Support) {a b a' b' : s.decode.graph}
    (m : a ⟶ b) (ha : a = a') (hb : b = b') :
    (Quiver.homOfEq m ha hb).val = m.val := by
  cases ha
  cases hb
  rfl

-- [proof->req~clafer-core-support~1]
theorem toDecodeGraph_comp_fromDecodeGraph (s : Support) :
    (s.toDecodeGraph).comp s.fromDecodeGraph = Prefunctor.id _ := by
  apply Prefunctor.ext' (by intro x; exact indexOfFin_toFin x)
  intro a b e
  apply Subtype.ext
  rw [carrier_homOfEq_val]
  exact indexOfFin_toFin e.val

-- [proof->req~clafer-core-support~1]
theorem fromDecodeGraph_comp_toDecodeGraph (s : Support) :
    (s.fromDecodeGraph).comp s.toDecodeGraph = Prefunctor.id _ := by
  apply Prefunctor.ext' (by intro x; exact indexToFin_ofFin x)
  intro a b e
  apply Subtype.ext
  rw [decodeGraph_homOfEq_val]
  exact indexToFin_ofFin e.val

end Support

/-! ## Declaration-checked support resolution -/

abbrev OccAt (a : BendResolvedSyntax.AST) := Index a.entries.length

noncomputable def occEntry (a : BendResolvedSyntax.AST) (i : OccAt a) :
    BendResolvedSyntax.Located :=
  listAt a.entries i

noncomputable def occDecl (a : BendResolvedSyntax.AST) (i : OccAt a) :
    BendResolvedSyntax.Declaration :=
  (occEntry a i).declaration

noncomputable def occId (a : BendResolvedSyntax.AST) (i : OccAt a) : DeclId :=
  (occDecl a i).id

noncomputable def occParent (a : BendResolvedSyntax.AST) (i : OccAt a) : Option DeclId :=
  (occEntry a i).parent

theorem occEntry_eq_lookup (a : BendResolvedSyntax.AST) (i : OccAt a) :
    occEntry a i = a.lookup (indexToFin i) :=
  listAt_eq_getElem a.entries i

theorem occEntry_decode_mem (a : BendResolvedSyntax.AST) (i : OccAt a) :
    (occEntry a i).decode ∈ a.decode.entries := by
  rw [occEntry_eq_lookup, a.lookup_exact]
  exact List.getElem_mem _

theorem exists_occAt_of_mem_decode (a : BendResolvedSyntax.AST)
    {d : Clafer.Located} (hd : d ∈ a.decode.entries) :
    ∃ i : OccAt a, (occEntry a i).decode = d := by
  rw [← a.entries_exact, List.mem_map] at hd
  obtain ⟨l, hl, rfl⟩ := hd
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  refine ⟨indexOfFin ⟨k, hk⟩, ?_⟩
  simp [occEntry, listAt_indexOfFin]

structure KnownAt (a : BendResolvedSyntax.AST) (value : DeclId) where
  atIdx : OccAt a
  id_eq : occId a atIdx = value

-- [proof->req~clafer-core-support~1]
theorem knownAt_exact (a : BendResolvedSyntax.AST) (value : DeclId) :
    Nonempty (KnownAt a value) ↔ a.decode.Known value := by
  constructor
  · rintro ⟨⟨i, hid⟩⟩
    exact ⟨(occEntry a i).decode, occEntry_decode_mem a i, hid⟩
  · rintro ⟨d, hd, hid⟩
    obtain ⟨i, hi⟩ := exists_occAt_of_mem_decode a hd
    refine ⟨⟨i, ?_⟩⟩
    change (occEntry a i).decode.declaration.id = value
    rw [hi]
    exact hid

def KindEndpoints (a : BendResolvedSyntax.AST) (s : Support) (i : OccAt a)
    (r : MapRef s.classCount) : Prop :=
  match r.kind with
  | .head => occParent a i = some (s.classId r.source) ∧ occId a i = s.classId r.target
  | .parent => occId a i = s.classId r.source ∧ occParent a i = some (s.classId r.target)
  | .dereference =>
      occId a i = s.classId r.source ∧
      (occDecl a i).reference.target = some (s.classId r.target)
  | .target =>
      occParent a i = some (s.classId r.source) ∧
      (occDecl a i).reference.target = some (s.classId r.target)
  | .inclusion =>
      occId a i = s.classId r.source ∧
      (occDecl a i).super = some (s.classId r.target)

structure MapRefResolved (a : BendResolvedSyntax.AST) (s : Support)
    (r : MapRef s.classCount) where
  atIdx : OccAt a
  owner_eq : occId a atIdx = r.owner
  endpoints : KindEndpoints a s atIdx r

abbrev MapResolved (a : BendResolvedSyntax.AST) (s : Support) (e : s.Edge) :=
  MapRefResolved a s (s.mapRef e)

-- [proof->req~clafer-core-support~1]
theorem mapResolved_exact (a : BendResolvedSyntax.AST) (s : Support) (e : s.Edge) :
    Nonempty (MapResolved a s e) ↔ s.decode.MapResolved a.decode (indexToFin e) := by
  constructor
  · rintro ⟨⟨i, howner, hend⟩⟩
    refine ⟨(occEntry a i).decode, occEntry_decode_mem a i, ?_, ?_⟩
    · dsimp [Support.decode, MapRef.decode]
      rw [indexOfFin_toFin]
      exact howner
    · dsimp [Support.decode, MapRef.decode]
      rw [indexOfFin_toFin]
      cases hk : (s.mapRef e).kind <;>
        simpa [KindEndpoints, hk, BendResolvedSyntax.Located.decode,
          BendResolvedSyntax.Declaration.decode, occId, occParent, occDecl] using hend
  · rintro ⟨d, hd, howner, hend⟩
    obtain ⟨i, hi⟩ := exists_occAt_of_mem_decode a hd
    refine ⟨⟨i, ?_, ?_⟩⟩
    · rw [← hi] at howner
      dsimp [Support.decode, MapRef.decode] at howner
      rw [indexOfFin_toFin] at howner
      exact howner
    · rw [← hi] at hend
      dsimp [Support.decode, MapRef.decode] at hend
      rw [indexOfFin_toFin] at hend
      cases hk : (s.mapRef e).kind <;>
        simpa [KindEndpoints, hk, BendResolvedSyntax.Located.decode,
          BendResolvedSyntax.Declaration.decode, occId, occParent, occDecl] using hend

-- [impl->req~clafer-integer-extraction~1]
structure IntOrigin (a : BendResolvedSyntax.AST) (value : DeclId) where
  atIdx : OccAt a
  id_eq : occId a atIdx = value
  origin_eq : (occDecl a atIdx).origin = .primitive .int

-- [proof->req~clafer-integer-extraction~1]
theorem intOrigin_exact (a : BendResolvedSyntax.AST) (value : DeclId) :
    Nonempty (IntOrigin a value) ↔
      ∃ d ∈ a.decode.entries, d.declaration.id = value ∧ d.declaration.origin = .primitive .int := by
  constructor
  · rintro ⟨⟨i, hid, horig⟩⟩
    exact ⟨(occEntry a i).decode, occEntry_decode_mem a i, hid, horig⟩
  · rintro ⟨d, hd, hid, horig⟩
    obtain ⟨i, hi⟩ := exists_occAt_of_mem_decode a hd
    refine ⟨⟨i, ?_, ?_⟩⟩
    · change (occEntry a i).decode.declaration.id = value
      rw [hi]; exact hid
    · change (occEntry a i).decode.declaration.origin = .primitive .int
      rw [hi]; exact horig

def NodeIntegerResolved (a : BendResolvedSyntax.AST) (node : ClassNode) : Type :=
  if node.integer then IntOrigin a node.id else Unit

-- [impl->req~clafer-core-support~1]
structure Resolved (a : BendResolvedSyntax.AST) (s : Support) where
  classes : AllD (fun n => KnownAt a n.id) s.classes
  maps : AllD (MapRefResolved a s) s.maps
  integers : AllD (NodeIntegerResolved a) s.classes

namespace Resolved

variable {a : BendResolvedSyntax.AST} {s : Support}

-- [proof->req~clafer-core-support~1]
def classKnown (res : Resolved a s) (v : s.Vertex) : KnownAt a (s.classId v) :=
  allDAt v res.classes

-- [proof->req~clafer-core-support~1]
def mapResolved (res : Resolved a s) (e : s.Edge) : MapResolved a s e :=
  allDAt e res.maps

-- [proof->req~clafer-core-support~1]
def mapOwnerKnown (res : Resolved a s) (e : s.Edge) : KnownAt a (s.mapOwner e) :=
  ⟨(res.mapResolved e).atIdx, (res.mapResolved e).owner_eq⟩

-- [proof->req~clafer-integer-extraction~1]
def integerResolved (res : Resolved a s) (v : s.Vertex) (h : s.isInteger v = true) :
    IntOrigin a (s.classId v) := by
  have cert := allDAt v res.integers
  unfold NodeIntegerResolved at cert
  change (listAt s.classes v).integer = true at h
  rw [h] at cert
  exact cert

end Resolved

-- [proof->req~clafer-core-support~1]
-- [proof->req~clafer-integer-extraction~1]
theorem resolved_exact (a : BendResolvedSyntax.AST) (s : Support) :
    Nonempty (Resolved a s) ↔ s.decode.Resolved a.decode := by
  constructor
  · rintro ⟨res⟩
    refine ⟨?_, ?_, ?_⟩
    · intro v
      have hk : KnownAt a (s.classId (indexOfFin v)) := res.classKnown (indexOfFin v)
      exact (knownAt_exact a _).mp ⟨hk⟩
    · intro e
      have hm := (mapResolved_exact a s (indexOfFin e)).mp ⟨res.mapResolved (indexOfFin e)⟩
      erw [indexToFin_ofFin] at hm
      exact hm
    · intro v hv
      have hi : s.isInteger (indexOfFin v) = true := hv
      exact (intOrigin_exact a _).mp ⟨res.integerResolved (indexOfFin v) hi⟩
  · classical
    intro h
    refine ⟨⟨allDOfFn s.classes ?_, allDOfFn s.maps ?_, allDOfFn s.classes ?_⟩⟩
    · intro v
      have hk := h.classes (indexToFin v)
      rw [Support.decode_classId] at hk
      exact Classical.choice ((knownAt_exact a (s.classId v)).mpr hk)
    · intro e
      have hm := h.maps (indexToFin e)
      exact Classical.choice ((mapResolved_exact a s e).mpr hm)
    · intro v
      unfold NodeIntegerResolved
      cases hflag : (listAt s.classes v).integer
      · exact ()
      · have hint := h.integers (indexToFin v) (by
          rw [Support.decode_integer]
          exact hflag)
        rw [Support.decode_classId] at hint
        exact Classical.choice ((intOrigin_exact a (s.classId v)).mpr hint)

/-! ## Inheritance closure and explicit widening -/

structure DirectSuper (a : BendResolvedSyntax.AST) (sub sup : DeclId) where
  atIdx : OccAt a
  sub_eq : occId a atIdx = sub
  sup_eq : (occDecl a atIdx).super = some sup

-- [proof->req~clafer-core-support~1]
theorem directSuper_exact (a : BendResolvedSyntax.AST) (sub sup : DeclId) :
    Nonempty (DirectSuper a sub sup) ↔ Clafer.Constraints.DirectSuper a.decode sub sup := by
  constructor
  · rintro ⟨⟨i, hsub, hsup⟩⟩
    exact ⟨(occEntry a i).decode, occEntry_decode_mem a i, hsub, hsup⟩
  · rintro ⟨d, hd, hsub, hsup⟩
    obtain ⟨i, hi⟩ := exists_occAt_of_mem_decode a hd
    refine ⟨⟨i, ?_, ?_⟩⟩
    · change (occEntry a i).decode.declaration.id = sub
      rw [hi]; exact hsub
    · change (occEntry a i).decode.declaration.super = some sup
      rw [hi]; exact hsup

inductive Extends (a : BendResolvedSyntax.AST) : DeclId → DeclId → Type where
  | refl {sub sup} : sub = sup → Extends a sub sup
  | direct {sub sup} : DirectSuper a sub sup → Extends a sub sup
  | trans {sub} (mid : DeclId) {sup} : Extends a sub mid → Extends a mid sup → Extends a sub sup

-- [proof->req~clafer-core-support~1]
noncomputable def Extends.preserves {a : BendResolvedSyntax.AST} {P : DeclId → Type u}
    (step : ∀ x y, DirectSuper a x y → P x → P y)
    {sub sup : DeclId} : Extends a sub sup → P sub → P sup
  | .refl h, px => h ▸ px
  | .direct ds, px => step _ _ ds px
  | .trans _ l r, px => r.preserves step (l.preserves step px)

-- [proof->req~clafer-core-support~1]
theorem extends_exact (a : BendResolvedSyntax.AST) (sub sup : DeclId) :
    Nonempty (Extends a sub sup) ↔ Clafer.Constraints.Extends a.decode sub sup := by
  constructor
  · rintro ⟨ext⟩
    induction ext with
    | refl h => subst h; exact .refl _
    | direct ds => exact .direct ((directSuper_exact a _ _).mp ⟨ds⟩)
    | trans _ _ _ ihl ihr => exact .trans ihl ihr
  · classical
    intro ext
    induction ext with
    | refl x => exact ⟨.refl rfl⟩
    | direct ds => exact ⟨.direct (Classical.choice ((directSuper_exact a _ _).mpr ds))⟩
    | trans _ _ ihl ihr =>
        exact ⟨.trans _ (Classical.choice ihl) (Classical.choice ihr)⟩

-- [impl->req~clafer-core-typing~1]
inductive Widen (s : Support) : s.Vertex → s.Vertex → Type where
  | same {x y} : s.classId x = s.classId y → Widen s x y
  | inclusion {x y} (edge : s.Edge) (is_inclusion : s.mapKind edge = .inclusion)
      (source_eq : s.mapSource edge = x) (target_eq : s.mapTarget edge = y) : Widen s x y
  | trans {x} (mid : s.Vertex) {y} : Widen s x mid → Widen s mid y → Widen s x y

namespace Widen

def refl (s : Support) (x : s.Vertex) : Widen s x x := .same rfl

def cast {s : Support} {x₁ x₂ y₁ y₂ : s.Vertex}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (w : Widen s x₁ y₁) : Widen s x₂ y₂ :=
  hx ▸ hy ▸ w

@[simp] theorem cast_rfl {s : Support} {x y : s.Vertex} (w : Widen s x y) :
    w.cast rfl rfl = w := rfl

-- [proof->req~clafer-core-support~1]
noncomputable def resolved {a : BendResolvedSyntax.AST} {s : Support} (res : Resolved a s)
    {x y : s.Vertex} : Widen s x y → Extends a (s.classId x) (s.classId y)
  | .same h => .refl h
  | .inclusion edge hk hsrc hdst => by
      obtain ⟨i, _, hend⟩ := res.mapResolved edge
      unfold KindEndpoints at hend
      change (s.mapRef edge).kind = .inclusion at hk
      rw [hk] at hend
      change s.mapSource edge = x at hsrc
      change s.mapTarget edge = y at hdst
      exact .direct ⟨i, hsrc ▸ hend.1, hdst ▸ hend.2⟩
  | .trans _ l r => .trans _ (l.resolved res) (r.resolved res)

def constraintsWiden_cast {s : Support} {u₁ u₂ v₁ v₂ : s.decode.Vertex}
    (hu : u₁ = u₂) (hv : v₁ = v₂)
    (w : Clafer.Constraints.Widen s.decode u₁ v₁) :
    Clafer.Constraints.Widen s.decode u₂ v₂ :=
  hu ▸ hv ▸ w

noncomputable def decode {s : Support} {x y : s.Vertex} :
    Widen s x y → Clafer.Constraints.Widen s.decode (indexToFin x) (indexToFin y)
  | .same h => .same (by
      erw [Support.decode_classId, Support.decode_classId]
      exact h)
  | .inclusion edge hk hsrc hdst =>
      constraintsWiden_cast
        ((Support.decode_mapSource s edge).trans (congrArg indexToFin hsrc))
        ((Support.decode_mapTarget s edge).trans (congrArg indexToFin hdst))
        (Clafer.Constraints.Widen.inclusion (s := s.decode) (indexToFin edge)
          (by erw [Support.decode_mapKind]; exact hk))
  | .trans _ l r => .trans l.decode r.decode

noncomputable def encodeAux {s : Support} {u v : s.decode.Vertex} :
    Clafer.Constraints.Widen s.decode u v → Widen s (indexOfFin u) (indexOfFin v)
  | .same h => .same h
  | .inclusion e hk =>
      .inclusion (indexOfFin e) hk
        (by simp [Support.decode, MapRef.decode, Support.mapSource])
        (by simp [Support.decode, MapRef.decode, Support.mapTarget])
  | .trans l r => .trans _ (encodeAux l) (encodeAux r)

noncomputable def encode {s : Support} {x y : s.Vertex}
    (w : Clafer.Constraints.Widen s.decode (indexToFin x) (indexToFin y)) : Widen s x y :=
  (encodeAux w).cast (indexOfFin_toFin x) (indexOfFin_toFin y)

private theorem encodeAux_cast {s : Support} {u₁ u₂ v₁ v₂ : s.decode.Vertex}
    (hu : u₁ = u₂) (hv : v₁ = v₂)
    (w : Clafer.Constraints.Widen s.decode u₁ v₁) :
    encodeAux (constraintsWiden_cast hu hv w) =
      (encodeAux w).cast (congrArg indexOfFin hu) (congrArg indexOfFin hv) := by
  cases hu
  cases hv
  rfl

private theorem cast_compose {s : Support} {x₁ x₂ x₃ y₁ y₂ y₃ : s.Vertex}
    (hx₁ : x₁ = x₂) (hx₂ : x₂ = x₃) (hy₁ : y₁ = y₂) (hy₂ : y₂ = y₃)
    (w : Widen s x₁ y₁) :
    (w.cast hx₁ hy₁).cast hx₂ hy₂ = w.cast (hx₁.trans hx₂) (hy₁.trans hy₂) := by
  cases hx₁
  cases hx₂
  cases hy₁
  cases hy₂
  rfl

private theorem cast_trans {s : Support} {x₁ x₂ mid y₁ y₂ : s.Vertex}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (l : Widen s x₁ mid) (r : Widen s mid y₁) :
    (Widen.trans mid l r).cast hx hy = .trans mid (l.cast hx rfl) (r.cast rfl hy) := by
  cases hx
  cases hy
  rfl

private theorem cast_mid_eq {s : Support} {x m₁ m₂ y : s.Vertex}
    (hm : m₁ = m₂) (l : Widen s x m₁) (r : Widen s m₁ y) :
    Widen.trans m₂ (l.cast rfl hm) (r.cast hm rfl) = Widen.trans m₁ l r := by
  cases hm
  rfl

private theorem cast_same {s : Support} {x₁ x₂ y₁ y₂ : s.Vertex}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (h : s.classId x₁ = s.classId y₁) :
    (Widen.same h).cast hx hy = .same (hx ▸ hy ▸ h) := by
  cases hx
  cases hy
  rfl

private theorem cast_inclusion {s : Support} {x₁ x₂ y₁ y₂ : s.Vertex}
    (hx : x₁ = x₂) (hy : y₁ = y₂)
    (e : s.Edge) (hk : s.mapKind e = .inclusion)
    (hs : s.mapSource e = x₁) (ht : s.mapTarget e = y₁) :
    (Widen.inclusion e hk hs ht).cast hx hy =
      .inclusion e hk (hs.trans hx) (ht.trans hy) := by
  cases hx
  cases hy
  rfl

private theorem inclusion_edge_ext {s : Support} {x y : s.Vertex}
    {e₁ e₂ : s.Edge} (he : e₁ = e₂)
    (hk₁ : s.mapKind e₁ = .inclusion) (hk₂ : s.mapKind e₂ = .inclusion)
    (hs₁ : s.mapSource e₁ = x) (hs₂ : s.mapSource e₂ = x)
    (ht₁ : s.mapTarget e₁ = y) (ht₂ : s.mapTarget e₂ = y) :
    Widen.inclusion e₁ hk₁ hs₁ ht₁ = Widen.inclusion e₂ hk₂ hs₂ ht₂ := by
  subst he
  rfl

theorem encode_decode {s : Support} {x y : s.Vertex} (w : Widen s x y) :
    encode (decode w) = w := by
  induction w with
  | same h =>
      unfold decode encode encodeAux
      erw [cast_same]
  | @inclusion x y edge hk hsrc hdst =>
      dsimp [decode, encode]
      erw [encodeAux_cast, cast_compose]
      dsimp [encodeAux]
      erw [cast_inclusion]
      exact inclusion_edge_ext (indexOfFin_toFin edge) _ _ _ _ _ _
  | @trans x mid y l r ihl ihr =>
      dsimp [decode, encode, encodeAux]
      erw [cast_trans]
      have hm := indexOfFin_toFin mid
      have hmid := cast_mid_eq hm ((encodeAux l.decode).cast (indexOfFin_toFin x) rfl)
        ((encodeAux r.decode).cast rfl (indexOfFin_toFin y))
      erw [← hmid, cast_compose, cast_compose]
      change Widen.trans mid (encode l.decode) (encode r.decode) = _
      rw [ihl, ihr]

private theorem constraintsWiden_cast_compose {s : Support}
    {u₁ u₂ u₃ v₁ v₂ v₃ : s.decode.Vertex}
    (hu₁ : u₁ = u₂) (hu₂ : u₂ = u₃) (hv₁ : v₁ = v₂) (hv₂ : v₂ = v₃)
    (w : Clafer.Constraints.Widen s.decode u₁ v₁) :
    constraintsWiden_cast hu₂ hv₂ (constraintsWiden_cast hu₁ hv₁ w) =
      constraintsWiden_cast (hu₁.trans hu₂) (hv₁.trans hv₂) w := by
  cases hu₁
  cases hu₂
  cases hv₁
  cases hv₂
  rfl

private theorem constraintsWiden_cast_trans {s : Support}
    {u₁ u₂ m v₁ v₂ : s.decode.Vertex}
    (hu : u₁ = u₂) (hv : v₁ = v₂)
    (l : Clafer.Constraints.Widen s.decode u₁ m)
    (r : Clafer.Constraints.Widen s.decode m v₁) :
    Clafer.Constraints.Widen.trans (constraintsWiden_cast hu rfl l) (constraintsWiden_cast rfl hv r) =
      constraintsWiden_cast hu hv (.trans l r) := by
  cases hu
  cases hv
  rfl

private theorem constraintsWiden_cast_mid {s : Support}
    {u m₁ m₂ v : s.decode.Vertex}
    (hm : m₁ = m₂)
    (l : Clafer.Constraints.Widen s.decode u m₁)
    (r : Clafer.Constraints.Widen s.decode m₁ v) :
    Clafer.Constraints.Widen.trans (constraintsWiden_cast rfl hm l) (constraintsWiden_cast hm rfl r) =
      Clafer.Constraints.Widen.trans l r := by
  cases hm
  rfl

private theorem decode_cast {s : Support} {x₁ x₂ y₁ y₂ : s.Vertex}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (w : Widen s x₁ y₁) :
    (w.cast hx hy).decode =
      constraintsWiden_cast (congrArg indexToFin hx) (congrArg indexToFin hy) w.decode := by
  cases hx
  cases hy
  rfl

private theorem constraintsWiden_same_cast {s : Support}
    {u₁ u₂ v₁ v₂ : s.decode.Vertex}
    (hu : u₁ = u₂) (hv : v₁ = v₂)
    (h₁ : s.decode.classId u₁ = s.decode.classId v₁)
    (h₂ : s.decode.classId u₂ = s.decode.classId v₂) :
    constraintsWiden_cast hu hv (Clafer.Constraints.Widen.same h₁) =
      Clafer.Constraints.Widen.same h₂ := by
  cases hu
  cases hv
  rfl

private theorem constraintsWiden_inclusion_cast {s : Support}
    {e₁ e₂ : s.decode.Edge} {u v : s.decode.Vertex}
    (he : e₁ = e₂)
    (hk₁ : (s.decode.mapRef e₁).kind = .inclusion)
    (hk₂ : (s.decode.mapRef e₂).kind = .inclusion)
    (hs₁ : (s.decode.mapRef e₁).source = u)
    (ht₁ : (s.decode.mapRef e₁).target = v)
    (hs₂ : (s.decode.mapRef e₂).source = u)
    (ht₂ : (s.decode.mapRef e₂).target = v) :
    constraintsWiden_cast hs₁ ht₁ (Clafer.Constraints.Widen.inclusion e₁ hk₁) =
      constraintsWiden_cast hs₂ ht₂ (Clafer.Constraints.Widen.inclusion e₂ hk₂) := by
  subst he
  rfl

private theorem decode_encodeAux {s : Support} {u v : s.decode.Vertex}
    (w : Clafer.Constraints.Widen s.decode u v) :
    (encodeAux w).decode =
      constraintsWiden_cast (indexToFin_ofFin u).symm (indexToFin_ofFin v).symm w := by
  induction w with
  | same h =>
      dsimp [encodeAux, decode]
      exact (constraintsWiden_same_cast _ _ h _).symm
  | @inclusion e hk =>
      dsimp [encodeAux, decode]
      exact constraintsWiden_inclusion_cast (indexToFin_ofFin e) _ hk _ _ _ _
  | @trans u m v l r ihl ihr =>
      dsimp [encodeAux, decode]
      rw [ihl, ihr]
      have hm := (indexToFin_ofFin m).symm
      have hmid := constraintsWiden_cast_mid hm.symm
        (constraintsWiden_cast (indexToFin_ofFin u).symm hm l)
        (constraintsWiden_cast hm (indexToFin_ofFin v).symm r)
      erw [constraintsWiden_cast_compose, constraintsWiden_cast_compose] at hmid
      erw [← hmid, constraintsWiden_cast_trans]

private theorem constraintsWiden_cast_id {s : Support} {u v : s.decode.Vertex}
    (hu : u = u) (hv : v = v)
    (w : Clafer.Constraints.Widen s.decode u v) :
    constraintsWiden_cast hu hv w = w :=
  rfl

theorem decode_encode {s : Support} {x y : s.Vertex}
    (w : Clafer.Constraints.Widen s.decode (indexToFin x) (indexToFin y)) :
    decode (encode w) = w := by
  unfold encode
  erw [decode_cast, decode_encodeAux, constraintsWiden_cast_compose]
  exact constraintsWiden_cast_id _ _ w

-- [proof->req~clafer-core-typing~1]
noncomputable def equiv (s : Support) (x y : s.Vertex) :
    Widen s x y ≃ Clafer.Constraints.Widen s.decode (indexToFin x) (indexToFin y) :=
  ⟨decode, encode, encode_decode, decode_encode⟩

end Widen

/-! ## Constraint boundary occurrence bindings -/

structure VertexFor (s : Support) (id : DeclId) where
  vertex : s.Vertex
  id_eq : s.classId vertex = id

-- [impl->req~clafer-core-binding~1]
structure Boundary (s : Support) (c : BendResolvedSyntax.Constraint) where
  context_eq : s.classId s.context = c.context
  occurrences : AllD (VertexFor s) c.scope
  domains : AllD (fun b => AllD (VertexFor s) b.domain) c.binders

namespace Boundary

variable {s : Support} {c : BendResolvedSyntax.Constraint}

def occurrence (b : Boundary s c) (i : Index c.scope.length) : s.Vertex :=
  (allDAt i b.occurrences).vertex

-- [proof->req~clafer-core-binding~1]
theorem occurrence_eq (b : Boundary s c) (i : Index c.scope.length) :
    s.classId (b.occurrence i) = listAt c.scope i :=
  (allDAt i b.occurrences).id_eq

def domain (b : Boundary s c) (bi : Index c.binders.length)
    (di : Index (listAt c.binders bi).domain.length) : s.Vertex :=
  (allDAt di (allDAt bi b.domains)).vertex

-- [proof->req~clafer-core-binding~1]
theorem domain_eq (b : Boundary s c) (bi : Index c.binders.length)
    (di : Index (listAt c.binders bi).domain.length) :
    s.classId (b.domain bi di) = listAt (listAt c.binders bi).domain di :=
  (allDAt di (allDAt bi b.domains)).id_eq

theorem getElem_congr_list {α : Type} (xs ys : List α) (k : Nat)
    (hx : k < xs.length) (hy : k < ys.length) (hxy : xs = ys) :
    GetElem.getElem xs k hx = GetElem.getElem ys k hy := by
  subst hxy
  rfl

theorem binder_decode_domain (c : BendResolvedSyntax.Constraint)
    (bi : Fin c.decode.binders.length) :
    c.decode.binders[bi].domainOccurrences =
      (listAt c.binders (indexOfFin (bi.cast (List.length_map _)))).domain := by
  rw [listAt_indexOfFin]
  have hlt : bi.val < c.binders.length := by
    simpa [BendResolvedSyntax.Constraint.decode] using bi.isLt
  change (c.binders.map BendResolvedSyntax.Binder.decode)[bi.val].domainOccurrences =
    (GetElem.getElem c.binders bi.val hlt).domain
  simp [BendResolvedSyntax.Binder.decode]

def decode (b : Boundary s c) : s.decode.Boundary c.decode where
  context_eq := by
    erw [Support.decode_classId]
    exact b.context_eq
  occurrence i := indexToFin (b.occurrence (indexOfFin i))
  occurrence_eq i := by
    erw [Support.decode_classId, occurrence_eq]
    exact listAt_indexOfFin c.scope i
  domain bi di :=
    let bi' : Fin c.binders.length := bi.cast (List.length_map _)
    indexToFin (b.domain (indexOfFin bi')
      (indexOfFin (di.cast (congrArg List.length (binder_decode_domain c bi)))))
  domain_eq bi di := by
    dsimp only
    erw [Support.decode_classId, domain_eq, listAt_indexOfFin]
    exact getElem_congr_list _ _ di.val _ di.isLt (binder_decode_domain c bi).symm

def encode (b : s.decode.Boundary c.decode) : Boundary s c where
  context_eq := by
    have h := b.context_eq
    erw [Support.decode_classId] at h
    exact h
  occurrences := allDOfFn c.scope fun i =>
    ⟨indexOfFin (b.occurrence (indexToFin i)), by
      have h := b.occurrence_eq (indexToFin i)
      rw [listAt_eq_getElem]
      exact h⟩
  domains := allDOfFn c.binders fun bi =>
    allDOfFn (listAt c.binders bi).domain fun di =>
      let biFin : Fin c.decode.binders.length := (indexToFin bi).cast (List.length_map _).symm
      have hdom : (listAt c.binders bi).domain = c.decode.binders[biFin].domainOccurrences := by
        rw [listAt_eq_getElem]
        change c.binders[(indexToFin bi).val].domain =
          (c.binders.map BendResolvedSyntax.Binder.decode)[(indexToFin bi).val].domainOccurrences
        simp [BendResolvedSyntax.Binder.decode]
      let diFin : Fin c.decode.binders[biFin].domainOccurrences.length :=
        (indexToFin di).cast (congrArg List.length hdom)
      ⟨indexOfFin (b.domain biFin diFin), by
        have h := b.domain_eq biFin diFin
        rw [listAt_eq_getElem]
        have h2 := getElem_congr_list _ _ (indexToFin di).val (indexToFin di).isLt diFin.isLt hdom
        exact h.trans h2.symm⟩

private theorem vertexFor_ext {id : DeclId} {u v : VertexFor s id} (h : u.vertex = v.vertex) :
    u = v := by
  cases u
  cases v
  cases h
  rfl

private theorem allD_ext {α : Type u} {P : α → Type v} {xs : List α}
    {a b : AllD P xs} (h : ∀ i : Index xs.length, allDAt i a = allDAt i b) :
    a = b := by
  rw [← allDOfFn_allDAt a, ← allDOfFn_allDAt b]
  congr
  funext i
  exact h i

private theorem domain_congr (b : Boundary s c)
    {bi₁ bi₂ : Index c.binders.length} (hbi : bi₁ = bi₂)
    {di₁ : Index (listAt c.binders bi₁).domain.length}
    {di₂ : Index (listAt c.binders bi₂).domain.length}
    (hdi : (indexToFin di₁).val = (indexToFin di₂).val) :
    b.domain bi₁ di₁ = b.domain bi₂ di₂ := by
  subst hbi
  exact congrArg (b.domain bi₁) (indexToFin_injective (Fin.ext hdi))

@[simp] theorem encode_decode (b : Boundary s c) : encode (decode b) = b := by
  cases b with
  | mk hctx occs doms =>
    dsimp [encode, decode]
    congr 1
    · apply allD_ext
      intro i
      rw [allDAt_allDOfFn]
      apply vertexFor_ext
      dsimp [occurrence]
      erw [indexOfFin_toFin, indexOfFin_toFin]
    · apply allD_ext
      intro bi
      rw [allDAt_allDOfFn]
      apply allD_ext
      intro di
      rw [allDAt_allDOfFn]
      apply vertexFor_ext
      dsimp only
      erw [indexOfFin_toFin]
      apply domain_congr ⟨hctx, occs, doms⟩
      · apply indexToFin_injective
        apply Fin.ext
        rw [indexToFin_ofFin]
        rfl
      · erw [indexToFin_ofFin]
        rfl

private theorem dom_congr
    (dom : (b : Fin c.decode.binders.length) →
      Fin c.decode.binders[b].domainOccurrences.length → s.decode.Vertex)
    {b₁ b₂ : Fin c.decode.binders.length} (hb : b₁ = b₂)
    {d₁ : Fin c.decode.binders[b₁].domainOccurrences.length}
    {d₂ : Fin c.decode.binders[b₂].domainOccurrences.length}
    (hd : d₁.val = d₂.val) : dom b₁ d₁ = dom b₂ d₂ := by
  subst hb
  exact congrArg (dom b₁) (Fin.ext hd)

@[simp] theorem decode_encode (b : s.decode.Boundary c.decode) : decode (encode b) = b := by
  cases b with
  | mk hctx occ occ_eq dom dom_eq =>
    dsimp [decode, encode]
    congr
    · funext i
      dsimp [occurrence]
      rw [allDAt_allDOfFn]
      erw [indexToFin_ofFin, indexToFin_ofFin]
    · funext bi di
      dsimp [domain]
      rw [allDAt_allDOfFn, allDAt_allDOfFn]
      dsimp only
      erw [indexToFin_ofFin]
      refine dom_congr dom ?_ ?_
      · apply Fin.ext; erw [indexToFin_ofFin]; rfl
      · simp only [Fin.val_cast, indexToFin_ofFin]

-- [proof->req~clafer-core-binding~1]
def equiv (s : Support) (c : BendResolvedSyntax.Constraint) :
    Boundary s c ≃ s.decode.Boundary c.decode :=
  ⟨decode, encode, encode_decode, decode_encode⟩

end Boundary

end Clafer.BendConstraintSupport
