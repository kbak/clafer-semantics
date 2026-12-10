module

public import Clafer.Constraints.Typing
public import Clafer.BendConstraintSupport
public import Clafer.BendInputValidity
public import FormalCD.BendInteger
public import FormalCD.BendVocabulary

/-!
# Typed resolved core constraints correspondence

SoSyM §6.2.2/Figure 22 and Appendix 4 D.1/Figure 28, D.2, D.3.1–D.3.2, with the
Q3 disposition (`docs/sources.md`) and adopted empty-collection extension (#134).
Copyable intrinsically typed expressions, positional lexical variable bindings
with shadowed display names and fresh binder IDs, multi-step map-path
navigation, external binder-domain chains, compiler input assumptions, and
full-support syntax-only DP-formula bindings correspond constructively to
`Clafer.Constraints`.
-/

@[expose] public section
universe u

namespace Clafer.BendConstraintTyping
open CategoryTheory DPGraph DPGraph.BendMorphism DPGraph.BendPredicateSignature
open FormalCD.BendInteger FormalCD.BendVocabulary
open Clafer.BendConstraintSupport

/-! ## Support vertex/edge index bridges -/

noncomputable abbrev decodeVertex {s : Support} (x : s.Vertex) : s.decode.Vertex :=
  indexToFin x

noncomputable abbrev encodeVertex {s : Support} (u : s.decode.Vertex) : s.Vertex :=
  indexOfFin u

@[simp] theorem encodeVertex_decodeVertex {s : Support} (x : s.Vertex) :
    encodeVertex (decodeVertex x) = x :=
  indexOfFin_toFin x

@[simp] theorem decodeVertex_encodeVertex {s : Support} (u : s.decode.Vertex) :
    decodeVertex (encodeVertex u) = u :=
  indexToFin_ofFin u

theorem decodeVertex_injective {s : Support} : Function.Injective (@decodeVertex s) := by
  intro x y h
  have := congrArg encodeVertex h
  simpa using this

noncomputable abbrev decodeEdge {s : Support} (e : s.Edge) : s.decode.Edge :=
  indexToFin e

noncomputable abbrev encodeEdge {s : Support} (e' : s.decode.Edge) : s.Edge :=
  indexOfFin e'

@[simp] theorem encodeEdge_decodeEdge {s : Support} (e : s.Edge) :
    encodeEdge (decodeEdge e) = e :=
  indexOfFin_toFin e

@[simp] theorem decodeEdge_encodeEdge {s : Support} (e' : s.decode.Edge) :
    decodeEdge (encodeEdge e') = e' :=
  indexToFin_ofFin e'

theorem decode_mapSource_eq (s : Support) (e : s.Edge) :
    (s.decode.mapRef (decodeEdge e)).source = decodeVertex (s.mapSource e) :=
  Support.decode_mapSource s e

theorem decode_mapTarget_eq (s : Support) (e : s.Edge) :
    (s.decode.mapRef (decodeEdge e)).target = decodeVertex (s.mapTarget e) :=
  Support.decode_mapTarget s e

theorem encode_mapSource_eq (s : Support) (e' : s.decode.Edge) :
    encodeVertex (s.decode.mapRef e').source = s.mapSource (encodeEdge e') := by
  apply decodeVertex_injective
  rw [decodeVertex_encodeVertex, ← decode_mapSource_eq, decodeEdge_encodeEdge]

theorem encode_mapTarget_eq (s : Support) (e' : s.decode.Edge) :
    encodeVertex (s.decode.mapRef e').target = s.mapTarget (encodeEdge e') := by
  apply decodeVertex_injective
  rw [decodeVertex_encodeVertex, ← decode_mapTarget_eq, decodeEdge_encodeEdge]

theorem encode_context_eq (s : Support) :
    encodeVertex s.decode.context = s.context :=
  indexOfFin_toFin s.context

theorem decode_isInteger_eq (s : Support) (x : s.Vertex) :
    s.decode.integer (decodeVertex x) = s.isInteger x :=
  Support.decode_integer s x

theorem encode_isInteger_eq (s : Support) (u : s.decode.Vertex) :
    s.isInteger (encodeVertex u) = s.decode.integer u := by
  rw [← decode_isInteger_eq, decodeVertex_encodeVertex]

private theorem widen_cast_heq {s : Support} {x₁ x₂ y₁ y₂ : s.Vertex}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (w : Widen s x₁ y₁) :
    w.cast hx hy ≍ w := by
  cases hx; cases hy; exact HEq.rfl

private theorem cWiden_cast_heq {s : Support} {u₁ u₂ v₁ v₂ : s.decode.Vertex}
    (hu : u₁ = u₂) (hv : v₁ = v₂)
    (w : Clafer.Constraints.Widen s.decode u₁ v₁) :
    Widen.constraintsWiden_cast hu hv w ≍ w := by
  cases hu; cases hv; exact HEq.rfl

private theorem widen_encodeAux_cast {s : Support} {u₁ u₂ v₁ v₂ : s.decode.Vertex}
    (hu : u₁ = u₂) (hv : v₁ = v₂)
    (w : Clafer.Constraints.Widen s.decode u₁ v₁) :
    Widen.encodeAux (Widen.constraintsWiden_cast hu hv w) ≍ Widen.encodeAux w := by
  cases hu; cases hv; exact HEq.rfl

noncomputable abbrev decodeWiden {s : Support} {x y : s.Vertex}
    (w : Widen s x y) : Clafer.Constraints.Widen s.decode (decodeVertex x) (decodeVertex y) :=
  w.decode

noncomputable abbrev encodeWidenAux {s : Support} {u v : s.decode.Vertex}
    (w' : Clafer.Constraints.Widen s.decode u v) : Widen s (encodeVertex u) (encodeVertex v) :=
  Widen.encodeAux w'

private theorem widen_encodeAux_decode_heq {s : Support} {x y : s.Vertex}
    (w : Widen s x y) :
    encodeWidenAux (decodeWiden w) ≍ w := by
  have hcast : Widen.encode w.decode ≍ Widen.encodeAux w.decode :=
    widen_cast_heq (indexOfFin_toFin x) (indexOfFin_toFin y) (Widen.encodeAux w.decode)
  exact hcast.symm.trans (heq_of_eq (Widen.encode_decode w))

private theorem widen_decode_encodeAux_heq {s : Support} {u v : s.decode.Vertex}
    (w' : Clafer.Constraints.Widen s.decode u v) :
    decodeWiden (encodeWidenAux w') ≍ w' := by
  let hu : u = decodeVertex (encodeVertex u) := (decodeVertex_encodeVertex u).symm
  let hv : v = decodeVertex (encodeVertex v) := (decodeVertex_encodeVertex v).symm
  let w'' := Widen.constraintsWiden_cast hu hv w'
  have henc_heq : Widen.encode w'' ≍ Widen.encodeAux w' :=
    (widen_cast_heq _ _ _).trans (widen_encodeAux_cast hu hv w')
  have henc_eq : Widen.encodeAux w' = Widen.encode w'' := eq_of_heq henc_heq.symm
  dsimp [decodeWiden, encodeWidenAux]
  rw [henc_eq, Widen.decode_encode]
  exact cWiden_cast_heq hu hv w'

/-! ## Sorts, lexical binders and positional variable occurrences -/

inductive Collection (s : Support) where
  | objects (element : s.Vertex)
  | relation (source target : s.Vertex)

namespace Collection

noncomputable abbrev decode {s : Support} : Collection s → Clafer.Constraints.Collection s.decode
  | .objects x => .objects (decodeVertex x)
  | .relation x y => .relation (decodeVertex x) (decodeVertex y)

noncomputable abbrev encode {s : Support} : Clafer.Constraints.Collection s.decode → Collection s
  | .objects x => .objects (encodeVertex x)
  | .relation x y => .relation (encodeVertex x) (encodeVertex y)

@[simp] theorem encode_decode {s : Support} (k : Collection s) : encode (decode k) = k := by
  cases k
  · exact congrArg Collection.objects (encodeVertex_decodeVertex _)
  · exact congrArg₂ Collection.relation (encodeVertex_decodeVertex _) (encodeVertex_decodeVertex _)

@[simp] theorem decode_encode {s : Support} (k : Clafer.Constraints.Collection s.decode) :
    decode (encode k) = k := by
  cases k
  · exact congrArg Clafer.Constraints.Collection.objects (decodeVertex_encodeVertex _)
  · exact congrArg₂ Clafer.Constraints.Collection.relation
      (decodeVertex_encodeVertex _) (decodeVertex_encodeVertex _)

-- [proof->req~clafer-core-typing~1]
noncomputable def equiv (s : Support) : Collection s ≃ Clafer.Constraints.Collection s.decode :=
  ⟨decode, encode, encode_decode, decode_encode⟩

end Collection

inductive Ty (s : Support) where
  | boolean
  | integer
  | collection (shape : Collection s)

namespace Ty

noncomputable abbrev decode {s : Support} : Ty s → Clafer.Constraints.Ty s.decode
  | .boolean => .boolean
  | .integer => .integer
  | .collection k => .collection k.decode

noncomputable abbrev encode {s : Support} : Clafer.Constraints.Ty s.decode → Ty s
  | .boolean => .boolean
  | .integer => .integer
  | .collection k => .collection (Collection.encode k)

@[simp] theorem encode_decode {s : Support} (t : Ty s) : encode (decode t) = t := by
  cases t
  · rfl
  · rfl
  · exact congrArg Ty.collection (Collection.encode_decode _)

@[simp] theorem decode_encode {s : Support} (t : Clafer.Constraints.Ty s.decode) :
    decode (encode t) = t := by
  cases t
  · rfl
  · rfl
  · exact congrArg Clafer.Constraints.Ty.collection (Collection.decode_encode _)

-- [proof->req~clafer-core-typing~1]
noncomputable def equiv (s : Support) : Ty s ≃ Clafer.Constraints.Ty s.decode :=
  ⟨decode, encode, encode_decode, decode_encode⟩

end Ty

structure Local (s : Support) where
  id : BinderId
  name : FormalCD.BendName.Name
  element : s.Vertex

namespace Local

noncomputable abbrev decode {s : Support} (b : Local s) : Clafer.Constraints.Local s.decode where
  id := b.id
  name := FormalCD.BendName.decode b.name
  element := decodeVertex b.element

noncomputable abbrev encode {s : Support} (b : Clafer.Constraints.Local s.decode) : Local s where
  id := b.id
  name := FormalCD.BendName.encode b.name
  element := encodeVertex b.element

@[simp] theorem encode_decode {s : Support} (b : Local s) : encode (decode b) = b := by
  rcases b with ⟨id, nm, el⟩
  dsimp [encode, decode]
  congr 1
  · exact FormalCD.BendName.encode_decode nm
  · exact encodeVertex_decodeVertex el

@[simp] theorem decode_encode {s : Support} (b : Clafer.Constraints.Local s.decode) :
    decode (encode b) = b := by
  rcases b with ⟨id, nm, el⟩
  dsimp [encode, decode]
  congr 1
  · exact FormalCD.BendName.decode_encode nm
  · exact decodeVertex_encodeVertex el

-- [proof->req~clafer-core-typing~1]
noncomputable def equiv (s : Support) : Local s ≃ Clafer.Constraints.Local s.decode :=
  ⟨decode, encode, encode_decode, decode_encode⟩

end Local

@[simp] theorem localList_encode_decode {s : Support} (Γ : List (Local s)) :
    (Γ.map Local.decode).map Local.encode = Γ := by
  induction Γ with
  | nil => rfl
  | cons b Γ ih => simp [ih]

@[simp] theorem localList_decode_encode {s : Support}
    (Γ' : List (Clafer.Constraints.Local s.decode)) :
    (Γ'.map Local.encode).map Local.decode = Γ' := by
  induction Γ' with
  | nil => rfl
  | cons b' Γ' ih => simp [ih]

def freshIn {s : Support} (id : BinderId) (Γ : List (Local s)) : Bool :=
  Γ.all (fun old => !decide (old.id = id))

-- [proof->req~clafer-core-typing~1]
theorem freshIn_iff {s : Support} (id : BinderId) (Γ : List (Local s)) :
    freshIn id Γ = true ↔ ∀ old ∈ Γ, old.id ≠ id := by
  simp [freshIn]

theorem freshIn_decode {s : Support} (b : Local s) (Γ : List (Local s)) :
    freshIn b.id Γ = true ↔ ∀ old ∈ Γ.map Local.decode, old.id ≠ b.decode.id := by
  rw [freshIn_iff]
  constructor
  · intro h old hold
    rw [List.mem_map] at hold
    obtain ⟨orig, horig, rfl⟩ := hold
    exact h orig horig
  · intro h orig horig
    exact h orig.decode (List.mem_map_of_mem horig)

theorem freshIn_encode {s : Support} (b' : Clafer.Constraints.Local s.decode)
    (Γ' : List (Clafer.Constraints.Local s.decode))
    (hf : ∀ old ∈ Γ', old.id ≠ b'.id) :
    freshIn (Local.encode b').id (Γ'.map Local.encode) = true := by
  rw [freshIn_iff]
  intro old hold
  rw [List.mem_map] at hold
  obtain ⟨orig, horig, rfl⟩ := hold
  exact hf orig horig

-- [impl->req~clafer-core-typing~1]
inductive Var {s : Support} : List (Local s) → s.Vertex → Type where
  | here {b : Local s} {Γ : List (Local s)} : Var (b :: Γ) b.element
  | there {b : Local s} {Γ : List (Local s)} {x : s.Vertex} : Var Γ x → Var (b :: Γ) x

namespace Var

noncomputable def index {s : Support} {Γ : List (Local s)} {x : s.Vertex} : Var Γ x → Nat
  | .here => 0
  | .there v => v.index + 1

-- [proof->req~clafer-core-typing~1]
theorem index_lt {s : Support} {Γ : List (Local s)} {x : s.Vertex} (v : Var Γ x) :
    v.index < Γ.length := by
  induction v with
  | here => simp [index]
  | there _ ih => simpa [index] using Nat.succ_lt_succ ih

-- [proof->req~clafer-core-typing~1]
theorem lookup {s : Support} {Γ : List (Local s)} {x : s.Vertex} (v : Var Γ x) :
    ∃ b, Γ[v.index]? = some b ∧ b.element = x := by
  induction v with
  | here => exact ⟨_, rfl, rfl⟩
  | there _ ih => simpa [index] using ih

-- [proof->req~clafer-core-typing~1]
theorem closed {s : Support} {x : s.Vertex} : IsEmpty (@Var s [] x) :=
  ⟨fun v => nomatch v⟩

noncomputable def decode {s : Support} {Γ : List (Local s)} {x : s.Vertex} :
    Var Γ x → Clafer.Constraints.Var (Γ.map Local.decode) (decodeVertex x)
  | .here => .here
  | .there v => .there v.decode

@[simp] theorem index_decode {s : Support} {Γ : List (Local s)} {x : s.Vertex} (v : Var Γ x) :
    v.decode.index = v.index := by
  induction v with
  | here => rfl
  | there _ ih =>
    change _ + 1 = _ + 1
    exact congrArg (· + 1) ih

noncomputable def encodeAux {s : Support}
    {Γ' : List (Clafer.Constraints.Local s.decode)} {u : s.decode.Vertex} :
    Clafer.Constraints.Var Γ' u → Var (Γ'.map Local.encode) (encodeVertex u)
  | .here => .here
  | .there v' => .there (encodeAux v')

noncomputable def castVar {s : Support} {Γ₁ Γ₂ : List (Local s)} {x₁ x₂ : s.Vertex}
    (hΓ : Γ₁ = Γ₂) (hx : x₁ = x₂) (v : Var Γ₁ x₁) : Var Γ₂ x₂ :=
  hΓ ▸ hx ▸ v

theorem castVar_heq {s : Support} {Γ₁ Γ₂ : List (Local s)} {x₁ x₂ : s.Vertex}
    (hΓ : Γ₁ = Γ₂) (hx : x₁ = x₂) (v : Var Γ₁ x₁) :
    castVar hΓ hx v ≍ v := by
  cases hΓ; cases hx; exact HEq.rfl

theorem decode_castVar_heq {s : Support} {Γ₁ Γ₂ : List (Local s)} {x₁ x₂ : s.Vertex}
    (hΓ : Γ₁ = Γ₂) (hx : x₁ = x₂) (v : Var Γ₁ x₁) :
    (castVar hΓ hx v).decode ≍ v.decode := by
  cases hΓ; cases hx; exact HEq.rfl

noncomputable def encode {s : Support} {Γ : List (Local s)} {x : s.Vertex}
    (v' : Clafer.Constraints.Var (Γ.map Local.decode) (decodeVertex x)) : Var Γ x :=
  castVar (localList_encode_decode Γ) (encodeVertex_decodeVertex x) (encodeAux v')

theorem encodeAux_decode_heq {s : Support} {Γ : List (Local s)} {x : s.Vertex}
    (v : Var Γ x) :
    encodeAux (decode v) ≍ v := by
  induction v with
  | @here b Γ =>
    change @Var.here s (Local.encode b.decode) ((Γ.map Local.decode).map Local.encode) ≍
      @Var.here s b Γ
    rw [Local.encode_decode, localList_encode_decode]
  | @there b Γ x v ih =>
    dsimp [decode, encodeAux]
    generalize encodeAux v.decode = ev at ih ⊢
    revert ev ih
    change ∀ (ev : Var ((Γ.map Local.decode).map Local.encode) (encodeVertex (decodeVertex x))),
      ev ≍ v → @Var.there s (Local.encode b.decode) _ _ ev ≍ @Var.there s b Γ x v
    rw [Local.encode_decode, localList_encode_decode, encodeVertex_decodeVertex]
    intro ev ih
    cases eq_of_heq ih
    rfl

theorem decode_encodeAux_heq {s : Support}
    {Γ' : List (Clafer.Constraints.Local s.decode)} {u : s.decode.Vertex}
    (v' : Clafer.Constraints.Var Γ' u) :
    decode (encodeAux v') ≍ v' := by
  induction v' with
  | @here b' Γ' =>
    change @Clafer.Constraints.Var.here s.decode (Local.encode b').decode
      ((Γ'.map Local.encode).map Local.decode) ≍
      @Clafer.Constraints.Var.here s.decode b' Γ'
    rw [Local.decode_encode, localList_decode_encode]
  | @there b' Γ' u v' ih =>
    dsimp [encodeAux, decode]
    generalize (encodeAux v').decode = dv at ih ⊢
    revert dv ih
    change ∀ (dv : Clafer.Constraints.Var ((Γ'.map Local.encode).map Local.decode)
        (decodeVertex (encodeVertex u))),
      dv ≍ v' →
        @Clafer.Constraints.Var.there s.decode (Local.encode b').decode _ _ dv ≍
          @Clafer.Constraints.Var.there s.decode b' Γ' u v'
    rw [Local.decode_encode, localList_decode_encode, decodeVertex_encodeVertex]
    intro dv ih
    cases eq_of_heq ih
    rfl

@[simp] theorem encode_decode {s : Support} {Γ : List (Local s)} {x : s.Vertex}
    (v : Var Γ x) :
    encode (decode v) = v :=
  eq_of_heq ((castVar_heq _ _ _).trans (encodeAux_decode_heq v))

@[simp] theorem decode_encode {s : Support} {Γ : List (Local s)} {x : s.Vertex}
    (v' : Clafer.Constraints.Var (Γ.map Local.decode) (decodeVertex x)) :
    decode (encode v') = v' :=
  eq_of_heq ((decode_castVar_heq _ _ _).trans (decode_encodeAux_heq v'))

-- [proof->req~clafer-core-typing~1]
noncomputable def equiv (s : Support) (Γ : List (Local s)) (x : s.Vertex) :
    Var Γ x ≃ Clafer.Constraints.Var (Γ.map Local.decode) (decodeVertex x) :=
  ⟨decode, encode, encode_decode, decode_encode⟩

end Var

/-! ## Intrinsically typed expressions -/

abbrev SetOp := Clafer.Constraints.SetOp
abbrev Arithmetic := Clafer.Constraints.Arithmetic

-- [impl->req~clafer-core-typing~1]
inductive Expr (s : Support) : List (Local s) → Ty s → Type where
  | boolean {Γ} (value : Bool) : Expr s Γ .boolean
  | integer {Γ} (value : Integer) : Expr s Γ .integer
  | empty {Γ} (shape : Collection s) : Expr s Γ (.collection shape)
  | this {Γ} : Expr s Γ (.collection (.objects s.context))
  | extent {Γ} (x : s.Vertex) : Expr s Γ (.collection (.objects x))
  | var {Γ x} : Var Γ x → Expr s Γ (.collection (.objects x))
  | map {Γ} (e : s.Edge) :
      Expr s Γ (.collection (.relation (s.mapSource e) (s.mapTarget e)))
  | and {Γ} : Expr s Γ .boolean → Expr s Γ .boolean → Expr s Γ .boolean
  | not {Γ} : Expr s Γ .boolean → Expr s Γ .boolean
  | equal {Γ t} : Expr s Γ t → Expr s Γ t → Expr s Γ .boolean
  | less {Γ} : Expr s Γ .integer → Expr s Γ .integer → Expr s Γ .boolean
  | arithmetic {Γ} : Arithmetic → Expr s Γ .integer → Expr s Γ .integer → Expr s Γ .integer
  -- [impl->req~clafer-integer-extraction~1]
  | integerOf {Γ x} (primitive : s.isInteger x = true) :
      Expr s Γ (.collection (.objects x)) → Expr s Γ .integer
  | cardinality {Γ k} : Expr s Γ (.collection k) → Expr s Γ .integer
  | setOp {Γ k} : SetOp → Expr s Γ (.collection k) → Expr s Γ (.collection k) →
      Expr s Γ (.collection k)
  | subset {Γ k} : Expr s Γ (.collection k) → Expr s Γ (.collection k) → Expr s Γ .boolean
  | image {Γ x y} : Expr s Γ (.collection (.objects x)) →
      Expr s Γ (.collection (.relation x y)) → Expr s Γ (.collection (.objects y))
  | join {Γ x y z} : Expr s Γ (.collection (.relation x y)) →
      Expr s Γ (.collection (.relation y z)) → Expr s Γ (.collection (.relation x z))
  | widenObjects {Γ x y} : Widen s x y → Expr s Γ (.collection (.objects x)) →
      Expr s Γ (.collection (.objects y))
  | widenRelation {Γ x y x' y'} : Widen s x x' → Widen s y y' →
      Expr s Γ (.collection (.relation x y)) → Expr s Γ (.collection (.relation x' y'))
  | all {Γ} (b : Local s) (fresh : freshIn b.id Γ = true)
      (domain : Expr s Γ (.collection (.objects b.element)))
      (body : Expr s (b :: Γ) .boolean) : Expr s Γ .boolean

namespace Expr

def some {s Γ k} (e : Expr s Γ (.collection k)) : Expr s Γ .boolean :=
  .less (.integer (.nonnegative 0)) (.cardinality e)

def no {s Γ k} (e : Expr s Γ (.collection k)) : Expr s Γ .boolean :=
  .equal (.cardinality e) (.integer (.nonnegative 0))

def one {s Γ k} (e : Expr s Γ (.collection k)) : Expr s Γ .boolean :=
  .equal (.cardinality e) (.integer (.nonnegative 1))

def lone {s Γ k} (e : Expr s Γ (.collection k)) : Expr s Γ .boolean :=
  .less (.cardinality e) (.integer (.nonnegative 2))

def implies {s Γ} (p q : Expr s Γ .boolean) : Expr s Γ .boolean :=
  .not (.and p (.not q))

def iff {s Γ} (p q : Expr s Γ .boolean) : Expr s Γ .boolean :=
  .and (p.implies q) (q.implies p)

def ge {s Γ} (p q : Expr s Γ .integer) : Expr s Γ .boolean :=
  .not (.less p q)

noncomputable def castExpr {s : Support} {Γ₁ Γ₂ : List (Local s)} {t₁ t₂ : Ty s}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (e : Expr s Γ₁ t₁) : Expr s Γ₂ t₂ :=
  hΓ ▸ ht ▸ e

theorem castExpr_heq {s : Support} {Γ₁ Γ₂ : List (Local s)} {t₁ t₂ : Ty s}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (e : Expr s Γ₁ t₁) :
    castExpr hΓ ht e ≍ e := by
  cases hΓ; cases ht; exact HEq.rfl

noncomputable def cExprCast {s : Clafer.Constraints.Support} {Γ : List (Clafer.Constraints.Local s)}
    {t₁ t₂ : Clafer.Constraints.Ty s} (ht : t₁ = t₂)
    (e : Clafer.Constraints.Expr s Γ t₁) : Clafer.Constraints.Expr s Γ t₂ :=
  ht ▸ e

theorem cExprCast_heq {s : Clafer.Constraints.Support} {Γ : List (Clafer.Constraints.Local s)}
    {t₁ t₂ : Clafer.Constraints.Ty s} (ht : t₁ = t₂)
    (e : Clafer.Constraints.Expr s Γ t₁) :
    cExprCast ht e ≍ e := by
  cases ht; exact HEq.rfl

theorem map_ty_eq (s : Support) (e : s.Edge) :
    Clafer.Constraints.Ty.collection
      (.relation (s.decode.mapRef (decodeEdge e)).source (s.decode.mapRef (decodeEdge e)).target) =
    (Ty.collection (.relation (s.mapSource e) (s.mapTarget e))).decode := by
  rw [decode_mapSource_eq, decode_mapTarget_eq]

theorem this_ty_encode_eq (s : Support) :
    Ty.collection (.objects s.context) =
      .collection (.objects (encodeVertex s.decode.context)) :=
  congrArg (fun x => Ty.collection (.objects x)) (encode_context_eq s).symm

theorem map_ty_encode_eq (s : Support) (e' : s.decode.Edge) :
    Ty.collection (.relation (s.mapSource (encodeEdge e')) (s.mapTarget (encodeEdge e'))) =
      .collection (.relation (encodeVertex (s.decode.mapRef e').source)
        (encodeVertex (s.decode.mapRef e').target)) := by
  rw [encode_mapSource_eq, encode_mapTarget_eq]

noncomputable def decode {s : Support} {Γ : List (Local s)} {t : Ty s} :
    Expr s Γ t → Clafer.Constraints.Expr s.decode (Γ.map Local.decode) t.decode
  | .boolean v => Clafer.Constraints.Expr.boolean (s := s.decode) v
  | .integer v => Clafer.Constraints.Expr.integer (s := s.decode) (toInt v)
  | .empty k => Clafer.Constraints.Expr.empty (s := s.decode) k.decode
  | .this => Clafer.Constraints.Expr.this (s := s.decode)
  | .extent x => Clafer.Constraints.Expr.extent (s := s.decode) (decodeVertex x)
  | .var v => Clafer.Constraints.Expr.var (s := s.decode) v.decode
  | .map e => cExprCast (map_ty_eq s e) (Clafer.Constraints.Expr.map (s := s.decode) (decodeEdge e))
  | .and l r => .and l.decode r.decode
  | .not a => .not a.decode
  | .equal l r => .equal l.decode r.decode
  | .less l r => .less l.decode r.decode
  | .arithmetic op l r => .arithmetic op l.decode r.decode
  | .integerOf hprim a =>
      .integerOf (by rw [decode_isInteger_eq]; exact hprim) a.decode
  | .cardinality a => .cardinality a.decode
  | .setOp op l r => .setOp op l.decode r.decode
  | .subset l r => .subset l.decode r.decode
  | .image base rel => .image base.decode rel.decode
  | .join l r => .join l.decode r.decode
  | .widenObjects w a => .widenObjects (decodeWiden w) a.decode
  | .widenRelation ws wd a => .widenRelation (decodeWiden ws) (decodeWiden wd) a.decode
  | .all b hfresh dom body =>
      .all b.decode ((freshIn_decode b _).mp hfresh) dom.decode body.decode

theorem decode_castExpr_heq {s : Support} {Γ₁ Γ₂ : List (Local s)} {t₁ t₂ : Ty s}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (e : Expr s Γ₁ t₁) :
    (castExpr hΓ ht e).decode ≍ e.decode := by
  cases hΓ; cases ht; exact HEq.rfl

noncomputable def encodeAux {s : Support}
    {Γ' : List (Clafer.Constraints.Local s.decode)} {t' : Clafer.Constraints.Ty s.decode} :
    Clafer.Constraints.Expr s.decode Γ' t' → Expr s (Γ'.map Local.encode) (Ty.encode t')
  | .boolean v => .boolean v
  | .integer n => .integer (fromInt n)
  | .empty k' => .empty (Collection.encode k')
  | .this => castExpr rfl (this_ty_encode_eq s) .this
  | .extent u => .extent (encodeVertex u)
  | .var v' => .var (Var.encodeAux v')
  | .map e' => castExpr rfl (map_ty_encode_eq s e') (.map (encodeEdge e'))
  | .and l' r' => .and (encodeAux l') (encodeAux r')
  | .not a' => .not (encodeAux a')
  | .equal l' r' => .equal (encodeAux l') (encodeAux r')
  | .less l' r' => .less (encodeAux l') (encodeAux r')
  | .arithmetic op l' r' => .arithmetic op (encodeAux l') (encodeAux r')
  | .integerOf hprim a' =>
      .integerOf (by rw [encode_isInteger_eq]; exact hprim) (encodeAux a')
  | .cardinality a' => .cardinality (encodeAux a')
  | .setOp op l' r' => .setOp op (encodeAux l') (encodeAux r')
  | .subset l' r' => .subset (encodeAux l') (encodeAux r')
  | .image b' r' => .image (encodeAux b') (encodeAux r')
  | .join l' r' => .join (encodeAux l') (encodeAux r')
  | .widenObjects w' a' => .widenObjects (encodeWidenAux w') (encodeAux a')
  | .widenRelation ws' wd' a' =>
      .widenRelation (encodeWidenAux ws') (encodeWidenAux wd') (encodeAux a')
  | .all b' hfresh dom' body' =>
      .all (Local.encode b') (freshIn_encode b' _ hfresh) (encodeAux dom') (encodeAux body')

private theorem encodeAux_cExprCast_heq {s : Support}
    {Γ' : List (Clafer.Constraints.Local s.decode)}
    {t₁ t₂ : Clafer.Constraints.Ty s.decode} (ht : t₁ = t₂)
    (e' : Clafer.Constraints.Expr s.decode Γ' t₁) :
    encodeAux (cExprCast ht e') ≍ encodeAux e' := by
  cases ht; exact HEq.rfl

noncomputable def encode {s : Support} {Γ : List (Local s)} {t : Ty s}
    (e' : Clafer.Constraints.Expr s.decode (Γ.map Local.decode) t.decode) : Expr s Γ t :=
  castExpr (localList_encode_decode Γ) (Ty.encode_decode t) (encodeAux e')

theorem encodeAux_decode_heq {s : Support} {Γ : List (Local s)} {t : Ty s}
    (e : Expr s Γ t) :
    encodeAux (decode e) ≍ e := by
  induction e with
  | @boolean Γ v =>
    dsimp [decode, encodeAux, Ty.decode, Ty.encode]
    rw [localList_encode_decode]
  | @integer Γ v =>
    dsimp [decode, encodeAux, Ty.decode, Ty.encode]
    rw [from_to, localList_encode_decode]
  | @empty Γ k =>
    dsimp [decode, encodeAux, Ty.decode, Ty.encode]
    rw [Collection.encode_decode, localList_encode_decode]
  | @this Γ =>
    dsimp [decode, encodeAux]
    refine (castExpr_heq _ _ _).trans ?_
    rw [localList_encode_decode]
  | @extent Γ x =>
    dsimp [decode, encodeAux, Ty.decode, Ty.encode, Collection.decode, Collection.encode]
    rw [encodeVertex_decodeVertex, localList_encode_decode]
  | @var Γ x v =>
    dsimp [decode, encodeAux, Ty.decode, Ty.encode, Collection.decode, Collection.encode]
    have hv := Var.encodeAux_decode_heq v
    generalize Var.encodeAux v.decode = ev at hv ⊢
    revert ev hv
    rw [localList_encode_decode, encodeVertex_decodeVertex]
    intro ev hv
    cases eq_of_heq hv
    rfl
  | @map Γ e =>
    dsimp [decode]
    refine (encodeAux_cExprCast_heq _ _).trans ?_
    dsimp [encodeAux]
    refine (castExpr_heq _ _ _).trans ?_
    rw [localList_encode_decode, encodeEdge_decodeEdge]
  | @and Γ l r ihl ihr =>
    dsimp only [decode, encodeAux]
    generalize encodeAux l.decode = el at ihl ⊢
    generalize encodeAux r.decode = er at ihr ⊢
    revert ihr; revert er; revert ihl; revert el
    dsimp [Ty.decode, Ty.encode]
    rw [localList_encode_decode]
    intro el hl er hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @not Γ a iha =>
    dsimp only [decode, encodeAux]
    generalize encodeAux a.decode = ea at iha ⊢
    revert iha; revert ea
    dsimp [Ty.decode, Ty.encode]
    rw [localList_encode_decode]
    intro ea ha
    cases eq_of_heq ha
    rfl
  | @equal Γ t l r ihl ihr =>
    dsimp only [decode, encodeAux]
    generalize encodeAux l.decode = el at ihl ⊢
    generalize encodeAux r.decode = er at ihr ⊢
    revert ihr; revert er; revert ihl; revert el
    rw [localList_encode_decode, Ty.encode_decode]
    intro el hl er hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @less Γ l r ihl ihr =>
    dsimp only [decode, encodeAux]
    generalize encodeAux l.decode = el at ihl ⊢
    generalize encodeAux r.decode = er at ihr ⊢
    revert ihr; revert er; revert ihl; revert el
    dsimp [Ty.decode, Ty.encode]
    rw [localList_encode_decode]
    intro el hl er hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @arithmetic Γ op l r ihl ihr =>
    dsimp only [decode, encodeAux]
    generalize encodeAux l.decode = el at ihl ⊢
    generalize encodeAux r.decode = er at ihr ⊢
    revert ihr; revert er; revert ihl; revert el
    dsimp [Ty.decode, Ty.encode]
    rw [localList_encode_decode]
    intro el hl er hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @integerOf Γ x hprim a iha =>
    dsimp only [decode, encodeAux]
    have hp_enc : s.isInteger (encodeVertex (decodeVertex x)) = true := by
      rw [encodeVertex_decodeVertex]
      exact hprim
    change Expr.integerOf hp_enc (encodeAux a.decode) ≍ Expr.integerOf hprim a
    generalize encodeAux a.decode = ea at iha ⊢
    revert hp_enc; revert iha; revert ea
    dsimp [Ty.decode, Ty.encode, Collection.decode, Collection.encode]
    rw [localList_encode_decode, encodeVertex_decodeVertex]
    intro ea ha hp'
    cases eq_of_heq ha
    rfl
  | @cardinality Γ k a iha =>
    dsimp only [decode, encodeAux]
    generalize encodeAux a.decode = ea at iha ⊢
    revert iha; revert ea
    dsimp [Ty.decode, Ty.encode]
    rw [localList_encode_decode, Collection.encode_decode]
    intro ea ha
    cases eq_of_heq ha
    rfl
  | @setOp Γ k op l r ihl ihr =>
    dsimp only [decode, encodeAux]
    generalize encodeAux l.decode = el at ihl ⊢
    generalize encodeAux r.decode = er at ihr ⊢
    revert ihr; revert er; revert ihl; revert el
    dsimp [Ty.decode, Ty.encode]
    rw [localList_encode_decode, Collection.encode_decode]
    intro el hl er hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @subset Γ k l r ihl ihr =>
    dsimp only [decode, encodeAux]
    generalize encodeAux l.decode = el at ihl ⊢
    generalize encodeAux r.decode = er at ihr ⊢
    revert ihr; revert er; revert ihl; revert el
    dsimp [Ty.decode, Ty.encode]
    rw [localList_encode_decode, Collection.encode_decode]
    intro el hl er hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @image Γ x y b r ihb ihr =>
    dsimp only [decode, encodeAux]
    generalize encodeAux b.decode = eb at ihb ⊢
    generalize encodeAux r.decode = er at ihr ⊢
    revert ihr; revert er; revert ihb; revert eb
    dsimp [Ty.decode, Ty.encode, Collection.decode, Collection.encode]
    rw [localList_encode_decode, encodeVertex_decodeVertex, encodeVertex_decodeVertex]
    intro eb hb er hr
    cases eq_of_heq hb
    cases eq_of_heq hr
    rfl
  | @join Γ x y z l r ihl ihr =>
    dsimp only [decode, encodeAux]
    generalize encodeAux l.decode = el at ihl ⊢
    generalize encodeAux r.decode = er at ihr ⊢
    revert ihr; revert er; revert ihl; revert el
    dsimp [Ty.decode, Ty.encode, Collection.decode, Collection.encode]
    rw [localList_encode_decode, encodeVertex_decodeVertex, encodeVertex_decodeVertex,
      encodeVertex_decodeVertex]
    intro el hl er hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @widenObjects Γ x y w a iha =>
    dsimp only [decode, encodeAux]
    have hw := widen_encodeAux_decode_heq w
    generalize encodeWidenAux (decodeWiden w) = ew at hw ⊢
    generalize encodeAux a.decode = ea at iha ⊢
    revert iha; revert ea; revert hw; revert ew
    dsimp only [Ty.decode, Ty.encode, Collection.decode, Collection.encode]
    rw [localList_encode_decode, encodeVertex_decodeVertex, encodeVertex_decodeVertex]
    intro ew hw ea ha
    cases eq_of_heq hw
    cases eq_of_heq ha
    rfl
  | @widenRelation Γ x y x' y' ws wd a iha =>
    dsimp only [decode, encodeAux]
    have hws := widen_encodeAux_decode_heq ws
    have hwd := widen_encodeAux_decode_heq wd
    generalize encodeWidenAux (decodeWiden ws) = ews at hws ⊢
    generalize encodeWidenAux (decodeWiden wd) = ewd at hwd ⊢
    generalize encodeAux a.decode = ea at iha ⊢
    revert iha; revert ea; revert hwd; revert ewd; revert hws; revert ews
    dsimp only [Ty.decode, Ty.encode, Collection.decode, Collection.encode]
    rw [localList_encode_decode, encodeVertex_decodeVertex, encodeVertex_decodeVertex,
      encodeVertex_decodeVertex, encodeVertex_decodeVertex]
    intro ews hws ewd hwd ea ha
    cases eq_of_heq hws
    cases eq_of_heq hwd
    cases eq_of_heq ha
    rfl
  | @all Γ b hfresh dom body ihd ihb =>
    rcases b with ⟨id, nm, el⟩
    dsimp only [decode, encodeAux]
    have hf_enc : freshIn (Local.encode (Local.decode ⟨id, nm, el⟩)).id
        ((Γ.map Local.decode).map Local.encode) = true :=
      freshIn_encode (Local.decode ⟨id, nm, el⟩) (Γ.map Local.decode)
        ((freshIn_decode ⟨id, nm, el⟩ Γ).mp hfresh)
    change Expr.all (Local.encode (Local.decode ⟨id, nm, el⟩)) hf_enc
      (encodeAux dom.decode) (encodeAux body.decode) ≍
      Expr.all ⟨id, nm, el⟩ hfresh dom body
    generalize encodeAux dom.decode = edom at ihd ⊢
    generalize encodeAux body.decode = ebody at ihb ⊢
    revert hf_enc; revert ihb; revert ebody; revert ihd; revert edom
    dsimp only [Ty.decode, Ty.encode, Collection.decode, Collection.encode,
      Local.decode, Local.encode, List.map]
    rw [FormalCD.BendName.encode_decode, encodeVertex_decodeVertex, localList_encode_decode]
    intro edom hdom ebody hbody hf'
    cases eq_of_heq hdom
    cases eq_of_heq hbody
    rfl

theorem decode_encodeAux_heq {s : Support}
    {Γ' : List (Clafer.Constraints.Local s.decode)} {t' : Clafer.Constraints.Ty s.decode}
    (e' : Clafer.Constraints.Expr s.decode Γ' t') :
    decode (encodeAux e') ≍ e' := by
  induction e' with
  | @boolean Γ' v =>
    dsimp [encodeAux, decode, Ty.encode, Ty.decode]
    rw [localList_decode_encode]
  | @integer Γ' n =>
    dsimp [encodeAux, decode, Ty.encode, Ty.decode]
    rw [to_from, localList_decode_encode]
  | @empty Γ' k' =>
    dsimp [encodeAux, decode, Ty.encode, Ty.decode]
    rw [Collection.decode_encode, localList_decode_encode]
  | @this Γ' =>
    dsimp [encodeAux]
    refine (decode_castExpr_heq _ _ _).trans ?_
    dsimp [decode]
    rw [localList_decode_encode]
    exact HEq.rfl
  | @extent Γ' u =>
    dsimp [encodeAux, decode, Ty.encode, Ty.decode, Collection.encode, Collection.decode]
    rw [decodeVertex_encodeVertex, localList_decode_encode]
  | @var Γ' u v' =>
    dsimp [encodeAux, decode, Ty.encode, Ty.decode, Collection.encode, Collection.decode]
    have hv := Var.decode_encodeAux_heq v'
    generalize (Var.encodeAux v').decode = dv at hv ⊢
    revert dv hv
    rw [localList_decode_encode, decodeVertex_encodeVertex]
    intro dv hv
    cases eq_of_heq hv
    rfl
  | @map Γ' e' =>
    dsimp [encodeAux]
    refine (decode_castExpr_heq _ _ _).trans ?_
    dsimp [decode]
    refine (cExprCast_heq _ _).trans ?_
    rw [localList_decode_encode, decodeEdge_encodeEdge]
  | @and Γ' l' r' ihl ihr =>
    dsimp only [encodeAux, decode]
    generalize (encodeAux l').decode = dl at ihl ⊢
    generalize (encodeAux r').decode = dr at ihr ⊢
    revert ihr; revert dr; revert ihl; revert dl
    dsimp [Ty.encode, Ty.decode]
    rw [localList_decode_encode]
    intro dl hl dr hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @not Γ' a' iha =>
    dsimp only [encodeAux, decode]
    generalize (encodeAux a').decode = da at iha ⊢
    revert iha; revert da
    dsimp [Ty.encode, Ty.decode]
    rw [localList_decode_encode]
    intro da ha
    cases eq_of_heq ha
    rfl
  | @equal Γ' t_arg l' r' ihl ihr =>
    dsimp only [encodeAux, decode]
    generalize (encodeAux l').decode = dl at ihl ⊢
    generalize (encodeAux r').decode = dr at ihr ⊢
    revert ihr; revert dr; revert ihl; revert dl
    rw [localList_decode_encode, Ty.decode_encode]
    intro dl hl dr hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @less Γ' l' r' ihl ihr =>
    dsimp only [encodeAux, decode]
    generalize (encodeAux l').decode = dl at ihl ⊢
    generalize (encodeAux r').decode = dr at ihr ⊢
    revert ihr; revert dr; revert ihl; revert dl
    dsimp [Ty.encode, Ty.decode]
    rw [localList_decode_encode]
    intro dl hl dr hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @arithmetic Γ' op l' r' ihl ihr =>
    dsimp only [encodeAux, decode]
    generalize (encodeAux l').decode = dl at ihl ⊢
    generalize (encodeAux r').decode = dr at ihr ⊢
    revert ihr; revert dr; revert ihl; revert dl
    dsimp [Ty.encode, Ty.decode]
    rw [localList_decode_encode]
    intro dl hl dr hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @integerOf Γ' u hprim a' iha =>
    dsimp only [encodeAux, decode]
    have hp_dec : s.decode.integer (decodeVertex (encodeVertex u)) = true := by
      rw [decodeVertex_encodeVertex]
      exact hprim
    change Clafer.Constraints.Expr.integerOf hp_dec (encodeAux a').decode ≍
      Clafer.Constraints.Expr.integerOf hprim a'
    generalize (encodeAux a').decode = da at iha ⊢
    revert hp_dec; revert iha; revert da
    dsimp [Ty.encode, Ty.decode, Collection.encode, Collection.decode]
    rw [localList_decode_encode, decodeVertex_encodeVertex]
    intro da ha hp'
    cases eq_of_heq ha
    rfl
  | @cardinality Γ' k' a' iha =>
    dsimp only [encodeAux, decode]
    generalize (encodeAux a').decode = da at iha ⊢
    revert iha; revert da
    dsimp [Ty.encode, Ty.decode]
    rw [localList_decode_encode, Collection.decode_encode]
    intro da ha
    cases eq_of_heq ha
    rfl
  | @setOp Γ' k' op l' r' ihl ihr =>
    dsimp only [encodeAux, decode]
    generalize (encodeAux l').decode = dl at ihl ⊢
    generalize (encodeAux r').decode = dr at ihr ⊢
    revert ihr; revert dr; revert ihl; revert dl
    dsimp [Ty.encode, Ty.decode]
    rw [localList_decode_encode, Collection.decode_encode]
    intro dl hl dr hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @subset Γ' k' l' r' ihl ihr =>
    dsimp only [encodeAux, decode]
    generalize (encodeAux l').decode = dl at ihl ⊢
    generalize (encodeAux r').decode = dr at ihr ⊢
    revert ihr; revert dr; revert ihl; revert dl
    dsimp [Ty.encode, Ty.decode]
    rw [localList_decode_encode, Collection.decode_encode]
    intro dl hl dr hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @image Γ' u v b' r' ihb ihr =>
    dsimp only [encodeAux, decode]
    generalize (encodeAux b').decode = db at ihb ⊢
    generalize (encodeAux r').decode = dr at ihr ⊢
    revert ihr; revert dr; revert ihb; revert db
    dsimp [Ty.encode, Ty.decode, Collection.encode, Collection.decode]
    rw [localList_decode_encode, decodeVertex_encodeVertex, decodeVertex_encodeVertex]
    intro db hb dr hr
    cases eq_of_heq hb
    cases eq_of_heq hr
    rfl
  | @join Γ' u m w l' r' ihl ihr =>
    dsimp only [encodeAux, decode]
    generalize (encodeAux l').decode = dl at ihl ⊢
    generalize (encodeAux r').decode = dr at ihr ⊢
    revert ihr; revert dr; revert ihl; revert dl
    dsimp [Ty.encode, Ty.decode, Collection.encode, Collection.decode]
    rw [localList_decode_encode, decodeVertex_encodeVertex, decodeVertex_encodeVertex,
      decodeVertex_encodeVertex]
    intro dl hl dr hr
    cases eq_of_heq hl
    cases eq_of_heq hr
    rfl
  | @widenObjects Γ' u v w' a' iha =>
    dsimp only [encodeAux, decode]
    have hw := widen_decode_encodeAux_heq w'
    generalize decodeWiden (encodeWidenAux w') = dw at hw ⊢
    generalize (encodeAux a').decode = da at iha ⊢
    revert iha; revert da; revert hw; revert dw
    dsimp only [Ty.encode, Ty.decode, Collection.encode, Collection.decode]
    rw [localList_decode_encode, decodeVertex_encodeVertex, decodeVertex_encodeVertex]
    intro dw hw da ha
    cases eq_of_heq hw
    cases eq_of_heq ha
    rfl
  | @widenRelation Γ' u₁ v₁ u₂ v₂ ws' wd' a' iha =>
    dsimp only [encodeAux, decode]
    have hws := widen_decode_encodeAux_heq ws'
    have hwd := widen_decode_encodeAux_heq wd'
    generalize decodeWiden (encodeWidenAux ws') = dws at hws ⊢
    generalize decodeWiden (encodeWidenAux wd') = dwd at hwd ⊢
    generalize (encodeAux a').decode = da at iha ⊢
    revert iha; revert da; revert hwd; revert dwd; revert hws; revert dws
    dsimp only [Ty.encode, Ty.decode, Collection.encode, Collection.decode]
    rw [localList_decode_encode, decodeVertex_encodeVertex, decodeVertex_encodeVertex,
      decodeVertex_encodeVertex, decodeVertex_encodeVertex]
    intro dws hws dwd hwd da ha
    cases eq_of_heq hws
    cases eq_of_heq hwd
    cases eq_of_heq ha
    rfl
  | @all Γ' b' hf' dom' body' ihd ihb =>
    rcases b' with ⟨id, nm, el⟩
    dsimp only [encodeAux, decode]
    have hf_dec : ∀ old ∈ (Γ'.map Local.encode).map Local.decode,
        old.id ≠ (Local.encode ⟨id, nm, el⟩).decode.id :=
      (freshIn_decode (Local.encode ⟨id, nm, el⟩) (Γ'.map Local.encode)).mp
        (freshIn_encode ⟨id, nm, el⟩ Γ' hf')
    change Clafer.Constraints.Expr.all (Local.encode ⟨id, nm, el⟩).decode hf_dec
      (encodeAux dom').decode (encodeAux body').decode ≍
      Clafer.Constraints.Expr.all ⟨id, nm, el⟩ hf' dom' body'
    generalize (encodeAux dom').decode = ddom at ihd ⊢
    generalize (encodeAux body').decode = dbody at ihb ⊢
    revert hf_dec; revert ihb; revert dbody; revert ihd; revert ddom
    dsimp only [Ty.encode, Ty.decode, Collection.encode, Collection.decode,
      Local.encode, Local.decode, List.map]
    rw [FormalCD.BendName.decode_encode, decodeVertex_encodeVertex, localList_decode_encode]
    intro ddom hdom dbody hbody hf''
    cases eq_of_heq hdom
    cases eq_of_heq hbody
    rfl

@[simp] theorem encode_decode {s : Support} {Γ : List (Local s)} {t : Ty s}
    (e : Expr s Γ t) :
    encode (decode e) = e :=
  eq_of_heq ((castExpr_heq _ _ _).trans (encodeAux_decode_heq e))

@[simp] theorem decode_encode {s : Support} {Γ : List (Local s)} {t : Ty s}
    (e' : Clafer.Constraints.Expr s.decode (Γ.map Local.decode) t.decode) :
    decode (encode e') = e' :=
  eq_of_heq ((decode_castExpr_heq _ _ _).trans (decode_encodeAux_heq e'))

-- [proof->req~clafer-core-typing~1]
noncomputable def equiv (s : Support) (Γ : List (Local s)) (t : Ty s) :
    Expr s Γ t ≃ Clafer.Constraints.Expr s.decode (Γ.map Local.decode) t.decode :=
  ⟨decode, encode, encode_decode, decode_encode⟩

end Expr

/-! ## Multi-step map paths and navigation -/

-- [impl->req~clafer-core-typing~1]
inductive Path (s : Support) : s.Vertex → s.Vertex → Type where
  | nil (x : s.Vertex) : Path s x x
  | cons {x y : s.Vertex} (e : s.Edge) (source_eq : s.mapSource e = x)
      (rest : Path s (s.mapTarget e) y) : Path s x y

namespace Path

noncomputable def length {s : Support} {x y : s.Vertex} : Path s x y → Nat
  | .nil _ => 0
  | .cons _ _ rest => rest.length + 1

-- [impl->req~clafer-core-typing~1]
noncomputable def navigate {s : Support} {Γ : List (Local s)} {x y : s.Vertex} :
    Path s x y → Expr s Γ (.collection (.objects x)) → Expr s Γ (.collection (.objects y))
  | .nil _, start => start
  | .cons e hsrc rest, start => rest.navigate (.image start (hsrc ▸ .map e))

-- [proof->req~clafer-core-typing~1]
@[simp] theorem navigate_nil {s : Support} {Γ : List (Local s)} {x : s.Vertex}
    (start : Expr s Γ (.collection (.objects x))) :
    (Path.nil x).navigate start = start := rfl

noncomputable def castPath {s : Support} {x₁ x₂ y₁ y₂ : s.Vertex}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Path s x₁ y₁) : Path s x₂ y₂ :=
  hx ▸ hy ▸ p

theorem castPath_heq {s : Support} {x₁ x₂ y₁ y₂ : s.Vertex}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Path s x₁ y₁) :
    castPath hx hy p ≍ p := by
  cases hx; cases hy; exact HEq.rfl

noncomputable def cPathCastTarget {s : Clafer.Constraints.Support} {u₁ u₂ v : s.Vertex}
    (hu : u₁ = u₂) (p : Clafer.Constraints.Path s u₁ v) : Clafer.Constraints.Path s u₂ v :=
  hu ▸ p

theorem cPathCastTarget_heq {s : Clafer.Constraints.Support} {u₁ u₂ v : s.Vertex}
    (hu : u₁ = u₂) (p : Clafer.Constraints.Path s u₁ v) :
    cPathCastTarget hu p ≍ p := by
  cases hu; exact HEq.rfl

noncomputable def decode {s : Support} {x y : s.Vertex} :
    Path s x y → Clafer.Constraints.Path s.decode (decodeVertex x) (decodeVertex y)
  | .nil x => .nil (decodeVertex x)
  | .cons e hsrc rest =>
      .cons (decodeEdge e)
        ((decode_mapSource_eq s e).trans (congrArg decodeVertex hsrc))
        (cPathCastTarget (decode_mapTarget_eq s e).symm rest.decode)

theorem decode_castPath_heq {s : Support} {x₁ x₂ y₁ y₂ : s.Vertex}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (p : Path s x₁ y₁) :
    (castPath hx hy p).decode ≍ p.decode := by
  cases hx; cases hy; exact HEq.rfl

-- [proof->req~clafer-core-typing~1]
theorem navigate_decode {s : Support} {Γ : List (Local s)} {x y : s.Vertex}
    (p : Path s x y) (start : Expr s Γ (.collection (.objects x))) :
    (p.navigate start).decode = p.decode.navigate start.decode := by
  induction p with
  | nil _ => rfl
  | @cons x y e hsrc rest ih =>
    cases hsrc
    dsimp [navigate]
    rw [ih]
    dsimp [decode, Clafer.Constraints.Path.navigate, Expr.decode]
    have hstep : ∀ (u₁ u₂ v₁ v₂ : s.decode.Vertex) (hu : u₁ = u₂) (hv : v₁ = v₂)
        (start' : Clafer.Constraints.Expr s.decode (Γ.map Local.decode) (.collection (.objects u₂)))
        (rest' : Clafer.Constraints.Path s.decode v₂ (decodeVertex y))
        (m : Clafer.Constraints.Expr s.decode (Γ.map Local.decode) (.collection (.relation u₁ v₁)))
        (hty : Clafer.Constraints.Ty.collection (.relation u₁ v₁) = .collection (.relation u₂ v₂)),
        rest'.navigate (.image start' (Expr.cExprCast hty m)) =
          (cPathCastTarget hv.symm rest').navigate (.image start'
            (hu ▸ m : Clafer.Constraints.Expr s.decode (Γ.map Local.decode)
              (.collection (.relation u₂ v₁)))) := by
      intro u₁ u₂ v₁ v₂ hu hv start' rest' m hty
      subst hu hv
      have hty_rfl : hty = rfl := rfl
      subst hty_rfl
      rfl
    exact hstep _ _ _ _ (decode_mapSource_eq s e) (decode_mapTarget_eq s e)
      start.decode rest.decode (.map (decodeEdge e)) (Expr.map_ty_eq s e)

noncomputable def encodeAux {s : Support} {u v : s.decode.Vertex} :
    Clafer.Constraints.Path s.decode u v → Path s (encodeVertex u) (encodeVertex v)
  | .nil u => .nil (encodeVertex u)
  | .cons e' hsrc' rest' =>
      .cons (encodeEdge e')
        ((encode_mapSource_eq s e').symm.trans (congrArg encodeVertex hsrc'))
        (castPath (encode_mapTarget_eq s e') rfl (encodeAux rest'))

private theorem encodeAux_cPathCastTarget_heq {s : Support} {u₁ u₂ v : s.decode.Vertex}
    (hu : u₁ = u₂) (p' : Clafer.Constraints.Path s.decode u₁ v) :
    encodeAux (cPathCastTarget hu p') ≍ encodeAux p' := by
  cases hu; exact HEq.rfl

noncomputable def encode {s : Support} {x y : s.Vertex}
    (p' : Clafer.Constraints.Path s.decode (decodeVertex x) (decodeVertex y)) : Path s x y :=
  castPath (encodeVertex_decodeVertex x) (encodeVertex_decodeVertex y) (encodeAux p')

theorem encodeAux_decode_heq {s : Support} {x y : s.Vertex} (p : Path s x y) :
    encodeAux (decode p) ≍ p := by
  induction p with
  | nil x =>
    dsimp [decode, encodeAux]
    rw [encodeVertex_decodeVertex]
  | @cons x y e hsrc rest ih =>
    dsimp [decode, encodeAux]
    have hrest : castPath (encode_mapTarget_eq s (decodeEdge e)) rfl
        (encodeAux (cPathCastTarget (decode_mapTarget_eq s e).symm rest.decode)) ≍ rest :=
      (castPath_heq _ _ _).trans ((encodeAux_cPathCastTarget_heq _ _).trans ih)
    have hs_enc : s.mapSource (encodeEdge (decodeEdge e)) = encodeVertex (decodeVertex x) :=
      ((encode_mapSource_eq s (decodeEdge e)).symm.trans
        (congrArg encodeVertex ((decode_mapSource_eq s e).trans (congrArg decodeVertex hsrc))))
    change Path.cons (encodeEdge (decodeEdge e)) hs_enc _ ≍ Path.cons e hsrc rest
    generalize castPath (encode_mapTarget_eq s (decodeEdge e)) rfl
      (encodeAux (cPathCastTarget (decode_mapTarget_eq s e).symm rest.decode)) = erest at hrest ⊢
    revert erest hs_enc hrest
    rw [encodeEdge_decodeEdge, encodeVertex_decodeVertex, encodeVertex_decodeVertex]
    intro erest hs' hr
    cases eq_of_heq hr
    rfl

theorem decode_encodeAux_heq {s : Support} {u v : s.decode.Vertex}
    (p' : Clafer.Constraints.Path s.decode u v) :
    decode (encodeAux p') ≍ p' := by
  induction p' with
  | nil u =>
    dsimp [encodeAux, decode]
    rw [decodeVertex_encodeVertex]
  | @cons u v e' hsrc' rest' ih =>
    dsimp [encodeAux, decode]
    have hrest : cPathCastTarget (decode_mapTarget_eq s (encodeEdge e')).symm
        (castPath (encode_mapTarget_eq s e') rfl (encodeAux rest')).decode ≍ rest' :=
      (cPathCastTarget_heq _ _).trans ((decode_castPath_heq _ _ _).trans ih)
    have hs_dec : (s.decode.mapRef (decodeEdge (encodeEdge e'))).source =
        decodeVertex (encodeVertex u) :=
      ((decode_mapSource_eq s (encodeEdge e')).trans
        (congrArg decodeVertex
          ((encode_mapSource_eq s e').symm.trans (congrArg encodeVertex hsrc'))))
    change Clafer.Constraints.Path.cons (decodeEdge (encodeEdge e')) hs_dec _ ≍
      Clafer.Constraints.Path.cons e' hsrc' rest'
    generalize cPathCastTarget (decode_mapTarget_eq s (encodeEdge e')).symm
      (castPath (encode_mapTarget_eq s e') rfl (encodeAux rest')).decode = drest at hrest ⊢
    revert drest hs_dec hrest
    rw [decodeEdge_encodeEdge, decodeVertex_encodeVertex, decodeVertex_encodeVertex]
    intro drest hs' hr
    cases eq_of_heq hr
    rfl

@[simp] theorem encode_decode {s : Support} {x y : s.Vertex} (p : Path s x y) :
    encode (decode p) = p :=
  eq_of_heq ((castPath_heq _ _ _).trans (encodeAux_decode_heq p))

@[simp] theorem decode_encode {s : Support} {x y : s.Vertex}
    (p' : Clafer.Constraints.Path s.decode (decodeVertex x) (decodeVertex y)) :
    decode (encode p') = p' :=
  eq_of_heq ((decode_castPath_heq _ _ _).trans (decode_encodeAux_heq p'))

-- [proof->req~clafer-core-typing~1]
noncomputable def equiv (s : Support) (x y : s.Vertex) :
    Path s x y ≃ Clafer.Constraints.Path s.decode (decodeVertex x) (decodeVertex y) :=
  ⟨decode, encode, encode_decode, decode_encode⟩

end Path

/-! ## Constraints, external lexical domain chains, compiler input and signature -/

-- [impl->req~clafer-core-typing~1]
structure Constraint where
  support : Support
  locals : List (Local support)
  body : Expr support locals .boolean

namespace Constraint

noncomputable def decode (q : Constraint) : Clafer.Constraints.Constraint where
  support := q.support.decode
  locals := q.locals.map Local.decode
  body := q.body.decode

noncomputable def encodeAt (s : Support)
    (ls' : List (Clafer.Constraints.Local s.decode))
    (b' : Clafer.Constraints.Expr s.decode ls' .boolean) : Constraint where
  support := s
  locals := ls'.map Local.encode
  body := Expr.encodeAux b'

noncomputable def castCConstraintSupport {s₁ s₂ : Clafer.Constraints.Support}
    (hs : s₁ = s₂) (ls : List (Clafer.Constraints.Local s₁))
    (b : Clafer.Constraints.Expr s₁ ls .boolean) :
    Σ ls' : List (Clafer.Constraints.Local s₂), Clafer.Constraints.Expr s₂ ls' .boolean :=
  hs ▸ ⟨ls, b⟩

noncomputable def encode (q' : Clafer.Constraints.Constraint) : Constraint :=
  let s := Support.encode q'.support
  let p := castCConstraintSupport (Support.decode_encode q'.support).symm q'.locals q'.body
  encodeAt s p.1 p.2

private theorem encode_decode_aux (s₁ s₂ : Support) (hs_enc : s₂ = s₁)
    (hs_dec : s₁.decode = s₂.decode)
    (ls : List (Local s₁)) (b : Expr s₁ ls .boolean) :
    encodeAt s₂ (castCConstraintSupport hs_dec (ls.map Local.decode) b.decode).1
      (castCConstraintSupport hs_dec (ls.map Local.decode) b.decode).2 =
      ⟨s₁, ls, b⟩ := by
  subst hs_enc
  have hdec_rfl : hs_dec = rfl := rfl
  subst hdec_rfl
  dsimp [castCConstraintSupport, encodeAt, Ty.decode, Ty.encode]
  have hb := Expr.encodeAux_decode_heq b
  generalize Expr.encodeAux b.decode = eb at hb ⊢
  revert eb hb
  dsimp [Ty.decode, Ty.encode]
  rw [localList_encode_decode]
  intro eb hb
  cases eq_of_heq hb
  rfl

private theorem decode_encode_aux (s : Support) (s' : Clafer.Constraints.Support)
    (hs : s' = s.decode) (ls' : List (Clafer.Constraints.Local s'))
    (b' : Clafer.Constraints.Expr s' ls' .boolean) :
    (encodeAt s (castCConstraintSupport hs ls' b').1
      (castCConstraintSupport hs ls' b').2).decode = ⟨s', ls', b'⟩ := by
  subst hs
  dsimp [castCConstraintSupport, encodeAt, decode, Ty.encode, Ty.decode]
  have hb := Expr.decode_encodeAux_heq b'
  generalize (Expr.encodeAux b').decode = db at hb ⊢
  revert db hb
  dsimp [Ty.encode, Ty.decode]
  rw [localList_decode_encode]
  intro db hb
  cases eq_of_heq hb
  rfl

@[simp] theorem encode_decode (q : Constraint) : encode (decode q) = q := by
  rcases q with ⟨s, ls, b⟩
  dsimp [encode, decode]
  exact encode_decode_aux s (Support.encode s.decode)
    (Support.encode_decode s) (Support.decode_encode s.decode).symm ls b

@[simp] theorem decode_encode (q' : Clafer.Constraints.Constraint) : decode (encode q') = q' := by
  rcases q' with ⟨s', ls', b'⟩
  dsimp [encode]
  exact decode_encode_aux (Support.encode s') s' (Support.decode_encode s').symm ls' b'

-- [proof->req~clafer-core-typing~1]
noncomputable def equiv : Constraint ≃ Clafer.Constraints.Constraint :=
  ⟨decode, encode, encode_decode, decode_encode⟩

end Constraint

-- [impl->req~clafer-core-typing~1]
inductive Domains (s : Support) : List (Local s) → Type where
  | nil : Domains s []
  | cons {Γ : List (Local s)} (b : Local s) (outer : Domains s Γ)
      (fresh : freshIn b.id Γ = true)
      (domain : Expr s Γ (.collection (.objects b.element))) : Domains s (b :: Γ)

namespace Domains

noncomputable def castDomains {s : Support} {Γ₁ Γ₂ : List (Local s)}
    (hΓ : Γ₁ = Γ₂) (d : Domains s Γ₁) : Domains s Γ₂ :=
  hΓ ▸ d

theorem castDomains_heq {s : Support} {Γ₁ Γ₂ : List (Local s)}
    (hΓ : Γ₁ = Γ₂) (d : Domains s Γ₁) :
    castDomains hΓ d ≍ d := by
  cases hΓ; exact HEq.rfl

noncomputable def decode {s : Support} {Γ : List (Local s)} :
    Domains s Γ → Clafer.Constraints.Domains s.decode (Γ.map Local.decode)
  | .nil => .nil
  | .cons b outer hfresh dom =>
      .cons b.decode outer.decode ((freshIn_decode b _).mp hfresh) dom.decode

theorem decode_castDomains_heq {s : Support} {Γ₁ Γ₂ : List (Local s)}
    (hΓ : Γ₁ = Γ₂) (d : Domains s Γ₁) :
    (castDomains hΓ d).decode ≍ d.decode := by
  cases hΓ; exact HEq.rfl

noncomputable def encodeAux {s : Support}
    {Γ' : List (Clafer.Constraints.Local s.decode)} :
    Clafer.Constraints.Domains s.decode Γ' → Domains s (Γ'.map Local.encode)
  | .nil => .nil
  | .cons b' outer' hf' dom' =>
      .cons (Local.encode b') (encodeAux outer') (freshIn_encode b' _ hf') (Expr.encodeAux dom')

noncomputable def encode {s : Support} {Γ : List (Local s)}
    (d' : Clafer.Constraints.Domains s.decode (Γ.map Local.decode)) : Domains s Γ :=
  castDomains (localList_encode_decode Γ) (encodeAux d')

theorem encodeAux_decode_heq {s : Support} {Γ : List (Local s)} (d : Domains s Γ) :
    encodeAux (decode d) ≍ d := by
  induction d with
  | nil => rfl
  | @cons Γ b outer hfresh dom ih =>
    rcases b with ⟨id, nm, el⟩
    dsimp only [decode, encodeAux]
    have hdom := Expr.encodeAux_decode_heq dom
    have hf_enc : freshIn (Local.encode (Local.decode ⟨id, nm, el⟩)).id
        ((Γ.map Local.decode).map Local.encode) = true :=
      freshIn_encode (Local.decode ⟨id, nm, el⟩) (Γ.map Local.decode)
        ((freshIn_decode ⟨id, nm, el⟩ Γ).mp hfresh)
    change Domains.cons (Local.encode (Local.decode ⟨id, nm, el⟩)) (encodeAux outer.decode) hf_enc
      (Expr.encodeAux dom.decode) ≍ Domains.cons ⟨id, nm, el⟩ outer hfresh dom
    generalize encodeAux outer.decode = eouter at ih ⊢
    generalize Expr.encodeAux dom.decode = edom at hdom ⊢
    revert hf_enc; revert hdom; revert edom; revert ih; revert eouter
    dsimp only [Ty.decode, Ty.encode, Collection.decode, Collection.encode,
      Local.decode, Local.encode]
    rw [FormalCD.BendName.encode_decode, encodeVertex_decodeVertex, localList_encode_decode]
    intro eouter ho edom hd hf'
    cases eq_of_heq ho
    cases eq_of_heq hd
    rfl

theorem decode_encodeAux_heq {s : Support}
    {Γ' : List (Clafer.Constraints.Local s.decode)}
    (d' : Clafer.Constraints.Domains s.decode Γ') :
    decode (encodeAux d') ≍ d' := by
  induction d' with
  | nil => rfl
  | @cons Γ' b' outer' hf' dom' ih =>
    rcases b' with ⟨id, nm, el⟩
    dsimp only [encodeAux, decode]
    have hdom := Expr.decode_encodeAux_heq dom'
    have hf_dec : ∀ old ∈ (Γ'.map Local.encode).map Local.decode,
        old.id ≠ (Local.encode ⟨id, nm, el⟩).decode.id :=
      (freshIn_decode (Local.encode ⟨id, nm, el⟩) (Γ'.map Local.encode)).mp
        (freshIn_encode ⟨id, nm, el⟩ Γ' hf')
    change Clafer.Constraints.Domains.cons (Local.encode ⟨id, nm, el⟩).decode (encodeAux outer').decode
      hf_dec (Expr.encodeAux dom').decode ≍
      Clafer.Constraints.Domains.cons ⟨id, nm, el⟩ outer' hf' dom'
    generalize (encodeAux outer').decode = douter at ih ⊢
    generalize (Expr.encodeAux dom').decode = ddom at hdom ⊢
    revert hf_dec; revert hdom; revert ddom; revert ih; revert douter
    dsimp only [Ty.encode, Ty.decode, Collection.encode, Collection.decode,
      Local.encode, Local.decode]
    rw [FormalCD.BendName.decode_encode, decodeVertex_encodeVertex, localList_decode_encode]
    intro douter ho ddom hd hf''
    cases eq_of_heq ho
    cases eq_of_heq hd
    rfl

@[simp] theorem encode_decode {s : Support} {Γ : List (Local s)} (d : Domains s Γ) :
    encode (decode d) = d :=
  eq_of_heq ((castDomains_heq _ _).trans (encodeAux_decode_heq d))

@[simp] theorem decode_encode {s : Support} {Γ : List (Local s)}
    (d' : Clafer.Constraints.Domains s.decode (Γ.map Local.decode)) :
    decode (encode d') = d' :=
  eq_of_heq ((decode_castDomains_heq _ _).trans (decode_encodeAux_heq d'))

-- [proof->req~clafer-core-typing~1]
noncomputable def equiv (s : Support) (Γ : List (Local s)) :
    Domains s Γ ≃ Clafer.Constraints.Domains s.decode (Γ.map Local.decode) :=
  ⟨decode, encode, encode_decode, decode_encode⟩

end Domains

-- [impl->req~clafer-core-support~1]
structure Constraint.Input (a : BendResolvedSyntax.AST) (q : Constraint)
    (c : BendResolvedSyntax.Constraint) where
  ast : BendInputValidity.WellFormed a.decode
  resolved : Resolved a q.support
  boundary_resolved : BendResolvedSyntax.ResolvedEvidence (fun id => KnownAt a id) c
  boundary : Boundary q.support c
  locals_match :
    (q.locals.reverse.map (fun b => (b.id, FormalCD.BendName.decode b.name))) =
      (c.binders.map (fun b => (b.id, FormalCD.BendName.decode b.name)))
  domains : Domains q.support q.locals

-- [proof->req~clafer-core-support~1]
theorem Constraint.input_exact (a : BendResolvedSyntax.AST) (q : Constraint)
    (c : BendResolvedSyntax.Constraint) :
    Nonempty (q.Input a c) ↔ q.decode.Input a.decode c.decode := by
  constructor
  · rintro ⟨inp⟩
    have hast : a.decode.WellFormed := (BendInputValidity.native_exact a).mp ⟨inp.ast⟩
    have hres : q.support.decode.Resolved a.decode := (resolved_exact a q.support).mp ⟨inp.resolved⟩
    have hb_res : c.decode.Resolved a.decode.Known := by
      have hev := (BendResolvedSyntax.resolution_evidence_exact (fun id => KnownAt a id) c).mp
        ⟨inp.boundary_resolved⟩
      rcases hev with ⟨hctx, hscope, huniq, hdoms⟩
      refine ⟨(knownAt_exact a _).mp hctx, ?_, huniq, ?_⟩
      · intro id hid
        exact (knownAt_exact a _).mp (hscope id hid)
      · intro b hb id hid
        exact (knownAt_exact a _).mp (hdoms b hb id hid)
    have hlm : (q.decode.locals.reverse.map (fun b => (b.id, b.name))) =
        (c.decode.binders.map (fun b => (b.id, b.name))) := by
      simpa [Constraint.decode, Local.decode, BendResolvedSyntax.Constraint.decode,
        BendResolvedSyntax.Binder.decode, List.map_reverse, List.map_map,
        Function.comp_def] using inp.locals_match
    exact ⟨hast, hres, hb_res, ⟨inp.boundary.decode⟩, hlm, ⟨inp.domains.decode⟩⟩
  · classical
    rintro ⟨hast, hres, hb_res, ⟨hb⟩, hlm, ⟨hdoms⟩⟩
    have hast' := Classical.choice ((BendInputValidity.native_exact a).mpr hast)
    have hres' := Classical.choice ((resolved_exact a q.support).mpr hres)
    have hb_res' : c.decode.Resolved (fun id => Nonempty (KnownAt a id)) := by
      rcases hb_res with ⟨hctx, hscope, huniq, hdom⟩
      refine ⟨(knownAt_exact a _).mpr hctx, ?_, huniq, ?_⟩
      · intro id hid
        exact (knownAt_exact a _).mpr (hscope id hid)
      · intro b hbm id hid
        exact (knownAt_exact a _).mpr (hdom b hbm id hid)
    have hb_ev := Classical.choice
      ((BendResolvedSyntax.resolution_evidence_exact (fun id => KnownAt a id) c).mpr hb_res')
    have hlm' : (q.locals.reverse.map (fun b => (b.id, FormalCD.BendName.decode b.name))) =
        (c.binders.map (fun b => (b.id, FormalCD.BendName.decode b.name))) := by
      simpa [Constraint.decode, Local.decode, BendResolvedSyntax.Constraint.decode,
        BendResolvedSyntax.Binder.decode, List.map_reverse, List.map_map,
        Function.comp_def] using hlm
    exact ⟨⟨hast', hres', hb_ev, Boundary.encode hb, hlm', Domains.encode hdoms⟩⟩

structure ResolvedConstraint (a : BendResolvedSyntax.AST) where
  boundary : BendResolvedSyntax.Constraint
  expression : Constraint
  valid : expression.Input a boundary

-- [proof->req~clafer-core-support~1]
theorem resolvedConstraint_exact (a : BendResolvedSyntax.AST) :
    Nonempty (ResolvedConstraint a) ↔
      Nonempty (Clafer.Constraints.ResolvedConstraint a.decode) := by
  constructor
  · rintro ⟨⟨c, q, h⟩⟩
    exact ⟨⟨c.decode, q.decode, (Constraint.input_exact a q c).mp ⟨h⟩⟩⟩
  · classical
    rintro ⟨⟨c', q', h'⟩⟩
    let c := BendResolvedSyntax.Constraint.encode c'
    let q := Constraint.encode q'
    have hc : c.decode = c' := BendResolvedSyntax.Constraint.decode_encode c'
    have hq : q.decode = q' := Constraint.decode_encode q'
    rw [← hc, ← hq] at h'
    exact ⟨⟨c, q, Classical.choice ((Constraint.input_exact a q c).mpr h')⟩⟩

noncomputable abbrev sigArity {ι : Type} (constraints : ι → Constraint) (i : ι) : Graph :=
  (constraints i).support.graph

-- [proof->req~clafer-core-binding~1]
noncomputable def sigArityRealization {ι : Type} (constraints : ι → Constraint) (i : ι) :
    (Code.id (sigArity constraints i)).Realization :=
  (constraints i).support.shapeRealization

-- [impl->req~clafer-core-binding~1]
noncomputable def formula {ι : Type} (constraints : ι → Constraint) {G : Graph} (i : ι)
    (binding : Code (sigArity constraints i) G) : FormulaCode ι (sigArity constraints) G :=
  ⟨i, binding⟩

-- [proof->req~clafer-core-binding~1]
@[simp] theorem formula_symbol {ι : Type} (constraints : ι → Constraint) {G : Graph} (i : ι)
    (binding : Code (sigArity constraints i) G) :
    (formula constraints i binding).symbol = i := rfl

-- [proof->req~clafer-core-binding~1]
@[simp] theorem formula_binding {ι : Type} (constraints : ι → Constraint) {G : Graph} (i : ι)
    (binding : Code (sigArity constraints i) G) :
    (formula constraints i binding).binding = binding := rfl

-- [proof->req~clafer-core-binding~1]
theorem formula_valid {ι : Type} (constraints : ι → Constraint) {G : Graph} (i : ι)
    (binding : Code (sigArity constraints i) G) (hv : binding.Valid) :
    (formula constraints i binding).Valid := hv

-- [proof->req~clafer-core-binding~1]
noncomputable def decodeCertifiedFormula {ι : Type} (constraints : ι → Constraint)
    {G : Graph} (f : FormulaCode.Certified ι (sigArity constraints) G) :
    DPGraph.Formula (Clafer.Constraints.signature (fun k => (constraints k).decode)) G.carrier :=
  Clafer.Constraints.Constraint.formula (fun k => (constraints k).decode) f.val.symbol
    (((constraints f.val.symbol).support.fromDecodeGraph).comp
      (⟨f.val.binding, f.property⟩ : Map (sigArity constraints f.val.symbol) G).toPrefunctor)

-- [proof->req~clafer-core-binding~1]
noncomputable def encodeCertifiedFormula {ι : Type} (constraints : ι → Constraint)
    {G : Graph}
    (f : DPGraph.Formula (Clafer.Constraints.signature (fun k => (constraints k).decode)) G.carrier) :
    FormulaCode.Certified ι (sigArity constraints) G :=
  let pf := ((constraints f.symbol).support.toDecodeGraph).comp f.binding
  ⟨formula constraints f.symbol (Map.fromPrefunctor pf).code, (Map.fromPrefunctor pf).valid⟩

-- [proof->req~clafer-core-binding~1]
theorem certifiedFormula_roundtrip_left {ι : Type} (constraints : ι → Constraint)
    {G : Graph} (f : FormulaCode.Certified ι (sigArity constraints) G) :
    encodeCertifiedFormula constraints (decodeCertifiedFormula constraints f) = f := by
  rcases f with ⟨⟨i, b⟩, hv⟩
  change b.Valid at hv
  apply Subtype.ext
  change formula constraints i
    (Map.fromPrefunctor (((constraints i).support.toDecodeGraph).comp
      (((constraints i).support.fromDecodeGraph).comp
        (⟨b, hv⟩ : Map (sigArity constraints i) G).toPrefunctor))).code = ⟨i, b⟩
  have hcomp : (((constraints i).support.toDecodeGraph).comp
      (((constraints i).support.fromDecodeGraph).comp
        (⟨b, hv⟩ : Map (sigArity constraints i) G).toPrefunctor)) =
      (⟨b, hv⟩ : Map (sigArity constraints i) G).toPrefunctor := by
    rw [← Prefunctor.comp_assoc, Support.toDecodeGraph_comp_fromDecodeGraph, Prefunctor.id_comp]
  rw [hcomp]
  rfl

-- [proof->req~clafer-core-binding~1]
theorem certifiedFormula_roundtrip_right {ι : Type} (constraints : ι → Constraint)
    {G : Graph}
    (f : DPGraph.Formula (Clafer.Constraints.signature (fun k => (constraints k).decode)) G.carrier) :
    decodeCertifiedFormula constraints (encodeCertifiedFormula constraints f) = f := by
  rcases f with ⟨i, b⟩
  let i₀ : ι := i
  let b₀ : (constraints i₀).support.decode.graph ⥤q G.carrier := b
  have hcomp : ((constraints i₀).support.fromDecodeGraph).comp
      (Map.fromPrefunctor (((constraints i₀).support.toDecodeGraph).comp b₀)).toPrefunctor = b₀ := by
    rw [Map.to_from, ← Prefunctor.comp_assoc, Support.fromDecodeGraph_comp_toDecodeGraph,
      Prefunctor.id_comp]
  exact congrArg (Clafer.Constraints.Constraint.formula (fun k => (constraints k).decode) i₀) hcomp

-- [proof->req~clafer-core-binding~1]
noncomputable def certifiedFormulaEquiv {ι : Type} (constraints : ι → Constraint) (G : Graph) :
    FormulaCode.Certified ι (sigArity constraints) G ≃
      DPGraph.Formula (Clafer.Constraints.signature (fun k => (constraints k).decode)) G.carrier :=
  ⟨decodeCertifiedFormula constraints, encodeCertifiedFormula constraints,
    certifiedFormula_roundtrip_left constraints, certifiedFormula_roundtrip_right constraints⟩

end Clafer.BendConstraintTyping
