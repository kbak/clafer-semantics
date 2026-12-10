module

public import Clafer.Constraints.Denotation
public import Clafer.Constraints.DenotationLaws
public import Clafer.Constraints.CollectionMeaning
public import Clafer.Constraints.Empty
public import Clafer.Constraints.DenotationDefined
public import Clafer.Constraints.DenotationSupport
public import Clafer.BendConstraintInteger

/-!
# Independent constraint denotation correspondence for Bend

SoSyM Appendix 4 D.1–D.4 / Figure 28, Appendix 6 (PDF p.34), accepted Q3
(ordinary set intersection) and Q7 (`display.version >= server.version`), and
adopted empty-collection extension `#134`, mirroring
`bend/Clafer/constraint_denotation/`.

Proves mathematical correspondence between Bend's signed integer arithmetic,
context-indexed environments, constructive finite-cardinality / collection
predicates, expression footprint observers, and relational partial denotation
and canonical `Clafer.Constraints.{Denotation, DenotationLaws,
CollectionMeaning, Empty, DenotationDefined, DenotationSupport}`:
- `BendArith`: signed arithmetic (`bendAdd`, `bendSub`, `bendNeg`, `bendLt`)
  exact against Lean `Int` (`+`, `-`, `neg`, `<`) and `bendNotLt_eq_le`,
- `BendEnvironment`: context-indexed `EnvVals` + `thisObj` equivalent to
  `Clafer.Constraints.Environment` (`closed`, `push`, `lookup`, `Admissible`),
- `BendCollection`: `HasCard` ↔ `S.Finite ∧ S.ncard = n`, `NotFinite` ↔
  `S.Infinite`, `CardResult` ↔ `finiteCard`, classical elimination of
  `DecidableOn` (`decidableOn_of_finite`), Q3 `bendCollectionOp`, and exact
  `RelImage` / `RelJoin` / `edgeRelation`,
- `BendFootprint`: `observesExtent` ↔ `v ∈ e.extents` and `observesMap` ↔
  `edge ∈ e.maps`, plus footprint congruence,
- `BendOutcome` & relational `BendDenotes`: exact bidirectional correspondence
  `Nonempty (BendDenotes m ρ e out) ↔ e.decode.denote m.toOrdinary ρ.toOrdinary = decodeOutcome out`,
  plus `BendDefined` ↔ `e.decode.Defined`, `BendHolds` ↔ `e.decode.Holds`, and
  `Universal` exact,
- `CollectionTyped`, `collection_meaning_exact`,
  `cardinality_objects_defined_exact`, `cardinality_relation_defined_exact`,
  `integerOf_singleton_defined_exact`, `all_defined_exact`,
- `Empty` laws and `VersionNavigation` denotation correspondence
  (`denote_version`, `denote_displayVersion`, `denote_serverVersion`,
  `denotation_defined`, `comparison_agrees`).
-/

@[expose] public section

universe u w

namespace Clafer.BendConstraintDenotation

open DPGraph DPGraph.Predicates
open DPGraph.BendPredicateSignature DPGraph.BendAmbientGraph DPGraph.BendNavigation
open FormalCD FormalCD.BendInteger FormalCD.BendIntegerOrder
open Clafer.BendConstraintSupport Clafer.BendConstraintTyping Clafer.BendConstraintInteger
open Clafer.Constraints

/-! ## Section 1: Signed Integer Arithmetic (`BendArith`) -/

namespace BendArith

/-- Signed difference `m - n` of two natural numbers as a `FormalCD.BendInteger.Integer`. -/
def subNatSigned (m n : Nat) : FormalCD.BendInteger.Integer :=
  if FormalCD.BendIntegerOrder.compareNat n m then
    .nonnegative (m - n)
  else
    .negative (n - m - 1)

theorem toInt_subNatSigned (m n : Nat) :
    toInt (subNatSigned m n) = (m : Int) - (n : Int) := by
  unfold subNatSigned
  cases h : FormalCD.BendIntegerOrder.compareNat n m with
  | true =>
    have hle : n ≤ m := (FormalCD.BendIntegerOrder.compareNat_exact n m).mp h
    simp only [↓reduceIte, toInt, Int.ofNat_eq_natCast]
    omega
  | false =>
    have hnot : ¬ (n ≤ m) := by
      intro hle
      have hc := (FormalCD.BendIntegerOrder.compareNat_exact n m).mpr hle
      rw [hc] at h
      cases h
    simp only [Bool.false_eq_true, ↓reduceIte, toInt, Int.negSucc_eq]
    omega

-- [impl->req~clafer-constraint-denotation~1]
/-- Signed unary negation on `FormalCD.BendInteger.Integer`. -/
def bendNeg : FormalCD.BendInteger.Integer → FormalCD.BendInteger.Integer
  | .nonnegative 0 => .nonnegative 0
  | .nonnegative (n + 1) => .negative n
  | .negative n => .nonnegative (n + 1)

-- [impl->req~clafer-constraint-denotation~1]
/-- Signed addition on `FormalCD.BendInteger.Integer`. -/
def bendAdd : FormalCD.BendInteger.Integer → FormalCD.BendInteger.Integer →
    FormalCD.BendInteger.Integer
  | .nonnegative m, .nonnegative n => .nonnegative (m + n)
  | .negative m, .negative n => .negative (m + n + 1)
  | .nonnegative m, .negative n => subNatSigned m (n + 1)
  | .negative m, .nonnegative n => subNatSigned n (m + 1)

-- [impl->req~clafer-constraint-denotation~1]
/-- Signed subtraction on `FormalCD.BendInteger.Integer`. -/
def bendSub (a b : FormalCD.BendInteger.Integer) : FormalCD.BendInteger.Integer :=
  bendAdd a (bendNeg b)

-- [impl->req~clafer-constraint-denotation~1]
/-- Structural strict integer less-than on `FormalCD.BendInteger.Integer`. -/
def bendLt (a b : FormalCD.BendInteger.Integer) : Bool :=
  Clafer.BendConstraintInteger.intLt a b

-- [impl->req~clafer-constraint-denotation~1]
/-- Dispatch for core arithmetic operators (`add` / `subtract`). -/
def bendArith (op : Clafer.Constraints.Arithmetic)
    (a b : FormalCD.BendInteger.Integer) : FormalCD.BendInteger.Integer :=
  match op with
  | .add => bendAdd a b
  | .subtract => bendSub a b

-- [proof->req~clafer-constraint-denotation~1]
@[simp] theorem toInt_bendNeg (x : FormalCD.BendInteger.Integer) :
    toInt (bendNeg x) = -toInt x := by
  cases x with
  | nonnegative n =>
    cases n with
    | zero => rfl
    | succ k => simp [bendNeg, toInt, Int.negSucc_eq]
  | negative n =>
    simp [bendNeg, toInt, Int.negSucc_eq]

-- [proof->req~clafer-constraint-denotation~1]
@[simp] theorem toInt_bendAdd (a b : FormalCD.BendInteger.Integer) :
    toInt (bendAdd a b) = toInt a + toInt b := by
  cases a <;> cases b <;>
    simp only [bendAdd, toInt_subNatSigned] <;>
    simp [toInt, Int.negSucc_eq] <;> omega

-- [proof->req~clafer-constraint-denotation~1]
@[simp] theorem toInt_bendSub (a b : FormalCD.BendInteger.Integer) :
    toInt (bendSub a b) = toInt a - toInt b := by
  simp [bendSub, Int.sub_eq_add_neg]

-- [proof->req~clafer-constraint-denotation~1]
@[simp] theorem toInt_bendArith (op : Clafer.Constraints.Arithmetic)
    (a b : FormalCD.BendInteger.Integer) :
    toInt (bendArith op a b) =
      match op with
      | .add => toInt a + toInt b
      | .subtract => toInt a - toInt b := by
  cases op <;> simp [bendArith]

-- [proof->req~clafer-constraint-denotation~1]
theorem bendLt_exact (a b : FormalCD.BendInteger.Integer) :
    bendLt a b = true ↔ toInt a < toInt b :=
  Clafer.BendConstraintInteger.intLt_exact a b

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Negated strict less-than (`!bendLt a b`) equals `compare b a` (`b ≤ a`). -/
theorem bendNotLt_eq_le (a b : FormalCD.BendInteger.Integer) :
    (!bendLt a b) = FormalCD.BendIntegerOrder.compare b a :=
  Clafer.BendConstraintInteger.intLt_not_eq_le a b

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem bendNotLt_iff_le (a b : FormalCD.BendInteger.Integer) :
    (!bendLt a b) = true ↔ toInt b ≤ toInt a := by
  rw [bendNotLt_eq_le, FormalCD.BendIntegerOrder.compare_exact]

theorem bendNeg_fromInt (x : Int) : bendNeg (fromInt x) = fromInt (-x) :=
  FormalCD.BendInteger.integerEquiv.injective (by simp [FormalCD.BendInteger.integerEquiv])

theorem bendAdd_fromInt (x y : Int) : bendAdd (fromInt x) (fromInt y) = fromInt (x + y) :=
  FormalCD.BendInteger.integerEquiv.injective (by simp [FormalCD.BendInteger.integerEquiv])

theorem bendSub_fromInt (x y : Int) : bendSub (fromInt x) (fromInt y) = fromInt (x - y) :=
  FormalCD.BendInteger.integerEquiv.injective (by simp [FormalCD.BendInteger.integerEquiv])

theorem bendLt_fromInt (x y : Int) : bendLt (fromInt x) (fromInt y) = true ↔ x < y := by
  rw [bendLt_exact, to_from, to_from]

end BendArith

noncomputable section

/-! ## Section 2: Context-Indexed Environments (`BendEnvironment`) -/

-- [impl->req~clafer-constraint-environments~1]
/-- Context-indexed tuple of bound object values mirroring Bend's lexical
environment stack (`EnvVals`). -/
inductive EnvVals {s : BendConstraintSupport.Support} (U : Type u) :
    List (BendConstraintTyping.Local s) → Type u where
  | nil : EnvVals U []
  | cons {b : BendConstraintTyping.Local s} {Γ : List (BendConstraintTyping.Local s)}
      (head : U) (tail : EnvVals U Γ) : EnvVals U (b :: Γ)

namespace EnvVals

variable {s : BendConstraintSupport.Support} {U : Type u}

def head {b : BendConstraintTyping.Local s} {Γ : List (BendConstraintTyping.Local s)}
    (vals : EnvVals U (b :: Γ)) : U :=
  match vals with
  | .cons h _ => h

def tail {b : BendConstraintTyping.Local s} {Γ : List (BendConstraintTyping.Local s)}
    (vals : EnvVals U (b :: Γ)) : EnvVals U Γ :=
  match vals with
  | .cons _ t => t

-- [impl->req~clafer-constraint-environments~1]
/-- Positional variable lookup in `EnvVals`, defined directly via `Var.rec`. -/
def lookup {Γ : List (BendConstraintTyping.Local s)} {x : s.Vertex}
    (v : BendConstraintTyping.Var Γ x) : EnvVals U Γ → U :=
  @BendConstraintTyping.Var.rec s (fun Γ _ _ => EnvVals U Γ → U)
    (fun vals => vals.head)
    (fun _ ih vals => ih vals.tail)
    Γ x v

@[simp] theorem lookup_here {b : BendConstraintTyping.Local s}
    {Γ : List (BendConstraintTyping.Local s)} (h : U) (t : EnvVals U Γ) :
    lookup .here (.cons (b := b) h t) = h := rfl

@[simp] theorem lookup_there {b : BendConstraintTyping.Local s}
    {Γ : List (BendConstraintTyping.Local s)} {x : s.Vertex}
    (v : BendConstraintTyping.Var Γ x) (h : U) (t : EnvVals U Γ) :
    lookup (.there v) (.cons (b := b) h t) = lookup v t := rfl

theorem lookup_of_heq {Γ₁ Γ₂ : List (BendConstraintTyping.Local s)} {x₁ x₂ : s.Vertex}
    (hΓ : Γ₁ = Γ₂) (hx : x₁ = x₂)
    {vals₁ : EnvVals U Γ₁} {vals₂ : EnvVals U Γ₂} (hvals : vals₁ ≍ vals₂)
    {v₁ : BendConstraintTyping.Var Γ₁ x₁} {v₂ : BendConstraintTyping.Var Γ₂ x₂}
    (hv : v₁ ≍ v₂) :
    lookup v₁ vals₁ = lookup v₂ vals₂ := by
  subst hΓ; subst hx
  cases eq_of_heq hvals
  cases eq_of_heq hv
  rfl

/-- Construct an `EnvVals` stack from a positional lookup function via `List.rec`. -/
def ofFn : (Γ : List (BendConstraintTyping.Local s)) →
    (∀ {x : s.Vertex}, BendConstraintTyping.Var Γ x → U) → EnvVals U Γ :=
  @List.rec (BendConstraintTyping.Local s)
    (fun Γ => (∀ {x : s.Vertex}, BendConstraintTyping.Var Γ x → U) → EnvVals U Γ)
    (fun _ => .nil)
    (fun _ _ ih f => .cons (f .here) (ih (fun v => f (.there v))))

@[simp] theorem lookup_ofFn {Γ : List (BendConstraintTyping.Local s)}
    (f : ∀ {x : s.Vertex}, BendConstraintTyping.Var Γ x → U)
    {x : s.Vertex} (v : BendConstraintTyping.Var Γ x) :
    lookup v (ofFn Γ f) = f v := by
  induction v with
  | here => rfl
  | there w ih => exact ih (fun u => f (.there u))

@[simp] theorem ofFn_lookup {Γ : List (BendConstraintTyping.Local s)} (vals : EnvVals U Γ) :
    ofFn Γ (fun v => lookup v vals) = vals := by
  induction vals with
  | nil => rfl
  | cons h t ih => exact congrArg (EnvVals.cons h) ih

-- [impl->req~clafer-constraint-environments~1]
/-- Entrywise admissibility of `EnvVals` against a `BendIntegerBinding`,
defined via `EnvVals.rec`. -/
def Admissible (m : BendIntegerBinding.{u,w} s U)
    {Γ : List (BendConstraintTyping.Local s)} (vals : EnvVals U Γ) : Type u :=
  @EnvVals.rec s U (fun _ _ => Type u)
    PUnit
    (fun {b _} head _ ih => (m.model.vertex b.element).Contains head × ih)
    Γ vals

def admissibleLookup {m : BendIntegerBinding.{u,w} s U}
    {Γ : List (BendConstraintTyping.Local s)} {x : s.Vertex}
    (v : BendConstraintTyping.Var Γ x) :
    (vals : EnvVals U Γ) → Admissible m vals → (m.model.vertex x).Contains (lookup v vals) :=
  @BendConstraintTyping.Var.rec s
    (fun Γ x v => (vals : EnvVals U Γ) → Admissible m vals →
      (m.model.vertex x).Contains (lookup v vals))
    (fun vals adm => match vals, adm with | .cons _ _, ⟨h, _⟩ => h)
    (fun _ ih vals adm => match vals, adm with | .cons _ t, ⟨_, rest⟩ => ih t rest)
    Γ x v

end EnvVals

-- [impl->req~clafer-constraint-environments~1]
/-- Bend constraint evaluation environment: one context object `thisObj` and
a context-indexed stack `vals` of singleton bound objects. -/
@[ext] structure BendEnvironment (s : BendConstraintSupport.Support) (U : Type u)
    (Γ : List (BendConstraintTyping.Local s)) where
  thisObj : U
  vals : EnvVals U Γ

namespace BendEnvironment

variable {s : BendConstraintSupport.Support} {U : Type u}

-- [impl->req~clafer-constraint-environments~1]
def closed (x : U) : BendEnvironment s U [] :=
  ⟨x, .nil⟩

-- [impl->req~clafer-constraint-environments~1]
def push {Γ : List (BendConstraintTyping.Local s)}
    (ρ : BendEnvironment s U Γ) (b : BendConstraintTyping.Local s) (x : U) :
    BendEnvironment s U (b :: Γ) :=
  ⟨ρ.thisObj, .cons x ρ.vals⟩

-- [impl->req~clafer-constraint-environments~1]
def lookup {Γ : List (BendConstraintTyping.Local s)}
    (ρ : BendEnvironment s U Γ) {x : s.Vertex} (v : BendConstraintTyping.Var Γ x) : U :=
  ρ.vals.lookup v

@[simp] theorem push_thisObj {Γ} (ρ : BendEnvironment s U Γ)
    (b : BendConstraintTyping.Local s) (x : U) :
    (ρ.push b x).thisObj = ρ.thisObj := rfl

@[simp] theorem push_here {Γ} (ρ : BendEnvironment s U Γ)
    (b : BendConstraintTyping.Local s) (x : U) :
    (ρ.push b x).lookup .here = x := rfl

@[simp] theorem push_there {Γ} (ρ : BendEnvironment s U Γ)
    (b : BendConstraintTyping.Local s) (x : U)
    {y : s.Vertex} (v : BendConstraintTyping.Var Γ y) :
    (ρ.push b x).lookup (.there v) = ρ.lookup v := rfl

-- [impl->req~clafer-constraint-environments~1]
/-- Decode a `BendEnvironment` into a canonical `Clafer.Constraints.Environment`. -/
def toOrdinary {Γ : List (BendConstraintTyping.Local s)} (ρ : BendEnvironment s U Γ) :
    Clafer.Constraints.Environment s.decode U (Γ.map BendConstraintTyping.Local.decode) where
  this := ρ.thisObj
  lookup := fun {_} v' =>
    ρ.lookup (BendConstraintTyping.Var.castVar (localList_encode_decode Γ) rfl
      (BendConstraintTyping.Var.encodeAux v'))

-- [impl->req~clafer-constraint-environments~1]
/-- Represent any canonical `Clafer.Constraints.Environment` over decoded locals
as a `BendEnvironment`. -/
def ofOrdinary {Γ : List (BendConstraintTyping.Local s)}
    (ρ : Clafer.Constraints.Environment s.decode U (Γ.map BendConstraintTyping.Local.decode)) :
    BendEnvironment s U Γ where
  thisObj := ρ.this
  vals := EnvVals.ofFn Γ (fun v => ρ.lookup v.decode)

-- [proof->req~clafer-constraint-environments~1]
@[simp] theorem toOrdinary_this {Γ} (ρ : BendEnvironment s U Γ) :
    ρ.toOrdinary.this = ρ.thisObj := rfl

-- [proof->req~clafer-constraint-environments~1]
@[simp] theorem toOrdinary_closed (x : U) :
    (closed (s := s) x).toOrdinary = Clafer.Constraints.Environment.closed x := by
  apply Clafer.Constraints.Environment.ext
  · rfl
  · funext u v
    exact nomatch v

-- [proof->req~clafer-constraint-environments~1]
@[simp] theorem toOrdinary_lookup_decode {Γ} (ρ : BendEnvironment s U Γ)
    {x : s.Vertex} (v : BendConstraintTyping.Var Γ x) :
    ρ.toOrdinary.lookup v.decode = ρ.lookup v := by
  unfold toOrdinary lookup
  exact EnvVals.lookup_of_heq rfl (encodeVertex_decodeVertex x) HEq.rfl
    ((BendConstraintTyping.Var.castVar_heq _ _ _).trans
      (BendConstraintTyping.Var.encodeAux_decode_heq v))

private theorem castVar_encodeAux_here {b : BendConstraintTyping.Local s}
    {Γ : List (BendConstraintTyping.Local s)} :
    BendConstraintTyping.Var.castVar (localList_encode_decode (b :: Γ)) rfl
      (BendConstraintTyping.Var.encodeAux
        (@Clafer.Constraints.Var.here s.decode b.decode
          (Γ.map BendConstraintTyping.Local.decode))) ≍
      (@BendConstraintTyping.Var.here s b Γ) := by
  refine (BendConstraintTyping.Var.castVar_heq _ _ _).trans ?_
  change @BendConstraintTyping.Var.here s (BendConstraintTyping.Local.encode b.decode)
    ((Γ.map BendConstraintTyping.Local.decode).map BendConstraintTyping.Local.encode) ≍
    @BendConstraintTyping.Var.here s b Γ
  rw [BendConstraintTyping.Local.encode_decode, localList_encode_decode]

private theorem castVar_encodeAux_there {b : BendConstraintTyping.Local s}
    {Γ : List (BendConstraintTyping.Local s)} {u : s.decode.Vertex}
    (w' : Clafer.Constraints.Var (Γ.map BendConstraintTyping.Local.decode) u) :
    BendConstraintTyping.Var.castVar (localList_encode_decode (b :: Γ)) rfl
      (BendConstraintTyping.Var.encodeAux
        (@Clafer.Constraints.Var.there s.decode b.decode
          (Γ.map BendConstraintTyping.Local.decode) u w')) ≍
      (@BendConstraintTyping.Var.there s b Γ (encodeVertex u)
        (BendConstraintTyping.Var.castVar (localList_encode_decode Γ) rfl
          (BendConstraintTyping.Var.encodeAux w'))) := by
  refine (BendConstraintTyping.Var.castVar_heq _ _ _).trans ?_
  dsimp only [BendConstraintTyping.Var.encodeAux]
  have hw := (BendConstraintTyping.Var.castVar_heq (localList_encode_decode Γ) rfl
    (BendConstraintTyping.Var.encodeAux w')).symm
  generalize BendConstraintTyping.Var.encodeAux w' = ew at hw ⊢
  generalize BendConstraintTyping.Var.castVar (localList_encode_decode Γ) rfl ew = cw at hw ⊢
  revert cw hw ew
  change ∀ (ew : BendConstraintTyping.Var
      ((Γ.map BendConstraintTyping.Local.decode).map BendConstraintTyping.Local.encode)
      (encodeVertex u))
    (cw : BendConstraintTyping.Var Γ (encodeVertex u)),
    ew ≍ cw →
      @BendConstraintTyping.Var.there s (BendConstraintTyping.Local.encode b.decode) _ _ ew ≍
        @BendConstraintTyping.Var.there s b Γ _ cw
  rw [BendConstraintTyping.Local.encode_decode, localList_encode_decode]
  intro ew cw hw
  cases eq_of_heq hw
  rfl

-- [proof->req~clafer-constraint-environments~1]
@[simp] theorem toOrdinary_push {Γ} (ρ : BendEnvironment s U Γ)
    (b : BendConstraintTyping.Local s) (x : U) :
    (ρ.push b x).toOrdinary = ρ.toOrdinary.push b.decode x := by
  apply Clafer.Constraints.Environment.ext
  · rfl
  · funext u v'
    cases v' with
    | here =>
      change (ρ.push b x).vals.lookup _ = x
      have h := EnvVals.lookup_of_heq (vals₁ := (ρ.push b x).vals) (vals₂ := (ρ.push b x).vals)
        rfl (encodeVertex_decodeVertex b.element) HEq.rfl (castVar_encodeAux_here (b := b) (Γ := Γ))
      exact h
    | there w' =>
      change (ρ.push b x).vals.lookup _ = ρ.toOrdinary.lookup w'
      have h := EnvVals.lookup_of_heq (vals₁ := (ρ.push b x).vals) (vals₂ := (ρ.push b x).vals)
        rfl rfl HEq.rfl (castVar_encodeAux_there (b := b) (Γ := Γ) w')
      exact h

-- [proof->req~clafer-constraint-environments~1]
@[simp] theorem ofOrdinary_toOrdinary {Γ} (ρ : BendEnvironment s U Γ) :
    ofOrdinary ρ.toOrdinary = ρ := by
  apply BendEnvironment.ext
  · rfl
  · change EnvVals.ofFn Γ (fun v => ρ.toOrdinary.lookup v.decode) = ρ.vals
    have hf : (fun {x : s.Vertex} (v : BendConstraintTyping.Var Γ x) =>
        ρ.toOrdinary.lookup v.decode) = (fun {x : s.Vertex} (v : BendConstraintTyping.Var Γ x) =>
        ρ.vals.lookup v) := by
      funext x v
      exact toOrdinary_lookup_decode ρ v
    rw [hf]
    exact EnvVals.ofFn_lookup ρ.vals

-- [proof->req~clafer-constraint-environments~1]
@[simp] theorem toOrdinary_ofOrdinary {Γ : List (BendConstraintTyping.Local s)}
    (ρ : Clafer.Constraints.Environment s.decode U (Γ.map BendConstraintTyping.Local.decode)) :
    (ofOrdinary ρ).toOrdinary = ρ := by
  apply Clafer.Constraints.Environment.ext
  · rfl
  · funext u v'
    change (EnvVals.ofFn Γ (fun v => ρ.lookup v.decode)).lookup _ = ρ.lookup v'
    rw [EnvVals.lookup_ofFn]
    have hdec : (BendConstraintTyping.Var.castVar (localList_encode_decode Γ) rfl
        (BendConstraintTyping.Var.encodeAux v')).decode ≍ v' :=
      (BendConstraintTyping.Var.decode_castVar_heq _ _ _).trans
        (BendConstraintTyping.Var.decode_encodeAux_heq v')
    have hlookup : ∀ {u₁ u₂ : s.decode.Vertex} (hu : u₁ = u₂)
        {w₁ : Clafer.Constraints.Var (Γ.map BendConstraintTyping.Local.decode) u₁}
        {w₂ : Clafer.Constraints.Var (Γ.map BendConstraintTyping.Local.decode) u₂},
        w₁ ≍ w₂ → ρ.lookup w₁ = ρ.lookup w₂ := by
      rintro _ _ rfl _ _ hw
      cases eq_of_heq hw
      rfl
    exact hlookup (decodeVertex_encodeVertex u) hdec

-- [proof->req~clafer-constraint-environments~1]
/-- Exact equivalence between context-indexed Bend environments and canonical
`Clafer.Constraints.Environment`. -/
def equiv (s : BendConstraintSupport.Support) (U : Type u)
    (Γ : List (BendConstraintTyping.Local s)) :
    BendEnvironment s U Γ ≃
      Clafer.Constraints.Environment s.decode U (Γ.map BendConstraintTyping.Local.decode) :=
  ⟨toOrdinary, ofOrdinary, ofOrdinary_toOrdinary, toOrdinary_ofOrdinary⟩

-- [impl->req~clafer-constraint-environments~1]
/-- Admissibility of a `BendEnvironment` in a `BendIntegerBinding`: `thisObj`
belongs to the context vertex and every bound variable belongs to its declared
element vertex. -/
structure Admissible {Γ : List (BendConstraintTyping.Local s)}
    (ρ : BendEnvironment s U Γ) (m : BendIntegerBinding.{u,w} s U) : Type u where
  thisMem : (m.model.vertex s.context).Contains ρ.thisObj
  valsMem : ρ.vals.Admissible m

-- [proof->req~clafer-constraint-environments~1]
def closed_admissible {m : BendIntegerBinding.{u,w} s U} {x : U}
    (hx : (m.model.vertex s.context).Contains x) :
    (closed (s := s) x).Admissible m :=
  ⟨hx, PUnit.unit⟩

-- [proof->req~clafer-constraint-environments~1]
def push_admissible {Γ} {ρ : BendEnvironment s U Γ}
    {m : BendIntegerBinding.{u,w} s U} (h : ρ.Admissible m)
    (b : BendConstraintTyping.Local s) {x : U}
    (hx : (m.model.vertex b.element).Contains x) :
    (ρ.push b x).Admissible m :=
  ⟨h.thisMem, hx, h.valsMem⟩

def admissible_lookup {Γ} {ρ : BendEnvironment s U Γ}
    {m : BendIntegerBinding.{u,w} s U} (h : ρ.Admissible m)
    {x : s.Vertex} (v : BendConstraintTyping.Var Γ x) :
    (m.model.vertex x).Contains (ρ.lookup v) :=
  EnvVals.admissibleLookup v ρ.vals h.valsMem

private theorem envVals_admissible_of_mem {m : BendIntegerBinding.{u,w} s U} :
    {Γ : List (BendConstraintTyping.Local s)} → (vals : EnvVals U Γ) →
    (∀ {x : s.Vertex} (v : BendConstraintTyping.Var Γ x),
      vals.lookup v ∈ (m.model.vertex x).extent) →
    Nonempty (vals.Admissible m)
  | [], .nil, _ => ⟨PUnit.unit⟩
  | b :: _, .cons head tail, hmem => by
    obtain ⟨hh⟩ := (BendAmbientGraph.Vertex.contains_exact _ head).mpr (hmem .here)
    obtain ⟨ht⟩ := envVals_admissible_of_mem tail (fun v => hmem (.there v))
    exact ⟨⟨hh, ht⟩⟩

-- [proof->req~clafer-constraint-environments~1]
/-- Exact equivalence between Bend environment admissibility and canonical
`Clafer.Constraints.Environment.Admissible`. -/
theorem admissible_exact {Γ : List (BendConstraintTyping.Local s)}
    (ρ : BendEnvironment s U Γ) (m : BendIntegerBinding.{u,w} s U) :
    Nonempty (ρ.Admissible m) ↔ ρ.toOrdinary.Admissible m.toOrdinary := by
  constructor
  · rintro ⟨h⟩
    refine ⟨?_, ?_⟩
    · have hmem : ρ.thisObj ∈ (m.model.vertex s.context).extent :=
        (BendAmbientGraph.Vertex.contains_exact _ ρ.thisObj).mp ⟨h.thisMem⟩
      have hobj : (m.toOrdinary.model.obj s.decode.context : Set U) =
          (m.model.vertex s.context).extent :=
        m.model.decodePrefunctor_obj_decode m.model_valid m.admitted s.context
      exact hobj.symm ▸ hmem
    · intro u v'
      let v : BendConstraintTyping.Var Γ (encodeVertex u) :=
        BendConstraintTyping.Var.castVar (localList_encode_decode Γ) rfl
          (BendConstraintTyping.Var.encodeAux v')
      have hc := admissible_lookup h v
      have hmem : ρ.lookup v ∈ (m.model.vertex (encodeVertex u)).extent :=
        (BendAmbientGraph.Vertex.contains_exact _ _).mp ⟨hc⟩
      have hobj : (m.toOrdinary.model.obj u : Set U) =
          (m.model.vertex (encodeVertex u)).extent :=
        m.model.decodePrefunctor_obj m.model_valid m.admitted u
      exact hobj.symm ▸ hmem
  · rintro ⟨hthis, hvals⟩
    have hobjCtx : (m.toOrdinary.model.obj s.decode.context : Set U) =
        (m.model.vertex s.context).extent :=
      m.model.decodePrefunctor_obj_decode m.model_valid m.admitted s.context
    obtain ⟨hctx⟩ := (BendAmbientGraph.Vertex.contains_exact _ ρ.thisObj).mpr (hobjCtx ▸ hthis)
    obtain ⟨hv⟩ := envVals_admissible_of_mem (m := m) ρ.vals (by
      intro x v
      have hobjX : (m.toOrdinary.model.obj (decodeVertex x) : Set U) =
          (m.model.vertex x).extent :=
        m.model.decodePrefunctor_obj_decode m.model_valid m.admitted x
      have hv' := hvals (decodeVertex x) v.decode
      rw [toOrdinary_lookup_decode] at hv'
      exact hobjX ▸ hv')
    exact ⟨⟨hctx, hv⟩⟩

end BendEnvironment

/-! ## Section 3: Finite Cardinality, Decidability Elimination, and Collection Operations (`BendCollection`) -/

namespace BendCollection

-- [impl->req~clafer-constraint-denotation~1]
/-- Constructive finite cardinality witness: an injective enumeration of `S`
indexed by `Index n` covering every member of `S`. -/
structure HasCard {A : Type u} (S : Set A) (n : Nat) : Type u where
  enum : Index n → A
  mem : ∀ i : Index n, enum i ∈ S
  inj : ∀ i j : Index n, enum i = enum j → i = j
  cover : ∀ a : A, a ∈ S → { i : Index n // enum i = a }

-- [proof->req~clafer-constraint-denotation~1]
/-- Exact correspondence between Bend's `HasCard S n` and Mathlib's
`S.Finite ∧ S.ncard = n`. -/
theorem hasCard_exact {A : Type u} (S : Set A) (n : Nat) :
    Nonempty (HasCard S n) ↔ S.Finite ∧ S.ncard = n := by
  constructor
  · rintro ⟨h⟩
    let e : Fin n ≃ S :=
      { toFun := fun i => ⟨h.enum (indexOfFin i), h.mem (indexOfFin i)⟩
        invFun := fun a => indexToFin (h.cover a.val a.property).val
        left_inv := fun i => by
          dsimp
          have heq := h.inj
            (h.cover (h.enum (indexOfFin i)) (h.mem (indexOfFin i))).val
            (indexOfFin i)
            (h.cover (h.enum (indexOfFin i)) (h.mem (indexOfFin i))).property
          rw [heq, indexToFin_ofFin]
        right_inv := fun a => Subtype.ext (by
          dsimp
          rw [indexOfFin_toFin]
          exact (h.cover a.val a.property).property) }
    have hfin : S.Finite := Set.finite_coe_iff.mp (Finite.of_equiv (Fin n) e)
    have hcard : S.ncard = n := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_fin]
    exact ⟨hfin, hcard⟩
  · rintro ⟨hfin, hcard⟩
    have : Fintype S := hfin.fintype
    have hfcard : Fintype.card S = n := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      exact hcard
    let e : Fin n ≃ S := (Fintype.equivFinOfCardEq hfcard).symm
    refine ⟨⟨fun i => (e (indexToFin i)).val,
      fun i => (e (indexToFin i)).property,
      fun i j hij => indexToFin_injective (e.injective (Subtype.ext hij)),
      fun a ha => ⟨indexOfFin (e.symm ⟨a, ha⟩), ?_⟩⟩⟩
    rw [indexToFin_ofFin, Equiv.apply_symm_apply]

-- [impl->req~clafer-constraint-denotation~1]
/-- Refutation of every finite enumeration of `S`. -/
def NotFinite {A : Type u} (S : Set A) : Type u :=
  ∀ n : Nat, HasCard S n → Empty

-- [proof->req~clafer-constraint-denotation~1]
/-- Exact correspondence between Bend's `NotFinite S` and `S.Infinite`. -/
theorem notFinite_exact {A : Type u} (S : Set A) :
    Nonempty (NotFinite S) ↔ S.Infinite := by
  constructor
  · rintro ⟨nf⟩ hfin
    obtain ⟨hc⟩ := (hasCard_exact S S.ncard).mpr ⟨hfin, rfl⟩
    exact Empty.elim (nf S.ncard hc)
  · intro hinf
    exact ⟨fun n hc => False.elim (hinf ((hasCard_exact S n).mp ⟨hc⟩).1)⟩

-- [proof->req~clafer-constraint-denotation~1]
/-- Any injection `Nat → S` yields a `NotFinite S` witness. -/
theorem notFinite_of_injection {A : Type u} {S : Set A} (f : Nat → A)
    (hmem : ∀ k, f k ∈ S) (hinj : Function.Injective f) :
    Nonempty (NotFinite S) := by
  rw [notFinite_exact]
  exact Set.infinite_of_injective_forall_mem hinj hmem

-- [impl->req~clafer-constraint-denotation~1]
/-- Relational cardinality result: `some (.nonnegative n)` with `HasCard S n`,
or `none` with `NotFinite S`. -/
inductive CardResult {A : Type u} (S : Set A) :
    Option FormalCD.BendInteger.Integer → Type u where
  | finite (n : Nat) (h : HasCard S n) : CardResult S (some (.nonnegative n))
  | infinite (h : NotFinite S) : CardResult S none

-- [proof->req~clafer-constraint-denotation~1]
/-- Exact correspondence between Bend's `CardResult` and canonical `finiteCard`. -/
theorem cardResult_exact {A : Type u} (S : Set A)
    (res : Option FormalCD.BendInteger.Integer) :
    Nonempty (CardResult S res) ↔
      Clafer.Constraints.finiteCard S = res.map (fun k => ULift.up (toInt k)) := by
  constructor
  · rintro ⟨h⟩
    cases h with
    | finite n hc =>
      obtain ⟨hfin, hnc⟩ := (hasCard_exact S n).mp ⟨hc⟩
      rw [finiteCard_finite S hfin, hnc]
      rfl
    | infinite hnf =>
      have hinf := (notFinite_exact S).mp ⟨hnf⟩
      rw [finiteCard_infinite S hinf]
      rfl
  · intro h
    by_cases hfin : S.Finite
    · rw [finiteCard_finite S hfin] at h
      cases res with
      | none => simp at h
      | some k =>
        simp only [Option.map_some, Option.some.injEq, ULift.up.injEq] at h
        have hk : k = .nonnegative S.ncard :=
          FormalCD.BendInteger.integerEquiv.injective (by
            change toInt k = toInt (.nonnegative S.ncard)
            exact h.symm)
        subst hk
        obtain ⟨hc⟩ := (hasCard_exact S S.ncard).mpr ⟨hfin, rfl⟩
        exact ⟨.finite S.ncard hc⟩
    · have hinf : S.Infinite := hfin
      rw [finiteCard_infinite S hinf] at h
      cases res with
      | none =>
        obtain ⟨hnf⟩ := (notFinite_exact S).mpr hinf
        exact ⟨.infinite hnf⟩
      | some _ => simp at h

-- [proof->req~clafer-constraint-denotation~1]
theorem cardResult_unique {A : Type u} (S : Set A)
    {a b : Option FormalCD.BendInteger.Integer}
    (ha : CardResult S a) (hb : CardResult S b) : a = b := by
  have heq := ((cardResult_exact S a).mp ⟨ha⟩).symm.trans ((cardResult_exact S b).mp ⟨hb⟩)
  cases a <;> cases b <;>
    simp_all only [Option.map_none, Option.map_some, Option.some.injEq, ULift.up.injEq,
      reduceCtorEq]
  rename_i a b
  exact FormalCD.BendInteger.integerEquiv.injective heq

-- [impl->req~clafer-constraint-denotation~1]
/-- Constructive decidability of a predicate on members of `S`, as required in
Bend when filtering a finite enumeration to a subset. -/
def DecidableOn {A : Type u} (S : Set A) (P : A → Prop) : Type u :=
  ∀ a : A, a ∈ S → PSum (P a) (¬ P a)

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Classical elimination of Bend's `DecidableOn` side-condition on any finite
(indeed arbitrary) set. -/
theorem decidableOn_of_finite {A : Type u} (S : Set A) (P : A → Prop)
    (_hf : S.Finite) : Nonempty (DecidableOn S P) := by
  classical
  exact ⟨fun a _ => if h : P a then .inl h else .inr h⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem decidableOn_elim {A : Type u} (S : Set A) (P : A → Prop) {Q : Prop} :
    (DecidableOn S P → Q) ↔ Q := by
  classical
  exact ⟨fun f => f (fun a _ => if h : P a then .inl h else .inr h), fun hq _ => hq⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem hasCard_subset {A : Type u} {S T : Set A} {n : Nat}
    (hS : HasCard S n) (hsub : T ⊆ S) :
    ∃ m : Nat, Nonempty (HasCard T m) := by
  have hfin : T.Finite := ((hasCard_exact S n).mp ⟨hS⟩).1.subset hsub
  exact ⟨T.ncard, (hasCard_exact T T.ncard).mpr ⟨hfin, rfl⟩⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem hasCard_prod {A B : Type u} {S : Set A} {T : Set B} {m n : Nat}
    (hS : HasCard S m) (hT : HasCard T n) :
    Nonempty (HasCard (S ×ˢ T) (m * n)) := by
  obtain ⟨hfS, hcS⟩ := (hasCard_exact S m).mp ⟨hS⟩
  obtain ⟨hfT, hcT⟩ := (hasCard_exact T n).mp ⟨hT⟩
  refine (hasCard_exact (S ×ˢ T) (m * n)).mpr ⟨hfS.prod hfT, ?_⟩
  rw [Set.ncard_prod, hcS, hcT]

-- [impl->req~clafer-constraint-denotation~1]
/-- Bend predicate-level collection operators with accepted Q3 ordinary
intersection. -/
def bendCollectionOp {A : Type u} (op : Clafer.Constraints.SetOp)
    (S T : Set A) : Set A :=
  match op with
  | .union => {x | x ∈ S ∨ x ∈ T}
  | .difference => {x | x ∈ S ∧ x ∉ T}
  | .intersection => {x | x ∈ S ∧ x ∈ T}

-- [proof->req~clafer-constraint-denotation~1]
theorem collectionOp_exact {A : Type u} (op : Clafer.Constraints.SetOp)
    (S T : Set A) :
    bendCollectionOp op S T = Clafer.Constraints.collectionOp op S T := by
  cases op <;> rfl

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem collectionOp_intersection_q3 {A : Type u} (S T : Set A) (x : A) :
    x ∈ bendCollectionOp .intersection S T ↔ x ∈ S ∧ x ∈ T :=
  Iff.rfl

-- [impl->req~clafer-constraint-denotation~1]
/-- Constructive relational image witness (`y ∈ S . R`). -/
structure RelImage {U : Type u} (S : Set U) (R : Set (U × U)) (y : U) : Type u where
  src : U
  memSrc : src ∈ S
  memRel : (src, y) ∈ R

-- [impl->req~clafer-constraint-denotation~1]
/-- Constructive relational composition witness (`p ∈ R₁ . R₂`). -/
structure RelJoin {U : Type u} (R₁ R₂ : Set (U × U)) (p : U × U) : Type u where
  mid : U
  memLeft : (p.1, mid) ∈ R₁
  memRight : (mid, p.2) ∈ R₂

def relImageSet {U : Type u} (S : Set U) (R : Set (U × U)) : Set U :=
  {y | Nonempty (RelImage S R y)}

def relJoinSet {U : Type u} (R₁ R₂ : Set (U × U)) : Set (U × U) :=
  {p | Nonempty (RelJoin R₁ R₂ p)}

-- [proof->req~clafer-constraint-denotation~1]
theorem relImage_exact {U : Type u} (S : Set U) (R : Set (U × U)) (y : U) :
    Nonempty (RelImage S R y) ↔ y ∈ relationalImage S R := by
  constructor
  · rintro ⟨⟨x, hx, hxy⟩⟩
    exact ⟨x, hx, hxy⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨⟨x, hx, hxy⟩⟩

-- [proof->req~clafer-constraint-denotation~1]
theorem relImageSet_exact {U : Type u} (S : Set U) (R : Set (U × U)) :
    relImageSet S R = relationalImage S R := by
  ext y
  exact relImage_exact S R y

-- [proof->req~clafer-constraint-denotation~1]
theorem relJoin_exact {U : Type u} (R₁ R₂ : Set (U × U)) (p : U × U) :
    Nonempty (RelJoin R₁ R₂ p) ↔ p ∈ relationalJoin R₁ R₂ := by
  constructor
  · rintro ⟨⟨mid, hl, hr⟩⟩
    exact ⟨mid, hl, hr⟩
  · rintro ⟨mid, hl, hr⟩
    exact ⟨⟨mid, hl, hr⟩⟩

-- [proof->req~clafer-constraint-denotation~1]
theorem relJoinSet_exact {U : Type u} (R₁ R₂ : Set (U × U)) :
    relJoinSet R₁ R₂ = relationalJoin R₁ R₂ := by
  ext p
  exact relJoin_exact R₁ R₂ p

/-- Ambient relation reduced from a Bend support edge without discarding the
original span links. -/
def edgeRelation {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U) (e : s.Edge) : Set (U × U) :=
  DPGraph.BendNavigation.relation (m.model.edge e).raw
    (m.model.edge e).source.embed (m.model.edge e).target.embed

private theorem relocate_ambientRelation {U : Type u} {A B C D : Set U}
    (q : DPGraph.Span.{u,u,max u w} A B) (hs : A = C) (ht : B = D) :
    ambientRelation (BendAmbientGraph.Binding.relocate q hs ht) = ambientRelation q := by
  cases hs; cases ht; rfl

private theorem binding_decode_ambientRelation {G : DPGraph.BendMorphism.Graph.{0,0}} {U : Type u}
    (b : BendAmbientGraph.Binding.{u,w,0,0} G U) {x y : G.carrier} (edge : x ⟶ y) :
    ambientRelation (b.decode.map edge) =
      ambientRelation ((b.map.code.edge edge.val).decode (b.admitted.arrows edge.val)) :=
  relocate_ambientRelation
    ((b.map.code.edge edge.val).decode (b.admitted.arrows edge.val))
    (congrArg BendAmbientGraph.Vertex.extent
      ((b.map.valid.1 edge.val).trans (congrArg b.map.code.vertex edge.property.1)))
    (congrArg BendAmbientGraph.Vertex.extent
      ((b.map.valid.2 edge.val).trans (congrArg b.map.code.vertex edge.property.2)))

-- [proof->req~clafer-constraint-denotation~1]
theorem edgeRelation_exact {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U) (e : s.Edge) :
    edgeRelation m e =
      ambientRelation (m.toOrdinary.model.map (s.decode.arrow (decodeEdge e))) := by
  have hrel := binding_decode_ambientRelation (m.model.toBinding m.model_valid m.admitted)
    (s.fromDecodeGraph.map (s.decode.arrow (decodeEdge e)))
  change edgeRelation m e = ambientRelation ((m.model.toBinding m.model_valid m.admitted).decode.map
    (s.fromDecodeGraph.map (s.decode.arrow (decodeEdge e))))
  rw [hrel]
  have hcongr : ∀ {e₁ e₂ : s.Edge}, e₁ = e₂ →
      ambientRelation ((m.model.edge e₁).decode (m.admitted.arrows e₁)) =
        ambientRelation ((m.model.edge e₂).decode (m.admitted.arrows e₂)) := by
    rintro _ _ rfl; rfl
  change edgeRelation m e =
    ambientRelation ((m.model.edge (encodeEdge (decodeEdge e))).decode
      (m.admitted.arrows (encodeEdge (decodeEdge e))))
  rw [hcongr (encodeEdge_decodeEdge e)]
  exact DPGraph.BendNavigation.ambient_relation_exact
    ((m.model.edge e).presentation (m.admitted.arrows e))
    ⟨(m.model.edge e).source.embed, (m.admitted.arrows e).source_valid⟩
    ⟨(m.model.edge e).target.embed, (m.admitted.arrows e).target_valid⟩

end BendCollection

/-! ## Section 4: Observed Support Footprints (`BendFootprint`) -/

namespace BendFootprint

def indexEq {n : Nat} (a b : Index n) : Bool :=
  (indexToFin a).val == (indexToFin b).val

theorem indexEq_iff {n : Nat} (a b : Index n) :
    indexEq a b = true ↔ a = b := by
  unfold indexEq
  simp only [beq_iff_eq]
  constructor
  · intro h
    exact indexToFin_injective (Fin.ext h)
  · intro h
    subst h
    rfl

-- [impl->req~clafer-constraint-semantic-laws~1]
/-- Boolean observer for whether `e` reads object extent `v`, defined directly
via `Expr.rec`. -/
def observesExtent {s : BendConstraintSupport.Support}
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (v : s.Vertex) (e : BendConstraintTyping.Expr s Γ t) : Bool :=
  @BendConstraintTyping.Expr.rec s (fun _ _ _ => Bool)
    (fun _ => false)
    (fun _ => false)
    (fun _ => false)
    false
    (fun x => indexEq v x)
    (fun _ => false)
    (fun _ => false)
    (fun _ _ l r => l || r)
    (fun _ a => a)
    (fun _ _ l r => l || r)
    (fun _ _ l r => l || r)
    (fun _ _ _ l r => l || r)
    (fun _ _ a => a)
    (fun _ a => a)
    (fun _ _ _ l r => l || r)
    (fun _ _ l r => l || r)
    (fun _ _ b r => b || r)
    (fun _ _ l r => l || r)
    (fun _ _ a => a)
    (fun _ _ _ a => a)
    (fun _ _ _ _ d b => d || b)
    Γ t e

-- [impl->req~clafer-constraint-semantic-laws~1]
/-- Boolean observer for whether `e` reads map occurrence `edge`, defined
directly via `Expr.rec`. -/
def observesMap {s : BendConstraintSupport.Support}
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (edge : s.Edge) (e : BendConstraintTyping.Expr s Γ t) : Bool :=
  @BendConstraintTyping.Expr.rec s (fun _ _ _ => Bool)
    (fun _ => false)
    (fun _ => false)
    (fun _ => false)
    false
    (fun _ => false)
    (fun _ => false)
    (fun f => indexEq edge f)
    (fun _ _ l r => l || r)
    (fun _ a => a)
    (fun _ _ l r => l || r)
    (fun _ _ l r => l || r)
    (fun _ _ _ l r => l || r)
    (fun _ _ a => a)
    (fun _ a => a)
    (fun _ _ _ l r => l || r)
    (fun _ _ l r => l || r)
    (fun _ _ b r => b || r)
    (fun _ _ l r => l || r)
    (fun _ _ a => a)
    (fun _ _ _ a => a)
    (fun _ _ _ _ d b => d || b)
    Γ t e

private theorem cExprCast_extents {s : Clafer.Constraints.Support}
    {Γ : List (Clafer.Constraints.Local s)} {t₁ t₂ : Clafer.Constraints.Ty s}
    (ht : t₁ = t₂) (e : Clafer.Constraints.Expr s Γ t₁) :
    (BendConstraintTyping.Expr.cExprCast ht e).extents = e.extents := by
  cases ht; rfl

private theorem cExprCast_maps {s : Clafer.Constraints.Support}
    {Γ : List (Clafer.Constraints.Local s)} {t₁ t₂ : Clafer.Constraints.Ty s}
    (ht : t₁ = t₂) (e : Clafer.Constraints.Expr s Γ t₁) :
    (BendConstraintTyping.Expr.cExprCast ht e).maps = e.maps := by
  cases ht; rfl

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem observesExtent_exact {s : BendConstraintSupport.Support}
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (v : s.Vertex) (e : BendConstraintTyping.Expr s Γ t) :
    observesExtent v e = true ↔ decodeVertex v ∈ e.decode.extents := by
  induction e with
  | boolean _ => simp [observesExtent, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.extents]
  | integer _ => simp [observesExtent, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.extents]
  | empty _ => simp [observesExtent, BendConstraintTyping.Expr.decode]
  | this => simp [observesExtent, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.extents]
  | extent x =>
    simp only [observesExtent, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.extents,
      Set.mem_singleton_iff, indexEq_iff]
    exact ⟨congrArg decodeVertex, fun h => decodeVertex_injective h⟩
  | var _ => simp [observesExtent, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.extents]
  | map f =>
    simp [observesExtent, BendConstraintTyping.Expr.decode, cExprCast_extents,
      Clafer.Constraints.Expr.extents]
  | and l r ihl ihr =>
    change (observesExtent v l || observesExtent v r) = true ↔
      decodeVertex v ∈ l.decode.extents ∪ r.decode.extents
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | not _ iha =>
    simpa [observesExtent, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.extents] using iha
  | equal l r ihl ihr =>
    change (observesExtent v l || observesExtent v r) = true ↔
      decodeVertex v ∈ l.decode.extents ∪ r.decode.extents
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | less l r ihl ihr =>
    change (observesExtent v l || observesExtent v r) = true ↔
      decodeVertex v ∈ l.decode.extents ∪ r.decode.extents
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | arithmetic _ l r ihl ihr =>
    change (observesExtent v l || observesExtent v r) = true ↔
      decodeVertex v ∈ l.decode.extents ∪ r.decode.extents
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | integerOf _ _ iha =>
    simpa [observesExtent, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.extents] using iha
  | cardinality _ iha =>
    simpa [observesExtent, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.extents] using iha
  | setOp _ l r ihl ihr =>
    change (observesExtent v l || observesExtent v r) = true ↔
      decodeVertex v ∈ l.decode.extents ∪ r.decode.extents
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | subset l r ihl ihr =>
    change (observesExtent v l || observesExtent v r) = true ↔
      decodeVertex v ∈ l.decode.extents ∪ r.decode.extents
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | image b r ihb ihr =>
    change (observesExtent v b || observesExtent v r) = true ↔
      decodeVertex v ∈ b.decode.extents ∪ r.decode.extents
    simp [Bool.or_eq_true, Set.mem_union, ihb, ihr]
  | join l r ihl ihr =>
    change (observesExtent v l || observesExtent v r) = true ↔
      decodeVertex v ∈ l.decode.extents ∪ r.decode.extents
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | widenObjects _ _ iha =>
    simpa [observesExtent, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.extents] using iha
  | widenRelation _ _ _ iha =>
    simpa [observesExtent, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.extents] using iha
  | all _ _ d b ihd ihb =>
    change (observesExtent v d || observesExtent v b) = true ↔
      decodeVertex v ∈ d.decode.extents ∪ b.decode.extents
    simp [Bool.or_eq_true, Set.mem_union, ihd, ihb]

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem observesMap_exact {s : BendConstraintSupport.Support}
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (edge : s.Edge) (e : BendConstraintTyping.Expr s Γ t) :
    observesMap edge e = true ↔ decodeEdge edge ∈ e.decode.maps := by
  induction e with
  | boolean _ => simp [observesMap, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.maps]
  | integer _ => simp [observesMap, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.maps]
  | empty _ => simp [observesMap, BendConstraintTyping.Expr.decode]
  | this => simp [observesMap, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.maps]
  | extent _ => simp [observesMap, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.maps]
  | var _ => simp [observesMap, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.maps]
  | map f =>
    simp only [observesMap, BendConstraintTyping.Expr.decode, cExprCast_maps,
      Clafer.Constraints.Expr.maps, Set.mem_singleton_iff, indexEq_iff]
    exact ⟨congrArg decodeEdge, fun h => indexToFin_injective h⟩
  | and l r ihl ihr =>
    change (observesMap edge l || observesMap edge r) = true ↔
      decodeEdge edge ∈ l.decode.maps ∪ r.decode.maps
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | not _ iha =>
    simpa [observesMap, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.maps] using iha
  | equal l r ihl ihr =>
    change (observesMap edge l || observesMap edge r) = true ↔
      decodeEdge edge ∈ l.decode.maps ∪ r.decode.maps
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | less l r ihl ihr =>
    change (observesMap edge l || observesMap edge r) = true ↔
      decodeEdge edge ∈ l.decode.maps ∪ r.decode.maps
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | arithmetic _ l r ihl ihr =>
    change (observesMap edge l || observesMap edge r) = true ↔
      decodeEdge edge ∈ l.decode.maps ∪ r.decode.maps
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | integerOf _ _ iha =>
    simpa [observesMap, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.maps] using iha
  | cardinality _ iha =>
    simpa [observesMap, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.maps] using iha
  | setOp _ l r ihl ihr =>
    change (observesMap edge l || observesMap edge r) = true ↔
      decodeEdge edge ∈ l.decode.maps ∪ r.decode.maps
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | subset l r ihl ihr =>
    change (observesMap edge l || observesMap edge r) = true ↔
      decodeEdge edge ∈ l.decode.maps ∪ r.decode.maps
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | image b r ihb ihr =>
    change (observesMap edge b || observesMap edge r) = true ↔
      decodeEdge edge ∈ b.decode.maps ∪ r.decode.maps
    simp [Bool.or_eq_true, Set.mem_union, ihb, ihr]
  | join l r ihl ihr =>
    change (observesMap edge l || observesMap edge r) = true ↔
      decodeEdge edge ∈ l.decode.maps ∪ r.decode.maps
    simp [Bool.or_eq_true, Set.mem_union, ihl, ihr]
  | widenObjects _ _ iha =>
    simpa [observesMap, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.maps] using iha
  | widenRelation _ _ _ iha =>
    simpa [observesMap, BendConstraintTyping.Expr.decode, Clafer.Constraints.Expr.maps] using iha
  | all _ _ d b ihd ihb =>
    change (observesMap edge d || observesMap edge b) = true ↔
      decodeEdge edge ∈ d.decode.maps ∪ b.decode.maps
    simp [Bool.or_eq_true, Set.mem_union, ihd, ihb]

end BendFootprint

/-! ## Section 5: Outcomes, `Universal`, and Relational `BendDenotes` -/

/-- Ambient carrier for a Bend collection shape, matching `Collection.Carrier`
on the decoded shape. -/
abbrev CollectionCarrier {s : BendConstraintSupport.Support} (U : Type u)
    (k : BendConstraintTyping.Collection s) : Type u :=
  k.decode.Carrier U

-- [impl->req~clafer-constraint-denotation~1]
/-- Sort-indexed Bend denotation outcomes: `Option Bool` for `.boolean`,
`Option Int` for `.integer`, and total `Set (CollectionCarrier U k)` for
`.collection k`. -/
inductive BendOutcome {s : BendConstraintSupport.Support} (U : Type u) :
    BendConstraintTyping.Ty s → Type u where
  | boolean (val : Option Bool) : BendOutcome U .boolean
  | integer (val : Option Int) : BendOutcome U .integer
  | collection {k : BendConstraintTyping.Collection s}
      (val : Set (CollectionCarrier U k)) : BendOutcome U (.collection k)

/-- Decode a Bend partial Boolean outcome to canonical `Option (ULift Prop)`. -/
def decodeBool : Option Bool → Option (ULift.{u} Prop)
  | none => none
  | some true => some ⟨True⟩
  | some false => some ⟨False⟩

theorem decodeBool_some (b : Bool) :
    decodeBool.{u} (some b) = some ⟨b = true⟩ := by
  cases b <;> simp [decodeBool]

theorem decodeBool_injective : Function.Injective (decodeBool.{u}) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some v => cases v <;> simp [decodeBool] at h
  | some u =>
    cases b with
    | none => cases u <;> simp [decodeBool] at h
    | some v =>
      cases u <;> cases v <;> simp [decodeBool] at h ⊢

-- [impl->req~clafer-constraint-denotation~1]
/-- Decode a `BendOutcome` to a canonical `Option (Value U t.decode)`. -/
def decodeOutcome {s : BendConstraintSupport.Support} {U : Type u} :
    {t : BendConstraintTyping.Ty s} → BendOutcome U t →
      Option (Clafer.Constraints.Value U t.decode)
  | .boolean, .boolean v => decodeBool v
  | .integer, .integer v => v.map ULift.up
  | .collection _, .collection S => Option.some S

-- [proof->req~clafer-constraint-denotation~1]
theorem decodeOutcome_injective {s : BendConstraintSupport.Support} {U : Type u}
    {t : BendConstraintTyping.Ty s} :
    Function.Injective (@decodeOutcome s U t) := by
  intro a b h
  cases a with
  | boolean va =>
    cases b with
    | boolean vb => exact congrArg BendOutcome.boolean (decodeBool_injective h)
  | integer va =>
    cases b with
    | integer vb =>
      cases va <;> cases vb <;>
        simp_all only [decodeOutcome, Option.map_none, Option.map_some,
          Option.some.injEq, ULift.up.injEq, reduceCtorEq]
  | collection Sa =>
    cases b with
    | collection Sb =>
      simp only [decodeOutcome, Option.some.injEq] at h
      exact congrArg BendOutcome.collection h

-- [impl->req~clafer-constraint-denotation~1]
/-- Definedness predicate on `BendOutcome`. -/
def OutcomeDefined {s : BendConstraintSupport.Support} {U : Type u} :
    {t : BendConstraintTyping.Ty s} → BendOutcome U t → Prop
  | .boolean, .boolean (some _) => True
  | .boolean, .boolean none => False
  | .integer, .integer (some _) => True
  | .integer, .integer none => False
  | .collection _, .collection _ => True

theorem outcomeDefined_iff_isSome {s : BendConstraintSupport.Support} {U : Type u}
    {t : BendConstraintTyping.Ty s} (out : BendOutcome U t) :
    OutcomeDefined out ↔ ∃ v, decodeOutcome out = Option.some v := by
  cases out with
  | boolean v =>
    cases v with
    | none => simp [OutcomeDefined, decodeOutcome, decodeBool]
    | some b => cases b <;> simp [OutcomeDefined, decodeOutcome, decodeBool]
  | integer v =>
    cases v with
    | none => simp [OutcomeDefined, decodeOutcome]
    | some n => simp [OutcomeDefined, decodeOutcome]
  | collection S =>
    simp [OutcomeDefined, decodeOutcome]

-- [impl->req~clafer-constraint-denotation~1]
/-- Relational outcome equality covering all three core sorts with strict
undefined propagation. -/
inductive OutcomeEq {s : BendConstraintSupport.Support} {U : Type u} :
    {t : BendConstraintTyping.Ty s} →
    BendOutcome U t → BendOutcome U t → Option Bool → Type u where
  | boolSome (p q : Bool) :
      OutcomeEq (.boolean (some p)) (.boolean (some q)) (some (p == q))
  | boolNoneLeft (b : Option Bool) :
      OutcomeEq (.boolean none) (.boolean b) none
  | boolNoneRight (a : Option Bool) :
      OutcomeEq (.boolean a) (.boolean none) none
  | intSome (x y : Int) :
      OutcomeEq (.integer (some x)) (.integer (some y)) (some (decide (x = y)))
  | intNoneLeft (b : Option Int) :
      OutcomeEq (.integer none) (.integer b) none
  | intNoneRight (a : Option Int) :
      OutcomeEq (.integer a) (.integer none) none
  | collEq {k : BendConstraintTyping.Collection s}
      (S T : Set (CollectionCarrier U k)) (h : S = T) :
      OutcomeEq (.collection S) (.collection T) (some true)
  | collNe {k : BendConstraintTyping.Collection s}
      (S T : Set (CollectionCarrier U k)) (h : S ≠ T) :
      OutcomeEq (.collection S) (.collection T) (some false)

-- [proof->req~clafer-constraint-denotation~1]
theorem outcomeEq_exact {s : BendConstraintSupport.Support} {U : Type u}
    {t : BendConstraintTyping.Ty s}
    (oa ob : BendOutcome U t) (res : Option Bool) :
    Nonempty (OutcomeEq oa ob res) ↔
      lift₂ (fun p q => ULift.up (p = q)) (decodeOutcome oa) (decodeOutcome ob) =
        decodeBool res := by
  constructor
  · rintro ⟨h⟩
    cases h with
    | boolSome p q =>
      cases p <;> cases q <;> simp [decodeOutcome, decodeBool, lift₂]
    | boolNoneLeft b =>
      simp [decodeOutcome, decodeBool, lift₂]
    | boolNoneRight a =>
      cases a with
      | none => simp [decodeOutcome, decodeBool, lift₂]
      | some p => cases p <;> simp [decodeOutcome, decodeBool, lift₂]
    | intSome x y =>
      simp only [decodeOutcome, Option.map_some, lift₂, Option.bind_some, decodeBool_some]
      congr 2
      exact propext ⟨fun heq => by simp [ULift.up.inj heq], fun heq => by simp at heq; rw [heq]⟩
    | intNoneLeft b =>
      simp [decodeOutcome, decodeBool, lift₂]
    | intNoneRight a =>
      cases a <;> simp [decodeOutcome, decodeBool, lift₂]
    | collEq S T h =>
      subst h
      simp [decodeOutcome, decodeBool, lift₂]
    | collNe S T h =>
      simp [decodeOutcome, decodeBool, lift₂, h]
  · intro h
    cases oa with
    | boolean va =>
      cases ob with
      | boolean vb =>
        cases va with
        | none =>
          have hres : res = none :=
            decodeBool_injective (by simpa [decodeOutcome, decodeBool, lift₂] using h.symm)
          subst hres
          exact ⟨.boolNoneLeft vb⟩
        | some p =>
          cases vb with
          | none =>
            have hres : res = none := decodeBool_injective (by
              cases p <;> simpa [decodeOutcome, decodeBool, lift₂] using h.symm)
            subst hres
            exact ⟨.boolNoneRight (some p)⟩
          | some q =>
            have hres : res = some (p == q) := decodeBool_injective (by
              cases p <;> cases q <;> simpa [decodeOutcome, decodeBool, lift₂] using h.symm)
            subst hres
            exact ⟨.boolSome p q⟩
    | integer va =>
      cases ob with
      | integer vb =>
        cases va with
        | none =>
          have hres : res = none :=
            decodeBool_injective (by simpa [decodeOutcome, decodeBool, lift₂] using h.symm)
          subst hres
          exact ⟨.intNoneLeft vb⟩
        | some x =>
          cases vb with
          | none =>
            have hres : res = none :=
              decodeBool_injective (by simpa [decodeOutcome, decodeBool, lift₂] using h.symm)
            subst hres
            exact ⟨.intNoneRight (some x)⟩
          | some y =>
            have hres : res = some (decide (x = y)) := decodeBool_injective (by
              rw [decodeBool_some]
              refine h.symm.trans ?_
              simp only [decodeOutcome, Option.map_some, lift₂, Option.bind_some]
              congr 2
              exact propext ⟨fun heq => by simp [ULift.up.inj heq],
                fun heq => by simp at heq; rw [heq]⟩)
            subst hres
            exact ⟨.intSome x y⟩
    | collection Sa =>
      cases ob with
      | collection Sb =>
        by_cases heq : Sa = Sb
        · have hres : res = some true := decodeBool_injective (by
            simpa [decodeOutcome, decodeBool, lift₂, heq] using h.symm)
          subst hres
          exact ⟨.collEq Sa Sb heq⟩
        · have hres : res = some false := decodeBool_injective (by
            simpa [decodeOutcome, decodeBool, lift₂, heq] using h.symm)
          subst hres
          exact ⟨.collNe Sa Sb heq⟩

-- [impl->req~clafer-constraint-denotation~1]
/-- Relational universal quantification over an arbitrary domain `S` with strict
undefined propagation on members of `S` and vacuous truth on `∅`. -/
inductive Universal {U : Type u} (S : Set U) (Body : U → Option Bool → Type u) :
    Option Bool → Type u where
  | holds (hall : ∀ x : U, x ∈ S → Body x (some true)) :
      Universal S Body (some true)
  | fails (val : U → Bool)
      (hval : ∀ x : U, x ∈ S → Body x (some (val x)))
      (witness : U) (hmem : witness ∈ S) (hfalse : val witness = false) :
      Universal S Body (some false)
  | undef (witness : U) (hmem : witness ∈ S) (hnone : Body witness none) :
      Universal S Body none

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Exact correspondence between Bend's relational `Universal` and canonical
`Clafer.Constraints.universal`. -/
theorem universal_exact {U : Type u} (S : Set U)
    (Body : U → Option Bool → Type u)
    (f : U → Option (ULift.{u} Prop))
    (hBody : ∀ x r, Nonempty (Body x r) ↔ f x = decodeBool r)
    (res : Option Bool) :
    Nonempty (Universal S Body res) ↔
      Clafer.Constraints.universal S f = decodeBool res := by
  constructor
  · rintro ⟨h⟩
    cases h with
    | holds hall =>
      have hdef : ∀ x ∈ S, ∃ p, f x = Option.some p := fun x hx =>
        ⟨⟨True⟩, (hBody x (some true)).mp ⟨hall x hx⟩⟩
      rw [universal_defined S f hdef]
      simp only [decodeBool, Option.some.injEq, ULift.up.injEq]
      exact propext ⟨fun _ => trivial, fun _ x hx => (hBody x (some true)).mp ⟨hall x hx⟩⟩
    | fails val hval w hw hfalse =>
      have hdef : ∀ x ∈ S, ∃ p, f x = Option.some p := fun x hx =>
        ⟨⟨val x = true⟩, by
          rw [(hBody x (some (val x))).mp ⟨hval x hx⟩, decodeBool_some]⟩
      rw [universal_defined S f hdef]
      simp only [decodeBool, Option.some.injEq, ULift.up.injEq]
      refine propext ⟨fun hall => ?_, False.elim⟩
      have hfw := hall w hw
      have hfw' := (hBody w (some (val w))).mp ⟨hval w hw⟩
      rw [hfalse] at hfw'
      rw [hfw'] at hfw
      simp [decodeBool] at hfw
    | undef w hw hnone =>
      have hfw : f w = none := (hBody w none).mp ⟨hnone⟩
      rw [universal_undefined S f w hw hfw]
      rfl
  · intro h
    classical
    by_cases hallDef : ∀ x ∈ S, (f x).isSome = true
    · have hfx : ∀ x ∈ S, ∃ r : Bool, f x = decodeBool (some r) := by
        intro x hx
        cases hfx' : f x with
        | none =>
          have hs := hallDef x hx
          simp [hfx'] at hs
        | some p =>
          by_cases hp : p.down
          · refine ⟨true, ?_⟩
            simp only [decodeBool, Option.some.injEq]
            cases p with
            | up P =>
              dsimp at hp
              exact congrArg ULift.up (propext ⟨fun _ => trivial, fun _ => hp⟩)
          · refine ⟨false, ?_⟩
            simp only [decodeBool, Option.some.injEq]
            cases p with
            | up P =>
              dsimp at hp
              exact congrArg ULift.up (propext ⟨hp, False.elim⟩)
      have huni : Clafer.Constraints.universal S f =
          Option.some ⟨∀ x ∈ S, f x = Option.some ⟨True⟩⟩ := by
        simp only [Clafer.Constraints.universal, ite_eq_left hallDef]
      by_cases htrue : ∀ x ∈ S, f x = Option.some ⟨True⟩
      · have hres : res = some true := decodeBool_injective (by
          rw [← h, huni]
          simp only [decodeBool, Option.some.injEq, ULift.up.injEq]
          exact propext ⟨fun _ => trivial, fun _ => htrue⟩)
        subst hres
        refine ⟨.holds (fun x hx => Classical.choice ?_)⟩
        exact (hBody x (some true)).mpr (htrue x hx)
      · have hres : res = some false := decodeBool_injective (by
          rw [← h, huni]
          simp only [decodeBool, Option.some.injEq, ULift.up.injEq]
          exact propext ⟨htrue, False.elim⟩)
        subst hres
        let val : U → Bool := fun x =>
          if hx : x ∈ S then Classical.choose (hfx x hx) else true
        have hval : ∀ x : U, x ∈ S → Body x (some (val x)) := fun x hx =>
          Classical.choice ((hBody x (some (val x))).mpr (by
            dsimp [val]
            rw [dite_eq_left hx]
            exact Classical.choose_spec (hfx x hx)))
        have hex : ∃ w, ∃ hw : w ∈ S, f w ≠ Option.some ⟨True⟩ := by
          by_contra hno
          apply htrue
          intro x hx
          by_contra hne
          exact hno ⟨x, hx, hne⟩
        obtain ⟨w, hw, hne⟩ := hex
        have hfalse : val w = false := by
          cases hv : val w with
          | false => rfl
          | true =>
            have hfw : f w = decodeBool (some (val w)) := by
              dsimp [val]
              rw [dite_eq_left hw]
              exact Classical.choose_spec (hfx w hw)
            rw [hv] at hfw
            exact False.elim (hne hfw)
        exact ⟨.fails val hval w hw hfalse⟩
    · have huni : Clafer.Constraints.universal S f = none := by
        simp only [Clafer.Constraints.universal, ite_eq_right hallDef]
      have hres : res = none := decodeBool_injective (by rw [← h, huni]; rfl)
      subst hres
      have hex : ∃ w, ∃ hw : w ∈ S, f w = none := by
        by_contra hno
        apply hallDef
        intro x hx
        cases hfx' : f x with
        | some _ => rfl
        | none => exact False.elim (hno ⟨x, hx, hfx'⟩)
      obtain ⟨w, hw, hfw⟩ := hex
      exact ⟨.undef w hw (Classical.choice ((hBody w none).mpr hfw))⟩

-- [impl->req~clafer-constraint-denotation~1]
/-- Relational partial denotation of all 21 constructors of
`BendConstraintTyping.Expr`, matching Bend's `Denotes` relation without nested
inductives. -/
inductive BendDenotes {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U) :
    {Γ : List (BendConstraintTyping.Local s)} →
    {t : BendConstraintTyping.Ty s} →
    BendEnvironment s U Γ →
    BendConstraintTyping.Expr s Γ t →
    BendOutcome U t → Type u where
  | boolean {Γ} {ρ : BendEnvironment s U Γ} (b : Bool) :
      BendDenotes m ρ (.boolean b) (.boolean (some b))
  | integer {Γ} {ρ : BendEnvironment s U Γ} (n : FormalCD.BendInteger.Integer) :
      BendDenotes m ρ (.integer n) (.integer (some (toInt n)))
  | empty {Γ} {ρ : BendEnvironment s U Γ} (k : BendConstraintTyping.Collection s) :
      BendDenotes m ρ (.empty k) (.collection ∅)
  | this {Γ} {ρ : BendEnvironment s U Γ} :
      BendDenotes m ρ .this (.collection {ρ.thisObj})
  | extent {Γ} {ρ : BendEnvironment s U Γ} (x : s.Vertex) :
      BendDenotes m ρ (.extent x) (.collection (m.model.vertex x).extent)
  | var {Γ x} {ρ : BendEnvironment s U Γ} (v : BendConstraintTyping.Var Γ x) :
      BendDenotes m ρ (.var v) (.collection {ρ.lookup v})
  | map {Γ} {ρ : BendEnvironment s U Γ} (f : s.Edge) :
      BendDenotes m ρ (.map f) (.collection (BendCollection.edgeRelation m f))
  | and_some {Γ} {ρ : BendEnvironment s U Γ}
      {a b : BendConstraintTyping.Expr s Γ .boolean} {p q : Bool}
      (ha : BendDenotes m ρ a (.boolean (some p)))
      (hb : BendDenotes m ρ b (.boolean (some q))) :
      BendDenotes m ρ (.and a b) (.boolean (some (p && q)))
  | and_none_left {Γ} {ρ : BendEnvironment s U Γ}
      {a b : BendConstraintTyping.Expr s Γ .boolean}
      (ha : BendDenotes m ρ a (.boolean none)) :
      BendDenotes m ρ (.and a b) (.boolean none)
  | and_none_right {Γ} {ρ : BendEnvironment s U Γ}
      {a b : BendConstraintTyping.Expr s Γ .boolean}
      (hb : BendDenotes m ρ b (.boolean none)) :
      BendDenotes m ρ (.and a b) (.boolean none)
  | not_some {Γ} {ρ : BendEnvironment s U Γ}
      {a : BendConstraintTyping.Expr s Γ .boolean} {p : Bool}
      (ha : BendDenotes m ρ a (.boolean (some p))) :
      BendDenotes m ρ (.not a) (.boolean (some (!p)))
  | not_none {Γ} {ρ : BendEnvironment s U Γ}
      {a : BendConstraintTyping.Expr s Γ .boolean}
      (ha : BendDenotes m ρ a (.boolean none)) :
      BendDenotes m ρ (.not a) (.boolean none)
  | equal {Γ t} {ρ : BendEnvironment s U Γ}
      {a b : BendConstraintTyping.Expr s Γ t}
      {oa ob : BendOutcome U t} {res : Option Bool}
      (ha : BendDenotes m ρ a oa)
      (hb : BendDenotes m ρ b ob)
      (heq : OutcomeEq oa ob res) :
      BendDenotes m ρ (.equal a b) (.boolean res)
  | less_some {Γ} {ρ : BendEnvironment s U Γ}
      {a b : BendConstraintTyping.Expr s Γ .integer} {x y : Int}
      (ha : BendDenotes m ρ a (.integer (some x)))
      (hb : BendDenotes m ρ b (.integer (some y))) :
      BendDenotes m ρ (.less a b)
        (.boolean (some (BendArith.bendLt (fromInt x) (fromInt y))))
  | less_none_left {Γ} {ρ : BendEnvironment s U Γ}
      {a b : BendConstraintTyping.Expr s Γ .integer}
      (ha : BendDenotes m ρ a (.integer none)) :
      BendDenotes m ρ (.less a b) (.boolean none)
  | less_none_right {Γ} {ρ : BendEnvironment s U Γ}
      {a b : BendConstraintTyping.Expr s Γ .integer}
      (hb : BendDenotes m ρ b (.integer none)) :
      BendDenotes m ρ (.less a b) (.boolean none)
  | arithmetic_some {Γ} {ρ : BendEnvironment s U Γ}
      (op : Clafer.Constraints.Arithmetic)
      {a b : BendConstraintTyping.Expr s Γ .integer} {x y : Int}
      (ha : BendDenotes m ρ a (.integer (some x)))
      (hb : BendDenotes m ρ b (.integer (some y))) :
      BendDenotes m ρ (.arithmetic op a b)
        (.integer (some (toInt (BendArith.bendArith op (fromInt x) (fromInt y)))))
  | arithmetic_none_left {Γ} {ρ : BendEnvironment s U Γ}
      (op : Clafer.Constraints.Arithmetic)
      {a b : BendConstraintTyping.Expr s Γ .integer}
      (ha : BendDenotes m ρ a (.integer none)) :
      BendDenotes m ρ (.arithmetic op a b) (.integer none)
  | arithmetic_none_right {Γ} {ρ : BendEnvironment s U Γ}
      (op : Clafer.Constraints.Arithmetic)
      {a b : BendConstraintTyping.Expr s Γ .integer}
      (hb : BendDenotes m ρ b (.integer none)) :
      BendDenotes m ρ (.arithmetic op a b) (.integer none)
  | integerOf {Γ x} {ρ : BendEnvironment s U Γ}
      (primitive : s.isInteger x = true)
      {a : BendConstraintTyping.Expr s Γ (.collection (.objects x))}
      {S : Set U} {res : Option FormalCD.BendInteger.Integer}
      (ha : BendDenotes m ρ a (.collection S))
      (hres : PredResult m.realization S res) :
      BendDenotes m ρ (.integerOf primitive a) (.integer (res.map toInt))
  | cardinality {Γ k} {ρ : BendEnvironment s U Γ}
      {a : BendConstraintTyping.Expr s Γ (.collection k)}
      {S : Set (CollectionCarrier U k)} {res : Option FormalCD.BendInteger.Integer}
      (ha : BendDenotes m ρ a (.collection S))
      (hres : BendCollection.CardResult S res) :
      BendDenotes m ρ (.cardinality a) (.integer (res.map toInt))
  | setOp {Γ k} {ρ : BendEnvironment s U Γ}
      (op : Clafer.Constraints.SetOp)
      {a b : BendConstraintTyping.Expr s Γ (.collection k)}
      {S T : Set (CollectionCarrier U k)}
      (ha : BendDenotes m ρ a (.collection S))
      (hb : BendDenotes m ρ b (.collection T)) :
      BendDenotes m ρ (.setOp op a b)
        (.collection (BendCollection.bendCollectionOp op S T))
  | subset_true {Γ k} {ρ : BendEnvironment s U Γ}
      {a b : BendConstraintTyping.Expr s Γ (.collection k)}
      {S T : Set (CollectionCarrier U k)}
      (ha : BendDenotes m ρ a (.collection S))
      (hb : BendDenotes m ρ b (.collection T))
      (hsub : S ⊆ T) :
      BendDenotes m ρ (.subset a b) (.boolean (some true))
  | subset_false {Γ k} {ρ : BendEnvironment s U Γ}
      {a b : BendConstraintTyping.Expr s Γ (.collection k)}
      {S T : Set (CollectionCarrier U k)}
      (ha : BendDenotes m ρ a (.collection S))
      (hb : BendDenotes m ρ b (.collection T))
      (hnot : ¬ (S ⊆ T)) :
      BendDenotes m ρ (.subset a b) (.boolean (some false))
  | image {Γ x y} {ρ : BendEnvironment s U Γ}
      {a : BendConstraintTyping.Expr s Γ (.collection (.objects x))}
      {b : BendConstraintTyping.Expr s Γ (.collection (.relation x y))}
      {S : Set U} {R : Set (U × U)}
      (ha : BendDenotes m ρ a (.collection S))
      (hb : BendDenotes m ρ b (.collection R)) :
      BendDenotes m ρ (.image a b) (.collection (BendCollection.relImageSet S R))
  | join {Γ x y z} {ρ : BendEnvironment s U Γ}
      {a : BendConstraintTyping.Expr s Γ (.collection (.relation x y))}
      {b : BendConstraintTyping.Expr s Γ (.collection (.relation y z))}
      {R₁ R₂ : Set (U × U)}
      (ha : BendDenotes m ρ a (.collection R₁))
      (hb : BendDenotes m ρ b (.collection R₂)) :
      BendDenotes m ρ (.join a b) (.collection (BendCollection.relJoinSet R₁ R₂))
  | widenObjects {Γ x y} {ρ : BendEnvironment s U Γ}
      (w : BendConstraintSupport.Widen s x y)
      {a : BendConstraintTyping.Expr s Γ (.collection (.objects x))} {S : Set U}
      (ha : BendDenotes m ρ a (.collection S)) :
      BendDenotes m ρ (.widenObjects w a) (.collection S)
  | widenRelation {Γ x y x' y'} {ρ : BendEnvironment s U Γ}
      (ws : BendConstraintSupport.Widen s x x')
      (wd : BendConstraintSupport.Widen s y y')
      {a : BendConstraintTyping.Expr s Γ (.collection (.relation x y))} {R : Set (U × U)}
      (ha : BendDenotes m ρ a (.collection R)) :
      BendDenotes m ρ (.widenRelation ws wd a) (.collection R)
  | all_holds {Γ} {ρ : BendEnvironment s U Γ}
      (b : BendConstraintTyping.Local s)
      (fresh : BendConstraintTyping.freshIn b.id Γ = true)
      {dom : BendConstraintTyping.Expr s Γ (.collection (.objects b.element))}
      {body : BendConstraintTyping.Expr s (b :: Γ) .boolean}
      {S : Set U}
      (hdom : BendDenotes m ρ dom (.collection S))
      (hall : ∀ x : U, x ∈ S → BendDenotes m (ρ.push b x) body (.boolean (some true))) :
      BendDenotes m ρ (.all b fresh dom body) (.boolean (some true))
  | all_fails {Γ} {ρ : BendEnvironment s U Γ}
      (b : BendConstraintTyping.Local s)
      (fresh : BendConstraintTyping.freshIn b.id Γ = true)
      {dom : BendConstraintTyping.Expr s Γ (.collection (.objects b.element))}
      {body : BendConstraintTyping.Expr s (b :: Γ) .boolean}
      {S : Set U}
      (hdom : BendDenotes m ρ dom (.collection S))
      (val : U → Bool)
      (hval : ∀ x : U, x ∈ S → BendDenotes m (ρ.push b x) body (.boolean (some (val x))))
      (witness : U) (hmem : witness ∈ S) (hfalse : val witness = false) :
      BendDenotes m ρ (.all b fresh dom body) (.boolean (some false))
  | all_undef {Γ} {ρ : BendEnvironment s U Γ}
      (b : BendConstraintTyping.Local s)
      (fresh : BendConstraintTyping.freshIn b.id Γ = true)
      {dom : BendConstraintTyping.Expr s Γ (.collection (.objects b.element))}
      {body : BendConstraintTyping.Expr s (b :: Γ) .boolean}
      {S : Set U}
      (hdom : BendDenotes m ρ dom (.collection S))
      (witness : U) (hmem : witness ∈ S)
      (hnone : BendDenotes m (ρ.push b witness) body (.boolean none)) :
      BendDenotes m ρ (.all b fresh dom body) (.boolean none)

private theorem cExprCast_denote_relation {s : Clafer.Constraints.Support} {U : Type u}
    {Γ} {x₁ y₁ x₂ y₂ : s.Vertex}
    (ht : Clafer.Constraints.Ty.collection (.relation x₁ y₁) =
          Clafer.Constraints.Ty.collection (.relation x₂ y₂))
    (e : Clafer.Constraints.Expr s Γ (.collection (.relation x₁ y₁)))
    (m : Clafer.Constraints.IntegerBinding.{u,w} s U)
    (ρ : Clafer.Constraints.Environment s U Γ) :
    (BendConstraintTyping.Expr.cExprCast ht e).denote m ρ = e.denote m ρ := by
  have hx : x₁ = x₂ := by cases ht; rfl
  have hy : y₁ = y₂ := by cases ht; rfl
  subst hx; subst hy; rfl

-- [proof->req~clafer-constraint-denotation~1]
/-- Soundness of Bend's relational `BendDenotes` against canonical `Expr.denote`. -/
theorem bendDenotes_sound {s : BendConstraintSupport.Support} {U : Type u}
    {m : BendIntegerBinding.{u,w} s U}
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    {ρ : BendEnvironment s U Γ} {e : BendConstraintTyping.Expr s Γ t}
    {out : BendOutcome U t} (h : BendDenotes m ρ e out) :
    e.decode.denote m.toOrdinary ρ.toOrdinary = decodeOutcome out := by
  induction h with
  | boolean b =>
    simp [BendConstraintTyping.Expr.decode, decodeOutcome, decodeBool_some]
  | integer n =>
    rfl
  | empty k =>
    rfl
  | this =>
    rfl
  | extent x =>
    exact congrArg Option.some (m.model.decodePrefunctor_obj_decode m.model_valid m.admitted x)
  | var v =>
    exact congrArg (fun u => Option.some ({u} : Set U)) (BendEnvironment.toOrdinary_lookup_decode _ v)
  | map f =>
    simp only [BendConstraintTyping.Expr.decode, cExprCast_denote_relation, denote_map,
      BendCollection.edgeRelation_exact, decodeOutcome]
  | @and_some _ _ _ _ p q _ _ iha ihb =>
    simp only [BendConstraintTyping.Expr.decode, denote_and, iha, ihb]
    cases p <;> cases q <;> simp [decodeOutcome, decodeBool, lift₂]
  | and_none_left _ iha =>
    simp [BendConstraintTyping.Expr.decode, iha, decodeOutcome, decodeBool, lift₂]
  | and_none_right _ ihb =>
    simp only [BendConstraintTyping.Expr.decode, denote_and, ihb, decodeOutcome, decodeBool]
    cases _ : Clafer.Constraints.Expr.denote _ _ _ <;> simp [lift₂]
  | @not_some _ _ _ p _ iha =>
    simp only [BendConstraintTyping.Expr.decode, denote_not, iha]
    cases p <;> simp [decodeOutcome, decodeBool]
  | not_none _ iha =>
    simp [BendConstraintTyping.Expr.decode, iha, decodeOutcome, decodeBool]
  | equal _ _ heq iha ihb =>
    simp only [BendConstraintTyping.Expr.decode, denote_equal, iha, ihb]
    exact (outcomeEq_exact _ _ _).mp ⟨heq⟩
  | @less_some _ _ _ _ x y _ _ iha ihb =>
    simp only [BendConstraintTyping.Expr.decode, denote_less, iha, ihb,
      decodeOutcome, Option.map_some, lift₂, Option.bind_some, decodeBool_some]
    congr 2
    exact propext (BendArith.bendLt_fromInt x y).symm
  | less_none_left _ iha =>
    simp [BendConstraintTyping.Expr.decode, iha, decodeOutcome, decodeBool, lift₂]
  | less_none_right _ ihb =>
    simp only [BendConstraintTyping.Expr.decode, denote_less, ihb, decodeOutcome, decodeBool]
    cases _ : Clafer.Constraints.Expr.denote _ _ _ <;> simp [lift₂]
  | @arithmetic_some _ _ op _ _ x y _ _ iha ihb =>
    simp only [BendConstraintTyping.Expr.decode, denote_arithmetic, iha, ihb,
      decodeOutcome, Option.map_some, lift₂, Option.bind_some, BendArith.toInt_bendArith,
      to_from]
    rfl
  | arithmetic_none_left op _ iha =>
    simp [BendConstraintTyping.Expr.decode, iha, decodeOutcome, lift₂]
  | arithmetic_none_right op _ ihb =>
    simp only [BendConstraintTyping.Expr.decode, denote_arithmetic, ihb, decodeOutcome]
    cases _ : Clafer.Constraints.Expr.denote _ _ _ <;> simp [lift₂]
  | integerOf _ _ hres iha =>
    simp only [BendConstraintTyping.Expr.decode, denote_integerOf, iha, decodeOutcome,
      Option.bind_some]
    have hpred := (predResult_exact m.realization m.realization_valid _ _).mp ⟨hres⟩
    change (m.toOrdinary.realization.extract _).map ULift.up = _
    rw [show m.toOrdinary.realization = m.realization.toOrdinary m.realization_valid from rfl,
      hpred, Option.map_map]
  | cardinality _ hres iha =>
    simp only [BendConstraintTyping.Expr.decode, denote_cardinality, iha, decodeOutcome,
      Option.bind_some]
    have hcard := (BendCollection.cardResult_exact _ _).mp ⟨hres⟩
    rw [hcard, Option.map_map]
    rfl
  | setOp op _ _ iha ihb =>
    simp only [BendConstraintTyping.Expr.decode, denote_setOp, iha, ihb,
      decodeOutcome, lift₂, Option.bind_some, Option.map_some, BendCollection.collectionOp_exact]
  | subset_true _ _ hsub iha ihb =>
    simp only [BendConstraintTyping.Expr.decode, denote_subset, iha, ihb,
      decodeOutcome, decodeBool, lift₂, Option.bind_some, Option.map_some, Option.some.injEq,
      ULift.up.injEq]
    exact propext ⟨fun _ => trivial, fun _ => hsub⟩
  | subset_false _ _ hnot iha ihb =>
    simp only [BendConstraintTyping.Expr.decode, denote_subset, iha, ihb,
      decodeOutcome, decodeBool, lift₂, Option.bind_some, Option.map_some, Option.some.injEq,
      ULift.up.injEq]
    exact propext ⟨hnot, False.elim⟩
  | image _ _ iha ihb =>
    simp only [BendConstraintTyping.Expr.decode, denote_image, iha, ihb,
      decodeOutcome, lift₂, Option.bind_some, Option.map_some, BendCollection.relImageSet_exact]
  | join _ _ iha ihb =>
    simp only [BendConstraintTyping.Expr.decode, denote_join, iha, ihb,
      decodeOutcome, lift₂, Option.bind_some, Option.map_some, BendCollection.relJoinSet_exact]
  | widenObjects _ _ iha =>
    exact iha
  | widenRelation _ _ _ iha =>
    exact iha
  | @all_holds _ ρ' b fresh dom body S _ _ ihdom ihall =>
    simp only [BendConstraintTyping.Expr.decode, denote_all, ihdom, decodeOutcome,
      Option.bind_some]
    have hdef : ∀ x ∈ S, ∃ p : ULift.{u} Prop,
        body.decode.denote m.toOrdinary (ρ'.toOrdinary.push b.decode x) = Option.some p :=
      fun x hx => ⟨ULift.up True, by
        rw [← BendEnvironment.toOrdinary_push]
        exact ihall x hx⟩
    rw [universal_defined _ _ hdef]
    simp only [decodeBool, Option.some.injEq, ULift.up.injEq]
    exact propext ⟨fun _ => trivial, fun _ x hx => by
      rw [← BendEnvironment.toOrdinary_push]
      exact ihall x hx⟩
  | @all_fails _ ρ' b fresh dom body S _ val _ w hw hfalse ihdom ihval =>
    simp only [BendConstraintTyping.Expr.decode, denote_all, ihdom, decodeOutcome,
      Option.bind_some]
    have hdef : ∀ x ∈ S, ∃ p : ULift.{u} Prop,
        body.decode.denote m.toOrdinary (ρ'.toOrdinary.push b.decode x) = Option.some p :=
      fun x hx => ⟨ULift.up (val x = true), by
        rw [← BendEnvironment.toOrdinary_push, ihval x hx]
        exact decodeBool_some (val x)⟩
    rw [universal_defined _ _ hdef]
    simp only [decodeBool, Option.some.injEq, ULift.up.injEq]
    refine propext ⟨fun hall => ?_, False.elim⟩
    have hfw := hall w hw
    rw [← BendEnvironment.toOrdinary_push, ihval w hw] at hfw
    simp [decodeOutcome, hfalse, decodeBool] at hfw
  | @all_undef _ ρ' b fresh dom body S _ w hw _ ihdom ihnone =>
    simp only [BendConstraintTyping.Expr.decode, denote_all, ihdom, decodeOutcome,
      Option.bind_some]
    have hfw : body.decode.denote m.toOrdinary (ρ'.toOrdinary.push b.decode w) = none := by
      rw [← BendEnvironment.toOrdinary_push]
      exact ihnone
    rw [universal_undefined _ _ w hw hfw]
    rfl

private theorem bendDenotes_exists {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U)
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (e : BendConstraintTyping.Expr s Γ t) :
    ∀ ρ : BendEnvironment s U Γ, ∃ out : BendOutcome U t, Nonempty (BendDenotes m ρ e out) := by
  classical
  induction e with
  | boolean b => intro ρ; exact ⟨_, ⟨.boolean b⟩⟩
  | integer n => intro ρ; exact ⟨_, ⟨.integer n⟩⟩
  | empty k => intro ρ; exact ⟨_, ⟨.empty k⟩⟩
  | this => intro ρ; exact ⟨_, ⟨.this⟩⟩
  | extent x => intro ρ; exact ⟨_, ⟨.extent x⟩⟩
  | var v => intro ρ; exact ⟨_, ⟨.var v⟩⟩
  | map f => intro ρ; exact ⟨_, ⟨.map f⟩⟩
  | and _ _ iha ihb =>
    intro ρ
    obtain ⟨oa, ⟨ha⟩⟩ := iha ρ
    obtain ⟨ob, ⟨hb⟩⟩ := ihb ρ
    cases oa with
    | boolean va =>
      cases ob with
      | boolean vb =>
        cases va with
        | none => exact ⟨_, ⟨.and_none_left ha⟩⟩
        | some p =>
          cases vb with
          | none => exact ⟨_, ⟨.and_none_right hb⟩⟩
          | some q => exact ⟨_, ⟨.and_some ha hb⟩⟩
  | not _ iha =>
    intro ρ
    obtain ⟨oa, ⟨ha⟩⟩ := iha ρ
    cases oa with
    | boolean va =>
      cases va with
      | none => exact ⟨_, ⟨.not_none ha⟩⟩
      | some p => exact ⟨_, ⟨.not_some ha⟩⟩
  | equal _ _ iha ihb =>
    intro ρ
    obtain ⟨oa, ⟨ha⟩⟩ := iha ρ
    obtain ⟨ob, ⟨hb⟩⟩ := ihb ρ
    cases oa with
    | boolean va =>
      cases ob with
      | boolean vb =>
        cases va with
        | none => exact ⟨_, ⟨.equal ha hb (.boolNoneLeft vb)⟩⟩
        | some p =>
          cases vb with
          | none => exact ⟨_, ⟨.equal ha hb (.boolNoneRight (some p))⟩⟩
          | some q => exact ⟨_, ⟨.equal ha hb (.boolSome p q)⟩⟩
    | integer va =>
      cases ob with
      | integer vb =>
        cases va with
        | none => exact ⟨_, ⟨.equal ha hb (.intNoneLeft vb)⟩⟩
        | some x =>
          cases vb with
          | none => exact ⟨_, ⟨.equal ha hb (.intNoneRight (some x))⟩⟩
          | some y => exact ⟨_, ⟨.equal ha hb (.intSome x y)⟩⟩
    | collection Sa =>
      cases ob with
      | collection Sb =>
        by_cases h : Sa = Sb
        · exact ⟨_, ⟨.equal ha hb (.collEq Sa Sb h)⟩⟩
        · exact ⟨_, ⟨.equal ha hb (.collNe Sa Sb h)⟩⟩
  | less _ _ iha ihb =>
    intro ρ
    obtain ⟨oa, ⟨ha⟩⟩ := iha ρ
    obtain ⟨ob, ⟨hb⟩⟩ := ihb ρ
    cases oa with
    | integer va =>
      cases ob with
      | integer vb =>
        cases va with
        | none => exact ⟨_, ⟨.less_none_left ha⟩⟩
        | some x =>
          cases vb with
          | none => exact ⟨_, ⟨.less_none_right hb⟩⟩
          | some y => exact ⟨_, ⟨.less_some ha hb⟩⟩
  | arithmetic op _ _ iha ihb =>
    intro ρ
    obtain ⟨oa, ⟨ha⟩⟩ := iha ρ
    obtain ⟨ob, ⟨hb⟩⟩ := ihb ρ
    cases oa with
    | integer va =>
      cases ob with
      | integer vb =>
        cases va with
        | none => exact ⟨_, ⟨.arithmetic_none_left op ha⟩⟩
        | some x =>
          cases vb with
          | none => exact ⟨_, ⟨.arithmetic_none_right op hb⟩⟩
          | some y => exact ⟨_, ⟨.arithmetic_some op ha hb⟩⟩
  | integerOf hprim _ iha =>
    intro ρ
    obtain ⟨oa, ⟨ha⟩⟩ := iha ρ
    cases oa with
    | collection S =>
      let res := ((m.realization.toOrdinary m.realization_valid).extract S).map fromInt
      have hres : Nonempty (PredResult m.realization S res) := by
        rw [predResult_exact m.realization m.realization_valid S res]
        dsimp [res]
        rw [Option.map_map]
        have hid : toInt ∘ fromInt = id := funext FormalCD.BendInteger.integerEquiv.apply_symm_apply
        rw [hid, Option.map_id]
        rfl
      obtain ⟨hr⟩ := hres
      exact ⟨_, ⟨.integerOf hprim ha hr⟩⟩
  | cardinality _ iha =>
    intro ρ
    obtain ⟨oa, ⟨ha⟩⟩ := iha ρ
    cases oa with
    | collection S =>
      by_cases hfin : S.Finite
      · obtain ⟨hc⟩ := (BendCollection.hasCard_exact S S.ncard).mpr ⟨hfin, rfl⟩
        exact ⟨_, ⟨.cardinality ha (.finite S.ncard hc)⟩⟩
      · obtain ⟨hnf⟩ := (BendCollection.notFinite_exact S).mpr hfin
        exact ⟨_, ⟨.cardinality ha (.infinite hnf)⟩⟩
  | setOp op _ _ iha ihb =>
    intro ρ
    obtain ⟨oa, ⟨ha⟩⟩ := iha ρ
    obtain ⟨ob, ⟨hb⟩⟩ := ihb ρ
    cases oa with
    | collection S =>
      cases ob with
      | collection T =>
        exact ⟨_, ⟨.setOp op ha hb⟩⟩
  | subset _ _ iha ihb =>
    intro ρ
    obtain ⟨oa, ⟨ha⟩⟩ := iha ρ
    obtain ⟨ob, ⟨hb⟩⟩ := ihb ρ
    cases oa with
    | collection S =>
      cases ob with
      | collection T =>
        by_cases hsub : S ⊆ T
        · exact ⟨_, ⟨.subset_true ha hb hsub⟩⟩
        · exact ⟨_, ⟨.subset_false ha hb hsub⟩⟩
  | image _ _ iha ihb =>
    intro ρ
    obtain ⟨oa, ⟨ha⟩⟩ := iha ρ
    obtain ⟨ob, ⟨hb⟩⟩ := ihb ρ
    cases oa with
    | collection S =>
      cases ob with
      | collection R =>
        exact ⟨_, ⟨.image ha hb⟩⟩
  | join _ _ iha ihb =>
    intro ρ
    obtain ⟨oa, ⟨ha⟩⟩ := iha ρ
    obtain ⟨ob, ⟨hb⟩⟩ := ihb ρ
    cases oa with
    | collection R₁ =>
      cases ob with
      | collection R₂ =>
        exact ⟨_, ⟨.join ha hb⟩⟩
  | widenObjects w _ iha =>
    intro ρ
    obtain ⟨oa, ⟨ha⟩⟩ := iha ρ
    cases oa with
    | collection S => exact ⟨_, ⟨.widenObjects w ha⟩⟩
  | widenRelation ws wd _ iha =>
    intro ρ
    obtain ⟨oa, ⟨ha⟩⟩ := iha ρ
    cases oa with
    | collection R => exact ⟨_, ⟨.widenRelation ws wd ha⟩⟩
  | all b fresh dom body ihdom ihbody =>
    intro ρ
    obtain ⟨odom, ⟨hdom⟩⟩ := ihdom ρ
    cases odom with
    | collection S =>
      by_cases hundef : ∃ x ∈ S, Nonempty (BendDenotes m (ρ.push b x) body (.boolean none))
      · obtain ⟨w, hw, ⟨hn⟩⟩ := hundef
        exact ⟨_, ⟨.all_undef b fresh hdom w hw hn⟩⟩
      · have hdef : ∀ x ∈ S, ∃ r : Bool,
            Nonempty (BendDenotes m (ρ.push b x) body (.boolean (some r))) := by
          intro x hx
          obtain ⟨ob, hb⟩ := ihbody (ρ.push b x)
          cases ob with
          | boolean vb =>
            cases vb with
            | none => exact False.elim (hundef ⟨x, hx, hb⟩)
            | some r => exact ⟨r, hb⟩
        by_cases hfail : ∃ x ∈ S, Nonempty (BendDenotes m (ρ.push b x) body (.boolean (some false)))
        · obtain ⟨w, hw, ⟨hf⟩⟩ := hfail
          let val : U → Bool := fun x =>
            if hx : x ∈ S then Classical.choose (hdef x hx) else true
          have hval : ∀ x : U, x ∈ S →
              BendDenotes m (ρ.push b x) body (.boolean (some (val x))) := fun x hx =>
            Classical.choice (by
              dsimp [val]
              rw [dite_eq_left hx]
              exact Classical.choose_spec (hdef x hx))
          have hfalse : val w = false := by
            have h1 := bendDenotes_sound (hval w hw)
            have h2 := bendDenotes_sound hf
            have heq := decodeOutcome_injective (h1.symm.trans h2)
            injection heq with hopt
            exact Option.some.inj hopt
          exact ⟨_, ⟨.all_fails b fresh hdom val hval w hw hfalse⟩⟩
        · have hall : ∀ x : U, x ∈ S →
              Nonempty (BendDenotes m (ρ.push b x) body (.boolean (some true))) := by
            intro x hx
            obtain ⟨r, hr⟩ := hdef x hx
            cases r with
            | true => exact hr
            | false => exact False.elim (hfail ⟨x, hx, hr⟩)
          exact ⟨_, ⟨.all_holds b fresh hdom (fun x hx => Classical.choice (hall x hx))⟩⟩

-- [proof->req~clafer-constraint-denotation~1]
/-- Exact bidirectional correspondence between Bend's relational `BendDenotes`
and canonical `Clafer.Constraints.Expr.denote`. -/
theorem bendDenotes_exact {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U)
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (ρ : BendEnvironment s U Γ) (e : BendConstraintTyping.Expr s Γ t)
    (out : BendOutcome U t) :
    Nonempty (BendDenotes m ρ e out) ↔
      e.decode.denote m.toOrdinary ρ.toOrdinary = decodeOutcome out := by
  constructor
  · rintro ⟨h⟩
    exact bendDenotes_sound h
  · intro h
    obtain ⟨out', ⟨hd⟩⟩ := bendDenotes_exists m e ρ
    have hs := bendDenotes_sound hd
    have heq : out' = out := decodeOutcome_injective (hs.symm.trans h)
    subst heq
    exact ⟨hd⟩

-- [proof->req~clafer-constraint-denotation~1]
/-- Denotation over `BendIntegerBinding.ofOrdinary b` agrees identically with
canonical denotation directly over `b`. -/
theorem bendDenotes_ofOrdinary {s : BendConstraintSupport.Support} {U : Type u}
    (b : Clafer.Constraints.IntegerBinding.{u,w} s.decode U)
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (ρ : BendEnvironment s U Γ) (e : BendConstraintTyping.Expr s Γ t)
    (out : BendOutcome U t) :
    Nonempty (BendDenotes (BendIntegerBinding.ofOrdinary b) ρ e out) ↔
      e.decode.denote b ρ.toOrdinary = decodeOutcome out := by
  rw [bendDenotes_exact]
  have hcongr := Clafer.Constraints.Expr.denote_congr e.decode
    (BendIntegerBinding.ofOrdinary b).toOrdinary b
    (BendIntegerBinding.ofOrdinary_toOrdinary_realization b)
    (BendIntegerBinding.ofOrdinary_toOrdinary_obj b)
    (by
      intro f
      have hiso := BendIntegerBinding.ofOrdinary_toOrdinary_map_iso b (s.decode.arrow f)
      ext p
      constructor
      · rintro ⟨l, hs, ht⟩
        exact ⟨hiso.equiv l, (hiso.source_eq l).trans hs, (hiso.target_eq l).trans ht⟩
      · rintro ⟨l, hs, ht⟩
        exact ⟨hiso.equiv.symm l, (hiso.symm.source_eq l).trans hs,
          (hiso.symm.target_eq l).trans ht⟩)
    ρ.toOrdinary
  rw [hcongr]

-- [proof->req~clafer-constraint-denotation~1]
theorem bendDenotes_unique {s : BendConstraintSupport.Support} {U : Type u}
    {m : BendIntegerBinding.{u,w} s U}
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    {ρ : BendEnvironment s U Γ} {e : BendConstraintTyping.Expr s Γ t}
    {o₁ o₂ : BendOutcome U t}
    (h₁ : BendDenotes m ρ e o₁) (h₂ : BendDenotes m ρ e o₂) : o₁ = o₂ :=
  decodeOutcome_injective ((bendDenotes_sound h₁).symm.trans (bendDenotes_sound h₂))

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- `BendDenotes` on `.all` factors exactly through `Universal`. -/
theorem all_universal_exact {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U)
    {Γ : List (BendConstraintTyping.Local s)} (ρ : BendEnvironment s U Γ)
    (b : BendConstraintTyping.Local s) (fresh : BendConstraintTyping.freshIn b.id Γ = true)
    (dom : BendConstraintTyping.Expr s Γ (.collection (.objects b.element)))
    (body : BendConstraintTyping.Expr s (b :: Γ) .boolean) (res : Option Bool) :
    Nonempty (BendDenotes m ρ (.all b fresh dom body) (.boolean res)) ↔
      ∃ S : Set U,
        Nonempty (BendDenotes m ρ dom (.collection S)) ∧
        Nonempty (Universal S (fun x r => BendDenotes m (ρ.push b x) body (.boolean r)) res) := by
  constructor
  · rintro ⟨h⟩
    cases h with
    | all_holds _ _ hdom hall => exact ⟨_, ⟨hdom⟩, ⟨.holds hall⟩⟩
    | all_fails _ _ hdom val hval w hw hfalse =>
      exact ⟨_, ⟨hdom⟩, ⟨.fails val hval w hw hfalse⟩⟩
    | all_undef _ _ hdom w hw hnone =>
      exact ⟨_, ⟨hdom⟩, ⟨.undef w hw hnone⟩⟩
  · rintro ⟨S, ⟨hdom⟩, ⟨huni⟩⟩
    cases huni with
    | holds hall => exact ⟨.all_holds b fresh hdom hall⟩
    | fails val hval w hw hfalse => exact ⟨.all_fails b fresh hdom val hval w hw hfalse⟩
    | undef w hw hnone => exact ⟨.all_undef b fresh hdom w hw hnone⟩

-- [impl->req~clafer-constraint-denotation~1]
/-- Definedness of a Bend expression in `(m, ρ)`: false is a defined result. -/
def BendDefined {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U)
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (ρ : BendEnvironment s U Γ) (e : BendConstraintTyping.Expr s Γ t) : Prop :=
  ∃ out : BendOutcome U t, Nonempty (BendDenotes m ρ e out) ∧ OutcomeDefined out

-- [impl->req~clafer-constraint-denotation~1]
/-- Satisfaction of a Bend Boolean expression in `(m, ρ)`. -/
def BendHolds {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U)
    {Γ : List (BendConstraintTyping.Local s)}
    (ρ : BendEnvironment s U Γ) (e : BendConstraintTyping.Expr s Γ .boolean) : Prop :=
  Nonempty (BendDenotes m ρ e (.boolean (some true)))

-- [proof->req~clafer-constraint-denotation~1]
theorem bendDefined_exact {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U)
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (ρ : BendEnvironment s U Γ) (e : BendConstraintTyping.Expr s Γ t) :
    BendDefined m ρ e ↔ e.decode.Defined m.toOrdinary ρ.toOrdinary := by
  constructor
  · rintro ⟨out, ⟨hd⟩, hdef⟩
    obtain ⟨v, hv⟩ := (outcomeDefined_iff_isSome out).mp hdef
    exact ⟨v, (bendDenotes_sound hd).trans hv⟩
  · rintro ⟨v, hv⟩
    obtain ⟨out, ⟨hd⟩⟩ := bendDenotes_exists m e ρ
    have hdec : decodeOutcome out = Option.some v := (bendDenotes_sound hd).symm.trans hv
    exact ⟨out, ⟨hd⟩, (outcomeDefined_iff_isSome out).mpr ⟨v, hdec⟩⟩

-- [proof->req~clafer-constraint-denotation~1]
theorem bendHolds_exact {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U)
    {Γ : List (BendConstraintTyping.Local s)}
    (ρ : BendEnvironment s U Γ) (e : BendConstraintTyping.Expr s Γ .boolean) :
    BendHolds m ρ e ↔ e.decode.Holds m.toOrdinary ρ.toOrdinary :=
  bendDenotes_exact m ρ e (.boolean (some true))

private theorem toOrdinary_obj_eq {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U) (u : s.decode.Vertex) :
    (m.toOrdinary.model.obj u : Set U) = (m.model.vertex (encodeVertex u)).extent :=
  m.model.decodePrefunctor_obj m.model_valid m.admitted u

private theorem toOrdinary_obj_decode {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U) (x : s.Vertex) :
    (m.toOrdinary.model.obj (decodeVertex x) : Set U) = (m.model.vertex x).extent :=
  m.model.decodePrefunctor_obj_decode m.model_valid m.admitted x

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Support footprint congruence: changes to unobserved extents or maps leave
`BendDenotes` unchanged. -/
theorem bendDenotes_support_congr {s : BendConstraintSupport.Support} {U : Type u}
    {Γ : List (BendConstraintTyping.Local s)} {t : BendConstraintTyping.Ty s}
    (e : BendConstraintTyping.Expr s Γ t)
    (m n : BendIntegerBinding.{u,w} s U)
    (hR : m.realization.toOrdinary m.realization_valid =
          n.realization.toOrdinary n.realization_valid)
    (hV : ∀ v : s.Vertex, BendFootprint.observesExtent v e = true →
      (m.model.vertex v).extent = (n.model.vertex v).extent)
    (hE : ∀ edge : s.Edge, BendFootprint.observesMap edge e = true →
      BendCollection.edgeRelation m edge = BendCollection.edgeRelation n edge)
    (ρ : BendEnvironment s U Γ) (out : BendOutcome U t) :
    Nonempty (BendDenotes m ρ e out) ↔ Nonempty (BendDenotes n ρ e out) := by
  rw [bendDenotes_exact, bendDenotes_exact]
  have hcongr := Clafer.Constraints.Expr.denote_support_congr e.decode m.toOrdinary n.toOrdinary
    hR
    (by
      intro u hu
      have hobs : BendFootprint.observesExtent (encodeVertex u) e = true :=
        (BendFootprint.observesExtent_exact (encodeVertex u) e).mpr
          (by rwa [decodeVertex_encodeVertex])
      rw [toOrdinary_obj_eq m u, toOrdinary_obj_eq n u]
      exact hV (encodeVertex u) hobs)
    (by
      intro f hf
      have hobs : BendFootprint.observesMap (encodeEdge f) e = true :=
        (BendFootprint.observesMap_exact (encodeEdge f) e).mpr
          (by rwa [decodeEdge_encodeEdge])
      have hm := BendCollection.edgeRelation_exact m (encodeEdge f)
      have hn := BendCollection.edgeRelation_exact n (encodeEdge f)
      have hhe := hE (encodeEdge f) hobs
      have hcast : ∀ {f₁ f₂ : s.decode.Edge}, f₁ = f₂ →
          ambientRelation (m.toOrdinary.model.map (s.decode.arrow f₁)) =
            ambientRelation (n.toOrdinary.model.map (s.decode.arrow f₁)) →
          ambientRelation (m.toOrdinary.model.map (s.decode.arrow f₂)) =
            ambientRelation (n.toOrdinary.model.map (s.decode.arrow f₂)) := by
        rintro _ _ rfl h; exact h
      exact hcast (decodeEdge_encodeEdge f) (hm.symm.trans (hhe.trans hn)))
    ρ.toOrdinary
  rw [hcongr]

/-! ## Section 5b: Derived Sugar Laws & Definedness Combinators -/

section SugarAndDefined

variable {s : BendConstraintSupport.Support} {U : Type u}
variable {Γ : List (BendConstraintTyping.Local s)}
variable (m : BendIntegerBinding.{u,w} s U) (ρ : BendEnvironment s U Γ)

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem denotes_some {k : BendConstraintTyping.Collection s}
    (a : BendConstraintTyping.Expr s Γ (.collection k))
    (S : Set (CollectionCarrier U k))
    (ha : BendDenotes m ρ a (.collection S))
    {n : Nat} (hf : BendCollection.HasCard S n) :
    BendHolds m ρ a.some ↔ S.Nonempty := by
  have hfin := ((BendCollection.hasCard_exact S n).mp ⟨hf⟩).1
  rw [bendHolds_exact]
  change (a.decode.some).Holds m.toOrdinary ρ.toOrdinary ↔ S.Nonempty
  rw [Clafer.Constraints.Expr.Holds,
    Clafer.Constraints.denotes_some m.toOrdinary ρ.toOrdinary a.decode S (bendDenotes_sound ha) hfin]
  simp only [Option.some.injEq, ULift.up.injEq, eq_iff_iff, iff_true]

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem denotes_no {k : BendConstraintTyping.Collection s}
    (a : BendConstraintTyping.Expr s Γ (.collection k))
    (S : Set (CollectionCarrier U k))
    (ha : BendDenotes m ρ a (.collection S))
    {n : Nat} (hf : BendCollection.HasCard S n) :
    BendHolds m ρ a.no ↔ S = ∅ := by
  have hfin := ((BendCollection.hasCard_exact S n).mp ⟨hf⟩).1
  rw [bendHolds_exact]
  change (a.decode.no).Holds m.toOrdinary ρ.toOrdinary ↔ S = ∅
  rw [Clafer.Constraints.Expr.Holds,
    Clafer.Constraints.denotes_no m.toOrdinary ρ.toOrdinary a.decode S (bendDenotes_sound ha) hfin]
  simp only [Option.some.injEq, ULift.up.injEq, eq_iff_iff, iff_true]

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem denotes_one {k : BendConstraintTyping.Collection s}
    (a : BendConstraintTyping.Expr s Γ (.collection k))
    (S : Set (CollectionCarrier U k))
    (ha : BendDenotes m ρ a (.collection S))
    {n : Nat} (hf : BendCollection.HasCard S n) :
    BendHolds m ρ a.one ↔ S.ncard = 1 := by
  have hfin := ((BendCollection.hasCard_exact S n).mp ⟨hf⟩).1
  rw [bendHolds_exact]
  change (a.decode.one).Holds m.toOrdinary ρ.toOrdinary ↔ S.ncard = 1
  rw [Clafer.Constraints.Expr.Holds,
    Clafer.Constraints.denotes_one m.toOrdinary ρ.toOrdinary a.decode S (bendDenotes_sound ha) hfin]
  simp only [Option.some.injEq, ULift.up.injEq, eq_iff_iff, iff_true]

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem denotes_lone {k : BendConstraintTyping.Collection s}
    (a : BendConstraintTyping.Expr s Γ (.collection k))
    (S : Set (CollectionCarrier U k))
    (ha : BendDenotes m ρ a (.collection S))
    {n : Nat} (hf : BendCollection.HasCard S n) :
    BendHolds m ρ a.lone ↔ S.ncard ≤ 1 := by
  have hfin := ((BendCollection.hasCard_exact S n).mp ⟨hf⟩).1
  rw [bendHolds_exact]
  change (a.decode.lone).Holds m.toOrdinary ρ.toOrdinary ↔ S.ncard ≤ 1
  rw [Clafer.Constraints.Expr.Holds,
    Clafer.Constraints.denotes_lone m.toOrdinary ρ.toOrdinary a.decode S (bendDenotes_sound ha) hfin]
  simp only [Option.some.injEq, ULift.up.injEq, eq_iff_iff, iff_true]

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem denotes_implies (a b : BendConstraintTyping.Expr s Γ .boolean) (p q : Bool)
    (ha : BendDenotes m ρ a (.boolean (some p)))
    (hb : BendDenotes m ρ b (.boolean (some q))) :
    Nonempty (BendDenotes m ρ (a.implies b) (.boolean (some (!p || q)))) := by
  rw [bendDenotes_exact]
  change (a.decode.implies b.decode).denote m.toOrdinary ρ.toOrdinary = decodeBool (some (!p || q))
  have ha' : a.decode.denote m.toOrdinary ρ.toOrdinary = Option.some ⟨p = true⟩ :=
    (bendDenotes_sound ha).trans (decodeBool_some p)
  have hb' : b.decode.denote m.toOrdinary ρ.toOrdinary = Option.some ⟨q = true⟩ :=
    (bendDenotes_sound hb).trans (decodeBool_some q)
  rw [Clafer.Constraints.denotes_implies m.toOrdinary ρ.toOrdinary a.decode b.decode
    (p = true) (q = true) ha' hb', decodeBool_some]
  cases p <;> cases q <;> simp

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem denotes_iff (a b : BendConstraintTyping.Expr s Γ .boolean) (p q : Bool)
    (ha : BendDenotes m ρ a (.boolean (some p)))
    (hb : BendDenotes m ρ b (.boolean (some q))) :
    Nonempty (BendDenotes m ρ (a.iff b) (.boolean (some (p == q)))) := by
  rw [bendDenotes_exact]
  change (a.decode.iff b.decode).denote m.toOrdinary ρ.toOrdinary = decodeBool (some (p == q))
  have ha' : a.decode.denote m.toOrdinary ρ.toOrdinary = Option.some ⟨p = true⟩ :=
    (bendDenotes_sound ha).trans (decodeBool_some p)
  have hb' : b.decode.denote m.toOrdinary ρ.toOrdinary = Option.some ⟨q = true⟩ :=
    (bendDenotes_sound hb).trans (decodeBool_some q)
  rw [Clafer.Constraints.denotes_iff m.toOrdinary ρ.toOrdinary a.decode b.decode
    (p = true) (q = true) ha' hb', decodeBool_some]
  cases p <;> cases q <;> simp

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem denotes_ge (a b : BendConstraintTyping.Expr s Γ .integer) (i j : Int)
    (ha : BendDenotes m ρ a (.integer (some i)))
    (hb : BendDenotes m ρ b (.integer (some j))) :
    Nonempty (BendDenotes m ρ (a.ge b)
      (.boolean (some (FormalCD.BendIntegerOrder.compare (fromInt j) (fromInt i))))) := by
  rw [bendDenotes_exact]
  change (a.decode.ge b.decode).denote m.toOrdinary ρ.toOrdinary =
    decodeBool (some (FormalCD.BendIntegerOrder.compare (fromInt j) (fromInt i)))
  rw [Clafer.Constraints.denotes_ge m.toOrdinary ρ.toOrdinary a.decode b.decode i j
    (bendDenotes_sound ha) (bendDenotes_sound hb), decodeBool_some]
  congr 2
  exact propext (FormalCD.BendIntegerOrder.all_integer_comparisons j i).symm

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem denotes_iff_true (a b : BendConstraintTyping.Expr s Γ .boolean)
    (hb : BendHolds m ρ b) (out : BendOutcome U .boolean) :
    Nonempty (BendDenotes m ρ (a.iff b) out) ↔ Nonempty (BendDenotes m ρ a out) := by
  rw [bendDenotes_exact, bendDenotes_exact]
  change (a.decode.iff b.decode).denote m.toOrdinary ρ.toOrdinary = decodeOutcome out ↔ _
  rw [Clafer.Constraints.denotes_iff_true m.toOrdinary ρ.toOrdinary a.decode b.decode
    ((bendHolds_exact m ρ b).mp hb)]

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem bendDefined_not {e : BendConstraintTyping.Expr s Γ .boolean}
    (h : BendDefined m ρ e) : BendDefined m ρ (.not e) :=
  (bendDefined_exact m ρ (.not e)).mpr ((bendDefined_exact m ρ e).mp h).not

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem bendDefined_and {a b : BendConstraintTyping.Expr s Γ .boolean}
    (ha : BendDefined m ρ a) (hb : BendDefined m ρ b) : BendDefined m ρ (.and a b) :=
  (bendDefined_exact m ρ (.and a b)).mpr
    (((bendDefined_exact m ρ a).mp ha).and ((bendDefined_exact m ρ b).mp hb))

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem bendDefined_equal {t : BendConstraintTyping.Ty s}
    {a b : BendConstraintTyping.Expr s Γ t}
    (ha : BendDefined m ρ a) (hb : BendDefined m ρ b) : BendDefined m ρ (.equal a b) :=
  (bendDefined_exact m ρ (.equal a b)).mpr
    (((bendDefined_exact m ρ a).mp ha).equal ((bendDefined_exact m ρ b).mp hb))

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem bendDefined_less {a b : BendConstraintTyping.Expr s Γ .integer}
    (ha : BendDefined m ρ a) (hb : BendDefined m ρ b) : BendDefined m ρ (.less a b) :=
  (bendDefined_exact m ρ (.less a b)).mpr
    (((bendDefined_exact m ρ a).mp ha).less ((bendDefined_exact m ρ b).mp hb))

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem bendDefined_implies {a b : BendConstraintTyping.Expr s Γ .boolean}
    (ha : BendDefined m ρ a) (hb : BendDefined m ρ b) : BendDefined m ρ (a.implies b) :=
  bendDefined_not m ρ (bendDefined_and m ρ ha (bendDefined_not m ρ hb))

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem bendDefined_iff {a b : BendConstraintTyping.Expr s Γ .boolean}
    (ha : BendDefined m ρ a) (hb : BendDefined m ρ b) : BendDefined m ρ (a.iff b) :=
  bendDefined_and m ρ (bendDefined_implies m ρ ha hb) (bendDefined_implies m ρ hb ha)

end SugarAndDefined

/-! ## Section 6: Typed Collection Meaning and Local Definedness Obligations -/

-- [impl->req~clafer-constraint-denotation~1]
/-- Typing invariant for collection outcomes in a `BendIntegerBinding`. -/
def CollectionTyped {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U) (k : BendConstraintTyping.Collection s)
    (S : Set (CollectionCarrier U k)) : Prop :=
  match k with
  | .objects x => ∀ u : U, u ∈ S → Nonempty ((m.model.vertex x).Contains u)
  | .relation x y => ∀ p : U × U, p ∈ S →
      Nonempty ((m.model.vertex x).Contains p.1) ∧
      Nonempty ((m.model.vertex y).Contains p.2)

-- [proof->req~clafer-constraint-denotation~1]
theorem collectionTyped_exact {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U) (k : BendConstraintTyping.Collection s)
    (S : Set (CollectionCarrier U k)) :
    CollectionTyped m k S ↔ k.decode.Typed m.toOrdinary S := by
  cases k with
  | objects x =>
    have hx := m.model.decodePrefunctor_obj_decode m.model_valid m.admitted x
    change (∀ u, u ∈ S → Nonempty ((m.model.vertex x).Contains u)) ↔
      S ⊆ (m.toOrdinary.model.obj (decodeVertex x) : Set U)
    constructor
    · intro h u hu
      exact hx.symm ▸ (BendAmbientGraph.Vertex.contains_exact _ u).mp (h u hu)
    · intro h u hu
      exact (BendAmbientGraph.Vertex.contains_exact _ u).mpr (hx ▸ h hu)
  | relation x y =>
    have hx := m.model.decodePrefunctor_obj_decode m.model_valid m.admitted x
    have hy := m.model.decodePrefunctor_obj_decode m.model_valid m.admitted y
    change (∀ p, p ∈ S →
        Nonempty ((m.model.vertex x).Contains p.1) ∧
        Nonempty ((m.model.vertex y).Contains p.2)) ↔
      (∀ p ∈ S, Set.Mem (m.toOrdinary.model.obj (decodeVertex x)) p.1 ∧
        Set.Mem (m.toOrdinary.model.obj (decodeVertex y)) p.2)
    constructor
    · intro h p hp
      obtain ⟨h1, h2⟩ := h p hp
      exact ⟨hx.symm ▸ (BendAmbientGraph.Vertex.contains_exact _ p.1).mp h1,
        hy.symm ▸ (BendAmbientGraph.Vertex.contains_exact _ p.2).mp h2⟩
    · intro h p hp
      obtain ⟨h1, h2⟩ := h p hp
      exact ⟨(BendAmbientGraph.Vertex.contains_exact _ p.1).mpr (hx ▸ h1),
        (BendAmbientGraph.Vertex.contains_exact _ p.2).mpr (hy ▸ h2)⟩

-- [proof->req~clafer-constraint-denotation~1]
/-- Every typed collection expression denotes a total, well-typed collection in
both Bend and canonical Lean semantics. -/
theorem collection_meaning_exact {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U)
    {Γ : List (BendConstraintTyping.Local s)} {k : BendConstraintTyping.Collection s}
    (e : BendConstraintTyping.Expr s Γ (.collection k))
    (ρ : BendEnvironment s U Γ) (hρ : ρ.Admissible m) :
    ∃ S : Set (CollectionCarrier U k),
      Nonempty (BendDenotes m ρ e (.collection S)) ∧
      CollectionTyped m k S ∧
      (e.decode.denote m.toOrdinary ρ.toOrdinary = Option.some S ∧
        k.decode.Typed m.toOrdinary S) := by
  have hρ' := (ρ.admissible_exact m).mp ⟨hρ⟩
  obtain ⟨S, hS, hT⟩ := e.decode.collection_meaning m.toOrdinary ρ.toOrdinary hρ'
  refine ⟨S, (bendDenotes_exact m ρ e (.collection S)).mpr hS,
    (collectionTyped_exact m k S).mpr hT, hS, hT⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Unary cardinality definedness requires only local finiteness of the
selected class extent (with Bend's `DecidableOn` eliminated classically). -/
theorem cardinality_objects_defined_exact {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U)
    {Γ : List (BendConstraintTyping.Local s)} {x : s.Vertex}
    (e : BendConstraintTyping.Expr s Γ (.collection (.objects x)))
    (ρ : BendEnvironment s U Γ) (hρ : ρ.Admissible m)
    {n : Nat} (hf : BendCollection.HasCard (m.model.vertex x).extent n) :
    BendDefined m ρ (.cardinality e) ∧
    (Clafer.Constraints.Expr.cardinality e.decode).Defined m.toOrdinary ρ.toOrdinary := by
  have hρ' := (ρ.admissible_exact m).mp ⟨hρ⟩
  have hfin : (m.toOrdinary.model.obj (decodeVertex x) : Set U).Finite := by
    rw [toOrdinary_obj_decode m x]
    exact ((BendCollection.hasCard_exact _ n).mp ⟨hf⟩).1
  have hord := e.decode.cardinality_objects_defined m.toOrdinary ρ.toOrdinary hρ' hfin
  exact ⟨(bendDefined_exact m ρ (.cardinality e)).mpr hord, hord⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Binary relation cardinality definedness uses only finite endpoint extents. -/
theorem cardinality_relation_defined_exact {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U)
    {Γ : List (BendConstraintTyping.Local s)} {x y : s.Vertex}
    (e : BendConstraintTyping.Expr s Γ (.collection (.relation x y)))
    (ρ : BendEnvironment s U Γ) (hρ : ρ.Admissible m)
    {nx ny : Nat}
    (hx : BendCollection.HasCard (m.model.vertex x).extent nx)
    (hy : BendCollection.HasCard (m.model.vertex y).extent ny) :
    BendDefined m ρ (.cardinality e) ∧
    (Clafer.Constraints.Expr.cardinality e.decode).Defined m.toOrdinary ρ.toOrdinary := by
  have hρ' := (ρ.admissible_exact m).mp ⟨hρ⟩
  have hfx : (m.toOrdinary.model.obj (decodeVertex x) : Set U).Finite := by
    rw [toOrdinary_obj_decode m x]
    exact ((BendCollection.hasCard_exact _ nx).mp ⟨hx⟩).1
  have hfy : (m.toOrdinary.model.obj (decodeVertex y) : Set U).Finite := by
    rw [toOrdinary_obj_decode m y]
    exact ((BendCollection.hasCard_exact _ ny).mp ⟨hy⟩).1
  have hord := e.decode.cardinality_relation_defined m.toOrdinary ρ.toOrdinary hρ' hfx hfy
  exact ⟨(bendDefined_exact m ρ (.cardinality e)).mpr hord, hord⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Typed singleton integer extraction is defined in both Bend and canonical
denotation once `HasCard S 1` holds. -/
theorem integerOf_singleton_defined_exact {s : BendConstraintSupport.Support} {U : Type u}
    (m : BendIntegerBinding.{u,w} s U)
    {Γ : List (BendConstraintTyping.Local s)} {x : s.Vertex}
    (e : BendConstraintTyping.Expr s Γ (.collection (.objects x)))
    (primitive : s.isInteger x = true)
    (ρ : BendEnvironment s U Γ) (hρ : ρ.Admissible m)
    (S : Set U) (hS : BendDenotes m ρ e (.collection S))
    (one : BendCollection.HasCard S 1) :
    BendDefined m ρ (.integerOf primitive e) ∧
    (Clafer.Constraints.Expr.integerOf
      (by rw [decode_isInteger_eq]; exact primitive) e.decode).Defined m.toOrdinary ρ.toOrdinary := by
  have hρ' := (ρ.admissible_exact m).mp ⟨hρ⟩
  have hS' : e.decode.denote m.toOrdinary ρ.toOrdinary = Option.some S :=
    bendDenotes_sound hS
  have hcard : S.ncard = 1 := ((BendCollection.hasCard_exact S 1).mp ⟨one⟩).2
  have hord := e.decode.integerOf_singleton_defined m.toOrdinary
    (by rw [decode_isInteger_eq]; exact primitive) ρ.toOrdinary hρ' S hS' hcard
  exact ⟨(bendDefined_exact m ρ (.integerOf primitive e)).mpr hord, hord⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Quantified bodies need definedness only at well-typed bound objects. -/
theorem all_defined_exact {s : BendConstraintSupport.Support} {U : Type u}
    {Γ : List (BendConstraintTyping.Local s)}
    (m : BendIntegerBinding.{u,w} s U)
    (ρ : BendEnvironment s U Γ) (hρ : ρ.Admissible m)
    (b : BendConstraintTyping.Local s) (fresh : BendConstraintTyping.freshIn b.id Γ = true)
    (domain : BendConstraintTyping.Expr s Γ (.collection (.objects b.element)))
    (body : BendConstraintTyping.Expr s (b :: Γ) .boolean)
    (hb : ∀ x : U, (m.model.vertex b.element).Contains x → BendDefined m (ρ.push b x) body) :
    BendDefined m ρ (.all b fresh domain body) ∧
    (Clafer.Constraints.Expr.all b.decode ((freshIn_decode b Γ).mp fresh)
      domain.decode body.decode).Defined m.toOrdinary ρ.toOrdinary := by
  have hρ' := (ρ.admissible_exact m).mp ⟨hρ⟩
  have hb' : ∀ x : U, Set.Mem (m.toOrdinary.model.obj b.decode.element) x →
      body.decode.Defined m.toOrdinary (ρ.toOrdinary.push b.decode x) := by
    intro x hx
    have hobj := m.model.decodePrefunctor_obj_decode m.model_valid m.admitted b.element
    obtain ⟨hc⟩ := (BendAmbientGraph.Vertex.contains_exact _ x).mpr (hobj ▸ hx)
    rw [← BendEnvironment.toOrdinary_push]
    exact (bendDefined_exact m (ρ.push b x) body).mp (hb x hc)
  have hord := Clafer.Constraints.Expr.all_defined m.toOrdinary ρ.toOrdinary hρ'
    b.decode ((freshIn_decode b Γ).mp fresh) domain.decode body.decode hb'
  exact ⟨(bendDefined_exact m ρ (.all b fresh domain body)).mpr hord, hord⟩

/-! ## Section 7: Empty-Collection Laws (`Empty`) -/

namespace EmptyLaws

variable {s : BendConstraintSupport.Support} {U : Type u}
variable {Γ : List (BendConstraintTyping.Local s)}
variable (m : BendIntegerBinding.{u,w} s U) (ρ : BendEnvironment s U Γ)

-- [proof->req~clafer-constraint-denotation~1]
theorem empty_defined (k : BendConstraintTyping.Collection s) :
    BendDefined m ρ (.empty k) :=
  ⟨.collection ∅, ⟨.empty k⟩, trivial⟩

theorem empty_observesExtent (v : s.Vertex) (k : BendConstraintTyping.Collection s) :
    BendFootprint.observesExtent v (BendConstraintTyping.Expr.empty (Γ := Γ) k) = false := rfl

theorem empty_observesMap (edge : s.Edge) (k : BendConstraintTyping.Collection s) :
    BendFootprint.observesMap edge (BendConstraintTyping.Expr.empty (Γ := Γ) k) = false := rfl

-- [proof->req~clafer-constraint-denotation~1]
theorem cardinality_empty (k : BendConstraintTyping.Collection s) :
    Nonempty (BendDenotes m ρ (.cardinality (.empty k)) (.integer (some 0))) := by
  rw [bendDenotes_exact]
  exact Clafer.Constraints.cardinality_empty m.toOrdinary ρ.toOrdinary k.decode

-- [proof->req~clafer-constraint-denotation~1]
theorem no_empty (k : BendConstraintTyping.Collection s) :
    BendHolds m ρ (BendConstraintTyping.Expr.no (.empty k)) := by
  rw [bendHolds_exact]
  exact Clafer.Constraints.no_empty m.toOrdinary ρ.toOrdinary k.decode

-- [proof->req~clafer-constraint-denotation~1]
theorem lone_empty (k : BendConstraintTyping.Collection s) :
    BendHolds m ρ (BendConstraintTyping.Expr.lone (.empty k)) := by
  rw [bendHolds_exact]
  exact Clafer.Constraints.lone_empty m.toOrdinary ρ.toOrdinary k.decode

-- [proof->req~clafer-constraint-denotation~1]
theorem some_empty (k : BendConstraintTyping.Collection s) :
    Nonempty (BendDenotes m ρ (BendConstraintTyping.Expr.some (.empty k)) (.boolean (some false))) := by
  rw [bendDenotes_exact]
  exact Clafer.Constraints.some_empty m.toOrdinary ρ.toOrdinary k.decode

-- [proof->req~clafer-constraint-denotation~1]
theorem one_empty (k : BendConstraintTyping.Collection s) :
    Nonempty (BendDenotes m ρ (BendConstraintTyping.Expr.one (.empty k)) (.boolean (some false))) := by
  rw [bendDenotes_exact]
  exact Clafer.Constraints.one_empty m.toOrdinary ρ.toOrdinary k.decode

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem union_empty {k : BendConstraintTyping.Collection s}
    (a : BendConstraintTyping.Expr s Γ (.collection k))
    (out : BendOutcome U (.collection k)) :
    Nonempty (BendDenotes m ρ (.setOp .union a (.empty k)) out) ↔
      Nonempty (BendDenotes m ρ a out) := by
  rw [bendDenotes_exact, bendDenotes_exact]
  exact ⟨fun h => (Clafer.Constraints.union_empty m.toOrdinary ρ.toOrdinary a.decode).symm.trans h,
    fun h => (Clafer.Constraints.union_empty m.toOrdinary ρ.toOrdinary a.decode).trans h⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem empty_union {k : BendConstraintTyping.Collection s}
    (a : BendConstraintTyping.Expr s Γ (.collection k))
    (out : BendOutcome U (.collection k)) :
    Nonempty (BendDenotes m ρ (.setOp .union (.empty k) a) out) ↔
      Nonempty (BendDenotes m ρ a out) := by
  rw [bendDenotes_exact, bendDenotes_exact]
  exact ⟨fun h => (Clafer.Constraints.empty_union m.toOrdinary ρ.toOrdinary a.decode).symm.trans h,
    fun h => (Clafer.Constraints.empty_union m.toOrdinary ρ.toOrdinary a.decode).trans h⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem difference_empty {k : BendConstraintTyping.Collection s}
    (a : BendConstraintTyping.Expr s Γ (.collection k))
    (out : BendOutcome U (.collection k)) :
    Nonempty (BendDenotes m ρ (.setOp .difference a (.empty k)) out) ↔
      Nonempty (BendDenotes m ρ a out) := by
  rw [bendDenotes_exact, bendDenotes_exact]
  exact ⟨fun h => (Clafer.Constraints.difference_empty m.toOrdinary ρ.toOrdinary a.decode).symm.trans h,
    fun h => (Clafer.Constraints.difference_empty m.toOrdinary ρ.toOrdinary a.decode).trans h⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem intersection_empty {k : BendConstraintTyping.Collection s}
    (a : BendConstraintTyping.Expr s Γ (.collection k)) (h : BendDefined m ρ a) :
    Nonempty (BendDenotes m ρ (.setOp .intersection a (.empty k)) (.collection ∅)) := by
  rw [bendDenotes_exact]
  exact Clafer.Constraints.intersection_empty m.toOrdinary ρ.toOrdinary a.decode
    ((bendDefined_exact m ρ a).mp h)

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem empty_difference {k : BendConstraintTyping.Collection s}
    (a : BendConstraintTyping.Expr s Γ (.collection k)) (h : BendDefined m ρ a) :
    Nonempty (BendDenotes m ρ (.setOp .difference (.empty k) a) (.collection ∅)) := by
  rw [bendDenotes_exact]
  exact Clafer.Constraints.empty_difference m.toOrdinary ρ.toOrdinary a.decode
    ((bendDefined_exact m ρ a).mp h)

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem empty_subset {k : BendConstraintTyping.Collection s}
    (a : BendConstraintTyping.Expr s Γ (.collection k)) (h : BendDefined m ρ a) :
    BendHolds m ρ (.subset (.empty k) a) := by
  rw [bendHolds_exact]
  exact Clafer.Constraints.empty_subset m.toOrdinary ρ.toOrdinary a.decode
    ((bendDefined_exact m ρ a).mp h)

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem image_empty {x y : s.Vertex}
    (r : BendConstraintTyping.Expr s Γ (.collection (.relation x y)))
    (h : BendDefined m ρ r) :
    Nonempty (BendDenotes m ρ (.image (.empty (.objects x)) r) (.collection ∅)) := by
  rw [bendDenotes_exact]
  exact Clafer.Constraints.image_empty m.toOrdinary ρ.toOrdinary r.decode
    ((bendDefined_exact m ρ r).mp h)

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem join_empty {x y z : s.Vertex}
    (r : BendConstraintTyping.Expr s Γ (.collection (.relation x y)))
    (h : BendDefined m ρ r) :
    Nonempty (BendDenotes m ρ (.join r (.empty (.relation y z))) (.collection ∅)) := by
  rw [bendDenotes_exact]
  exact Clafer.Constraints.join_empty m.toOrdinary ρ.toOrdinary r.decode
    ((bendDefined_exact m ρ r).mp h)

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem all_empty (b : BendConstraintTyping.Local s)
    (fresh : BendConstraintTyping.freshIn b.id Γ = true)
    (body : BendConstraintTyping.Expr s (b :: Γ) .boolean) :
    BendHolds m ρ (.all b fresh (.empty (.objects b.element)) body) := by
  rw [bendHolds_exact]
  exact Clafer.Constraints.all_empty m.toOrdinary ρ.toOrdinary b.decode
    ((freshIn_decode b Γ).mp fresh) body.decode

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem integerOf_empty {x : s.Vertex} (h : s.isInteger x = true) :
    Nonempty (BendDenotes m ρ (.integerOf h (.empty (.objects x))) (.integer none)) := by
  rw [bendDenotes_exact]
  exact Clafer.Constraints.integerOf_empty m.toOrdinary ρ.toOrdinary
    (by rw [decode_isInteger_eq]; exact h)

end EmptyLaws

/-! ## Section 8: Appendix 6 `VersionNavigation` Denotation Correspondence -/

namespace VersionNavigation

variable {U : Type u} (m : BendVersionModel.{u,w} U)

private theorem edgeRelation_image_eq_edgeImage {s : BendConstraintSupport.Support}
    (b : BendIntegerBinding.{u,w} s U) (e : s.Edge) (P : Set U) :
    BendCollection.relImageSet P (BendCollection.edgeRelation b e) = b.edgeImage e P := by
  rw [BendCollection.relImageSet_exact, BendCollection.edgeRelation_exact, b.edgeImage_exact]
  exact DPGraph.Predicates.image_span _ P

private theorem denote_cast_support {s₁ s₂ : Clafer.Constraints.Support}
    (hs : s₁ = s₂)
    (e₁ : Clafer.Constraints.Expr s₁ [] .boolean)
    (e₂ : Clafer.Constraints.Expr s₂ [] .boolean)
    (he : (⟨s₁, [], e₁⟩ : Clafer.Constraints.Constraint) = ⟨s₂, [], e₂⟩)
    (b : Clafer.Constraints.IntegerBinding.{u,w} s₁ U) (x : U) :
    e₁.denote b (.closed x) =
      e₂.denote (BendVersionModel.castIntegerBinding hs b) (.closed x) := by
  subst hs
  cases he
  rfl

-- [proof->req~clafer-constraint-denotation~1]
/-- General `Fragment.version` denotation follows the exact two-step navigation
and predicate-level extraction bridge, matching `VersionNavigation.denote_version`. -/
theorem denote_version {Γ : List (BendConstraintTyping.Local Fragment.support)}
    (ρ : BendEnvironment Fragment.support U Γ)
    (a : BendConstraintTyping.Expr Fragment.support Γ (.collection (.objects Fragment.vComp)))
    (S : Set U) (ha : BendDenotes m.toBendIntegerBinding ρ a (.collection S))
    (res : Option FormalCD.BendInteger.Integer) :
    Nonempty (BendDenotes m.toBendIntegerBinding ρ (Fragment.version a)
      (.integer (res.map toInt))) ↔
      Nonempty (PredResult m.realization (m.versionObjects S) res) := by
  have hstep1 :
      BendCollection.relImageSet S
        (BendCollection.edgeRelation m.toBendIntegerBinding Fragment.eVersionHead) =
      m.toBendIntegerBinding.edgeImage Fragment.eVersionHead S :=
    edgeRelation_image_eq_edgeImage m.toBendIntegerBinding Fragment.eVersionHead S
  have h1 : BendDenotes m.toBendIntegerBinding ρ
      (.image a (BendConstraintTyping.Expr.map (s := Fragment.support) Fragment.eVersionHead))
      (.collection (m.toBendIntegerBinding.edgeImage Fragment.eVersionHead S)) := by
    have raw := BendDenotes.image ha (BendDenotes.map (m := m.toBendIntegerBinding) (ρ := ρ)
      Fragment.eVersionHead)
    exact hstep1 ▸ raw
  have hstep2 :
      BendCollection.relImageSet (m.toBendIntegerBinding.edgeImage Fragment.eVersionHead S)
        (BendCollection.edgeRelation m.toBendIntegerBinding Fragment.eVersionDref) =
      m.versionObjects S :=
    edgeRelation_image_eq_edgeImage m.toBendIntegerBinding Fragment.eVersionDref _
  have h2 : BendDenotes m.toBendIntegerBinding ρ
      (.image (.image a (BendConstraintTyping.Expr.map (s := Fragment.support) Fragment.eVersionHead))
        (BendConstraintTyping.Expr.map (s := Fragment.support) Fragment.eVersionDref))
      (.collection (m.versionObjects S)) := by
    have raw := BendDenotes.image h1 (BendDenotes.map (m := m.toBendIntegerBinding) (ρ := ρ)
      Fragment.eVersionDref)
    exact hstep2 ▸ raw
  constructor
  · rintro ⟨hv⟩
    have hsound := bendDenotes_sound hv
    have h2s := bendDenotes_sound h2
    have hbind :
        (m.toBendIntegerBinding.toOrdinary.realization.extract (m.versionObjects S)).map ULift.up =
          (res.map toInt).map ULift.up := by
      have hdec : (Fragment.version a).decode.denote m.toBendIntegerBinding.toOrdinary ρ.toOrdinary =
          (((BendConstraintTyping.Expr.image
              (.image a (BendConstraintTyping.Expr.map (s := Fragment.support) Fragment.eVersionHead))
              (BendConstraintTyping.Expr.map (s := Fragment.support) Fragment.eVersionDref)).decode.denote
            m.toBendIntegerBinding.toOrdinary ρ.toOrdinary).bind
            (fun T => (m.toBendIntegerBinding.toOrdinary.realization.extract T).map ULift.up)) := rfl
      rw [hdec, h2s] at hsound
      exact hsound
    rw [predResult_exact m.realization m.realization_valid]
    have hbind' :
        ((m.realization.toOrdinary m.realization_valid).extract (m.versionObjects S)).map ULift.up =
          (res.map toInt).map ULift.up := hbind
    cases hext : (m.realization.toOrdinary m.realization_valid).extract (m.versionObjects S) with
    | none =>
      rw [hext] at hbind'
      cases res with
      | none => rfl
      | some n => simp at hbind'
    | some k =>
      rw [hext] at hbind'
      cases res with
      | none => simp at hbind'
      | some n =>
        simp only [Option.map_some, Option.some.injEq, ULift.up.injEq] at hbind'
        rw [hbind']
        rfl
  · rintro ⟨hr⟩
    exact ⟨.integerOf rfl h2 hr⟩

-- [proof->req~clafer-constraint-denotation~1]
/-- Denotation of `Fragment.displayVersion` on a closed display environment,
agreeing with `Clafer.Constraints.VersionNavigation.denote_displayVersion`. -/
theorem denote_displayVersion (d : (m.model.vertex Fragment.vDisplay).Carrier)
    (res : Option FormalCD.BendInteger.Integer) :
    (Nonempty (BendDenotes m.toBendIntegerBinding
      (.closed ((m.model.vertex Fragment.vDisplay).embed d))
      Fragment.displayVersion (.integer (res.map toInt))) ↔
      Nonempty (PredResult m.realization
        (m.versionObjects {(m.model.vertex Fragment.vDisplay).embed d}) res)) ∧
    Clafer.Constraints.VersionNavigation.displayVersion.denote
      m.toOrdinary.toIntegerBinding (.closed (m.displayPoint d).val) =
      (m.toOrdinary.realization.extract
        (m.toOrdinary.versionObjects {(m.displayPoint d).val})).map ULift.up := by
  refine ⟨?_, Clafer.Constraints.VersionNavigation.denote_displayVersion m.toOrdinary (m.displayPoint d)⟩
  exact denote_version m (.closed ((m.model.vertex Fragment.vDisplay).embed d))
    (.widenObjects Fragment.displayWiden .this)
    {(m.model.vertex Fragment.vDisplay).embed d}
    (.widenObjects Fragment.displayWiden .this)
    res

-- [proof->req~clafer-constraint-denotation~1]
/-- Denotation of `Fragment.serverVersion` on a closed display environment,
agreeing with `Clafer.Constraints.VersionNavigation.denote_serverVersion`. -/
theorem denote_serverVersion (d : (m.model.vertex Fragment.vDisplay).Carrier)
    (res : Option FormalCD.BendInteger.Integer) :
    (Nonempty (BendDenotes m.toBendIntegerBinding
      (.closed ((m.model.vertex Fragment.vDisplay).embed d))
      Fragment.serverVersion (.integer (res.map toInt))) ↔
      Nonempty (PredResult m.realization (m.versionObjects (m.serverObjects d)) res)) ∧
    Clafer.Constraints.VersionNavigation.serverVersion.denote
      m.toOrdinary.toIntegerBinding (.closed (m.displayPoint d).val) =
      (m.toOrdinary.realization.extract
        (m.toOrdinary.versionObjects (m.toOrdinary.serverObjects (m.displayPoint d)))).map ULift.up := by
  refine ⟨?_, Clafer.Constraints.VersionNavigation.denote_serverVersion m.toOrdinary (m.displayPoint d)⟩
  let ρ := BendEnvironment.closed (s := Fragment.support) ((m.model.vertex Fragment.vDisplay).embed d)
  have hstep1 :
      BendCollection.relImageSet {(m.model.vertex Fragment.vDisplay).embed d}
        (BendCollection.edgeRelation m.toBendIntegerBinding Fragment.eServerHead) =
      m.toBendIntegerBinding.edgeImage Fragment.eServerHead
        {(m.model.vertex Fragment.vDisplay).embed d} :=
    edgeRelation_image_eq_edgeImage m.toBendIntegerBinding Fragment.eServerHead _
  have h1 : BendDenotes m.toBendIntegerBinding ρ
      (.image .this (BendConstraintTyping.Expr.map (s := Fragment.support) Fragment.eServerHead))
      (.collection (m.toBendIntegerBinding.edgeImage Fragment.eServerHead
        {(m.model.vertex Fragment.vDisplay).embed d})) := by
    have raw := BendDenotes.image (BendDenotes.this (m := m.toBendIntegerBinding) (ρ := ρ))
      (BendDenotes.map (m := m.toBendIntegerBinding) (ρ := ρ) Fragment.eServerHead)
    exact hstep1 ▸ raw
  have hstep2 :
      BendCollection.relImageSet
        (m.toBendIntegerBinding.edgeImage Fragment.eServerHead
          {(m.model.vertex Fragment.vDisplay).embed d})
        (BendCollection.edgeRelation m.toBendIntegerBinding Fragment.eServerDref) =
      m.serverObjects d :=
    edgeRelation_image_eq_edgeImage m.toBendIntegerBinding Fragment.eServerDref _
  have h2 : BendDenotes m.toBendIntegerBinding ρ
      (.image (.image .this (BendConstraintTyping.Expr.map (s := Fragment.support) Fragment.eServerHead))
        (BendConstraintTyping.Expr.map (s := Fragment.support) Fragment.eServerDref))
      (.collection (m.serverObjects d)) := by
    have raw := BendDenotes.image h1
      (BendDenotes.map (m := m.toBendIntegerBinding) (ρ := ρ) Fragment.eServerDref)
    exact hstep2 ▸ raw
  exact denote_version m ρ
    (.widenObjects Fragment.ecuWiden
      (.image (.image .this (BendConstraintTyping.Expr.map (s := Fragment.support) Fragment.eServerHead))
        (BendConstraintTyping.Expr.map (s := Fragment.support) Fragment.eServerDref)))
    (m.serverObjects d)
    (.widenObjects Fragment.ecuWiden h2)
    res

private theorem comparison_denote_bridge (d : (m.model.vertex Fragment.vDisplay).Carrier) :
    Fragment.comparison.decode.denote m.toBendIntegerBinding.toOrdinary
      (.closed ((m.model.vertex Fragment.vDisplay).embed d)) =
    Clafer.Constraints.VersionNavigation.comparison.denote
      m.toOrdinary.toIntegerBinding (.closed (m.displayPoint d).val) :=
  denote_cast_support Fragment.support_decode
    Fragment.comparison.decode Clafer.Constraints.VersionNavigation.comparison
    Fragment.constraint_decode
    m.toBendIntegerBinding.toOrdinary ((m.model.vertex Fragment.vDisplay).embed d)

-- [proof->req~clafer-constraint-environments~1]
/-- Well-definedness of Appendix 6's `comparison` derived from the four map
multiplicity obligations in `BendVersionModel`, agreeing with canonical
`VersionNavigation.denotation_defined`. -/
theorem denotation_defined (d : (m.model.vertex Fragment.vDisplay).Carrier) :
    BendDefined m.toBendIntegerBinding
      (.closed ((m.model.vertex Fragment.vDisplay).embed d)) Fragment.comparison ∧
    Clafer.Constraints.VersionNavigation.comparison.Defined
      m.toOrdinary.toIntegerBinding (.closed (m.displayPoint d).val) := by
  have hord := Clafer.Constraints.VersionNavigation.denotation_defined m.toOrdinary (m.displayPoint d)
  refine ⟨?_, hord⟩
  rw [bendDefined_exact, BendEnvironment.toOrdinary_closed]
  obtain ⟨v, hv⟩ := hord
  exact ⟨v, (comparison_denote_bridge m d).trans hv⟩

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Exact agreement between Bend's `BendDenotes` of `Fragment.comparison`,
structural signed order `compare j i`, and canonical
`VersionNavigation.comparison_agrees`. -/
theorem comparison_agrees (d : (m.model.vertex Fragment.vDisplay).Carrier)
    (i j : FormalCD.BendInteger.Integer)
    (hd : m.versionObjects {(m.model.vertex Fragment.vDisplay).embed d} = {m.realization.encode i})
    (hs : m.versionObjects (m.serverObjects d) = {m.realization.encode j}) :
    Nonempty (BendDenotes m.toBendIntegerBinding
      (.closed ((m.model.vertex Fragment.vDisplay).embed d))
      Fragment.comparison
      (.boolean (some (FormalCD.BendIntegerOrder.compare j i)))) ∧
    Clafer.Constraints.VersionNavigation.comparison.denote
      m.toOrdinary.toIntegerBinding (.closed (m.displayPoint d).val) =
      Option.some ⟨toInt j ≤ toInt i⟩ := by
  have hd' : m.toOrdinary.versionObjects {(m.displayPoint d).val} =
      {m.toOrdinary.realization.encode (toInt i)} := by
    rw [← m.versionObjects_exact, m.toOrdinary_realization]
    change m.versionObjects {(m.model.vertex Fragment.vDisplay).embed d} =
      {m.realization.encode (fromInt (toInt i))}
    rw [from_to]
    exact hd
  have hs' : m.toOrdinary.versionObjects (m.toOrdinary.serverObjects (m.displayPoint d)) =
      {m.toOrdinary.realization.encode (toInt j)} := by
    rw [← m.serverObjects_exact, ← m.versionObjects_exact, m.toOrdinary_realization]
    change m.versionObjects (m.serverObjects d) =
      {m.realization.encode (fromInt (toInt j))}
    rw [from_to]
    exact hs
  have hord := Clafer.Constraints.VersionNavigation.comparison_agrees m.toOrdinary
    (m.displayPoint d) (toInt i) (toInt j) hd' hs'
  refine ⟨?_, hord⟩
  rw [bendDenotes_exact, BendEnvironment.toOrdinary_closed, comparison_denote_bridge, hord]
  change Option.some ⟨toInt j ≤ toInt i⟩ = decodeBool (some (FormalCD.BendIntegerOrder.compare j i))
  rw [decodeBool_some]
  congr 2
  exact propext (FormalCD.BendIntegerOrder.compare_exact j i).symm

private theorem castIntegerBinding_symm_cancel {s₁ s₂ : Clafer.Constraints.Support} (h : s₁ = s₂)
    (b : Clafer.Constraints.IntegerBinding.{u,w} s₂ U) :
    BendVersionModel.castIntegerBinding h (BendVersionModel.castIntegerBinding h.symm b) = b := by
  subst h; rfl

-- [proof->req~clafer-constraint-semantic-laws~1]
/-- Denotation of `Fragment.comparison` over `BendVersionModel.ofOrdinary m`
agrees directly with canonical `VersionNavigation.comparison.denote` over `m`. -/
theorem comparison_denote_ofOrdinary (m : Clafer.Constraints.VersionNavigation.Model.{u,w} U)
    (x : U) (res : Option Bool) :
    Nonempty (BendDenotes (BendVersionModel.ofOrdinary m).toBendIntegerBinding
      (.closed x) Fragment.comparison (.boolean res)) ↔
      Clafer.Constraints.VersionNavigation.comparison.denote
        m.toIntegerBinding (.closed x) = decodeBool res := by
  change Nonempty (BendDenotes
      (BendIntegerBinding.ofOrdinary
        (BendVersionModel.castIntegerBinding Fragment.support_decode.symm m.toIntegerBinding))
      (.closed x) Fragment.comparison (.boolean res)) ↔ _
  rw [bendDenotes_ofOrdinary, BendEnvironment.toOrdinary_closed]
  have hbridge :
      Fragment.comparison.decode.denote
        (BendVersionModel.castIntegerBinding Fragment.support_decode.symm m.toIntegerBinding)
        (.closed x) =
      Clafer.Constraints.VersionNavigation.comparison.denote m.toIntegerBinding (.closed x) := by
    have h := denote_cast_support Fragment.support_decode
      Fragment.comparison.decode Clafer.Constraints.VersionNavigation.comparison
      Fragment.constraint_decode
      (BendVersionModel.castIntegerBinding Fragment.support_decode.symm m.toIntegerBinding) x
    simpa [castIntegerBinding_symm_cancel Fragment.support_decode m.toIntegerBinding] using h
  rw [hbridge]
  rfl

end VersionNavigation

end

end Clafer.BendConstraintDenotation
