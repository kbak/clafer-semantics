module

public import Clafer.Behavioral.CapacityBounds
public import Clafer.Behavioral.Properties

/-!
# Pool-restriction soundness via trace renaming / ever-live carrier embeddings

Closes the step from per-parent `EverLiveUnder` cardinality bounds (Theorems 1 and 2 in
`Clafer.Behavioral.CapacityBounds`) to sound `Properties.Model.Asserts` and
`Properties.Model.Possible` equivalence over a smaller reduced slot pool.

Constructs trace transport `transportTrace` along an injective `CarrierEmbedding` preserving
`Structural.Valid`, `Modifiers.Holds`, `WithinScope`, `Observation.sets`, and all temporal
formulas, builds an ever-live carrier embedding by containment-tree depth induction
(`exists_liveEmbedding_of_perParentCap`), and derives end-to-end pool-restriction theorems
(`sets_pool_restriction_asserts_and_possible_iff`, `sets_any_pool_equivalence_iff`,
`final_staticParent_pool_restriction_iff`, `pigeonhole_pool_restriction_iff`).
-/

@[expose] public section
namespace Clafer.Behavioral.CapacityBounds

open Clafer.Behavioral
open Clafer.Behavioral.TraceSystem
open Clafer.Semantics

universe u v

/-! ## 3. Renaming / ever-live embedding invariance and pool-restriction soundness -/

section PoolRestriction

-- [impl->req~behavioral-k-induction~1]
/-- All identities that are live at least once during an infinite trace `τ`. -/
def EverAlive {C : Type} {U : Type u} (τ : Trace C U) : Set U :=
  {x | ∃ t, x ∈ τ.live t}

/-- Validity of a static `Identities` pool independent of any particular trace. -/
abbrev IdentitiesValidPool {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) : Prop :=
  Structural.IdentitiesValid m (toTrace ids (fun _ => ⟨∅, fun _ _ _ => False⟩))

/-- Depth of an identity from the synthetic root along `ids.parent`. -/
inductive HasDepth {C : Type} {U : Type u} (ids : Identities C U) : Nat → U → Prop
  | zero : HasDepth ids 0 ids.root
  | succ {n : Nat} {x p : U} :
      ids.parent x = some p → HasDepth ids n p → HasDepth ids (n + 1) x

/-- An injective carrier embedding on a parent-closed carrier subset `W ⊆ U`
(containing `ids₁.root`) from pool `ids₁` into pool `ids₂`, preserving `root`,
`directType`, and `parent`. Setting `W = Set.univ` yields a full `PoolEmbedding`;
setting `W = EverAlive τ` yields a trace-specific ever-live embedding. -/
structure CarrierEmbedding {k : Nat} {U : Type u} {V : Type v}
    (W : Set U) (ids₁ : Identities (Fin k) U) (ids₂ : Identities (Fin k) V) where
  toFun : U → V
  root_mem : ids₁.root ∈ W
  injOn : Set.InjOn toFun W
  map_root : toFun ids₁.root = ids₂.root
  map_type : ∀ x ∈ W, ids₂.directType (toFun x) = ids₁.directType x
  map_parent : ∀ x ∈ W, ∀ p, ids₁.parent x = some p →
    p ∈ W ∧ ids₂.parent (toFun x) = some (toFun p)

/-- Full-carrier injective pool embedding (e.g. a reduced slot pool embedded into
a larger unreduced or universal identity pool). -/
abbrev PoolEmbedding {k : Nat} {U : Type u} {V : Type v}
    (ids₁ : Identities (Fin k) U) (ids₂ : Identities (Fin k) V) :=
  CarrierEmbedding Set.univ ids₁ ids₂

/-- Transport a trace `τ` along an embedding function `f : U → V` into a target
identity pool `ids₂`. Live sets and dereference links are pushed forward along `f`. -/
def transportTrace {k : Nat} {U : Type u} {V : Type v}
    (ids₂ : Identities (Fin k) V) (f : U → V) (τ : Trace (Fin k) U) : Trace (Fin k) V where
  identities := ids₂
  live t := f '' τ.live t
  deref t d y₁ y₂ :=
    ∃ x₁ x₂, x₁ ∈ τ.live t ∧ x₂ ∈ τ.live t ∧ f x₁ = y₁ ∧ f x₂ = y₂ ∧ τ.deref t d x₁ x₂

/-- An environment whose `this` and bound sets all lie inside `W`. -/
def EnvIn {U : Type u} (W : Set U) {n : Nat} (ρ : Environment U n) : Prop :=
  ρ.this ∈ W ∧ ∀ i, ρ.lookup i ⊆ W

/-- Image of a behavioral environment under a carrier map `f : U → V`. -/
def envMap {U : Type u} {V : Type v} (f : U → V) {n : Nat}
    (ρ : Environment U n) : Environment V n where
  this := f ρ.this
  lookup i := f '' ρ.lookup i

/-- Equivariance of partial observations across a carrier embedding `f` on `W`. -/
structure EmbeddingEquivariantObs {A D : Nat → Type} {U : Type u} {V : Type v}
    (W : Set U) (f : U → V)
    (O₁ : PartialObservation A D U) (O₂ : PartialObservation A D V) : Prop where
  atom_eq : ∀ {n} (a : A n) (ρ : Environment U n) (t : Nat),
    EnvIn W ρ → O₂.atom a (envMap f ρ) t = O₁.atom a ρ t
  domain_eq : ∀ {n} (dom : D n) (ρ : Environment U n) (t : Nat),
    EnvIn W ρ → O₂.domain dom (envMap f ρ) t = (O₁.domain dom ρ t).map (f '' ·)
  domain_in_W : ∀ {n} (dom : D n) (ρ : Environment U n) (t : Nat) (S : Set U),
    EnvIn W ρ → O₁.domain dom ρ t = some S → S ⊆ W

/-- Equivariance of constraint attachment contexts across a carrier embedding `f` on `W`. -/
def EmbeddingEquivariantContext {U : Type u} {V : Type v} (W : Set U) (f : U → V)
    (ctx₁ : Nat → Set U) (ctx₂ : Nat → Set V) : Prop :=
  (∀ t, ctx₁ t ⊆ W) ∧ (∀ t, ctx₂ t = f '' ctx₁ t)

/-- A static identity pool `ids` allocates at least `cap d` distinct slots of direct
type `d` under every parent identity of `d`'s declared parent type `c`, for every
non-root concrete declaration `d` with finite capacity `cap d = some n`. -/
def HasPerParentSlots {k : Nat} {V : Type v} (m : Structural.Core k)
    (ids : Identities (Fin k) V) (cap : Fin k → Option Nat) : Prop :=
  ∀ d c n, m.family.parent d = some c → m.authoredAbstract d = false →
    cap d = some n →
    ∀ q : V, m.toEffectiveCore.Ancestor (ids.directType q) c →
      (n : ENat) ≤ {y : V | ids.directType y = d ∧ ids.parent y = some q}.encard

/-- Slot-embedding condition for declarations left unbounded (`cap d = none`, such as
unbounded primitive domains). Vacuously true when all non-root concrete declarations
are finitely capped. -/
def HasUnboundedSlots {k : Nat} {U : Type u} {V : Type v} (m : Structural.Core k)
    (ids₁ : Identities (Fin k) U) (ids₂ : Identities (Fin k) V)
    (cap : Fin k → Option Nat) : Prop :=
  ∀ d c, m.family.parent d = some c → m.authoredAbstract d = false →
    cap d = none →
    ∀ (p : U) (q : V), ids₂.directType q = ids₁.directType p →
      Nonempty ({x : U // ids₁.directType x = d ∧ ids₁.parent x = some p} ↪
        {y : V // ids₂.directType y = d ∧ ids₂.parent y = some q})

-- [proof->req~behavioral-k-induction~1]
theorem hasDepth_unique {C : Type} {U : Type u} {ids : Identities C U}
    (hroot : ids.parent ids.root = none) {n₁ n₂ : Nat} {x : U}
    (h₁ : HasDepth ids n₁ x) (h₂ : HasDepth ids n₂ x) : n₁ = n₂ := by
  induction h₁ generalizing n₂ with
  | zero =>
    cases h₂ with
    | zero => rfl
    | succ hp _ => rw [hroot] at hp; cases hp
  | @succ n₁ x p hp _ ih =>
    cases h₂ with
    | zero => rw [hroot] at hp; cases hp
    | @succ n₂ _ p' hp' h₂' =>
      have hpp' : p = p' := Option.some.inj (hp.symm.trans hp')
      subst hpp'
      exact congrArg Nat.succ (ih h₂')

theorem everAlive_hasDepth {k : Nat} {U : Type u} {m : Structural.Core k}
    {τ : Trace (Fin k) U} (hv : Structural.Valid m τ) {x : U} (hx : x ∈ EverAlive τ) :
    ∃ n, HasDepth τ.identities n x := by
  obtain ⟨t, hxt⟩ := hx
  have hr : (τ.raw m.toEffectiveCore t).Reaches x := (hv.states t).reachable x hxt
  clear hxt
  induction hr with
  | refl => exact ⟨0, .zero⟩
  | @tail b c _ hbc ih =>
    obtain ⟨_, hd⟩ := hbc
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ hd.1.2.2 hn⟩

private theorem hasDepth_zero_eq {C : Type} {U : Type u} {ids : Identities C U}
    {x : U} (h : HasDepth ids 0 x) : x = ids.root := by
  cases h; rfl

private theorem envIn_push {U : Type u} {W : Set U} {n : Nat} {ρ : Environment U n}
    {S : Set U} (hρ : EnvIn W ρ) (hS : S ⊆ W) : EnvIn W (ρ.push S) := by
  refine ⟨hρ.1, fun i => ?_⟩
  cases i using Fin.cases with
  | zero => simpa [Environment.push_zero] using hS
  | succ j => simpa [Environment.push_succ] using hρ.2 j

private theorem envMap_push {U : Type u} {V : Type v} (f : U → V) {n : Nat}
    (ρ : Environment U n) (S : Set U) :
    envMap f (ρ.push S) = (envMap f ρ).push (f '' S) := by
  cases ρ with
  | mk th lk =>
    simp only [envMap, Environment.push]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

private theorem envMap_closed {U : Type u} {V : Type v} (f : U → V) (x : U) :
    envMap f (.closed x) = .closed (f x) := by
  simp only [envMap, Environment.closed]
  congr 1
  funext i
  exact Fin.elim0 i

section TransportProofs

variable {k : Nat} {U : Type u} {V : Type v}
variable {m : Structural.Core k} {τ : Trace (Fin k) U}
variable {W : Set U} {ids₂ : Identities (Fin k) V}

theorem transportTrace_live_iff (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) (t : Nat) {x : U} (hx : x ∈ W) :
    e.toFun x ∈ (transportTrace ids₂ e.toFun τ).live t ↔ x ∈ τ.live t := by
  constructor
  · rintro ⟨x', hx', heq⟩
    have hx'W : x' ∈ W := hW ⟨t, hx'⟩
    exact (e.injOn hx'W hx heq) ▸ hx'
  · intro hxt
    exact ⟨x, hxt, rfl⟩

theorem transportTrace_mem_head_iff (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) (t : Nat) (d : Fin k) (y : V) :
    y ∈ ((transportTrace ids₂ e.toFun τ).raw m.toEffectiveCore t).head d ↔
      ∃ x ∈ (τ.raw m.toEffectiveCore t).head d, e.toFun x = y := by
  constructor
  · rintro ⟨⟨x, hxt, rfl⟩, hanc⟩
    have hxW : x ∈ W := hW ⟨t, hxt⟩
    change m.toEffectiveCore.Ancestor (ids₂.directType (e.toFun x)) d at hanc
    rw [e.map_type x hxW] at hanc
    exact ⟨x, ⟨hxt, hanc⟩, rfl⟩
  · rintro ⟨x, ⟨hxt, hanc⟩, rfl⟩
    have hxW : x ∈ W := hW ⟨t, hxt⟩
    exact ⟨⟨x, hxt, rfl⟩, (e.map_type x hxW).symm ▸ hanc⟩

theorem transportTrace_head_eq_image (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) (t : Nat) (d : Fin k) :
    ((transportTrace ids₂ e.toFun τ).raw m.toEffectiveCore t).head d =
      e.toFun '' (τ.raw m.toEffectiveCore t).head d := by
  ext y
  exact transportTrace_mem_head_iff hW e t d y

theorem transportTrace_contains_iff (hv : Structural.Valid m τ)
    (hids₂ : IdentitiesValidPool m ids₂) (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) (t : Nat) (d : Fin k) (q y : V) :
    ((transportTrace ids₂ e.toFun τ).raw m.toEffectiveCore t).contains d q y ↔
      ∃ p x, e.toFun p = q ∧ e.toFun x = y ∧ (τ.raw m.toEffectiveCore t).contains d p x := by
  constructor
  · rintro ⟨⟨⟨p, hpt, rfl⟩, ⟨x, hxt, rfl⟩, hpar⟩, hanc, hpar_d⟩
    have hpW : p ∈ W := hW ⟨t, hpt⟩
    have hxW : x ∈ W := hW ⟨t, hxt⟩
    change ids₂.parent (e.toFun x) = some (e.toFun p) at hpar
    change m.toEffectiveCore.Ancestor (ids₂.directType (e.toFun x)) d at hanc
    have hxr : x ≠ τ.identities.root := by
      intro hrt
      subst hrt
      rw [e.map_root] at hpar
      have hrt_par : ids₂.parent ids₂.root = none := hids₂.root_parent
      rw [hrt_par] at hpar
      cases hpar
    obtain ⟨p', hp'⟩ := hv.identities.parent_exists x hxr
    obtain ⟨hp'W, hpar2⟩ := e.map_parent x hxW p' hp'
    have hpp' : p' = p := e.injOn hp'W hpW (Option.some.inj (hpar2.symm.trans hpar))
    subst hpp'
    rw [e.map_type x hxW] at hanc
    exact ⟨p', x, rfl, rfl, ⟨hpt, hxt, hp'⟩, hanc, hpar_d⟩
  · rintro ⟨p, x, rfl, rfl, ⟨hpt, hxt, hp⟩, hanc, hpar_d⟩
    have hxW : x ∈ W := hW ⟨t, hxt⟩
    obtain ⟨_, hpar2⟩ := e.map_parent x hxW p hp
    exact ⟨⟨⟨p, hpt, rfl⟩, ⟨x, hxt, rfl⟩, hpar2⟩, (e.map_type x hxW).symm ▸ hanc, hpar_d⟩

theorem transportTrace_deref_iff (hv : Structural.Valid m τ)
    (hW : EverAlive τ ⊆ W) (e : CarrierEmbedding W τ.identities ids₂)
    (t : Nat) (d : Fin k) {x₁ x₂ : U} (hx₁ : x₁ ∈ W) (hx₂ : x₂ ∈ W) :
    (transportTrace ids₂ e.toFun τ).deref t d (e.toFun x₁) (e.toFun x₂) ↔
      τ.deref t d x₁ x₂ := by
  constructor
  · rintro ⟨a, b, ha, hb, hea, heb, hlink⟩
    have ha1 : a = x₁ := e.injOn (hW ⟨t, ha⟩) hx₁ hea
    have hb2 : b = x₂ := e.injOn (hW ⟨t, hb⟩) hx₂ heb
    subst ha1; subst hb2
    exact hlink
  · intro hlink
    obtain ⟨h1, _, _, h2⟩ := (hv.states t).typed.2 d x₁ x₂ hlink
    exact ⟨x₁, x₂, h1.1, h2.1, rfl, rfl, hlink⟩

theorem transportTrace_inheritedDeref_iff (hv : Structural.Valid m τ)
    (hW : EverAlive τ ⊆ W) (e : CarrierEmbedding W τ.identities ids₂)
    (t : Nat) (d : Fin k) (y₁ y₂ : V) :
    InheritedReference.deref m.family ((transportTrace ids₂ e.toFun τ).raw m.toEffectiveCore t) d y₁ y₂ ↔
      ∃ x₁ x₂, e.toFun x₁ = y₁ ∧ e.toFun x₂ = y₂ ∧
        InheritedReference.deref m.family (τ.raw m.toEffectiveCore t) d x₁ x₂ := by
  constructor
  · rintro ⟨o, hown, hy₁, a, b, ha, hb, hea, heb, hlink⟩
    have haW : a ∈ W := hW ⟨t, ha⟩
    have hy₁' : a ∈ (τ.raw m.toEffectiveCore t).head d := by
      obtain ⟨x, hx, hxe⟩ := (transportTrace_mem_head_iff hW e t d y₁).mp hy₁
      have hxa : x = a := e.injOn (hW ⟨t, hx.1⟩) haW (hxe.trans hea.symm)
      exact hxa ▸ hx
    exact ⟨a, b, hea, heb, o, hown, hy₁', hlink⟩
  · rintro ⟨x₁, x₂, rfl, rfl, o, hown, hx₁, hlink⟩
    obtain ⟨h1, _, _, h2⟩ := (hv.states t).typed.2 o x₁ x₂ hlink
    exact ⟨o, hown, (transportTrace_mem_head_iff hW e t d (e.toFun x₁)).mpr ⟨x₁, hx₁, rfl⟩,
      x₁, x₂, h1.1, h2.1, rfl, rfl, hlink⟩

private theorem transportTrace_contains_equiv (hv : Structural.Valid m τ)
    (hids₂ : IdentitiesValidPool m ids₂) (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) (t : Nat) (d : Fin k) {p : U} (hp : p ∈ W) :
    Nonempty ({x // (τ.raw m.toEffectiveCore t).contains d p x} ≃
      {y // ((transportTrace ids₂ e.toFun τ).raw m.toEffectiveCore t).contains d (e.toFun p) y}) := by
  let toF : {x // (τ.raw m.toEffectiveCore t).contains d p x} →
      {y // ((transportTrace ids₂ e.toFun τ).raw m.toEffectiveCore t).contains d (e.toFun p) y} :=
    fun x => ⟨e.toFun x.val,
      (transportTrace_contains_iff hv hids₂ hW e t d (e.toFun p) (e.toFun x.val)).mpr
        ⟨p, x.val, rfl, rfl, x.property⟩⟩
  refine ⟨Equiv.ofBijective toF ⟨?_, ?_⟩⟩
  · intro x₁ x₂ h
    exact Subtype.ext (e.injOn (hW ⟨t, x₁.property.1.2.1⟩) (hW ⟨t, x₂.property.1.2.1⟩) (congrArg Subtype.val h))
  · rintro ⟨y, hy⟩
    obtain ⟨p', x, hp', rfl, hx⟩ := (transportTrace_contains_iff hv hids₂ hW e t d (e.toFun p) y).mp hy
    have hpp' : p' = p := e.injOn (hW ⟨t, hx.1.1⟩) hp hp'
    subst hpp'
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem transportTrace_childObjects_equiv (hv : Structural.Valid m τ)
    (hids₂ : IdentitiesValidPool m ids₂) (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) (t : Nat) (d : Fin k) {p : U} (hp : p ∈ W) :
    Nonempty ({x // Semantics.Groups.ChildObjects m.family (τ.raw m.toEffectiveCore t) d p x} ≃
      {y // Semantics.Groups.ChildObjects m.family
        ((transportTrace ids₂ e.toFun τ).raw m.toEffectiveCore t) d (e.toFun p) y}) := by
  let toF : {x // Semantics.Groups.ChildObjects m.family (τ.raw m.toEffectiveCore t) d p x} →
      {y // Semantics.Groups.ChildObjects m.family
        ((transportTrace ids₂ e.toFun τ).raw m.toEffectiveCore t) d (e.toFun p) y} :=
    fun x => ⟨e.toFun x.val, by
      obtain ⟨a, ha, c', hc', hcont⟩ := x.property
      exact ⟨a, ha, c', hc',
        (transportTrace_contains_iff hv hids₂ hW e t c' (e.toFun p) (e.toFun x.val)).mpr
          ⟨p, x.val, rfl, rfl, hcont⟩⟩⟩
  refine ⟨Equiv.ofBijective toF ⟨?_, ?_⟩⟩
  · intro x₁ x₂ h
    obtain ⟨_, _, _, _, hc₁⟩ := x₁.property
    obtain ⟨_, _, _, _, hc₂⟩ := x₂.property
    exact Subtype.ext (e.injOn (hW ⟨t, hc₁.1.2.1⟩) (hW ⟨t, hc₂.1.2.1⟩) (congrArg Subtype.val h))
  · rintro ⟨y, a, ha, c', hc', hy⟩
    obtain ⟨p', x, hp', rfl, hx⟩ := (transportTrace_contains_iff hv hids₂ hW e t c' (e.toFun p) y).mp hy
    have hpp' : p' = p := e.injOn (hW ⟨t, hx.1.1⟩) hp hp'
    subst hpp'
    exact ⟨⟨x, a, ha, c', hc', hx⟩, rfl⟩

/-- Transporting a valid trace along a `CarrierEmbedding` into a valid target pool
preserves `Structural.Valid` completely (all 13 state-validity clauses). -/
theorem transportTrace_structuralValid (hv : Structural.Valid m τ)
    (hids₂ : IdentitiesValidPool m ids₂) (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) :
    Structural.Valid m (transportTrace ids₂ e.toFun τ) := by
  let τ' := transportTrace ids₂ e.toFun τ
  have hparent_live : ∀ t y q, y ∈ τ'.live t → ids₂.parent y = some q → q ∈ τ'.live t := by
    rintro t y q ⟨x, hxt, rfl⟩ hpar
    have hxW : x ∈ W := hW ⟨t, hxt⟩
    have hxr : x ≠ τ.identities.root := by
      intro hrt; subst hrt; rw [e.map_root] at hpar
      have : ids₂.parent ids₂.root = none := hids₂.root_parent
      rw [this] at hpar; cases hpar
    obtain ⟨p, hp⟩ := hv.identities.parent_exists x hxr
    obtain ⟨_, hpar2⟩ := e.map_parent x hxW p hp
    have hqp : q = e.toFun p := Option.some.inj (hpar.symm.trans hpar2)
    subst hqp
    exact ⟨p, hv.parent_live t x p hxt hp, rfl⟩
  refine ⟨⟨hids₂.root_type, hids₂.root_only, hids₂.concrete,
      hids₂.root_parent, hids₂.parent_exists, hids₂.parent_typed⟩,
    fun t => ⟨τ.identities.root, hv.root_live t, e.map_root⟩,
    hparent_live, fun t => ?_⟩
  have hst := hv.states t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. typed
  · constructor
    · intro d q y hcont
      obtain ⟨p, x, rfl, rfl, hcont0⟩ := (transportTrace_contains_iff hv hids₂ hW e t d q y).mp hcont
      obtain ⟨hx_h, c, hc, hp_h⟩ := hst.typed.1 d p x hcont0
      exact ⟨(transportTrace_mem_head_iff hW e t d _).mpr ⟨x, hx_h, rfl⟩,
        c, hc, (transportTrace_mem_head_iff hW e t c _).mpr ⟨p, hp_h, rfl⟩⟩
    · rintro d y₁ y₂ ⟨x₁, x₂, hx₁, hx₂, rfl, rfl, hlink⟩
      obtain ⟨h1, c, hc, h2⟩ := hst.typed.2 d x₁ x₂ hlink
      exact ⟨(transportTrace_mem_head_iff hW e t d _).mpr ⟨x₁, h1, rfl⟩,
        c, hc, (transportTrace_mem_head_iff hW e t c _).mpr ⟨x₂, h2, rfl⟩⟩
  -- 2. root_head
  · intro y
    rw [transportTrace_mem_head_iff hW e t m.family.root y]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxr : x = τ.identities.root := (hst.root_head x).mp hx
      subst hxr; exact e.map_root
    · rintro rfl
      exact ⟨τ.identities.root, (hst.root_head _).mpr rfl, e.map_root⟩
  -- 3. root_separate
  · intro d hd hr
    obtain ⟨x, hx, hxe⟩ := (transportTrace_mem_head_iff hW e t d ids₂.root).mp hr
    have hxr : x = τ.identities.root := e.injOn (hW ⟨t, hx.1⟩) e.root_mem (hxe.trans e.map_root.symm)
    exact hst.root_separate d hd (hxr ▸ hx)
  -- 4. inherits
  · intro d c hsup y hy
    obtain ⟨x, hx, rfl⟩ := (transportTrace_mem_head_iff hW e t d y).mp hy
    exact (transportTrace_mem_head_iff hW e t c _).mpr ⟨x, hst.inherits d c hsup x hx, rfl⟩
  -- 5. abstracts
  · intro d habs
    constructor
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (transportTrace_mem_head_iff hW e t d y).mp hy
      obtain ⟨c, hc, hxc⟩ := (hst.abstracts d habs).1 x hx
      exact ⟨c, hc, (transportTrace_mem_head_iff hW e t c _).mpr ⟨x, hxc, rfl⟩⟩
    · intro c₁ c₂ hc₁ hc₂ hne y ⟨hy₁, hy₂⟩
      obtain ⟨x₁, hx₁, hxe₁⟩ := (transportTrace_mem_head_iff hW e t c₁ y).mp hy₁
      obtain ⟨x₂, hx₂, hxe₂⟩ := (transportTrace_mem_head_iff hW e t c₂ y).mp hy₂
      have heq : x₁ = x₂ := e.injOn (hW ⟨t, hx₁.1⟩) (hW ⟨t, hx₂.1⟩) (hxe₁.trans hxe₂.symm)
      exact (hst.abstracts d habs).2 c₁ c₂ hc₁ hc₂ hne x₁ ⟨hx₁, heq ▸ hx₂⟩
  -- 6. parents
  · intro d c hpar y hy
    obtain ⟨x, hx, rfl⟩ := (transportTrace_mem_head_iff hW e t d y).mp hy
    obtain ⟨p, hpx, huniq⟩ := hst.parents d c hpar x hx
    refine ⟨e.toFun p, (transportTrace_contains_iff hv hids₂ hW e t d _ _).mpr ⟨p, x, rfl, rfl, hpx⟩, ?_⟩
    intro q hq
    obtain ⟨p', x', rfl, hx', hcont'⟩ := (transportTrace_contains_iff hv hids₂ hW e t d q (e.toFun x)).mp hq
    have hxx' : x' = x := e.injOn (hW ⟨t, hcont'.1.2.1⟩) (hW ⟨t, hx.1⟩) hx'
    subst hxx'
    exact congrArg e.toFun (huniq p' hcont')
  -- 7. references
  · intro d c href y hy
    obtain ⟨x, hx, rfl⟩ := (transportTrace_mem_head_iff hW e t d y).mp hy
    obtain ⟨z, hxz, huniq⟩ := hst.references d c href x hx
    obtain ⟨_, _, _, hz_h⟩ := hst.typed.2 d x z hxz
    refine ⟨e.toFun z, ⟨x, z, hx.1, hz_h.1, rfl, rfl, hxz⟩, ?_⟩
    rintro w ⟨x', z', hx', _, hxe, rfl, hlink'⟩
    have hxx' : x' = x := e.injOn (hW ⟨t, hx'⟩) (hW ⟨t, hx.1⟩) hxe
    subst hxx'
    exact congrArg e.toFun (huniq z' hlink')
  -- 8. coherent
  · rintro d₁ d₂ y w₁ w₂ ⟨x₁, z₁, hx₁, _, hxe₁, rfl, hl₁⟩ ⟨x₂, z₂, hx₂, _, hxe₂, rfl, hl₂⟩
    have hxx : x₁ = x₂ := e.injOn (hW ⟨t, hx₁⟩) (hW ⟨t, hx₂⟩) (hxe₁.trans hxe₂.symm)
    rcases hxx with rfl
    exact congrArg e.toFun (hst.coherent d₁ d₂ x₁ z₁ z₂ hl₁ hl₂)
  -- 9. keys
  · intro d o hown hkind q w y₁ y₂ hc₁ hl₁ hc₂ hl₂
    obtain ⟨p₁, x₁, hp₁, rfl, hcx₁⟩ := (transportTrace_contains_iff hv hids₂ hW e t d q y₁).mp hc₁
    obtain ⟨p₂, x₂, hp₂, rfl, hcx₂⟩ := (transportTrace_contains_iff hv hids₂ hW e t d q y₂).mp hc₂
    have hpp : p₁ = p₂ := e.injOn (hW ⟨t, hcx₁.1.1⟩) (hW ⟨t, hcx₂.1.1⟩) (hp₁.trans hp₂.symm)
    rcases hpp with rfl
    obtain ⟨a₁, b₁, ha₁, hb₁, hlx₁⟩ := (transportTrace_inheritedDeref_iff hv hW e t d _ w).mp hl₁
    obtain ⟨a₂, b₂, ha₂, hb₂, hlx₂⟩ := (transportTrace_inheritedDeref_iff hv hW e t d _ w).mp hl₂
    have hxa₁ : a₁ = x₁ := e.injOn (hW ⟨t, hlx₁.choose_spec.2.1.1⟩) (hW ⟨t, hcx₁.1.2.1⟩) ha₁
    have hxa₂ : a₂ = x₂ := e.injOn (hW ⟨t, hlx₂.choose_spec.2.1.1⟩) (hW ⟨t, hcx₂.1.2.1⟩) ha₂
    have hbb : b₁ = b₂ := e.injOn (hW ⟨t, hv.target_live hlx₁⟩) (hW ⟨t, hv.target_live hlx₂⟩) (hb₁.trans hb₂.symm)
    rcases hxa₁ with rfl; rcases hxa₂ with rfl; rcases hbb with rfl
    exact congrArg e.toFun (hst.keys d o hown hkind p₁ b₁ a₁ a₂ hcx₁ hlx₁ hcx₂ hlx₂)
  -- 10. multiplicities
  · intro d c hpar q hq
    obtain ⟨p, hp, rfl⟩ := (transportTrace_mem_head_iff hW e t c q).mp hq
    obtain ⟨eqv⟩ := transportTrace_contains_equiv hv hids₂ hW e t d (hW ⟨t, hp.1⟩)
    exact (DPGraph.Predicates.inRange_iff _ eqv).mp (hst.multiplicities d c hpar p hp)
  -- 11. groups
  · intro d hconc ⟨q, hq⟩
    obtain ⟨p, hp, rfl⟩ := (transportTrace_mem_head_iff hW e t d q).mp hq
    obtain ⟨eqv⟩ := transportTrace_childObjects_equiv hv hids₂ hW e t d (hW ⟨t, hp.1⟩)
    exact (DPGraph.Predicates.inRange_iff _ eqv).mp (hst.groups d hconc ⟨p, hp⟩)
  -- 12. disjoint
  · intro d₁ d₂ y hy₁ hy₂
    obtain ⟨x₁, hx₁, hxe₁⟩ := (transportTrace_mem_head_iff hW e t d₁ y).mp hy₁
    obtain ⟨x₂, hx₂, hxe₂⟩ := (transportTrace_mem_head_iff hW e t d₂ y).mp hy₂
    have hxx : x₁ = x₂ := e.injOn (hW ⟨t, hx₁.1⟩) (hW ⟨t, hx₂.1⟩) (hxe₁.trans hxe₂.symm)
    exact hst.disjoint d₁ d₂ x₁ hx₁ (hxx ▸ hx₂)
  -- 13. reachable
  · rintro y ⟨x, hxt, rfl⟩
    have hr := hst.reachable x hxt
    induction hr with
    | refl =>
      change (τ'.raw m.toEffectiveCore t).Reaches (e.toFun τ.identities.root)
      rw [e.map_root]
      exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      obtain ⟨d, hcont⟩ := hbc
      exact (ih hcont.1.1).tail ⟨d,
        (transportTrace_contains_iff hv hids₂ hW e t d _ _).mpr ⟨b, c, rfl, rfl, hcont⟩⟩

/-- Transporting a trace preserves `Modifiers.Holds` across every declaration. -/
theorem transportTrace_modifiersHolds (hv : Structural.Valid m τ)
    (hids₂ : IdentitiesValidPool m ids₂) (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂)
    {declared : Fin k → Set Modifiers.Modifier} (hmod : Modifiers.Holds m τ declared) :
    Modifiers.Holds m (transportTrace ids₂ e.toFun τ) declared := by
  let τ' := transportTrace ids₂ e.toFun τ
  have hheads_img : ∀ t d p, p ∈ W →
      ReferenceObservation.heads (Structural.current m τ' t) d (e.toFun p) =
      e.toFun '' ReferenceObservation.heads (Structural.current m τ t) d p := by
    intro t d p hp
    ext y
    simp only [ReferenceObservation.heads, Structural.current, Structural.observed_contains,
      Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hy
      obtain ⟨p', x, hp', rfl, hx⟩ := (transportTrace_contains_iff hv hids₂ hW e t d (e.toFun p) y).mp hy
      have hpp' : p' = p := e.injOn (hW ⟨t, hx.1.1⟩) hp hp'
      exact ⟨x, hpp' ▸ hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact (transportTrace_contains_iff hv hids₂ hW e t d _ _).mpr ⟨p, x, rfl, rfl, hx⟩
  have hderef_img : ∀ t d x, x ∈ W →
      {y | (Structural.current m τ' t).deref d (e.toFun x) y} =
      e.toFun '' {y | (Structural.current m τ t).deref d x y} := by
    intro t d x hx
    ext y
    simp only [Structural.current, Structural.observed, Trace.raw, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hy
      obtain ⟨x', z, hx', rfl, hl⟩ := (transportTrace_inheritedDeref_iff hv hW e t d (e.toFun x) y).mp hy
      have hxx' : x' = x := e.injOn (hW ⟨t, hl.choose_spec.2.1.1⟩) hx hx'
      exact ⟨z, hxx' ▸ hl, rfl⟩
    · rintro ⟨z, hl, rfl⟩
      exact (transportTrace_inheritedDeref_iff hv hW e t d _ _).mpr ⟨x, z, rfl, rfl, hl⟩
  have htarg_img : ∀ t d p, p ∈ W →
      ReferenceObservation.targets (Structural.current m τ' t) d (e.toFun p) =
      e.toFun '' ReferenceObservation.targets (Structural.current m τ t) d p := by
    intro t d p hp
    ext y
    simp only [ReferenceObservation.targets, ReferenceObservation.assignments,
      Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨w, hw_h, hw_d⟩
      rw [hheads_img t d p hp] at hw_h
      obtain ⟨x, hx_h, rfl⟩ := hw_h
      have hxd : y ∈ {z | (Structural.current m τ' t).deref d (e.toFun x) z} := hw_d
      rw [hderef_img t d x (hW ⟨t, hx_h.1.2.1⟩)] at hxd
      obtain ⟨z, hz, rfl⟩ := hxd
      exact ⟨z, ⟨x, hx_h, hz⟩, rfl⟩
    · rintro ⟨z, ⟨x, hx_h, hx_d⟩, rfl⟩
      refine ⟨e.toFun x, ?_, ?_⟩
      · rw [hheads_img t d p hp]; exact ⟨x, hx_h, rfl⟩
      · change e.toFun z ∈ {w | (Structural.current m τ' t).deref d (e.toFun x) w}
        rw [hderef_img t d x (hW ⟨t, hx_h.1.2.1⟩)]
        exact ⟨z, hx_d, rfl⟩
  intro d
  refine ⟨?_, ?_, ?_, ?_⟩
  -- initial
  · intro hinit t q ⟨c, hc, hq⟩ hstarts
    obtain ⟨p, hp, rfl⟩ := (transportTrace_mem_head_iff hW e t c q).mp hq
    have hpW : p ∈ W := hW ⟨t, hp.1⟩
    have hstarts0 : τ.Starts t p := by
      refine ⟨hp.1, ?_⟩
      rcases hstarts.2 with rfl | ⟨j, rfl, hnot⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, rfl, fun hj => hnot ((transportTrace_live_iff hW e j hpW).mpr hj)⟩
    obtain ⟨x, hx⟩ := (hmod d).1 hinit t p ⟨c, hc, hp⟩ hstarts0
    refine ⟨e.toFun x, ?_⟩
    rw [hheads_img t d p hpW]
    exact ⟨x, hx, rfl⟩
  -- final
  · intro hfin
    refine ⟨fun q => (Modifiers.stable_iff_adjacent _ _).mpr fun t hqt hqt1 => ?_,
            fun y hanc => (Modifiers.stable_iff_adjacent _ _).mpr fun t hyt hyt1 => ?_⟩
    · obtain ⟨p, hpt, rfl⟩ := hqt
      have hpW : p ∈ W := hW ⟨t, hpt⟩
      have hpt1 : p ∈ τ.live (t + 1) := (transportTrace_live_iff hW e (t + 1) hpW).mp hqt1
      rw [hheads_img t d p hpW, hheads_img (t + 1) d p hpW,
        (Modifiers.stable_iff_adjacent _ _).mp (((hmod d).2.1 hfin).1 p) t hpt hpt1]
    · obtain ⟨x, hxt, rfl⟩ := hyt
      have hxW : x ∈ W := hW ⟨t, hxt⟩
      have hxt1 : x ∈ τ.live (t + 1) := (transportTrace_live_iff hW e (t + 1) hxW).mp hyt1
      have hanc0 : m.toEffectiveCore.Ancestor (τ.identities.directType x) d :=
        (e.map_type x hxW) ▸ hanc
      rw [hderef_img t d x hxW, hderef_img (t + 1) d x hxW,
        (Modifiers.stable_iff_adjacent _ _).mp (((hmod d).2.1 hfin).2 x hanc0) t hxt hxt1]
  -- finalref
  · intro hfr y hanc
    rw [Modifiers.stable_iff_adjacent]
    intro t hyt hyt1
    obtain ⟨x, hxt, rfl⟩ := hyt
    have hxW : x ∈ W := hW ⟨t, hxt⟩
    have hxt1 : x ∈ τ.live (t + 1) := (transportTrace_live_iff hW e (t + 1) hxW).mp hyt1
    have hanc0 : m.toEffectiveCore.Ancestor (τ.identities.directType x) d :=
      (e.map_type x hxW) ▸ hanc
    rw [hderef_img t d x hxW, hderef_img (t + 1) d x hxW,
      (Modifiers.stable_iff_adjacent _ _).mp ((hmod d).2.2.1 hfr x hanc0) t hxt hxt1]
  -- finaltarget
  · intro hft q
    rw [Modifiers.stable_iff_adjacent]
    intro t hqt hqt1
    obtain ⟨p, hpt, rfl⟩ := hqt
    have hpW : p ∈ W := hW ⟨t, hpt⟩
    have hpt1 : p ∈ τ.live (t + 1) := (transportTrace_live_iff hW e (t + 1) hpW).mp hqt1
    rw [htarg_img t d p hpW, htarg_img (t + 1) d p hpW,
      (Modifiers.stable_iff_adjacent _ _).mp ((hmod d).2.2.2 hft p) t hpt hpt1]

theorem transportTrace_everLive_eq (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) (d : Fin k) :
    EverLive m.toEffectiveCore (transportTrace ids₂ e.toFun τ) d =
      e.toFun '' EverLive m.toEffectiveCore τ d := by
  ext y
  simp only [EverLive, transportTrace, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨t, x, hxt, rfl⟩, hanc⟩
    have hxW : x ∈ W := hW ⟨t, hxt⟩
    exact ⟨x, ⟨⟨t, hxt⟩, (e.map_type x hxW) ▸ hanc⟩, rfl⟩
  · rintro ⟨x, ⟨⟨t, hxt⟩, hanc⟩, rfl⟩
    have hxW : x ∈ W := hW ⟨t, hxt⟩
    exact ⟨⟨t, x, hxt, rfl⟩, (e.map_type x hxW).symm ▸ hanc⟩

theorem transportTrace_everLive_encard_eq (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) (d : Fin k) :
    (EverLive m.toEffectiveCore (transportTrace ids₂ e.toFun τ) d).encard =
      (EverLive m.toEffectiveCore τ d).encard := by
  rw [transportTrace_everLive_eq hW e d]
  exact Set.InjOn.encard_image (e.injOn.mono fun x hx => hW hx.1)

theorem transportTrace_withinScope (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) {scopes : Fin k → Option Nat}
    (hs : WithinScope m.toEffectiveCore τ scopes) :
    WithinScope m.toEffectiveCore (transportTrace ids₂ e.toFun τ) scopes := by
  intro d n hdn
  rw [transportTrace_everLive_encard_eq hW e d]
  exact hs d n hdn

private theorem transportTrace_parentPresent_iff (hv : Structural.Valid m τ)
    (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) {x : U} (hx : x ∈ W) (t : Nat) :
    (transportTrace ids₂ e.toFun τ).ParentPresent (e.toFun x) t ↔ τ.ParentPresent x t := by
  simp only [Trace.ParentPresent, transportTrace]
  constructor
  · rintro (hrt | ⟨q, hpar, ⟨p, hpt, rfl⟩⟩)
    · exact Or.inl (e.injOn hx e.root_mem (hrt.trans e.map_root.symm))
    · by_cases hxr : x = τ.identities.root
      · exact Or.inl hxr
      · obtain ⟨p', hp'⟩ := hv.identities.parent_exists x hxr
        obtain ⟨hp'W, hpar2⟩ := e.map_parent x hx p' hp'
        have hpp' : p' = p := e.injOn hp'W (hW ⟨t, hpt⟩) (Option.some.inj (hpar2.symm.trans hpar))
        subst hpp'
        exact Or.inr ⟨p', hp', hpt⟩
  · rintro (rfl | ⟨p, hp, hpt⟩)
    · exact Or.inl e.map_root
    · obtain ⟨_, hpar2⟩ := e.map_parent x hx p hp
      exact Or.inr ⟨e.toFun p, hpar2, ⟨p, hpt, rfl⟩⟩

private theorem transportTrace_parentPresent_fun (hv : Structural.Valid m τ)
    (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) {x : U} (hx : x ∈ W) :
    (transportTrace ids₂ e.toFun τ).ParentPresent (e.toFun x) = τ.ParentPresent x := by
  funext j
  exact propext (transportTrace_parentPresent_iff hv hW e hx j)

private theorem transportTrace_starts_iff (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) {x : U} (hx : x ∈ W) (t : Nat) :
    (transportTrace ids₂ e.toFun τ).Starts t (e.toFun x) ↔ τ.Starts t x := by
  cases t with
  | zero => simp [transportTrace_live_iff hW e 0 hx]
  | succ t =>
    simp [transportTrace_live_iff hW e (t + 1) hx, transportTrace_live_iff hW e t hx]

private theorem transportTrace_ends_iff (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) {x : U} (hx : x ∈ W) (t : Nat) :
    (transportTrace ids₂ e.toFun τ).Ends t (e.toFun x) ↔ τ.Ends t x := by
  simp [Trace.Ends, transportTrace_live_iff hW e t hx, transportTrace_live_iff hW e (t + 1) hx]

private theorem quantifier_eval_image_iff {W : Set U} {f : U → V} (hinj : Set.InjOn f W)
    {S : Set U} (hS : S ⊆ W) {P₁ : U → Prop} {P₂ : V → Prop}
    (hP : ∀ x ∈ S, P₂ (f x) ↔ P₁ x) (q : Quantifier) :
    q.eval (f '' S) P₂ ↔ q.eval S P₁ := by
  cases q with
  | all =>
    constructor
    · intro h x hx; exact (hP x hx).mp (h (f x) ⟨x, hx, rfl⟩)
    · rintro h y ⟨x, hx, rfl⟩; exact (hP x hx).mpr (h x hx)
  | some =>
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩; exact ⟨x, hx, (hP x hx).mp hy⟩
    · rintro ⟨x, hx, hxP⟩; exact ⟨f x, ⟨x, hx, rfl⟩, (hP x hx).mpr hxP⟩
  | no =>
    constructor
    · rintro h ⟨x, hx, hxP⟩; exact h ⟨f x, ⟨x, hx, rfl⟩, (hP x hx).mpr hxP⟩
    · rintro h ⟨y, ⟨x, hx, rfl⟩, hy⟩; exact h ⟨x, hx, (hP x hx).mp hy⟩
  | one =>
    constructor
    · rintro ⟨y, ⟨⟨x, hx, rfl⟩, hy⟩, huniq⟩
      refine ⟨x, ⟨hx, (hP x hx).mp hy⟩, fun x' ⟨hx', hx'P⟩ => ?_⟩
      exact hinj (hS hx') (hS hx) (huniq (f x') ⟨⟨x', hx', rfl⟩, (hP x' hx').mpr hx'P⟩)
    · rintro ⟨x, ⟨hx, hxP⟩, huniq⟩
      refine ⟨f x, ⟨⟨x, hx, rfl⟩, (hP x hx).mpr hxP⟩, ?_⟩
      rintro y ⟨⟨x', hx', rfl⟩, hy⟩
      exact congrArg f (huniq x' ⟨hx', (hP x' hx').mp hy⟩)
  | lone =>
    constructor
    · intro h x₁ hx₁ x₂ hx₂ hp₁ hp₂
      exact hinj (hS hx₁) (hS hx₂)
        (h (f x₁) ⟨x₁, hx₁, rfl⟩ (f x₂) ⟨x₂, hx₂, rfl⟩
          ((hP x₁ hx₁).mpr hp₁) ((hP x₂ hx₂).mpr hp₂))
    · rintro h y₁ ⟨x₁, hx₁, rfl⟩ y₂ ⟨x₂, hx₂, rfl⟩ hp₁ hp₂
      exact congrArg f (h x₁ hx₁ x₂ hx₂ ((hP x₁ hx₁).mp hp₁) ((hP x₂ hx₂).mp hp₂))

/-- Formula-level renaming invariance under `transportTrace` for any
`EmbeddingEquivariantObs`: `Defined`, `raw`, signed `denote`, `Satisfies`, and
`Constraint.Holds` are all preserved (`↔`). -/
theorem transportTrace_defined_iff {A D : Nat → Type}
    (hv : Structural.Valid m τ) (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂)
    {O₁ : PartialObservation A D U} {O₂ : PartialObservation A D V}
    (hobs : EmbeddingEquivariantObs W e.toFun O₁ O₂)
    {n : Nat} (a : Formula A D n) (ρ : Environment U n) (t : Nat) (hρ : EnvIn W ρ) :
    a.Defined (transportTrace ids₂ e.toFun τ) O₂ (envMap e.toFun ρ) t ↔ a.Defined τ O₁ ρ t := by
  induction a generalizing t with
  | truth => rfl
  | atom a =>
    simp only [Formula.Defined, hobs.atom_eq a ρ t hρ]
  | not a ih => exact ih ρ t hρ
  | and a b iha ihb | or a b iha ihb | implies a b iha ihb
  | iff a b iha ihb | xor a b iha ihb =>
    exact and_congr (iha ρ t hρ) (ihb ρ t hρ)
  | ite cnd a b ihc iha ihb =>
    exact and_congr (ihc ρ t hρ) (and_congr (iha ρ t hρ) (ihb ρ t hρ))
  | next a ih =>
    simp only [Formula.Defined, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact imp_congr_right fun _ => ih ρ (t + 1) hρ
  | eventually a ih | always a ih =>
    simp only [Formula.Defined, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ => ih ρ j hρ
  | strongUntil a b iha ihb | weakUntil a b iha ihb =>
    simp only [Formula.Defined, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun _ =>
      and_congr (iha ρ j hρ) (ihb ρ j hρ)
  | previous a ih | weakPrevious a ih =>
    simp only [Formula.Defined, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    apply Lifetime.weakPrevious_congr
    cases t with
    | zero => trivial
    | succ t => exact fun _ => ih ρ t hρ
  | once a ih | historically a ih =>
    simp only [Formula.Defined, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact Lifetime.historically_congr fun j _ _ => ih ρ j hρ
  | since a b iha ihb | triggered a b iha ihb =>
    simp only [Formula.Defined, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact Lifetime.historically_congr fun j _ _ => and_congr (iha ρ j hρ) (ihb ρ j hρ)
  | initially a ih =>
    simp only [Formula.Defined, envMap, transportTrace_starts_iff hW e hρ.1 t]
    exact imp_congr_right fun _ => ih ρ t hρ
  | «finally» a ih =>
    simp only [Formula.Defined, envMap, transportTrace_ends_iff hW e hρ.1 t]
    exact imp_congr_right fun _ => ih ρ t hρ
  | quant q dom a ih =>
    simp only [Formula.Defined, hobs.domain_eq dom ρ t hρ]
    cases hdom : O₁.domain dom ρ t with
    | none => simp
    | some S =>
      have hSW : S ⊆ W := hobs.domain_in_W dom ρ t S hρ hdom
      simp only [Option.map_some, Option.some.injEq, exists_eq_left']
      constructor
      · intro h x hx
        have h1 := h (e.toFun x) ⟨x, hx, rfl⟩
        rw [← Set.image_singleton, ← envMap_push] at h1
        exact (ih (ρ.push {x}) t (envIn_push hρ (Set.singleton_subset_iff.mpr (hSW hx)))).mp h1
      · rintro h y ⟨x, hx, rfl⟩
        rw [← Set.image_singleton, ← envMap_push]
        exact (ih (ρ.push {x}) t (envIn_push hρ (Set.singleton_subset_iff.mpr (hSW hx)))).mpr (h x hx)
  | letSet dom a ih =>
    simp only [Formula.Defined, hobs.domain_eq dom ρ t hρ]
    cases hdom : O₁.domain dom ρ t with
    | none => simp
    | some S =>
      have hSW : S ⊆ W := hobs.domain_in_W dom ρ t S hρ hdom
      simp only [Option.map_some, Option.some.injEq, exists_eq_left']
      rw [← envMap_push]
      exact ih (ρ.push S) t (envIn_push hρ hSW)

theorem transportTrace_raw_iff {A D : Nat → Type}
    (hv : Structural.Valid m τ) (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂)
    {O₁ : PartialObservation A D U} {O₂ : PartialObservation A D V}
    (hobs : EmbeddingEquivariantObs W e.toFun O₁ O₂)
    {n : Nat} (a : Formula A D n) (ρ : Environment U n) (t : Nat)
    (hρ : EnvIn W ρ) (hdef : a.Defined τ O₁ ρ t) :
    a.raw (transportTrace ids₂ e.toFun τ) O₂.canonical (envMap e.toFun ρ) t ↔
      a.raw τ O₁.canonical ρ t := by
  induction a generalizing t with
  | truth => rfl
  | atom a =>
    simp only [Formula.raw, PartialObservation.canonical, PartialObservation.complete,
      hobs.atom_eq a ρ t hρ]
  | not a ih => exact not_congr (ih ρ t hρ hdef)
  | and a b iha ihb | or a b iha ihb | implies a b iha ihb
  | iff a b iha ihb | xor a b iha ihb =>
    simp only [Formula.raw, iha ρ t hρ hdef.1, ihb ρ t hρ hdef.2]
  | ite cnd a b ihc iha ihb =>
    simp only [Formula.raw, ihc ρ t hρ hdef.1, iha ρ t hρ hdef.2.1, ihb ρ t hρ hdef.2.2]
  | next a ih =>
    simp only [Formula.raw, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact Lifetime.next_congr fun hp => ih ρ (t + 1) hρ (hdef hp)
  | eventually a ih =>
    simp only [Formula.raw, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact Lifetime.eventually_congr fun j hj hp => ih ρ j hρ (hdef j hj hp)
  | always a ih =>
    simp only [Formula.raw, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact Lifetime.always_congr fun j hj hp => ih ρ j hρ (hdef j hj hp)
  | strongUntil a b iha ihb =>
    simp only [Formula.raw, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact Lifetime.until_congr (fun j hj hp => iha ρ j hρ (hdef j hj hp).1)
      (fun j hj hp => ihb ρ j hρ (hdef j hj hp).2)
  | weakUntil a b iha ihb =>
    simp only [Formula.raw, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact Lifetime.weakUntil_congr (fun j hj hp => iha ρ j hρ (hdef j hj hp).1)
      (fun j hj hp => ihb ρ j hρ (hdef j hj hp).2)
  | previous a ih =>
    simp only [Formula.raw, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    apply Lifetime.previous_congr
    cases t with | zero => trivial | succ t => exact fun hp => ih ρ t hρ (hdef hp)
  | weakPrevious a ih =>
    simp only [Formula.raw, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    apply Lifetime.weakPrevious_congr
    cases t with | zero => trivial | succ t => exact fun hp => ih ρ t hρ (hdef hp)
  | once a ih =>
    simp only [Formula.raw, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact Lifetime.once_congr fun j hj hp => ih ρ j hρ (hdef j hj hp)
  | historically a ih =>
    simp only [Formula.raw, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact Lifetime.historically_congr fun j hj hp => ih ρ j hρ (hdef j hj hp)
  | since a b iha ihb =>
    simp only [Formula.raw, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact Lifetime.since_congr (fun j hj hp => iha ρ j hρ (hdef j hj hp).1)
      (fun j hj hp => ihb ρ j hρ (hdef j hj hp).2)
  | triggered a b iha ihb =>
    simp only [Formula.raw, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact Lifetime.triggered_congr (fun j hj hp => iha ρ j hρ (hdef j hj hp).1)
      (fun j hj hp => ihb ρ j hρ (hdef j hj hp).2)
  | initially a ih =>
    simp only [Formula.raw, envMap, transportTrace_starts_iff hW e hρ.1 t]
    exact imp_congr_right fun hs => ih ρ t hρ (hdef hs)
  | «finally» a ih =>
    simp only [Formula.raw, envMap, transportTrace_ends_iff hW e hρ.1 t]
    exact imp_congr_right fun he => ih ρ t hρ (hdef he)
  | quant q dom a ih =>
    obtain ⟨S, hS, hbodies⟩ := hdef
    have hSW : S ⊆ W := hobs.domain_in_W dom ρ t S hρ hS
    have hS2 : O₂.domain dom (envMap e.toFun ρ) t = some (e.toFun '' S) := by
      rw [hobs.domain_eq dom ρ t hρ, hS]; rfl
    simp only [Formula.raw, PartialObservation.canonical, PartialObservation.complete, hS, hS2,
      Option.getD_some]
    exact quantifier_eval_image_iff e.injOn hSW (fun x hx => by
      rw [← Set.image_singleton, ← envMap_push]
      exact ih (ρ.push {x}) t (envIn_push hρ (Set.singleton_subset_iff.mpr (hSW hx))) (hbodies x hx)) q
  | letSet dom a ih =>
    obtain ⟨S, hS, hbody⟩ := hdef
    have hSW : S ⊆ W := hobs.domain_in_W dom ρ t S hρ hS
    have hS2 : O₂.domain dom (envMap e.toFun ρ) t = some (e.toFun '' S) := by
      rw [hobs.domain_eq dom ρ t hρ, hS]; rfl
    simp only [Formula.raw, PartialObservation.canonical, PartialObservation.complete, hS, hS2,
      Option.getD_some]
    rw [← envMap_push]
    exact ih (ρ.push S) t (envIn_push hρ hSW) hbody

theorem transportTrace_denote_iff {A D : Nat → Type}
    (hv : Structural.Valid m τ) (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂)
    {O₁ : PartialObservation A D U} {O₂ : PartialObservation A D V}
    (hobs : EmbeddingEquivariantObs W e.toFun O₁ O₂)
    {n : Nat} (a : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat)
    (hρ : EnvIn W ρ) (hdef : a.Defined τ O₁ ρ t) :
    a.denote (transportTrace ids₂ e.toFun τ) O₂.canonical s (envMap e.toFun ρ) t ↔
      a.denote τ O₁.canonical s ρ t := by
  induction a generalizing s t with
  | truth => rfl
  | atom a =>
    simp only [Formula.denote, polarity, PartialObservation.canonical, PartialObservation.complete,
      hobs.atom_eq a ρ t hρ]
  | not a ih => exact ih (!s) ρ t hρ hdef
  | and a b iha ihb | or a b iha ihb | implies a b iha ihb
  | iff a b iha ihb | xor a b iha ihb =>
    cases s <;> simp only [Formula.denote, Bool.false_eq_true, ite_true, ite_false,
      iha true ρ t hρ hdef.1, iha false ρ t hρ hdef.1,
      ihb true ρ t hρ hdef.2, ihb false ρ t hρ hdef.2]
  | ite cnd a b ihc iha ihb =>
    cases s <;> simp only [Formula.denote, Bool.false_eq_true, ite_true, ite_false,
      ihc true ρ t hρ hdef.1, ihc false ρ t hρ hdef.1,
      iha true ρ t hρ hdef.2.1, iha false ρ t hρ hdef.2.1,
      ihb true ρ t hρ hdef.2.2, ihb false ρ t hρ hdef.2.2]
  | next a ih =>
    simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1]
    exact Lifetime.next_congr fun hp => ih s ρ (t + 1) hρ (hdef hp)
  | eventually a ih =>
    cases s
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.always_congr fun j hj hp => ih false ρ j hρ (hdef j hj hp)
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        ↓reduceIte]
      exact Lifetime.eventually_congr fun j hj hp => ih true ρ j hρ (hdef j hj hp)
  | always a ih =>
    cases s
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.eventually_congr fun j hj hp => ih false ρ j hρ (hdef j hj hp)
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        ↓reduceIte]
      exact Lifetime.always_congr fun j hj hp => ih true ρ j hρ (hdef j hj hp)
  | strongUntil a b iha ihb =>
    cases s
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.weakUntil_congr (fun j hj hp => ihb false ρ j hρ (hdef j hj hp).2)
        (fun j hj hp => and_congr (iha false ρ j hρ (hdef j hj hp).1)
          (ihb false ρ j hρ (hdef j hj hp).2))
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        ↓reduceIte]
      exact Lifetime.until_congr (fun j hj hp => iha true ρ j hρ (hdef j hj hp).1)
        (fun j hj hp => ihb true ρ j hρ (hdef j hj hp).2)
  | weakUntil a b iha ihb =>
    cases s
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.until_congr (fun j hj hp => ihb false ρ j hρ (hdef j hj hp).2)
        (fun j hj hp => and_congr (iha false ρ j hρ (hdef j hj hp).1)
          (ihb false ρ j hρ (hdef j hj hp).2))
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        ↓reduceIte]
      exact Lifetime.weakUntil_congr (fun j hj hp => iha true ρ j hρ (hdef j hj hp).1)
        (fun j hj hp => ihb true ρ j hρ (hdef j hj hp).2)
  | previous a ih =>
    cases s
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        Bool.false_eq_true, ↓reduceIte]
      apply Lifetime.weakPrevious_congr
      cases t with | zero => trivial | succ t => exact fun hp => ih false ρ t hρ (hdef hp)
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        ↓reduceIte]
      apply Lifetime.previous_congr
      cases t with | zero => trivial | succ t => exact fun hp => ih true ρ t hρ (hdef hp)
  | weakPrevious a ih =>
    cases s
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        Bool.false_eq_true, ↓reduceIte]
      apply Lifetime.previous_congr
      cases t with | zero => trivial | succ t => exact fun hp => ih false ρ t hρ (hdef hp)
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        ↓reduceIte]
      apply Lifetime.weakPrevious_congr
      cases t with | zero => trivial | succ t => exact fun hp => ih true ρ t hρ (hdef hp)
  | once a ih =>
    cases s
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.historically_congr fun j hj hp => ih false ρ j hρ (hdef j hj hp)
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        ↓reduceIte]
      exact Lifetime.once_congr fun j hj hp => ih true ρ j hρ (hdef j hj hp)
  | historically a ih =>
    cases s
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.once_congr fun j hj hp => ih false ρ j hρ (hdef j hj hp)
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        ↓reduceIte]
      exact Lifetime.historically_congr fun j hj hp => ih true ρ j hρ (hdef j hj hp)
  | since a b iha ihb =>
    cases s
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.triggered_congr (fun j hj hp => iha false ρ j hρ (hdef j hj hp).1)
        (fun j hj hp => ihb false ρ j hρ (hdef j hj hp).2)
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        ↓reduceIte]
      exact Lifetime.since_congr (fun j hj hp => iha true ρ j hρ (hdef j hj hp).1)
        (fun j hj hp => ihb true ρ j hρ (hdef j hj hp).2)
  | triggered a b iha ihb =>
    cases s
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        Bool.false_eq_true, ↓reduceIte]
      exact Lifetime.since_congr (fun j hj hp => iha false ρ j hρ (hdef j hj hp).1)
        (fun j hj hp => ihb false ρ j hρ (hdef j hj hp).2)
    · simp only [Formula.denote, envMap, transportTrace_parentPresent_fun hv hW e hρ.1,
        ↓reduceIte]
      exact Lifetime.triggered_congr (fun j hj hp => iha true ρ j hρ (hdef j hj hp).1)
        (fun j hj hp => ihb true ρ j hρ (hdef j hj hp).2)
  | initially a ih =>
    simp only [Formula.denote, envMap, transportTrace_starts_iff hW e hρ.1 t]
    exact imp_congr_right fun hs => ih s ρ t hρ (hdef hs)
  | «finally» a ih =>
    simp only [Formula.denote, envMap, transportTrace_ends_iff hW e hρ.1 t]
    exact imp_congr_right fun he => ih s ρ t hρ (hdef he)
  | quant q dom a ih =>
    obtain ⟨S, hS, hbodies⟩ := hdef
    have hSW : S ⊆ W := hobs.domain_in_W dom ρ t S hρ hS
    have hS2 : O₂.domain dom (envMap e.toFun ρ) t = some (e.toFun '' S) := by
      rw [hobs.domain_eq dom ρ t hρ, hS]; rfl
    have hdom1 : O₁.canonical.domain dom ρ t = S := by
      simp [PartialObservation.canonical, PartialObservation.complete, hS]
    have hdom2 : O₂.canonical.domain dom (envMap e.toFun ρ) t = e.toFun '' S := by
      simp [PartialObservation.canonical, PartialObservation.complete, hS2]
    have hsigned (s' : Bool) (x : U) (hx : x ∈ S) :
        a.denote (transportTrace ids₂ e.toFun τ) O₂.canonical s' ((envMap e.toFun ρ).push {e.toFun x}) t ↔
        a.denote τ O₁.canonical s' (ρ.push {x}) t := by
      rw [← Set.image_singleton, ← envMap_push]
      exact ih s' (ρ.push {x}) t (envIn_push hρ (Set.singleton_subset_iff.mpr (hSW hx))) (hbodies x hx)
    have hraw (q' : Quantifier) :
        q'.eval (e.toFun '' S)
          (fun y => a.raw (transportTrace ids₂ e.toFun τ) O₂.canonical ((envMap e.toFun ρ).push {y}) t) ↔
        q'.eval S (fun x => a.raw τ O₁.canonical (ρ.push {x}) t) :=
      quantifier_eval_image_iff e.injOn hSW (fun x hx => by
        rw [← Set.image_singleton, ← envMap_push]
        exact transportTrace_raw_iff hv hW e hobs a (ρ.push {x}) t
          (envIn_push hρ (Set.singleton_subset_iff.mpr (hSW hx))) (hbodies x hx)) q'
    cases q with
    | all =>
      cases s
      · simp only [Formula.denote, hdom1, hdom2, Bool.false_eq_true, ↓reduceIte]
        exact quantifier_eval_image_iff e.injOn hSW (hsigned false) .some
      · simp only [Formula.denote, hdom1, hdom2, ↓reduceIte]
        exact quantifier_eval_image_iff e.injOn hSW (hsigned true) .all
    | some =>
      cases s
      · simp only [Formula.denote, hdom1, hdom2, Bool.false_eq_true, ↓reduceIte]
        exact quantifier_eval_image_iff e.injOn hSW (hsigned false) .all
      · simp only [Formula.denote, hdom1, hdom2, ↓reduceIte]
        exact quantifier_eval_image_iff e.injOn hSW (hsigned true) .some
    | no =>
      cases s
      · simp only [Formula.denote, hdom1, hdom2, Bool.false_eq_true, ↓reduceIte]
        exact quantifier_eval_image_iff e.injOn hSW (hsigned true) .some
      · simp only [Formula.denote, hdom1, hdom2, ↓reduceIte]
        exact quantifier_eval_image_iff e.injOn hSW (hsigned false) .all
    | one =>
      cases s <;> simp only [Formula.denote, hdom1, hdom2, polarity,
        Bool.false_eq_true, ite_true, ite_false, hraw .one]
    | lone =>
      cases s <;> simp only [Formula.denote, hdom1, hdom2, polarity,
        Bool.false_eq_true, ite_true, ite_false, hraw .lone]
  | letSet dom a ih =>
    obtain ⟨S, hS, hbody⟩ := hdef
    have hSW : S ⊆ W := hobs.domain_in_W dom ρ t S hρ hS
    have hS2 : O₂.domain dom (envMap e.toFun ρ) t = some (e.toFun '' S) := by
      rw [hobs.domain_eq dom ρ t hρ, hS]; rfl
    simp only [Formula.denote, PartialObservation.canonical, PartialObservation.complete, hS, hS2,
      Option.getD_some]
    rw [← envMap_push]
    exact ih s (ρ.push S) t (envIn_push hρ hSW) hbody

theorem transportTrace_satisfies_iff {A D : Nat → Type}
    (hv : Structural.Valid m τ) (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂)
    {O₁ : PartialObservation A D U} {O₂ : PartialObservation A D V}
    (hobs : EmbeddingEquivariantObs W e.toFun O₁ O₂)
    {n : Nat} (a : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat) (hρ : EnvIn W ρ) :
    a.Satisfies (transportTrace ids₂ e.toFun τ) O₂ s (envMap e.toFun ρ) t ↔
      a.Satisfies τ O₁ s ρ t := by
  constructor
  · rintro ⟨hdef2, hden2⟩
    have hdef1 := (transportTrace_defined_iff hv hW e hobs a ρ t hρ).mp hdef2
    exact ⟨hdef1, (transportTrace_denote_iff hv hW e hobs a s ρ t hρ hdef1).mp hden2⟩
  · rintro ⟨hdef1, hden1⟩
    exact ⟨(transportTrace_defined_iff hv hW e hobs a ρ t hρ).mpr hdef1,
      (transportTrace_denote_iff hv hW e hobs a s ρ t hρ hdef1).mpr hden1⟩

theorem transportTrace_constraint_holds_iff {A D : Nat → Type}
    (hv : Structural.Valid m τ) (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂)
    {O₁ : PartialObservation A D U} {O₂ : PartialObservation A D V}
    (hobs : EmbeddingEquivariantObs W e.toFun O₁ O₂)
    (cs₁ : Properties.Constraint (Fin k) A D U)
    (cs₂ : Properties.Constraint (Fin k) A D V)
    (hbody : cs₂.body = cs₁.body)
    (hctx : EmbeddingEquivariantContext W e.toFun (cs₁.contexts τ) (cs₂.contexts (transportTrace ids₂ e.toFun τ))) :
    cs₂.Holds (transportTrace ids₂ e.toFun τ) O₂ ↔ cs₁.Holds τ O₁ := by
  constructor
  · intro h2 t x hx hlive
    have hxW : x ∈ W := hctx.1 t hx
    have hρ : EnvIn W (.closed x) := ⟨hxW, fun i => Fin.elim0 i⟩
    have hsat := h2 t (e.toFun x) (hctx.2 t ▸ ⟨x, hx, rfl⟩)
      ((transportTrace_live_iff hW e t hxW).mpr hlive)
    rw [hbody, ← envMap_closed] at hsat
    exact (transportTrace_satisfies_iff hv hW e hobs cs₁.body true (.closed x) t hρ).mp hsat
  · intro h1 t y hy hlive
    rw [hctx.2 t] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxW : x ∈ W := hctx.1 t hx
    have hρ : EnvIn W (.closed x) := ⟨hxW, fun i => Fin.elim0 i⟩
    have hsat := h1 t x hx ((transportTrace_live_iff hW e t hxW).mp hlive)
    rw [hbody, ← envMap_closed]
    exact (transportTrace_satisfies_iff hv hW e hobs cs₁.body true (.closed x) t hρ).mpr hsat

/-! ### Concrete equivariance for `Observation.sets` and `PartialObservation.primitives` -/

theorem transportTrace_setExpr_eval (hv : Structural.Valid m τ)
    (hids₂ : IdentitiesValidPool m ids₂) (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂)
    {n : Nat} (a : SetExpr (Fin k) n) (ρ : Environment U n) (t : Nat) (hρ : EnvIn W ρ) :
    Structural.eval m τ a ρ t ⊆ W ∧
    e.toFun '' Structural.eval m τ a ρ t =
      Structural.eval m (transportTrace ids₂ e.toFun τ) a (envMap e.toFun ρ) t := by
  let τ' := transportTrace ids₂ e.toFun τ
  have hv' := transportTrace_structuralValid hv hids₂ hW e
  have hstep : ∀ (s : Step (Fin k)) (A : Set U), A ⊆ W →
      s.image m.toEffectiveCore (Structural.observed m τ) t A ⊆ W ∧
      e.toFun '' s.image m.toEffectiveCore (Structural.observed m τ) t A =
        s.image m.toEffectiveCore (Structural.observed m τ') t (e.toFun '' A) := by
    intro s A hAW
    cases s with
    | parent =>
      refine ⟨fun p ⟨_, _, _, hp⟩ => hW ⟨t, hp⟩, ?_⟩
      ext q
      simp only [Step.image, Step.relation, Structural.observed, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, ⟨x, hxA, hpar, hpt⟩, rfl⟩
        obtain ⟨_, hpar2⟩ := e.map_parent x (hAW hxA) p hpar
        exact ⟨e.toFun x, ⟨x, hxA, rfl⟩, hpar2, ⟨p, hpt, rfl⟩⟩
      · rintro ⟨y, ⟨x, hxA, rfl⟩, hpar, ⟨p, hpt, rfl⟩⟩
        have hxW : x ∈ W := hAW hxA
        have hxr : x ≠ τ.identities.root := by
          intro hrt; subst hrt
          change ids₂.parent (e.toFun τ.identities.root) = some (e.toFun p) at hpar
          rw [e.map_root] at hpar
          have hrt_par : ids₂.parent ids₂.root = none := hids₂.root_parent
          rw [hrt_par] at hpar; cases hpar
        obtain ⟨p', hp'⟩ := hv.identities.parent_exists x hxr
        obtain ⟨hp'W, hpar2⟩ := e.map_parent x hxW p' hp'
        have hpp' : p' = p := e.injOn hp'W (hW ⟨t, hpt⟩) (Option.some.inj (hpar2.symm.trans hpar))
        subst hpp'
        exact ⟨p', ⟨x, hxA, hp', hpt⟩, rfl⟩
    | child d =>
      refine ⟨fun x ⟨_, _, hcont⟩ => hW ⟨t, hcont.1.2.1⟩, ?_⟩
      ext y
      simp only [Step.image, Step.relation, Structural.observed_contains, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨p, hpA, hcont⟩, rfl⟩
        exact ⟨e.toFun p, ⟨p, hpA, rfl⟩,
          (transportTrace_contains_iff hv hids₂ hW e t d _ _).mpr ⟨p, x, rfl, rfl, hcont⟩⟩
      · rintro ⟨q, ⟨p, hpA, rfl⟩, hcont⟩
        obtain ⟨p', x, hp', rfl, hcont0⟩ := (transportTrace_contains_iff hv hids₂ hW e t d _ y).mp hcont
        have hpp' : p' = p := e.injOn (hW ⟨t, hcont0.1.1⟩) (hAW hpA) hp'
        subst hpp'
        exact ⟨x, ⟨p', hpA, hcont0⟩, rfl⟩
    | deref d =>
      refine ⟨fun y ⟨_, _, _, hy, _⟩ => hW ⟨t, hy⟩, ?_⟩
      ext y
      simp only [Step.image, Set.mem_image, Set.mem_ofPred_eq,
        Structural.observed_deref m τ hv t d, Structural.observed_deref m τ' hv' t d]
      constructor
      · rintro ⟨z, ⟨x, hxA, hl⟩, rfl⟩
        exact ⟨e.toFun x, ⟨x, hxA, rfl⟩,
          (transportTrace_inheritedDeref_iff hv hW e t d _ _).mpr ⟨x, z, rfl, rfl, hl⟩⟩
      · rintro ⟨w, ⟨x, hxA, rfl⟩, hl⟩
        obtain ⟨x', z, hx', rfl, hl0⟩ := (transportTrace_inheritedDeref_iff hv hW e t d _ y).mp hl
        have hxx' : x' = x := e.injOn (hW ⟨t, hl0.choose_spec.2.1.1⟩) (hAW hxA) hx'
        subst hxx'
        exact ⟨z, ⟨x', hxA, hl0⟩, rfl⟩
  induction a with
  | empty => exact ⟨Set.empty_subset _, by simp [Structural.eval, SetExpr.eval]⟩
  | this =>
    refine ⟨fun x hx => hx.1.symm ▸ hρ.1, ?_⟩
    ext y
    simp only [Structural.eval, SetExpr.eval, Structural.observed, envMap,
      Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨rfl, hxt⟩, rfl⟩
      exact ⟨rfl, ⟨ρ.this, hxt, rfl⟩⟩
    · rintro ⟨rfl, ⟨x', hx', hxe⟩⟩
      have hxx' : x' = ρ.this := e.injOn (hW ⟨t, hx'⟩) hρ.1 hxe
      exact ⟨ρ.this, ⟨rfl, hxx' ▸ hx'⟩, rfl⟩
  | root =>
    refine ⟨Set.singleton_subset_iff.mpr e.root_mem, ?_⟩
    simp [Structural.eval, SetExpr.eval, Structural.observed, transportTrace, e.map_root]
  | var v =>
    exact ⟨hρ.2 v, rfl⟩
  | extent d =>
    refine ⟨fun x hx => hW ⟨t, hx.1⟩, ?_⟩
    exact (transportTrace_head_eq_image hW e t d).symm
  | union a b iha ihb =>
    refine ⟨Set.union_subset iha.1 ihb.1, ?_⟩
    change e.toFun '' (Structural.eval m τ a ρ t ∪ Structural.eval m τ b ρ t) =
      Structural.eval m τ' a (envMap e.toFun ρ) t ∪ Structural.eval m τ' b (envMap e.toFun ρ) t
    rw [Set.image_union, iha.2, ihb.2]
  | inter a b iha ihb =>
    refine ⟨Set.inter_subset_left.trans iha.1, ?_⟩
    change e.toFun '' (Structural.eval m τ a ρ t ∩ Structural.eval m τ b ρ t) =
      Structural.eval m τ' a (envMap e.toFun ρ) t ∩ Structural.eval m τ' b (envMap e.toFun ρ) t
    rw [Set.InjOn.image_inter e.injOn iha.1 ihb.1, iha.2, ihb.2]
  | diff a b iha ihb =>
    refine ⟨Set.sdiff_subset.trans iha.1, ?_⟩
    change e.toFun '' (Structural.eval m τ a ρ t \ Structural.eval m τ b ρ t) =
      Structural.eval m τ' a (envMap e.toFun ρ) t \ Structural.eval m τ' b (envMap e.toFun ρ) t
    rw [← iha.2, ← ihb.2]
    ext y
    constructor
    · rintro ⟨x, ⟨hxa, hxb⟩, rfl⟩
      refine ⟨⟨x, hxa, rfl⟩, ?_⟩
      rintro ⟨x', hx'b, heq⟩
      exact hxb (e.injOn (ihb.1 hx'b) (iha.1 hxa) heq ▸ hx'b)
    · rintro ⟨⟨x, hxa, rfl⟩, hnot⟩
      exact ⟨x, ⟨hxa, fun hxb => hnot ⟨x, hxb, rfl⟩⟩, rfl⟩
  | step s a iha =>
    obtain ⟨hsub, himg⟩ := hstep s (Structural.eval m τ a ρ t) iha.1
    refine ⟨hsub, ?_⟩
    change e.toFun '' s.image m.toEffectiveCore (Structural.observed m τ) t (Structural.eval m τ a ρ t) =
      s.image m.toEffectiveCore (Structural.observed m τ') t (Structural.eval m τ' a (envMap e.toFun ρ) t)
    rw [himg, iha.2]
  | thisStep s =>
    obtain ⟨hsub, himg⟩ := hstep s {ρ.this} (Set.singleton_subset_iff.mpr hρ.1)
    exact ⟨hsub, by simpa only [Structural.eval, SetExpr.eval, envMap, Set.image_singleton] using himg⟩

/-- Canonical `Observation.sets` is equivariant under every `CarrierEmbedding`. -/
theorem transportTrace_sets_equivariantObs (hv : Structural.Valid m τ)
    (hids₂ : IdentitiesValidPool m ids₂) (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) :
    EmbeddingEquivariantObs W e.toFun
      (.ofTotal (Observation.sets m.toEffectiveCore (Structural.observed m τ)))
      (.ofTotal (Observation.sets m.toEffectiveCore
        (Structural.observed m (transportTrace ids₂ e.toFun τ)))) where
  atom_eq a ρ t hρ := by
    simp only [PartialObservation.ofTotal, Observation.sets]
    congr 1
    cases a with
    | inhabited s =>
      obtain ⟨_, himg⟩ := transportTrace_setExpr_eval hv hids₂ hW e s ρ t hρ
      change (Structural.eval m (transportTrace ids₂ e.toFun τ) s (envMap e.toFun ρ) t).Nonempty =
        (Structural.eval m τ s ρ t).Nonempty
      rw [← himg]
      exact propext Set.image_nonempty
    | equal a b =>
      obtain ⟨haW, ha_img⟩ := transportTrace_setExpr_eval hv hids₂ hW e a ρ t hρ
      obtain ⟨hbW, hb_img⟩ := transportTrace_setExpr_eval hv hids₂ hW e b ρ t hρ
      change (Structural.eval m (transportTrace ids₂ e.toFun τ) a (envMap e.toFun ρ) t =
          Structural.eval m (transportTrace ids₂ e.toFun τ) b (envMap e.toFun ρ) t) =
        (Structural.eval m τ a ρ t = Structural.eval m τ b ρ t)
      rw [← ha_img, ← hb_img]
      exact propext (e.injOn.image_eq_image_iff haW hbW)
    | subset a b =>
      obtain ⟨haW, ha_img⟩ := transportTrace_setExpr_eval hv hids₂ hW e a ρ t hρ
      obtain ⟨hbW, hb_img⟩ := transportTrace_setExpr_eval hv hids₂ hW e b ρ t hρ
      change (Structural.eval m (transportTrace ids₂ e.toFun τ) a (envMap e.toFun ρ) t ⊆
          Structural.eval m (transportTrace ids₂ e.toFun τ) b (envMap e.toFun ρ) t) =
        (Structural.eval m τ a ρ t ⊆ Structural.eval m τ b ρ t)
      rw [← ha_img, ← hb_img]
      exact propext (e.injOn.image_subset_image_iff haW hbW)
  domain_eq dom ρ t hρ := by
    obtain ⟨_, himg⟩ := transportTrace_setExpr_eval hv hids₂ hW e dom ρ t hρ
    simp only [PartialObservation.ofTotal, Observation.sets, Option.map_some]
    congr 1
    exact himg.symm
  domain_in_W dom ρ t S hρ hS := by
    obtain ⟨hsub, _⟩ := transportTrace_setExpr_eval hv hids₂ hW e dom ρ t hρ
    simp only [PartialObservation.ofTotal, Observation.sets, Option.some.injEq] at hS
    subst hS
    exact hsub

theorem transportTrace_root_context {A D : Nat → Type}
    (e : CarrierEmbedding W τ.identities ids₂) (body : Formula A D 0) :
    EmbeddingEquivariantContext W e.toFun
      ((Properties.Constraint.root body).contexts τ)
      ((Properties.Constraint.root body).contexts (transportTrace ids₂ e.toFun τ)) :=
  ⟨fun _ => Set.singleton_subset_iff.mpr e.root_mem,
   fun _ => by simp [Properties.Constraint.root, transportTrace, e.map_root]⟩

theorem transportTrace_nested_context {A D : Nat → Type} (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) (d : Fin k) (body : Formula A D 0) :
    EmbeddingEquivariantContext W e.toFun
      ((Properties.Constraint.nested m d body).contexts τ)
      ((Properties.Constraint.nested m d body).contexts (transportTrace ids₂ e.toFun τ)) :=
  ⟨fun t _ hx => hW ⟨t, hx.1⟩,
   fun t => transportTrace_head_eq_image hW e t d⟩

end TransportProofs

/-! ### Constructing an ever-live embedding from per-parent capacity bounds -/

private theorem nonempty_embedding_of_encard_le_nat {U : Type u} {V : Type v}
    {A : Set U} {B : Set V} {N : Nat}
    (hA : A.encard ≤ (N : ENat)) (hB : (N : ENat) ≤ B.encard) :
    Nonempty ({x // x ∈ A} ↪ {y // y ∈ B}) := by
  classical
  have hAfin : A.Finite := by
    by_contra hinf
    rw [Set.Infinite.encard_eq hinf] at hA
    exact absurd hA (by simp)
  let FA : Finset U := hAfin.toFinset
  have hFA_le_N : FA.card ≤ N := by
    have : (FA.card : ENat) ≤ N := by
      rw [← Set.encard_coe_eq_coe_finsetCard, show (FA : Set U) = A from hAfin.coe_toFinset]
      exact hA
    exact Nat.cast_le.mp this
  have hFA_le_B : (FA.card : ENat) ≤ B.encard := le_trans (Nat.cast_le.mpr hFA_le_N) hB
  obtain ⟨B₀, hB₀_sub, hB₀_card⟩ := Set.exists_subset_encard_eq hFA_le_B
  have hB₀fin : B₀.Finite := Set.finite_of_encard_eq_coe hB₀_card
  let FB : Finset V := hB₀fin.toFinset
  have hFB_card : FB.card = FA.card := by
    have : (FB.card : ENat) = FA.card := by
      rw [← Set.encard_coe_eq_coe_finsetCard, show (FB : Set V) = B₀ from hB₀fin.coe_toFinset]
      exact hB₀_card
    exact Nat.cast_injective this
  let eqA : {x // x ∈ A} ≃ Fin FA.card :=
    (Equiv.subtypeEquivRight (fun x => (hAfin.mem_toFinset).symm)).trans FA.equivFin
  let eqB : Fin FA.card ≃ {y // y ∈ B₀} :=
    (Fin.castOrderIso hFB_card.symm).toEquiv.trans
      (FB.equivFin.symm.trans (Equiv.subtypeEquivRight (fun y => hB₀fin.mem_toFinset)))
  exact ⟨(eqA.trans eqB).toEmbedding.trans
    (Function.Embedding.subtypeMap (Function.Embedding.refl V) hB₀_sub)⟩

private structure DepthMap {k : Nat} {U : Type u} {V : Type v}
    (ids₁ : Identities (Fin k) U) (ids₂ : Identities (Fin k) V) (W : Set U) (n : Nat) where
  fn : {x : U // x ∈ W ∧ HasDepth ids₁ n x} → V
  inj : Function.Injective fn
  map_type : ∀ x, ids₂.directType (fn x) = ids₁.directType x.val
  map_depth : ∀ x, HasDepth ids₂ n (fn x)

/-- Depth-inductive renaming construction: if every parent `p` owns at most `cap d`
ever-live `d`-identities on `τ` (for every finitely capped declaration `d`), and a valid
target pool `ids₂` allocates at least `cap d` slots per parent (plus unbounded slot
embeddings for `cap d = none`), then `EverAlive τ` embeds into `ids₂` preserving `root`,
`directType`, and `parent`. -/
theorem exists_liveEmbedding_of_perParentCap {k : Nat} {U : Type u} {V : Type v}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (ids₂ : Identities (Fin k) V)
    (hv : Structural.Valid m τ) (hids₂ : IdentitiesValidPool m ids₂)
    (cap : Fin k → Option Nat)
    (hcap : ∀ d n, cap d = some n → ∀ p, (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ n)
    (hslots : HasPerParentSlots m ids₂ cap)
    (hunb : HasUnboundedSlots m τ.identities ids₂ cap) :
    Nonempty (CarrierEmbedding (EverAlive τ) τ.identities ids₂) := by
  classical
  let ids₁ := τ.identities
  let W := EverAlive τ
  have hroot_mem : ids₁.root ∈ W := ⟨0, hv.root_live 0⟩
  have hpar_mem : ∀ x ∈ W, ∀ p, ids₁.parent x = some p → p ∈ W := by
    rintro x ⟨t, hxt⟩ p hp
    exact ⟨t, hv.parent_live t x p hxt hp⟩
  -- Build a coherent family of depth-indexed maps `dm n` with explicit parent-preservation
  -- from level `n + 1` back to level `n`.
  let step : ∀ (n : Nat) (dm : DepthMap ids₁ ids₂ W n),
      {dm' : DepthMap ids₁ ids₂ W (n + 1) //
        ∀ (x : {x : U // x ∈ W ∧ HasDepth ids₁ (n + 1) x})
          (p : {p : U // p ∈ W ∧ HasDepth ids₁ n p}),
          ids₁.parent x.val = some p.val →
          ids₂.parent (dm'.fn x) = some (dm.fn p)} := by
    intro n dm
    -- For every `(p, d)`, choose an injection from `p`'s ever-live direct-type-`d` children
    -- into `dm.fn p`'s direct-type-`d` slots in `ids₂`.
    have hex_child : ∀ (p : {p : U // p ∈ W ∧ HasDepth ids₁ n p}) (d : Fin k),
        Nonempty ({x : U // x ∈ W ∧ ids₁.directType x = d ∧ ids₁.parent x = some p.val} ↪
          {y : V // ids₂.directType y = d ∧ ids₂.parent y = some (dm.fn p)}) := by
      intro p d
      by_cases hne : ∃ x, x ∈ W ∧ ids₁.directType x = d ∧ ids₁.parent x = some p.val
      · obtain ⟨x₀, _, hxd₀, hxp₀⟩ := hne
        obtain ⟨c, hpar_d, hanc_p⟩ := hv.identities.parent_typed x₀ p.val hxp₀
        rw [hxd₀] at hpar_d
        have hconc : m.authoredAbstract d = false := hxd₀ ▸ hv.identities.concrete x₀
        cases hcd : cap d with
        | some N =>
          have hsub : {x : U | x ∈ W ∧ ids₁.directType x = d ∧ ids₁.parent x = some p.val} ⊆
              EverLiveUnder m.toEffectiveCore τ d p.val := by
            rintro x ⟨hxW, hxd, hxp⟩
            exact ⟨⟨hxW, hxd ▸ Relation.ReflTransGen.refl⟩, hxp⟩
          have hA : {x : U | x ∈ W ∧ ids₁.directType x = d ∧ ids₁.parent x = some p.val}.encard ≤ N :=
            le_trans (Set.encard_le_encard hsub) (hcap d N hcd p.val)
          have hanc_q : m.toEffectiveCore.Ancestor (ids₂.directType (dm.fn p)) c := by
            rw [dm.map_type p]; exact hanc_p
          have hB : (N : ENat) ≤ {y : V | ids₂.directType y = d ∧ ids₂.parent y = some (dm.fn p)}.encard :=
            hslots d c N hpar_d hconc hcd (dm.fn p) hanc_q
          exact nonempty_embedding_of_encard_le_nat hA hB
        | none =>
          obtain ⟨emb⟩ := hunb d c hpar_d hconc hcd p.val (dm.fn p) (dm.map_type p)
          exact ⟨⟨fun x => emb ⟨x.val, x.property.2⟩, fun a b hab =>
            Subtype.ext (Subtype.mk.inj (emb.injective hab))⟩⟩
      · refine ⟨⟨fun x => (hne ⟨x.val, x.property⟩).elim,
          fun x => (hne ⟨x.val, x.property⟩).elim⟩⟩
    let chooseEmb (p : {p : U // p ∈ W ∧ HasDepth ids₁ n p}) (d : Fin k) :=
      Classical.choice (hex_child p d)
    have hpar_of : ∀ x : {x : U // x ∈ W ∧ HasDepth ids₁ (n + 1) x},
        ∃ p : {p : U // p ∈ W ∧ HasDepth ids₁ n p}, ids₁.parent x.val = some p.val := by
      rintro ⟨x, hxW, hdx⟩
      cases hdx with
      | @succ _ _ p hp hdp => exact ⟨⟨p, hpar_mem x hxW p hp, hdp⟩, hp⟩
    let fn' : {x : U // x ∈ W ∧ HasDepth ids₁ (n + 1) x} → V := fun x =>
      let p := Classical.choose (hpar_of x)
      let hp := Classical.choose_spec (hpar_of x)
      (chooseEmb p (ids₁.directType x.val) ⟨x.val, x.property.1, rfl, hp⟩).val
    have hfn'_type : ∀ x, ids₂.directType (fn' x) = ids₁.directType x.val := fun x =>
      (chooseEmb (Classical.choose (hpar_of x)) (ids₁.directType x.val)
        ⟨x.val, x.property.1, rfl, Classical.choose_spec (hpar_of x)⟩).property.1
    have hfn'_par : ∀ x (p : {p : U // p ∈ W ∧ HasDepth ids₁ n p}),
        ids₁.parent x.val = some p.val → ids₂.parent (fn' x) = some (dm.fn p) := by
      intro x p hp
      have hp_eq : Classical.choose (hpar_of x) = p :=
        Subtype.ext (Option.some.inj ((Classical.choose_spec (hpar_of x)).symm.trans hp))
      have hprop := (chooseEmb (Classical.choose (hpar_of x)) (ids₁.directType x.val)
        ⟨x.val, x.property.1, rfl, Classical.choose_spec (hpar_of x)⟩).property.2
      exact hp_eq ▸ hprop
    have hfn'_depth : ∀ x, HasDepth ids₂ (n + 1) (fn' x) := fun x =>
      let p := Classical.choose (hpar_of x)
      .succ (hfn'_par x p (Classical.choose_spec (hpar_of x))) (dm.map_depth p)
    have hfn'_inj : Function.Injective fn' := by
      intro x₁ x₂ heq
      have hpar_eq : ids₂.parent (fn' x₁) = ids₂.parent (fn' x₂) := congrArg ids₂.parent heq
      rw [hfn'_par x₁ (Classical.choose (hpar_of x₁)) (Classical.choose_spec (hpar_of x₁)),
          hfn'_par x₂ (Classical.choose (hpar_of x₂)) (Classical.choose_spec (hpar_of x₂))] at hpar_eq
      have hp_eq : Classical.choose (hpar_of x₁) = Classical.choose (hpar_of x₂) :=
        dm.inj (Option.some.inj hpar_eq)
      have hd_eq : ids₁.directType x₁.val = ids₁.directType x₂.val :=
        (hfn'_type x₁).symm.trans ((congrArg ids₂.directType heq).trans (hfn'_type x₂))
      have hval_eq : ∀ {p₁ p₂ : {p : U // p ∈ W ∧ HasDepth ids₁ n p}} {d₁ d₂ : Fin k}
          (hp : p₁ = p₂) (hd : d₁ = d₂)
          (hx₁ : x₁.val ∈ W ∧ ids₁.directType x₁.val = d₁ ∧ ids₁.parent x₁.val = some p₁.val)
          (hx₂ : x₂.val ∈ W ∧ ids₁.directType x₂.val = d₂ ∧ ids₁.parent x₂.val = some p₂.val),
          (chooseEmb p₁ d₁ ⟨x₁.val, hx₁⟩).val = (chooseEmb p₂ d₂ ⟨x₂.val, hx₂⟩).val →
          x₁ = x₂ := by
        rintro p₁ p₂ d₁ d₂ rfl rfl hx₁ hx₂ h
        exact Subtype.ext (Subtype.mk.inj ((chooseEmb p₁ d₁).injective (Subtype.ext h)))
      exact hval_eq hp_eq hd_eq
        ⟨x₁.property.1, rfl, Classical.choose_spec (hpar_of x₁)⟩
        ⟨x₂.property.1, rfl, Classical.choose_spec (hpar_of x₂)⟩ heq
    exact ⟨⟨fn', hfn'_inj, hfn'_type, hfn'_depth⟩, hfn'_par⟩
  let dm0 : DepthMap ids₁ ids₂ W 0 :=
    { fn := fun _ => ids₂.root
      inj := fun x₁ x₂ _ => Subtype.ext ((hasDepth_zero_eq x₁.property.2).trans (hasDepth_zero_eq x₂.property.2).symm)
      map_type := fun x => by
        have hx : x.val = ids₁.root := hasDepth_zero_eq x.property.2
        have hrt₂ : ids₂.directType ids₂.root = m.family.root := hids₂.root_type
        rw [hx, hrt₂, hv.identities.root_type]
      map_depth := fun _ => .zero }
  let dmSeq : (n : Nat) → DepthMap ids₁ ids₂ W n :=
    Nat.rec dm0 (fun n ih => (step n ih).val)
  have hdm_par : ∀ n (x : {x : U // x ∈ W ∧ HasDepth ids₁ (n + 1) x})
      (p : {p : U // p ∈ W ∧ HasDepth ids₁ n p}),
      ids₁.parent x.val = some p.val →
      ids₂.parent ((dmSeq (n + 1)).fn x) = some ((dmSeq n).fn p) :=
    fun n => (step n (dmSeq n)).property
  let depthOf (x : U) (hx : x ∈ W) : Nat := Classical.choose (everAlive_hasDepth hv hx)
  have hdepthOf (x : U) (hx : x ∈ W) : HasDepth ids₁ (depthOf x hx) x :=
    Classical.choose_spec (everAlive_hasDepth hv hx)
  let toFun : U → V := fun x =>
    if hx : x ∈ W then (dmSeq (depthOf x hx)).fn ⟨x, hx, hdepthOf x hx⟩ else ids₂.root
  have htoFun_at : ∀ n (x : U) (hx : x ∈ W) (hd : HasDepth ids₁ n x),
      toFun x = (dmSeq n).fn ⟨x, hx, hd⟩ := by
    intro n x hx hd
    have hneq : depthOf x hx = n := hasDepth_unique hv.identities.root_parent (hdepthOf x hx) hd
    simp only [toFun, dite_eq_left_of_eq_true (eq_true hx)]
    cases hneq
    rfl
  refine ⟨⟨toFun, hroot_mem, ?_, ?_, ?_, ?_⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hd₁ : HasDepth ids₂ (depthOf x₁ hx₁) (toFun x₁) := by
      rw [htoFun_at (depthOf x₁ hx₁) x₁ hx₁ (hdepthOf x₁ hx₁)]
      exact (dmSeq _).map_depth _
    have hd₂ : HasDepth ids₂ (depthOf x₂ hx₂) (toFun x₂) := by
      rw [htoFun_at (depthOf x₂ hx₂) x₂ hx₂ (hdepthOf x₂ hx₂)]
      exact (dmSeq _).map_depth _
    have hdeq : depthOf x₁ hx₁ = depthOf x₂ hx₂ :=
      hasDepth_unique hids₂.root_parent hd₁ (heq ▸ hd₂)
    rw [htoFun_at (depthOf x₁ hx₁) x₁ hx₁ (hdepthOf x₁ hx₁),
        htoFun_at (depthOf x₁ hx₁) x₂ hx₂ (hdeq ▸ hdepthOf x₂ hx₂)] at heq
    exact congrArg Subtype.val ((dmSeq (depthOf x₁ hx₁)).inj heq)
  · rw [htoFun_at 0 ids₁.root hroot_mem .zero]
    rfl
  · intro x hx
    rw [htoFun_at (depthOf x hx) x hx (hdepthOf x hx)]
    exact (dmSeq _).map_type _
  · intro x hx p hp
    have hpW : p ∈ W := hpar_mem x hx p hp
    have hd_succ : HasDepth ids₁ (depthOf p hpW + 1) x := .succ hp (hdepthOf p hpW)
    refine ⟨hpW, ?_⟩
    rw [htoFun_at (depthOf p hpW + 1) x hx hd_succ,
        htoFun_at (depthOf p hpW) p hpW (hdepthOf p hpW)]
    exact hdm_par (depthOf p hpW) ⟨x, hx, hd_succ⟩ ⟨p, hpW, hdepthOf p hpW⟩ hp

/-! ### End-to-end pool-restriction soundness for Theorems 1 and 2 -/

/-- Attachment selector independent of the ambient identity carrier (`root` or
nested declaration view `d`), allowing identical syntactic specifications to be
interpreted simultaneously on a full pool `U` and a reduced slot pool `V`. -/
inductive Attachment (k : Nat) where
  | root
  | nested (d : Fin k)
  deriving DecidableEq

/-- Carrier-independent constraint specification (`attachment`, `body`). -/
structure ConstraintSpec (k : Nat) (A D : Nat → Type) where
  attachment : Attachment k
  body : Formula A D 0

/-- Interpret a `ConstraintSpec` on a particular carrier `U`. -/
def ConstraintSpec.toConstraint {k : Nat} {A D : Nat → Type} {U : Type u}
    (m : Structural.Core k) (sp : ConstraintSpec k A D) : Properties.Constraint (Fin k) A D U :=
  match sp.attachment with
  | .root => Properties.Constraint.root sp.body
  | .nested d => Properties.Constraint.nested m d sp.body

@[simp] theorem ConstraintSpec.toConstraint_body {k : Nat} {A D : Nat → Type} {U : Type u}
    (m : Structural.Core k) (sp : ConstraintSpec k A D) :
    (sp.toConstraint (U := U) m).body = sp.body := by
  cases sp with
  | mk att body => cases att <;> rfl

/-- T1-scoped behavioral `Properties.Model` over a fixed identity pool `ids` with
`Observation.sets` and carrier-independent constraint specifications. -/
def scopedSetsModel {k : Nat} {U : Type u} (m : Structural.Core k)
    (ids : Identities (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)))) :
    Properties.Model (Fin k) (SetAtom (Fin k)) (SetExpr (Fin k)) U where
  admissible := {τ | τ.identities = ids ∧ Structural.Valid m τ ∧
    Modifiers.Holds m τ declared ∧ WithinScope m.toEffectiveCore τ scopes}
  observations τ := .ofTotal (Observation.sets m.toEffectiveCore (Structural.observed m τ))
  constraints := ConstraintSpec.toConstraint m '' specs

private theorem constraintSpec_equivariantContext {k : Nat} {A D : Nat → Type}
    {U : Type u} {V : Type v} {m : Structural.Core k} {τ : Trace (Fin k) U}
    {W : Set U} {ids₂ : Identities (Fin k) V} (hW : EverAlive τ ⊆ W)
    (e : CarrierEmbedding W τ.identities ids₂) (sp : ConstraintSpec k A D) :
    EmbeddingEquivariantContext W e.toFun
      ((sp.toConstraint (U := U) m).contexts τ)
      ((sp.toConstraint (U := V) m).contexts (transportTrace ids₂ e.toFun τ)) := by
  cases sp with
  | mk att body =>
    cases att with
    | root => exact transportTrace_root_context e body
    | nested d => exact transportTrace_nested_context hW e d body

/-- One-way transport of `Asserts` and `Possible` across any per-parent capacity budget:
if every `mdl₁`-admissible trace respects `cap`, and `ids₂` allocates at least `cap` slots
per parent (`HasPerParentSlots` + `HasUnboundedSlots`), then assertions proved on `ids₂`
hold on `ids₁` and scenarios possible on `ids₁` remain possible on `ids₂`. -/
theorem sets_capacity_transfer {k : Nat} {U : Type u} {V : Type v}
    (m : Structural.Core k)
    (ids₁ : Identities (Fin k) U) (ids₂ : Identities (Fin k) V)
    (hids₂ : IdentitiesValidPool m ids₂)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))))
    (cap : Fin k → Option Nat)
    (hcap : ∀ τ, τ.identities = ids₁ → Structural.Valid m τ →
      Modifiers.Holds m τ declared → WithinScope m.toEffectiveCore τ scopes →
      ∀ d n, cap d = some n → ∀ p, (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ n)
    (hslots : HasPerParentSlots m ids₂ cap)
    (hunb : HasUnboundedSlots m ids₁ ids₂ cap) :
    let mdl₁ := scopedSetsModel m ids₁ declared scopes specs
    let mdl₂ := scopedSetsModel m ids₂ declared scopes specs
    (∀ a : ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)),
      mdl₂.Asserts (a.toConstraint m) → mdl₁.Asserts (a.toConstraint m)) ∧
    (∀ sc : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))),
      mdl₁.Possible (ConstraintSpec.toConstraint m '' sc) →
      mdl₂.Possible (ConstraintSpec.toConstraint m '' sc)) := by
  intro mdl₁ mdl₂
  have hlift : ∀ τ, mdl₁.Satisfies τ →
      ∃ e : CarrierEmbedding (EverAlive τ) τ.identities ids₂,
        mdl₂.Satisfies (transportTrace ids₂ e.toFun τ) := by
    rintro τ ⟨⟨hids, hv, hmod, hsc⟩, hcs⟩
    have hcap_τ := hcap τ hids hv hmod hsc
    have hunb_τ : HasUnboundedSlots m τ.identities ids₂ cap := hids ▸ hunb
    obtain ⟨e⟩ := exists_liveEmbedding_of_perParentCap m τ ids₂ hv hids₂ cap hcap_τ hslots hunb_τ
    have hobs := transportTrace_sets_equivariantObs hv hids₂ Set.Subset.rfl e
    refine ⟨e, ⟨⟨rfl, transportTrace_structuralValid hv hids₂ Set.Subset.rfl e,
      transportTrace_modifiersHolds hv hids₂ Set.Subset.rfl e hmod,
      transportTrace_withinScope Set.Subset.rfl e hsc⟩, ?_⟩⟩
    rintro _ ⟨sp, hsp, rfl⟩
    exact (transportTrace_constraint_holds_iff hv Set.Subset.rfl e hobs
      (sp.toConstraint m) (sp.toConstraint m) (by simp)
      (constraintSpec_equivariantContext Set.Subset.rfl e sp)).mpr
      (hcs _ ⟨sp, hsp, rfl⟩)
  constructor
  · intro a ha₂ τ hsat₁
    obtain ⟨e, hsat₂⟩ := hlift τ hsat₁
    have hv := hsat₁.1.2.1
    have hobs := transportTrace_sets_equivariantObs hv hids₂ Set.Subset.rfl e
    exact (transportTrace_constraint_holds_iff hv Set.Subset.rfl e hobs
      (a.toConstraint m) (a.toConstraint m) (by simp)
      (constraintSpec_equivariantContext Set.Subset.rfl e a)).mp (ha₂ _ hsat₂)
  · rintro sc ⟨τ, hsat₁, hsc₁⟩
    obtain ⟨e, hsat₂⟩ := hlift τ hsat₁
    have hv := hsat₁.1.2.1
    have hobs := transportTrace_sets_equivariantObs hv hids₂ Set.Subset.rfl e
    refine ⟨transportTrace ids₂ e.toFun τ, hsat₂, ?_⟩
    rintro _ ⟨sp, hsp, rfl⟩
    exact (transportTrace_constraint_holds_iff hv Set.Subset.rfl e hobs
      (sp.toConstraint m) (sp.toConstraint m) (by simp)
      (constraintSpec_equivariantContext Set.Subset.rfl e sp)).mpr
      (hsc₁ _ ⟨sp, hsp, rfl⟩)

/-- Exact pool-restriction equivalence (`Asserts` and `Possible`) when a reduced slot
pool `ids₂` embeds into a full pool `ids₁` (`PoolEmbedding ids₂ ids₁`) and allocates at
least `cap d` slots per parent for a sound per-parent capacity budget `cap`. -/
theorem sets_pool_restriction_asserts_and_possible_iff {k : Nat} {U : Type u} {V : Type v}
    (m : Structural.Core k)
    (ids₁ : Identities (Fin k) U) (ids₂ : Identities (Fin k) V)
    (hids₁ : IdentitiesValidPool m ids₁) (hids₂ : IdentitiesValidPool m ids₂)
    (ι : PoolEmbedding ids₂ ids₁)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))))
    (cap : Fin k → Option Nat)
    (hcap : ∀ τ, τ.identities = ids₁ → Structural.Valid m τ →
      Modifiers.Holds m τ declared → WithinScope m.toEffectiveCore τ scopes →
      ∀ d n, cap d = some n → ∀ p, (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ n)
    (hslots : HasPerParentSlots m ids₂ cap)
    (hunb : HasUnboundedSlots m ids₁ ids₂ cap) :
    let mdl₁ := scopedSetsModel m ids₁ declared scopes specs
    let mdl₂ := scopedSetsModel m ids₂ declared scopes specs
    (∀ a : ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)),
      mdl₁.Asserts (a.toConstraint m) ↔ mdl₂.Asserts (a.toConstraint m)) ∧
    (∀ sc : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))),
      mdl₁.Possible (ConstraintSpec.toConstraint m '' sc) ↔
      mdl₂.Possible (ConstraintSpec.toConstraint m '' sc)) := by
  intro mdl₁ mdl₂
  obtain ⟨hA_back, hP_fwd⟩ :=
    sets_capacity_transfer m ids₁ ids₂ hids₂ declared scopes specs cap hcap hslots hunb
  have hpush : ∀ τ₂, mdl₂.Satisfies τ₂ →
      ∃ h : τ₂.identities = ids₂, mdl₁.Satisfies (transportTrace ids₁ ι.toFun τ₂) := by
    rintro τ₂ ⟨⟨hids, hv, hmod, hsc⟩, hcs⟩
    refine ⟨hids, ?_⟩
    let ι' : CarrierEmbedding Set.univ τ₂.identities ids₁ := hids ▸ ι
    have hto : ι'.toFun = ι.toFun := by cases hids; rfl
    have hW : EverAlive τ₂ ⊆ Set.univ := Set.subset_univ _
    have hobs := transportTrace_sets_equivariantObs hv hids₁ hW ι'
    rw [← hto]
    refine ⟨⟨rfl, transportTrace_structuralValid hv hids₁ hW ι',
      transportTrace_modifiersHolds hv hids₁ hW ι' hmod,
      transportTrace_withinScope hW ι' hsc⟩, ?_⟩
    rintro _ ⟨sp, hsp, rfl⟩
    exact (transportTrace_constraint_holds_iff hv hW ι' hobs
      (sp.toConstraint m) (sp.toConstraint m) (by simp)
      (constraintSpec_equivariantContext hW ι' sp)).mpr
      (hcs _ ⟨sp, hsp, rfl⟩)
  constructor
  · intro a
    refine ⟨fun ha₁ τ₂ hsat₂ => ?_, hA_back a⟩
    obtain ⟨hids, hsat₁⟩ := hpush τ₂ hsat₂
    let ι' : CarrierEmbedding Set.univ τ₂.identities ids₁ := hids ▸ ι
    have hto : ι'.toFun = ι.toFun := by cases hids; rfl
    have hv := hsat₂.1.2.1
    have hW : EverAlive τ₂ ⊆ Set.univ := Set.subset_univ _
    have hobs := transportTrace_sets_equivariantObs hv hids₁ hW ι'
    have hhold := ha₁ _ hsat₁
    rw [← hto] at hhold
    exact (transportTrace_constraint_holds_iff hv hW ι' hobs
      (a.toConstraint m) (a.toConstraint m) (by simp)
      (constraintSpec_equivariantContext hW ι' a)).mp hhold
  · intro sc
    refine ⟨hP_fwd sc, ?_⟩
    rintro ⟨τ₂, hsat₂, hsc₂⟩
    obtain ⟨hids, hsat₁⟩ := hpush τ₂ hsat₂
    let ι' : CarrierEmbedding Set.univ τ₂.identities ids₁ := hids ▸ ι
    have hto : ι'.toFun = ι.toFun := by cases hids; rfl
    have hv := hsat₂.1.2.1
    have hW : EverAlive τ₂ ⊆ Set.univ := Set.subset_univ _
    have hobs := transportTrace_sets_equivariantObs hv hids₁ hW ι'
    refine ⟨transportTrace ids₁ ι.toFun τ₂, hsat₁, ?_⟩
    rintro _ ⟨sp, hsp, rfl⟩
    rw [← hto]
    exact (transportTrace_constraint_holds_iff hv hW ι' hobs
      (sp.toConstraint m) (sp.toConstraint m) (by simp)
      (constraintSpec_equivariantContext hW ι' sp)).mpr
      (hsc₂ _ ⟨sp, hsp, rfl⟩)

/-- Symmetric arbitrary-pool equivalence (no sub-pool inclusion `ι` required):
any two valid pools `ids₁` (e.g., an infinite universal carrier) and `ids₂` (e.g., a
minimal reduced slot pool) that both allocate at least `cap` slots per parent for a
semantically valid per-parent capacity budget `cap` give identical `Asserts` and
`Possible` results. -/
theorem sets_any_pool_equivalence_iff {k : Nat} {U : Type u} {V : Type v}
    (m : Structural.Core k)
    (ids₁ : Identities (Fin k) U) (ids₂ : Identities (Fin k) V)
    (hids₁ : IdentitiesValidPool m ids₁) (hids₂ : IdentitiesValidPool m ids₂)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))))
    (cap : Fin k → Option Nat)
    (hcap₁ : ∀ τ, τ.identities = ids₁ → Structural.Valid m τ →
      Modifiers.Holds m τ declared → WithinScope m.toEffectiveCore τ scopes →
      ∀ d n, cap d = some n → ∀ p, (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ n)
    (hcap₂ : ∀ τ, τ.identities = ids₂ → Structural.Valid m τ →
      Modifiers.Holds m τ declared → WithinScope m.toEffectiveCore τ scopes →
      ∀ d n, cap d = some n → ∀ p, (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ n)
    (hslots₁ : HasPerParentSlots m ids₁ cap) (hslots₂ : HasPerParentSlots m ids₂ cap)
    (hunb₁₂ : HasUnboundedSlots m ids₁ ids₂ cap) (hunb₂₁ : HasUnboundedSlots m ids₂ ids₁ cap) :
    let mdl₁ := scopedSetsModel m ids₁ declared scopes specs
    let mdl₂ := scopedSetsModel m ids₂ declared scopes specs
    (∀ a : ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)),
      mdl₁.Asserts (a.toConstraint m) ↔ mdl₂.Asserts (a.toConstraint m)) ∧
    (∀ sc : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))),
      mdl₁.Possible (ConstraintSpec.toConstraint m '' sc) ↔
      mdl₂.Possible (ConstraintSpec.toConstraint m '' sc)) := by
  obtain ⟨hA_21, hP_12⟩ :=
    sets_capacity_transfer m ids₁ ids₂ hids₂ declared scopes specs cap hcap₁ hslots₂ hunb₁₂
  obtain ⟨hA_12, hP_21⟩ :=
    sets_capacity_transfer m ids₂ ids₁ hids₁ declared scopes specs cap hcap₂ hslots₁ hunb₂₁
  exact ⟨fun a => ⟨hA_12 a, hA_21 a⟩, fun sc => ⟨hP_12 sc, hP_21 sc⟩⟩

/-- Direct Theorem 1 pool-restriction corollary: restricting a declaration `d` that is
effectively `final` under a `StaticFinalChain` parent `c` from `scopes d = some S` down
to `min S hi` slots per parent (leaving every other declaration at `scopes`) preserves
`Asserts` and `Possible` identically. -/
theorem final_staticParent_pool_restriction_iff {k : Nat} {U : Type u} {V : Type v}
    (m : Structural.Core k)
    (ids₁ : Identities (Fin k) U) (ids₂ : Identities (Fin k) V)
    (hids₁ : IdentitiesValidPool m ids₁) (hids₂ : IdentitiesValidPool m ids₂)
    (ι : PoolEmbedding ids₂ ids₁)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))))
    {d c : Fin k} (hpar : m.family.parent d = some c)
    (hfin : Modifiers.Effective m.family declared d .final)
    (hchain : StaticFinalChain m declared c)
    {S hi : Nat} (hscope : scopes d = some S)
    (hhi : (m.family.multiplicity d).upper = .finite hi)
    (hslots : HasPerParentSlots m ids₂ (Function.update scopes d (some (Nat.min S hi))))
    (hunb : HasUnboundedSlots m ids₁ ids₂ (Function.update scopes d (some (Nat.min S hi)))) :
    let mdl₁ := scopedSetsModel m ids₁ declared scopes specs
    let mdl₂ := scopedSetsModel m ids₂ declared scopes specs
    (∀ a : ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)),
      mdl₁.Asserts (a.toConstraint m) ↔ mdl₂.Asserts (a.toConstraint m)) ∧
    (∀ sc : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))),
      mdl₁.Possible (ConstraintSpec.toConstraint m '' sc) ↔
      mdl₂.Possible (ConstraintSpec.toConstraint m '' sc)) := by
  refine sets_pool_restriction_asserts_and_possible_iff m ids₁ ids₂ hids₁ hids₂ ι
    declared scopes specs (Function.update scopes d (some (Nat.min S hi))) ?_ hslots hunb
  intro τ _ hv hmod hsc e n hen p
  by_cases hed : e = d
  · subst hed
    simp only [Function.update_self, Option.some.injEq] at hen
    subst hen
    exact final_staticParent_capacity_le m τ declared scopes hv hmod hsc hpar hfin hchain hscope hhi p
  · simp only [Function.update_of_ne hed] at hen
    exact le_trans (Set.encard_le_encard (everLiveUnder_subset_everLive m.toEffectiveCore τ e p))
      (hsc e n hen)

/-- Direct Theorem 2 pool-restriction corollary: restricting a top-level-owned mandatory
child declaration `d` (`parent d = some c`, `parent c = some root`, `card.low c ≥ M`,
`card.low d ≥ l`, `scopes d = some S`) down to `S - (M - 1) * l` slots per parent
(leaving every other declaration at `scopes`) preserves `Asserts` and `Possible`
identically. -/
theorem pigeonhole_pool_restriction_iff {k : Nat} {U : Type u} {V : Type v}
    (m : Structural.Core k)
    (ids₁ : Identities (Fin k) U) (ids₂ : Identities (Fin k) V)
    (hids₁ : IdentitiesValidPool m ids₁) (hids₂ : IdentitiesValidPool m ids₂)
    (ι : PoolEmbedding ids₂ ids₁)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (specs : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))))
    {d c : Fin k} (hpar_d : m.family.parent d = some c)
    (hpar_c : m.family.parent c = some m.family.root)
    {M S l : Nat} (hM : M ≤ (m.family.multiplicity c).lower)
    (hl : l ≤ (m.family.multiplicity d).lower)
    (hscope : scopes d = some S)
    (hslots : HasPerParentSlots m ids₂ (Function.update scopes d (some (S - (M - 1) * l))))
    (hunb : HasUnboundedSlots m ids₁ ids₂ (Function.update scopes d (some (S - (M - 1) * l)))) :
    let mdl₁ := scopedSetsModel m ids₁ declared scopes specs
    let mdl₂ := scopedSetsModel m ids₂ declared scopes specs
    (∀ a : ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k)),
      mdl₁.Asserts (a.toConstraint m) ↔ mdl₂.Asserts (a.toConstraint m)) ∧
    (∀ sc : Set (ConstraintSpec k (SetAtom (Fin k)) (SetExpr (Fin k))),
      mdl₁.Possible (ConstraintSpec.toConstraint m '' sc) ↔
      mdl₂.Possible (ConstraintSpec.toConstraint m '' sc)) := by
  refine sets_pool_restriction_asserts_and_possible_iff m ids₁ ids₂ hids₁ hids₂ ι
    declared scopes specs (Function.update scopes d (some (S - (M - 1) * l))) ?_ hslots hunb
  intro τ _ hv _ hsc e n hen p
  by_cases hed : e = d
  · subst hed
    simp only [Function.update_self, Option.some.injEq] at hen
    subst hen
    exact pigeonhole_capacity_le_of_lower_parents m τ scopes hv hsc hpar_d hpar_c
      (((hv.states 0).root_head _).mpr rfl) hM hl hscope p
  · simp only [Function.update_of_ne hed] at hen
    exact le_trans (Set.encard_le_encard (everLiveUnder_subset_everLive m.toEffectiveCore τ e p))
      (hsc e n hen)

end PoolRestriction

end Clafer.Behavioral.CapacityBounds
