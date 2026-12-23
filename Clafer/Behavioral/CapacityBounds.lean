module

public import Clafer.Behavioral.TraceSystem
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Basic

/-!
# Temporal per-parent capacity bounds, pool-restriction soundness, and single-leaf collapse

Formalizes three progressively stronger per-parent identity capacity theorems under T1
trace-wide scopes (`WithinScope`) and fixed-parent `Identities` (`EverLiveUnder`), plus
the renaming / pool-restriction bridge to reduced slot pools and syntactic observation
bridges for identity-unobservable single-leaf quotienting:

1. **Static (`final` under `StaticFinalChain`) per-parent capacity:**
   `final_staticParent_everLiveUnder_eq_heads_zero` and `final_staticParent_capacity_le`
   bound `(EverLiveUnder m τ d p).encard ≤ min (scope d) (card.high d)`.
2. **Pigeonhole per-parent capacity for mandatory / `initial`-forced children:**
   `pigeonhole_capacity_le`, `pigeonhole_capacity_outside_le`, `pigeonhole_saturated_fixed`,
   and general initial-parent constructors `exists_initial_parents_of_lower` /
   `exists_initial_parents_of_root_lower` / `exists_initial_parents_of_staticFinalChain_lower` /
   `exists_initial_parents_of_parent_set`.
3. **Pool-restriction soundness via renaming / ever-live carrier embeddings:**
   `transportTrace_*`, `exists_liveEmbedding_of_perParentCap`,
   `capacity_pool_restriction_asserts_and_possible_iff`,
   `sets_pool_restriction_asserts_and_possible_iff`,
   `sets_any_pool_equivalence_iff`, `final_staticParent_pool_restriction_iff`, and
   `pigeonhole_pool_restriction_iff` close the step from per-parent `encard` bounds to
   sound `Properties.Model.Asserts` / `Properties.Model.Possible` equivalence over a
   smaller reduced slot pool.
4. **Identity-unobservable single-leaf (`SingleLeaf`, `0..1` or `1..1`) quotient:**
   `collapseLeaf_*`, `canonicalLeaf_drop_leaf_scope_iff`, abstract
   `leaf_quotient_asserts_and_possible_iff`, and syntactic observation bridges
   `leaf_quotient_sets_asserts_and_possible_iff` and
   `leaf_quotient_primitives_asserts_and_possible_iff` directly over `Observation.sets`
   and `PartialObservation.primitives`.
-/

@[expose] public section
namespace Clafer.Behavioral.CapacityBounds

open Clafer.Behavioral
open Clafer.Behavioral.TraceSystem
open Clafer.Semantics

universe u v

/-! ## Core per-parent trace-wide extent (`EverLiveUnder`) -/

-- [impl->req~behavioral-k-induction~1]
/-- T1 trace-wide extent of declaration `d` restricted to identities whose fixed
T1 parent is `p`. -/
def EverLiveUnder {k : Nat} {U : Type u} (m : EffectiveCore k)
    (τ : Trace (Fin k) U) (d : Fin k) (p : U) : Set U :=
  {x | x ∈ EverLive m τ d ∧ τ.identities.parent x = some p}

-- [proof->req~behavioral-k-induction~1]
theorem everLiveUnder_subset_everLive {k : Nat} {U : Type u} (m : EffectiveCore k)
    (τ : Trace (Fin k) U) (d : Fin k) (p : U) :
    EverLiveUnder m τ d p ⊆ EverLive m τ d :=
  fun _ hx => hx.1

/-- Under T1 fixed-parent semantics, per-parent trace-wide extents are pairwise
disjoint across distinct parent identities. -/
theorem everLiveUnder_disjoint {k : Nat} {U : Type u} (m : EffectiveCore k)
    (τ : Trace (Fin k) U) (d : Fin k) {p q : U} (hpq : p ≠ q) :
    Disjoint (EverLiveUnder m τ d p) (EverLiveUnder m τ d q) := by
  rw [Set.disjoint_left]
  intro x hxp hxq
  exact hpq (Option.some.inj (hxp.2.symm.trans hxq.2))

theorem heads_subset_everLiveUnder {k : Nat} {U : Type u} (m : Structural.Core k)
    (τ : Trace (Fin k) U) (t : Nat) (d : Fin k) (p : U) :
    ReferenceObservation.heads (Structural.current m τ t) d p ⊆
      EverLiveUnder m.toEffectiveCore τ d p := by
  intro x hx
  exact ⟨⟨⟨t, hx.1.2.1⟩, hx.2.1⟩, hx.1.2.2⟩

theorem everLiveUnder_eq_iUnion_heads {k : Nat} {U : Type u} (m : Structural.Core k)
    (τ : Trace (Fin k) U) (hv : Structural.Valid m τ)
    {d : Fin k} (hpar : m.family.parent d ≠ none) (p : U) :
    EverLiveUnder m.toEffectiveCore τ d p =
      ⋃ t, ReferenceObservation.heads (Structural.current m τ t) d p := by
  ext x
  simp only [EverLiveUnder, EverLive, Set.mem_ofPred_eq, Set.mem_iUnion,
    ReferenceObservation.heads, Structural.current, Trace.raw, Trace.ParentAt]
  constructor
  · rintro ⟨⟨⟨t, hxt⟩, hanc⟩, hp⟩
    exact ⟨t, ⟨hv.parent_live t x p hxt hp, hxt, hp⟩, hanc, hpar⟩
  · rintro ⟨t, ⟨_, hxt, hp⟩, hanc, _⟩
    exact ⟨⟨⟨t, hxt⟩, hanc⟩, hp⟩

theorem inRange_lower_le_encard {U : Type u} {r : DPGraph.Predicates.Range}
    {S : Set U} (hr : DPGraph.Predicates.InRange r {x : U // x ∈ S}) :
    (r.lower : ENat) ≤ S.encard := by
  obtain ⟨⟨e⟩, _⟩ := hr
  have h1 : (r.lower : ENat) = ENat.card (Fin r.lower) := by simp
  rw [h1, ← ENat.card_coe_set_eq]
  exact ENat.card_le_card_of_injective e.injective

theorem inRange_encard_le_upper {U : Type u} {r : DPGraph.Predicates.Range}
    {S : Set U} {hi : Nat} (hr : DPGraph.Predicates.InRange r {x : U // x ∈ S})
    (hhi : r.upper = .finite hi) :
    S.encard ≤ hi := by
  obtain ⟨_, hup⟩ := hr
  rw [hhi] at hup
  obtain ⟨e⟩ := hup
  have h1 : (hi : ENat) = ENat.card (Fin hi) := by simp
  rw [h1, ← ENat.card_coe_set_eq]
  exact ENat.card_le_card_of_injective e.injective

/-! ## 1. Static (`final` under static parent chain) per-parent capacity -/

-- [impl->req~behavioral-k-induction~1]
/-- A declaration `c` has a static `final` ancestor chain when it is the permanent
synthetic root, an effectively `final` declaration under a `StaticFinalChain`
parent declaration, or a declaration every concrete subtype of which has a
`StaticFinalChain`. -/
inductive StaticFinalChain {k : Nat} (m : Structural.Core k)
    (declared : Fin k → Set Modifiers.Modifier) : Fin k → Prop
  | root : StaticFinalChain m declared m.family.root
  | concrete {a q : Fin k} :
      Modifiers.Effective m.family declared a .final →
      m.family.parent a = some q →
      StaticFinalChain m declared q →
      StaticFinalChain m declared a
  | abstract {c : Fin k} :
      (∀ a, m.toEffectiveCore.Ancestor a c → m.authoredAbstract a = false →
        StaticFinalChain m declared a) →
      StaticFinalChain m declared c

-- [proof->req~behavioral-k-induction~1]
/-- Any instance of a declaration with a `StaticFinalChain` that is ever live is
live at every time step `t : Nat`. -/
theorem staticFinalChain_always_live {k : Nat} {U : Type u} (m : Structural.Core k)
    (τ : Trace (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (hv : Structural.Valid m τ) (hmod : Modifiers.Holds m τ declared)
    {c : Fin k} (hchain : StaticFinalChain m declared c) :
    ∀ x, m.toEffectiveCore.Ancestor (τ.identities.directType x) c →
      (∃ t₀, x ∈ τ.live t₀) → ∀ t, x ∈ τ.live t := by
  induction hchain with
  | root =>
    rintro x hanc ⟨t₀, hxt₀⟩ t
    have hroot : x = τ.identities.root := ((hv.states t₀).root_head x).mp ⟨hxt₀, hanc⟩
    subst hroot
    exact hv.root_live t
  | @concrete a q hfin hpar_a _ ih =>
    rintro x hanc ⟨t₀, hxt₀⟩ t
    by_cases hxr : x = τ.identities.root
    · subst hxr; exact hv.root_live t
    · have hpar_ne : m.family.parent a ≠ none := by rw [hpar_a]; exact Option.some_ne_none _
      obtain ⟨p, hp⟩ := hv.identities.parent_exists x hxr
      have hp_t₀ : p ∈ τ.live t₀ := hv.parent_live t₀ x p hxt₀ hp
      have hmem_t₀ : x ∈ ReferenceObservation.heads (Structural.current m τ t₀) a p :=
        ⟨⟨hp_t₀, hxt₀, hp⟩, hanc, hpar_ne⟩
      obtain ⟨_, q', hpar_a', hpc'⟩ := (hv.states t₀).typed.1 a p x hmem_t₀
      have hqq' : q' = q := Option.some.inj (hpar_a'.symm.trans hpar_a)
      rcases hqq' with rfl
      have hp_live : ∀ j, p ∈ τ.live j := ih p hpc'.2 ⟨t₀, hp_t₀⟩
      have hstab := ((hmod a).2.1 hfin).1 p
      have h0_eq : ∀ j,
          ReferenceObservation.heads (Structural.current m τ 0) a p =
          ReferenceObservation.heads (Structural.current m τ j) a p :=
        fun j => hstab 0 j (Nat.zero_le j) (fun j' _ _ => hp_live j')
      have hmem_t : x ∈ ReferenceObservation.heads (Structural.current m τ t) a p := by
        rw [← h0_eq t, h0_eq t₀]
        exact hmem_t₀
      exact hmem_t.1.2.1
  | @abstract c _ ih =>
    rintro x hanc ⟨t₀, hxt₀⟩ t
    exact ih (τ.identities.directType x) hanc (hv.identities.concrete x) x
      Relation.ReflTransGen.refl ⟨t₀, hxt₀⟩ t

/-- Static (`final` under a `StaticFinalChain` parent) containment invariance:
for every parent `p`, every `d`-identity ever live under `p` is already live at
`t = 0` and remains live at every `t : Nat`. -/
theorem final_staticParent_everLiveUnder_eq_heads_zero {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (hv : Structural.Valid m τ) (hmod : Modifiers.Holds m τ declared)
    {d c : Fin k} (hpar : m.family.parent d = some c)
    (hfin : Modifiers.Effective m.family declared d .final)
    (hchain : StaticFinalChain m declared c) (p : U) :
    EverLiveUnder m.toEffectiveCore τ d p =
      ReferenceObservation.heads (Structural.current m τ 0) d p := by
  apply Set.Subset.antisymm _ (heads_subset_everLiveUnder m τ 0 d p)
  intro x hx
  obtain ⟨⟨⟨t₀, hxt₀⟩, hanc⟩, hp⟩ := hx
  have hp_t₀ : p ∈ τ.live t₀ := hv.parent_live t₀ x p hxt₀ hp
  have hcont_t₀ : (τ.raw m.toEffectiveCore t₀).contains d p x :=
    ⟨⟨hp_t₀, hxt₀, hp⟩, hanc, by rw [hpar]; exact Option.some_ne_none _⟩
  obtain ⟨_, c', hc', hpc'⟩ := (hv.states t₀).typed.1 d p x hcont_t₀
  have hcc' : c' = c := Option.some.inj (hc'.symm.trans hpar)
  subst hcc'
  have hp_all : ∀ t, p ∈ τ.live t :=
    staticFinalChain_always_live m τ declared hv hmod hchain p hpc'.2 ⟨t₀, hp_t₀⟩
  have hstab := ((hmod d).2.1 hfin).1 p
  have heq : ReferenceObservation.heads (Structural.current m τ 0) d p =
      ReferenceObservation.heads (Structural.current m τ t₀) d p :=
    hstab 0 t₀ (Nat.zero_le t₀) (fun j _ _ => hp_all j)
  rw [heq]
  exact hcont_t₀

/-- Theorem 1 (Static per-parent capacity bound):
if `d` is effectively `final` under a `StaticFinalChain` parent declaration `c`,
then on every valid trace with `Modifiers.Holds` and T1 `WithinScope`, any single
parent `p` can ever own at most `min (scope d) (card.high d)` distinct `d`-identities
across all `t : Nat`. Combined with Section 3's renaming/pool-restriction theorems
(`final_staticParent_pool_restriction_iff`), this yields sound slot allocation. -/
theorem final_staticParent_capacity_le {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (hv : Structural.Valid m τ) (hmod : Modifiers.Holds m τ declared)
    (hs : WithinScope m.toEffectiveCore τ scopes)
    {d c : Fin k} (hpar : m.family.parent d = some c)
    (hfin : Modifiers.Effective m.family declared d .final)
    (hchain : StaticFinalChain m declared c)
    {S hi : Nat} (hscope : scopes d = some S)
    (hhi : (m.family.multiplicity d).upper = .finite hi) (p : U) :
    (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ (Nat.min S hi : Nat) := by
  have hle_S : (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ S :=
    le_trans (Set.encard_le_encard (everLiveUnder_subset_everLive m.toEffectiveCore τ d p))
      (hs d S hscope)
  have hle_hi : (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ hi := by
    rw [final_staticParent_everLiveUnder_eq_heads_zero m τ declared hv hmod hpar hfin hchain p]
    by_cases hne : (ReferenceObservation.heads (Structural.current m τ 0) d p).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨_, c', hc', hpc'⟩ := (hv.states 0).typed.1 d p x hx
      have hcc' : c = c' := Option.some.inj (hpar.symm.trans hc')
      rcases hcc' with rfl
      have hmult := (hv.states 0).multiplicities d c hpar p hpc'
      exact inRange_encard_le_upper hmult hhi
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.encard_empty]
      exact zero_le
  by_cases hcmp : S ≤ hi
  · simpa [Nat.min_eq_left hcmp] using hle_S
  · simpa [Nat.min_eq_right (Nat.le_of_not_le hcmp)] using hle_hi

/-! ## 2. Pigeonhole per-parent capacity for mandatory / `initial`-forced children -/

-- [proof->req~behavioral-k-induction~1]
/-- Bridge 2a (mandatory lower multiplicity): every live parent `p` of declared
parent type `c` at time `t` has at least `(m.family.multiplicity d).lower` live
`d`-children at time `t`. -/
theorem heads_encard_ge_lower {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (hv : Structural.Valid m τ)
    {d c : Fin k} (hpar : m.family.parent d = some c) {t : Nat} {p : U}
    (hp : p ∈ (τ.raw m.toEffectiveCore t).head c) :
    ((m.family.multiplicity d).lower : ENat) ≤
      (ReferenceObservation.heads (Structural.current m τ t) d p).encard :=
  inRange_lower_le_encard ((hv.states t).multiplicities d c hpar p hp)

/-- Bridge 2b (`initial` modifier): every live parent `p` of declared parent type `c`
at `t = 0` has at least `1` live `d`-child at `t = 0` when `d` is effectively `initial`. -/
theorem heads_encard_ge_one_of_initial {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (hmod : Modifiers.Holds m τ declared)
    {d c : Fin k} (hpar : m.family.parent d = some c)
    (hinit : Modifiers.Effective m.family declared d .initial) {p : U}
    (hp : p ∈ (τ.raw m.toEffectiveCore 0).head c) :
    (1 : ENat) ≤ (ReferenceObservation.heads (Structural.current m τ 0) d p).encard := by
  have hne : (ReferenceObservation.heads (Structural.current m τ 0) d p).Nonempty :=
    (hmod d).1 hinit 0 p ⟨c, hpar, hp⟩ ((τ.starts_zero p).mpr hp.1)
  obtain ⟨x, hx⟩ := hne
  calc (1 : ENat) = ({x} : Set U).encard := by simp
    _ ≤ (ReferenceObservation.heads (Structural.current m τ 0) d p).encard :=
      Set.encard_le_encard (Set.singleton_subset_iff.mpr hx)

/-- General initial-parent constructor: if `o` is a live owner of type `g` at `t = 0`
and declaration `c` under `g` has lower multiplicity `≥ M`, then there exists a finite
set `P₀` of `M` distinct `c`-instances live at `t = 0`. -/
theorem exists_initial_parents_of_lower {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (hv : Structural.Valid m τ)
    {c g : Fin k} (hpar : m.family.parent c = some g)
    {o : U} (ho : o ∈ (τ.raw m.toEffectiveCore 0).head g)
    {M : Nat} (hM : M ≤ (m.family.multiplicity c).lower) :
    ∃ P₀ : Finset U, P₀.card = M ∧ ∀ p ∈ P₀, p ∈ (τ.raw m.toEffectiveCore 0).head c := by
  classical
  obtain ⟨⟨emb⟩, _⟩ := (hv.states 0).multiplicities c g hpar o ho
  let f : Fin M → U := fun i => (emb (Fin.castLE hM i)).val
  have hf_inj : Function.Injective f := fun i j hij =>
    Fin.castLE_injective hM (emb.injective (Subtype.ext hij))
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact ((hv.states 0).typed.1 c o (emb (Fin.castLE hM i)).val (emb (Fin.castLE hM i)).property).1

/-- Top-level specialization of `exists_initial_parents_of_lower`: any top-level
declaration `c` (`parent c = some root`) with lower multiplicity `≥ M` yields `M`
distinct live `c`-instances at `t = 0`. -/
theorem exists_initial_parents_of_root_lower {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (hv : Structural.Valid m τ)
    {c : Fin k} (hpar : m.family.parent c = some m.family.root)
    {M : Nat} (hM : M ≤ (m.family.multiplicity c).lower) :
    ∃ P₀ : Finset U, P₀.card = M ∧ ∀ p ∈ P₀, p ∈ (τ.raw m.toEffectiveCore 0).head c :=
  exists_initial_parents_of_lower m τ hv hpar (((hv.states 0).root_head _).mpr rfl) hM

/-- `StaticFinalChain` owner specialization of `exists_initial_parents_of_lower`:
any ever-live owner `o` of a `StaticFinalChain` declaration `g` is live at `t = 0`,
so a child declaration `c` under `g` with lower multiplicity `≥ M` yields `M` distinct
live `c`-instances at `t = 0`. -/
theorem exists_initial_parents_of_staticFinalChain_lower {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (declared : Fin k → Set Modifiers.Modifier)
    (hv : Structural.Valid m τ) (hmod : Modifiers.Holds m τ declared)
    {c g : Fin k} (hpar : m.family.parent c = some g)
    (hchain : StaticFinalChain m declared g)
    {o : U} (ho_anc : m.toEffectiveCore.Ancestor (τ.identities.directType o) g)
    (ho_live : ∃ t₀, o ∈ τ.live t₀)
    {M : Nat} (hM : M ≤ (m.family.multiplicity c).lower) :
    ∃ P₀ : Finset U, P₀.card = M ∧ ∀ p ∈ P₀, p ∈ (τ.raw m.toEffectiveCore 0).head c :=
  exists_initial_parents_of_lower m τ hv hpar
    ⟨staticFinalChain_always_live m τ declared hv hmod hchain o ho_anc ho_live 0, ho_anc⟩ hM

/-- Inductive multi-level initial-parent constructor: given `Q₀` live `g`-owners at
`t = 0` and a child declaration `c` under `g` with lower multiplicity `≥ L`, T1
fixed-parent disjointness yields `Q₀.card * L` distinct live `c`-instances at `t = 0`. -/
theorem exists_initial_parents_of_parent_set {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (hv : Structural.Valid m τ)
    {c g : Fin k} (hpar : m.family.parent c = some g)
    (Q₀ : Finset U) (hQ : ∀ q ∈ Q₀, q ∈ (τ.raw m.toEffectiveCore 0).head g)
    {L : Nat} (hL : L ≤ (m.family.multiplicity c).lower) :
    ∃ P₀ : Finset U, P₀.card = Q₀.card * L ∧ ∀ p ∈ P₀, p ∈ (τ.raw m.toEffectiveCore 0).head c := by
  classical
  have hex : ∀ q : Q₀, ∃ S : Finset U, S.card = L ∧
      ∀ p ∈ S, (τ.raw m.toEffectiveCore 0).contains c q.val p := by
    intro q
    obtain ⟨⟨emb⟩, _⟩ := (hv.states 0).multiplicities c g hpar q.val (hQ q.val q.property)
    let f : Fin L → U := fun i => (emb (Fin.castLE hL i)).val
    have hf_inj : Function.Injective f := fun i j hij =>
      Fin.castLE_injective hL (emb.injective (Subtype.ext hij))
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact (emb (Fin.castLE hL i)).property
  let F : U → Finset U := fun q => if hq : q ∈ Q₀ then Classical.choose (hex ⟨q, hq⟩) else ∅
  have hF_card : ∀ q ∈ Q₀, (F q).card = L := fun q hq => by
    simp only [F, dite_eq_left_of_eq_true (eq_true hq)]
    exact (Classical.choose_spec (hex ⟨q, hq⟩)).1
  have hF_cont : ∀ q ∈ Q₀, ∀ p ∈ F q, (τ.raw m.toEffectiveCore 0).contains c q p := fun q hq => by
    simp only [F, dite_eq_left_of_eq_true (eq_true hq)]
    exact (Classical.choose_spec (hex ⟨q, hq⟩)).2
  have hdisj : Set.PairwiseDisjoint (Q₀ : Set U) F := by
    intro q₁ hq₁ q₂ hq₂ hne
    change Disjoint (F q₁) (F q₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hc₁ := hF_cont q₁ hq₁ p hp₁
    have hc₂ := hF_cont q₂ hq₂ p hp₂
    exact hne (Option.some.inj (hc₁.1.2.2.symm.trans hc₂.1.2.2))
  refine ⟨Q₀.biUnion F, ?_, ?_⟩
  · rw [Finset.card_biUnion hdisj]
    calc ∑ q ∈ Q₀, (F q).card = ∑ _q ∈ Q₀, L := Finset.sum_congr rfl hF_card
      _ = Q₀.card * L := by simp
  · intro p hp
    obtain ⟨q, hq, hpF⟩ := Finset.mem_biUnion.mp hp
    exact ((hv.states 0).typed.1 c q p (hF_cont q hq p hpF)).1

private theorem encard_biUnion_pairwiseDisjoint {U : Type u} (R : Finset U) (F : U → Set U)
    (hdisj : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → Disjoint (F a) (F b)) :
    (⋃ q ∈ (R : Set U), F q).encard = ∑ q ∈ R, (F q).encard := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_s : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (F x) (F y) :=
      fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    have hdisj_a : Disjoint (F a) (⋃ q ∈ (s : Set U), F q) := by
      rw [Set.disjoint_iUnion₂_right]
      intro q hq
      exact hdisj a (Finset.mem_insert_self a s) q (Finset.mem_insert_of_mem hq)
        (fun heq => ha (heq ▸ hq))
    rw [Finset.coe_insert, Set.biUnion_insert, Set.encard_union_eq hdisj_a,
      ih hdisj_s, Finset.sum_insert ha]

private theorem pigeonhole_sum_bound {k : Nat} {U : Type u}
    (m : EffectiveCore k) (τ : Trace (Fin k) U) (scopes : Fin k → Option Nat)
    (hs : WithinScope m τ scopes) {d : Fin k} {S l : Nat}
    (hscope : scopes d = some S) (R : Finset U) (p : U) (hpR : p ∉ R)
    (hlower : ∀ q ∈ R, (l : ENat) ≤ (EverLiveUnder m τ d q).encard) :
    (EverLiveUnder m τ d p).encard + ((R.card * l : Nat) : ENat) ≤ S := by
  have hdisj_R : ∀ a ∈ R, ∀ b ∈ R, a ≠ b →
      Disjoint (EverLiveUnder m τ d a) (EverLiveUnder m τ d b) :=
    fun a _ b _ hab => everLiveUnder_disjoint m τ d hab
  have hdisj_p : Disjoint (EverLiveUnder m τ d p) (⋃ q ∈ (R : Set U), EverLiveUnder m τ d q) := by
    rw [Set.disjoint_iUnion₂_right]
    intro q hq
    exact everLiveUnder_disjoint m τ d (fun heq => hpR (heq ▸ hq))
  have hsub : EverLiveUnder m τ d p ∪ (⋃ q ∈ (R : Set U), EverLiveUnder m τ d q) ⊆
      EverLive m τ d := by
    refine Set.union_subset (everLiveUnder_subset_everLive m τ d p) ?_
    exact Set.iUnion₂_subset (fun q _ => everLiveUnder_subset_everLive m τ d q)
  have hsum : ((R.card * l : Nat) : ENat) ≤ ∑ q ∈ R, (EverLiveUnder m τ d q).encard := by
    calc ((R.card * l : Nat) : ENat)
        = (R.card : ENat) * (l : ENat) := by rw [Nat.cast_mul]
      _ = ∑ _q ∈ R, (l : ENat) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ R, (EverLiveUnder m τ d q).encard := Finset.sum_le_sum hlower
  calc (EverLiveUnder m τ d p).encard + ((R.card * l : Nat) : ENat)
      ≤ (EverLiveUnder m τ d p).encard + ∑ q ∈ R, (EverLiveUnder m τ d q).encard :=
        add_le_add le_rfl hsum
    _ = (EverLiveUnder m τ d p).encard + (⋃ q ∈ (R : Set U), EverLiveUnder m τ d q).encard := by
        rw [encard_biUnion_pairwiseDisjoint R (EverLiveUnder m τ d) hdisj_R]
    _ = (EverLiveUnder m τ d p ∪ (⋃ q ∈ (R : Set U), EverLiveUnder m τ d q)).encard :=
        (Set.encard_union_eq hdisj_p).symm
    _ ≤ (EverLive m τ d).encard := Set.encard_le_encard hsub
    _ ≤ S := hs d S hscope

private theorem enat_le_sub_of_add_le {a : ENat} {b c : Nat}
    (hbc : b ≤ c) (h : a + (b : ENat) ≤ (c : ENat)) : a ≤ ((c - b : Nat) : ENat) := by
  cases a with
  | top =>
    simp at h
  | coe n =>
    have hnat : n + b ≤ c := by
      have : ((n + b : Nat) : ENat) ≤ (c : ENat) := by simpa [Nat.cast_add] using h
      exact Nat.cast_le.mp this
    exact Nat.cast_le.mpr (by omega)

/-- Theorem 2 (Pigeonhole per-parent capacity bound):
if a finite set `P₀` of `M = P₀.card` distinct parents each own at least `l` live
`d`-children at `t = 0` (established e.g. via `heads_encard_ge_lower` or
`heads_encard_ge_one_of_initial`), and `scopes d = some S`, then under T1 fixed-parent
semantics every parent `p` can ever own at most `S - (P₀.card - 1) * l` distinct
`d`-identities across all `t : Nat`. (Note that `(P₀.card - 1) * l ≤ S` is derived
automatically from `WithinScope`.) Combined with Section 3's renaming/pool-restriction
theorems (`pigeonhole_pool_restriction_iff`), this yields sound slot allocation. -/
theorem pigeonhole_capacity_le {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (scopes : Fin k → Option Nat)
    (hs : WithinScope m.toEffectiveCore τ scopes)
    {d : Fin k} {S l : Nat} (hscope : scopes d = some S)
    (P₀ : Finset U)
    (hinit : ∀ q ∈ P₀, (l : ENat) ≤ (ReferenceObservation.heads (Structural.current m τ 0) d q).encard)
    (p : U) :
    (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ ((S - (P₀.card - 1) * l : Nat) : ENat) := by
  classical
  let R := P₀.erase p
  have hpR : p ∉ R := Finset.notMem_erase p P₀
  have hR_lower : ∀ q ∈ R, (l : ENat) ≤ (EverLiveUnder m.toEffectiveCore τ d q).encard := fun q hq =>
    le_trans (hinit q (Finset.mem_of_mem_erase hq))
      (Set.encard_le_encard (heads_subset_everLiveUnder m τ 0 d q))
  have hsum := pigeonhole_sum_bound m.toEffectiveCore τ scopes hs hscope R p hpR hR_lower
  have hcard : P₀.card - 1 ≤ R.card := by
    dsimp only [R]
    by_cases hpP : p ∈ P₀
    · rw [Finset.card_erase_of_mem hpP]
    · rw [Finset.erase_eq_of_notMem hpP]; omega
  have hmul : (P₀.card - 1) * l ≤ R.card * l := Nat.mul_le_mul_right l hcard
  have hbound : (EverLiveUnder m.toEffectiveCore τ d p).encard + (((P₀.card - 1) * l : Nat) : ENat) ≤ S :=
    le_trans (add_le_add le_rfl (Nat.cast_le.mpr hmul)) hsum
  have hleS : (P₀.card - 1) * l ≤ S :=
    Nat.cast_le.mp (le_trans (le_add_of_nonneg_left zero_le) hbound)
  exact enat_le_sub_of_add_le hleS hbound

/-- Sharper pigeonhole bound for parents `p ∉ P₀`: all `M` parents in `P₀` are
distinct from `p`, leaving at most `S - P₀.card * l` identities for `p`. -/
theorem pigeonhole_capacity_outside_le {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (scopes : Fin k → Option Nat)
    (hs : WithinScope m.toEffectiveCore τ scopes)
    {d : Fin k} {S l : Nat} (hscope : scopes d = some S)
    (P₀ : Finset U)
    (hinit : ∀ q ∈ P₀, (l : ENat) ≤ (ReferenceObservation.heads (Structural.current m τ 0) d q).encard)
    {p : U} (hp : p ∉ P₀) :
    (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ ((S - P₀.card * l : Nat) : ENat) := by
  have hlower : ∀ q ∈ P₀, (l : ENat) ≤ (EverLiveUnder m.toEffectiveCore τ d q).encard := fun q hq =>
    le_trans (hinit q hq) (Set.encard_le_encard (heads_subset_everLiveUnder m τ 0 d q))
  have hsum := pigeonhole_sum_bound m.toEffectiveCore τ scopes hs hscope P₀ p hp hlower
  have hMl : P₀.card * l ≤ S :=
    Nat.cast_le.mp (le_trans (le_add_of_nonneg_left zero_le) hsum)
  exact enat_le_sub_of_add_le hMl hsum

/-- Exact-saturation corollary (`S = P₀.card`, `l = 1`):
1. Every `p ∈ P₀` has per-parent capacity at most `1` and can never birth a second
   `d`-identity (`EverLiveUnder d p = heads 0 d p`).
2. Every `p ∉ P₀` can never own any `d`-identity (`EverLiveUnder d p = ∅`).
3. If `d` is mandatory (`card.low d ≥ 1`) under declared parent `c`, then for every
   `p ∈ P₀` of type `c`, containment is statically fixed at every live step
   (`p ∈ τ.live t → heads t d p = heads 0 d p`, matching Alloy non-`var`). -/
theorem pigeonhole_saturated_fixed {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (scopes : Fin k → Option Nat)
    (hv : Structural.Valid m τ) (hs : WithinScope m.toEffectiveCore τ scopes)
    {d : Fin k} (P₀ : Finset U) (hscope : scopes d = some P₀.card)
    (hinit : ∀ q ∈ P₀, (1 : ENat) ≤ (ReferenceObservation.heads (Structural.current m τ 0) d q).encard) :
    (∀ p ∈ P₀, EverLiveUnder m.toEffectiveCore τ d p =
      ReferenceObservation.heads (Structural.current m τ 0) d p ∧
      (EverLiveUnder m.toEffectiveCore τ d p).encard = 1) ∧
    (∀ p ∉ P₀, EverLiveUnder m.toEffectiveCore τ d p = ∅) ∧
    (∀ c, m.family.parent d = some c → 1 ≤ (m.family.multiplicity d).lower →
      ∀ p ∈ P₀, m.toEffectiveCore.Ancestor (τ.identities.directType p) c →
        ∀ t, p ∈ τ.live t →
          ReferenceObservation.heads (Structural.current m τ t) d p =
          ReferenceObservation.heads (Structural.current m τ 0) d p) := by
  have hin : ∀ p ∈ P₀,
      EverLiveUnder m.toEffectiveCore τ d p =
        ReferenceObservation.heads (Structural.current m τ 0) d p ∧
      (EverLiveUnder m.toEffectiveCore τ d p).encard = 1 := by
    intro p hpP
    have hpos : 1 ≤ P₀.card := Finset.card_pos.mpr ⟨p, hpP⟩
    have hcap1 : (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ 1 := by
      have h := pigeonhole_capacity_le m τ scopes hs hscope P₀ hinit p
      have hsub : P₀.card - (P₀.card - 1) * 1 = 1 := by omega
      rw [hsub] at h
      simpa using h
    have hsub := heads_subset_everLiveUnder m τ 0 d p
    have hge1 : (1 : ENat) ≤ (ReferenceObservation.heads (Structural.current m τ 0) d p).encard :=
      hinit p hpP
    have hever_ge1 : (1 : ENat) ≤ (EverLiveUnder m.toEffectiveCore τ d p).encard :=
      le_trans hge1 (Set.encard_le_encard hsub)
    have hever_eq1 : (EverLiveUnder m.toEffectiveCore τ d p).encard = 1 :=
      le_antisymm hcap1 hever_ge1
    have hss : (EverLiveUnder m.toEffectiveCore τ d p).Subsingleton :=
      Set.encard_le_one_iff_subsingleton.mp hcap1
    have hne : (ReferenceObservation.heads (Structural.current m τ 0) d p).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.encard_empty] at hge1
      exact absurd hge1 (by decide)
    obtain ⟨x₀, hx₀⟩ := hne
    have heq : EverLiveUnder m.toEffectiveCore τ d p =
        ReferenceObservation.heads (Structural.current m τ 0) d p := by
      apply Set.Subset.antisymm _ hsub
      intro x hx
      have hxx₀ : x = x₀ := hss hx (hsub hx₀)
      exact hxx₀ ▸ hx₀
    exact ⟨heq, hever_eq1⟩
  refine ⟨hin, ?_, ?_⟩
  · intro p hp
    have hle0 : (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ 0 := by
      have h := pigeonhole_capacity_outside_le m τ scopes hs hscope P₀ hinit hp
      simpa using h
    exact Set.encard_eq_zero.mp (le_antisymm hle0 zero_le)
  · intro c hpar hlow p hpP hanc t hpt
    obtain ⟨heq0, hcard1⟩ := hin p hpP
    have hss : (EverLiveUnder m.toEffectiveCore τ d p).Subsingleton :=
      Set.encard_le_one_iff_subsingleton.mp (le_of_eq hcard1)
    have hsub_t : ReferenceObservation.heads (Structural.current m τ t) d p ⊆
        EverLiveUnder m.toEffectiveCore τ d p := heads_subset_everLiveUnder m τ t d p
    have hge1_t : (1 : ENat) ≤ (ReferenceObservation.heads (Structural.current m τ t) d p).encard :=
      le_trans (Nat.cast_le.mpr hlow) (heads_encard_ge_lower m τ hv hpar ⟨hpt, hanc⟩)
    have hne_t : (ReferenceObservation.heads (Structural.current m τ t) d p).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.encard_empty] at hge1_t
      exact absurd hge1_t (by decide)
    obtain ⟨xt, hxt⟩ := hne_t
    rw [← heq0]
    apply Set.Subset.antisymm hsub_t
    intro x hx
    have hxxt : x = xt := hss hx (hsub_t hxt)
    exact hxxt ▸ hxt

/-- Direct Theorem 2 wrapper combining initial-parent construction (`card.low c ≥ M`
under a live `g`-owner at `t = 0`) with mandatory child lower multiplicity `card.low d ≥ l`. -/
theorem pigeonhole_capacity_le_of_lower_parents {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (scopes : Fin k → Option Nat)
    (hv : Structural.Valid m τ) (hs : WithinScope m.toEffectiveCore τ scopes)
    {d c g : Fin k} (hpar_d : m.family.parent d = some c)
    (hpar_c : m.family.parent c = some g)
    {o : U} (ho : o ∈ (τ.raw m.toEffectiveCore 0).head g)
    {M S l : Nat} (hM : M ≤ (m.family.multiplicity c).lower)
    (hl : l ≤ (m.family.multiplicity d).lower)
    (hscope : scopes d = some S) (p : U) :
    (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ ((S - (M - 1) * l : Nat) : ENat) := by
  obtain ⟨P₀, hcard, hP₀⟩ := exists_initial_parents_of_lower m τ hv hpar_c ho hM
  have hinit : ∀ q ∈ P₀, (l : ENat) ≤
      (ReferenceObservation.heads (Structural.current m τ 0) d q).encard :=
    fun q hq => le_trans (Nat.cast_le.mpr hl) (heads_encard_ge_lower m τ hv hpar_d (hP₀ q hq))
  have hbound := pigeonhole_capacity_le m τ scopes hs hscope P₀ hinit p
  rwa [hcard] at hbound

/-- Direct Theorem 2 wrapper combining initial-parent construction (`card.low c ≥ M`
under a live `g`-owner at `t = 0`) with an `initial` child declaration `d`. -/
theorem pigeonhole_capacity_le_of_initial_parents {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U)
    (declared : Fin k → Set Modifiers.Modifier) (scopes : Fin k → Option Nat)
    (hv : Structural.Valid m τ) (hmod : Modifiers.Holds m τ declared)
    (hs : WithinScope m.toEffectiveCore τ scopes)
    {d c g : Fin k} (hpar_d : m.family.parent d = some c)
    (hpar_c : m.family.parent c = some g)
    {o : U} (ho : o ∈ (τ.raw m.toEffectiveCore 0).head g)
    {M S : Nat} (hM : M ≤ (m.family.multiplicity c).lower)
    (hinit_mod : Modifiers.Effective m.family declared d .initial)
    (hscope : scopes d = some S) (p : U) :
    (EverLiveUnder m.toEffectiveCore τ d p).encard ≤ ((S - (M - 1) : Nat) : ENat) := by
  obtain ⟨P₀, hcard, hP₀⟩ := exists_initial_parents_of_lower m τ hv hpar_c ho hM
  have hinit : ∀ q ∈ P₀, (1 : ENat) ≤
      (ReferenceObservation.heads (Structural.current m τ 0) d q).encard :=
    fun q hq => heads_encard_ge_one_of_initial m τ declared hmod hpar_d hinit_mod (hP₀ q hq)
  have hbound := pigeonhole_capacity_le m τ scopes hs hscope P₀ hinit p
  rw [hcard, Nat.mul_one] at hbound
  exact hbound

/-- Direct exact-saturation wrapper combining `exists_initial_parents_of_lower`,
`heads_encard_ge_lower`, and `pigeonhole_saturated_fixed`. -/
theorem pigeonhole_saturated_fixed_of_lower_parents {k : Nat} {U : Type u}
    (m : Structural.Core k) (τ : Trace (Fin k) U) (scopes : Fin k → Option Nat)
    (hv : Structural.Valid m τ) (hs : WithinScope m.toEffectiveCore τ scopes)
    {d c g : Fin k} (hpar_d : m.family.parent d = some c)
    (hpar_c : m.family.parent c = some g)
    {o : U} (ho : o ∈ (τ.raw m.toEffectiveCore 0).head g)
    {M : Nat} (hM : M ≤ (m.family.multiplicity c).lower)
    (hlow_d : 1 ≤ (m.family.multiplicity d).lower)
    (hscope : scopes d = some M) :
    ∃ P₀ : Finset U, P₀.card = M ∧
      (∀ p ∈ P₀, EverLiveUnder m.toEffectiveCore τ d p =
        ReferenceObservation.heads (Structural.current m τ 0) d p ∧
        (EverLiveUnder m.toEffectiveCore τ d p).encard = 1 ∧
        ∀ t, p ∈ τ.live t →
          ReferenceObservation.heads (Structural.current m τ t) d p =
          ReferenceObservation.heads (Structural.current m τ 0) d p) ∧
      (∀ p ∉ P₀, EverLiveUnder m.toEffectiveCore τ d p = ∅) := by
  obtain ⟨P₀, hcard, hP₀⟩ := exists_initial_parents_of_lower m τ hv hpar_c ho hM
  have hinit : ∀ q ∈ P₀, (1 : ENat) ≤
      (ReferenceObservation.heads (Structural.current m τ 0) d q).encard :=
    fun q hq => le_trans (Nat.cast_le.mpr hlow_d) (heads_encard_ge_lower m τ hv hpar_d (hP₀ q hq))
  have hscope' : scopes d = some P₀.card := by rw [hcard, hscope]
  obtain ⟨hin, hout, hfix⟩ := pigeonhole_saturated_fixed m τ scopes hv hs P₀ hscope' hinit
  refine ⟨P₀, hcard, fun p hpP => ?_, hout⟩
  obtain ⟨heq, h1⟩ := hin p hpP
  exact ⟨heq, h1, hfix c hpar_d hlow_d p hpP (hP₀ p hpP).2⟩

end Clafer.Behavioral.CapacityBounds
