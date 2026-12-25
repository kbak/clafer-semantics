module

public import Clafer.Behavioral.PartialObservation

/-!
# Strict-definedness quantifier dead-pair pruning and symmetric-pair folding

Formalizes the semantic preconditions and soundness boundaries for two solver
and compiler quantifier optimizations under Clafer's D3 strict partial semantics
(`PartialObservation.lean`) and signed temporal denotation (`Denotation.lean`):

1. **Dead-branch short-circuiting and dead-pair pruning** (`implies`, `and`, `or`,
   and quantified bodies): under strict D3 `Formula.Defined`, short-circuiting
   `a => b` to `truth` (or `a && b` to `!truth`) when `a` is statically false,
   or `a || b` to `truth` when `a` is statically true, preserves
   `Formula.Satisfies` across both source signs **if and only if** `b.Defined`
   holds on the skipped branch/pair. Without `b.Defined`, short-circuiting turns
   an undefined formula into a satisfied one.
2. **Static singleton and disjoint-bound inequality soundness**: if `lhs ⊆ A`,
   `rhs ⊆ B`, `Disjoint A B` (in particular distinct static singletons
   `lhs ⊆ {x}`, `rhs ⊆ {y}` with `x ≠ y`), then `lhs = rhs` holds **if and only
   if** both `lhs = ∅` and `rhs = ∅`. Static inequality `lhs ≠ rhs` therefore
   requires at least one side to be non-empty; two optional empty singletons
   satisfy `∅ = ∅` even when their static target constants differ.
3. **Symmetric-pair folding** (`all`, `some`, `no`; `disj` and non-`disj`):
   folding `i ≠ j` to `i < j` (for `disj`) or all pairs to `i ≤ j` (for
   non-`disj`) preserves `Formula.Satisfies` in both source signs when the body
   is BOTH truth-symmetric (in both signs) AND definedness-symmetric.
4. **Three concrete soundness boundaries**:
   - `one` / `lone` counting quantifiers fail under pair folding (for any
     symmetric predicate, ordered distinct pairs occur in twin pairs, so
     `one disj u; v | P u v` is universally false and `lone` collapses to `no`,
     whereas folded `i < j` can be true on a 2-element domain).
   - Truth-symmetric yet definedness-asymmetric bodies fail under pair folding
     by dropping the undefined reversed pair `(b, a)`.
   - Non-associative commutative operations (witnessed by 1-decimal-digit
     half-up rounded multiplication `roundMul10 x y = (x * y + 5) / 10` on
     `4, 6, 7`) violate 3-way swap symmetry `(u ⊗ c) ⊗ v ≠ (v ⊗ c) ⊗ u`,
     breaking syntactic AC folding of `(u ++ c) ++ v`.
-/

@[expose] public section
namespace Clafer.Behavioral
universe u

namespace QuantifierPruning
open Formula

/-! ## Section 1: D3 strict-definedness dead-branch short-circuiting -/

section DeadBranchShortCircuit
variable {A D : Nat → Type} {C : Type} {U : Type u} {n : Nat}

-- [proof->req~behavioral-reference-atoms~1]
theorem implies_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    (a b : Formula A D n) (ρ : Environment U n) (t : Nat) :
    (a.implies b).Defined τ O ρ t ↔ a.Defined τ O ρ t ∧ b.Defined τ O ρ t :=
  Iff.rfl

-- [proof->req~behavioral-reference-atoms~1]
theorem and_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    (a b : Formula A D n) (ρ : Environment U n) (t : Nat) :
    (a.and b).Defined τ O ρ t ↔ a.Defined τ O ρ t ∧ b.Defined τ O ρ t :=
  Iff.rfl

-- [proof->req~behavioral-reference-atoms~1]
theorem or_defined_iff (τ : Trace C U) (O : PartialObservation A D U)
    (a b : Formula A D n) (ρ : Environment U n) (t : Nat) :
    (a.or b).Defined τ O ρ t ↔ a.Defined τ O ρ t ∧ b.Defined τ O ρ t :=
  Iff.rfl

-- [proof->req~behavioral-formula-denotation~1]
/-- Total signed denotation of `a => b` short-circuits to `truth` in both
source signs whenever `a` is false in positive polarity and true in negative
polarity. -/
theorem implies_shortCircuit_denote (τ : Trace C U) (O : Observation A D U)
    (a b : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat)
    (hpos : ¬ a.denote τ O true ρ t) (hneg : a.denote τ O false ρ t) :
    (a.implies b).denote τ O s ρ t ↔ Formula.truth.denote τ O s ρ t := by
  cases s with
  | true => simp [denote, polarity, hneg]
  | false => simp [denote, polarity, hpos]

-- [proof->req~behavioral-formula-denotation~1]
/-- Total signed denotation of `a => b` short-circuits to `truth` in both signs
whenever `b` is true in positive polarity and false in negative polarity. -/
theorem implies_true_conseq_shortCircuit_denote (τ : Trace C U) (O : Observation A D U)
    (a b : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat)
    (hpos : b.denote τ O true ρ t) (hneg : ¬ b.denote τ O false ρ t) :
    (a.implies b).denote τ O s ρ t ↔ Formula.truth.denote τ O s ρ t := by
  cases s with
  | true => simp [denote, polarity, hpos]
  | false => simp [denote, polarity, hneg]

-- [proof->req~behavioral-formula-denotation~1]
/-- Total signed denotation of `a && b` short-circuits to `!truth` in both
source signs whenever `a` is false in positive polarity and true in negative
polarity. -/
theorem and_shortCircuit_denote (τ : Trace C U) (O : Observation A D U)
    (a b : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat)
    (hpos : ¬ a.denote τ O true ρ t) (hneg : a.denote τ O false ρ t) :
    (a.and b).denote τ O s ρ t ↔ Formula.truth.not.denote τ O s ρ t := by
  cases s with
  | true => simp [denote, polarity, hpos]
  | false => simp [denote, polarity, hneg]

-- [proof->req~behavioral-formula-denotation~1]
theorem and_right_shortCircuit_denote (τ : Trace C U) (O : Observation A D U)
    (a b : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat)
    (hpos : ¬ b.denote τ O true ρ t) (hneg : b.denote τ O false ρ t) :
    (a.and b).denote τ O s ρ t ↔ Formula.truth.not.denote τ O s ρ t := by
  cases s with
  | true => simp [denote, polarity, hpos]
  | false => simp [denote, polarity, hneg]

-- [proof->req~behavioral-formula-denotation~1]
/-- Total signed denotation of `a || b` short-circuits to `truth` in both
source signs whenever `a` is true in positive polarity and false in negative
polarity. -/
theorem or_shortCircuit_denote (τ : Trace C U) (O : Observation A D U)
    (a b : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat)
    (hpos : a.denote τ O true ρ t) (hneg : ¬ a.denote τ O false ρ t) :
    (a.or b).denote τ O s ρ t ↔ Formula.truth.denote τ O s ρ t := by
  cases s with
  | true => simp [denote, polarity, hpos]
  | false => simp [denote, polarity, hneg]

-- [proof->req~behavioral-formula-denotation~1]
theorem or_right_shortCircuit_denote (τ : Trace C U) (O : Observation A D U)
    (a b : Formula A D n) (s : Bool) (ρ : Environment U n) (t : Nat)
    (hpos : b.denote τ O true ρ t) (hneg : ¬ b.denote τ O false ρ t) :
    (a.or b).denote τ O s ρ t ↔ Formula.truth.denote τ O s ρ t := by
  cases s with
  | true => simp [denote, polarity, hpos]
  | false => simp [denote, polarity, hneg]

-- [proof->req~behavioral-reference-atoms~1]
/-- Exact D3 strictness law for dead-antecedent implication short-circuiting:
when `a` is defined and false, `(a => b).Satisfies true` agrees with
`truth.Satisfies true` **if and only if** `b.Defined` holds. -/
theorem implies_shortCircuit_satisfies_true_iff_defined (τ : Trace C U)
    (O : PartialObservation A D U) (a b : Formula A D n) (ρ : Environment U n) (t : Nat)
    (hadef : a.Defined τ O ρ t)
    (hpos : ¬ a.denote τ O.canonical true ρ t) (hneg : a.denote τ O.canonical false ρ t) :
    ((a.implies b).Satisfies τ O true ρ t ↔ Formula.truth.Satisfies τ O true ρ t) ↔
      b.Defined τ O ρ t := by
  have hden := implies_shortCircuit_denote τ O.canonical a b true ρ t hpos hneg
  simp only [Satisfies, Defined, hadef, true_and]
  rw [hden]
  simp [denote, polarity]

-- [proof->req~behavioral-reference-atoms~1]
/-- Both-sign exact D3 characterization for dead-antecedent `implies`:
short-circuiting `a => b` to `truth` preserves `Satisfies` in BOTH source signs
**if and only if** `b.Defined` holds. -/
theorem implies_shortCircuit_satisfies_iff_defined (τ : Trace C U)
    (O : PartialObservation A D U) (a b : Formula A D n) (ρ : Environment U n) (t : Nat)
    (hadef : a.Defined τ O ρ t)
    (hpos : ¬ a.denote τ O.canonical true ρ t) (hneg : a.denote τ O.canonical false ρ t) :
    (∀ s : Bool, (a.implies b).Satisfies τ O s ρ t ↔ Formula.truth.Satisfies τ O s ρ t) ↔
      b.Defined τ O ρ t := by
  constructor
  · intro h
    exact (implies_shortCircuit_satisfies_true_iff_defined τ O a b ρ t hadef hpos hneg).mp (h true)
  · intro hbdef s
    have hden := implies_shortCircuit_denote τ O.canonical a b s ρ t hpos hneg
    simp only [Satisfies, Defined, hadef, hbdef, and_self, true_and, hden]

-- [proof->req~behavioral-reference-atoms~1]
theorem implies_shortCircuit_satisfies (τ : Trace C U)
    (O : PartialObservation A D U) (a b : Formula A D n) (s : Bool)
    (ρ : Environment U n) (t : Nat)
    (hadef : a.Defined τ O ρ t)
    (hpos : ¬ a.denote τ O.canonical true ρ t) (hneg : a.denote τ O.canonical false ρ t)
    (hbdef : b.Defined τ O ρ t) :
    (a.implies b).Satisfies τ O s ρ t ↔ Formula.truth.Satisfies τ O s ρ t :=
  (implies_shortCircuit_satisfies_iff_defined τ O a b ρ t hadef hpos hneg).mpr hbdef s

-- [proof->req~behavioral-reference-atoms~1]
/-- Both-sign exact D3 characterization for true-consequent `implies`:
short-circuiting `a => b` to `truth` when `b` is statically true preserves
`Satisfies` in both signs **if and only if** `a.Defined` holds. -/
theorem implies_true_conseq_shortCircuit_satisfies_iff_defined (τ : Trace C U)
    (O : PartialObservation A D U) (a b : Formula A D n) (ρ : Environment U n) (t : Nat)
    (hbdef : b.Defined τ O ρ t)
    (hpos : b.denote τ O.canonical true ρ t) (hneg : ¬ b.denote τ O.canonical false ρ t) :
    (∀ s : Bool, (a.implies b).Satisfies τ O s ρ t ↔ Formula.truth.Satisfies τ O s ρ t) ↔
      a.Defined τ O ρ t := by
  constructor
  · intro h
    have ht := (h true).mpr ⟨trivial, trivial⟩
    exact ht.1.1
  · intro hadef s
    have hden := implies_true_conseq_shortCircuit_denote τ O.canonical a b s ρ t hpos hneg
    simp only [Satisfies, Defined, hadef, hbdef, and_self, true_and, hden]

-- [proof->req~behavioral-reference-atoms~1]
/-- Exact D3 strictness law for dead-LHS conjunction short-circuiting:
when `a` is defined and false, `(a && b).Satisfies false` agrees with
`(!truth).Satisfies false` **if and only if** `b.Defined` holds. Notice that
the failure surfaces in the **negative** source polarity (`s = false`). -/
theorem and_shortCircuit_satisfies_false_iff_defined (τ : Trace C U)
    (O : PartialObservation A D U) (a b : Formula A D n) (ρ : Environment U n) (t : Nat)
    (hadef : a.Defined τ O ρ t)
    (hpos : ¬ a.denote τ O.canonical true ρ t) (hneg : a.denote τ O.canonical false ρ t) :
    ((a.and b).Satisfies τ O false ρ t ↔ Formula.truth.not.Satisfies τ O false ρ t) ↔
      b.Defined τ O ρ t := by
  have hden := and_shortCircuit_denote τ O.canonical a b false ρ t hpos hneg
  simp only [Satisfies, Defined, hadef, true_and]
  rw [hden]
  simp [denote, polarity]

-- [proof->req~behavioral-reference-atoms~1]
/-- Both-sign exact D3 characterization for dead-LHS `and`: short-circuiting
`a && b` to `!truth` preserves `Satisfies` in BOTH source signs **if and only
if** `b.Defined` holds. -/
theorem and_shortCircuit_satisfies_iff_defined (τ : Trace C U)
    (O : PartialObservation A D U) (a b : Formula A D n) (ρ : Environment U n) (t : Nat)
    (hadef : a.Defined τ O ρ t)
    (hpos : ¬ a.denote τ O.canonical true ρ t) (hneg : a.denote τ O.canonical false ρ t) :
    (∀ s : Bool, (a.and b).Satisfies τ O s ρ t ↔ Formula.truth.not.Satisfies τ O s ρ t) ↔
      b.Defined τ O ρ t := by
  constructor
  · intro h
    exact (and_shortCircuit_satisfies_false_iff_defined τ O a b ρ t hadef hpos hneg).mp (h false)
  · intro hbdef s
    have hden := and_shortCircuit_denote τ O.canonical a b s ρ t hpos hneg
    simp only [Satisfies, Defined, hadef, hbdef, and_self, true_and, hden]

-- [proof->req~behavioral-reference-atoms~1]
theorem and_shortCircuit_satisfies (τ : Trace C U)
    (O : PartialObservation A D U) (a b : Formula A D n) (s : Bool)
    (ρ : Environment U n) (t : Nat)
    (hadef : a.Defined τ O ρ t)
    (hpos : ¬ a.denote τ O.canonical true ρ t) (hneg : a.denote τ O.canonical false ρ t)
    (hbdef : b.Defined τ O ρ t) :
    (a.and b).Satisfies τ O s ρ t ↔ Formula.truth.not.Satisfies τ O s ρ t :=
  (and_shortCircuit_satisfies_iff_defined τ O a b ρ t hadef hpos hneg).mpr hbdef s

-- [proof->req~behavioral-reference-atoms~1]
theorem and_right_shortCircuit_satisfies_iff_defined (τ : Trace C U)
    (O : PartialObservation A D U) (a b : Formula A D n) (ρ : Environment U n) (t : Nat)
    (hbdef : b.Defined τ O ρ t)
    (hpos : ¬ b.denote τ O.canonical true ρ t) (hneg : b.denote τ O.canonical false ρ t) :
    (∀ s : Bool, (a.and b).Satisfies τ O s ρ t ↔ Formula.truth.not.Satisfies τ O s ρ t) ↔
      a.Defined τ O ρ t := by
  constructor
  · intro h
    have hf := (h false).mpr ⟨trivial, trivial⟩
    exact hf.1.1
  · intro hadef s
    have hden := and_right_shortCircuit_denote τ O.canonical a b s ρ t hpos hneg
    simp only [Satisfies, Defined, hadef, hbdef, and_self, true_and, hden]

-- [proof->req~behavioral-reference-atoms~1]
/-- Exact D3 strictness law for true-LHS disjunction short-circuiting:
when `a` is defined and true, `(a || b).Satisfies true` agrees with
`truth.Satisfies true` **if and only if** `b.Defined` holds. -/
theorem or_shortCircuit_satisfies_true_iff_defined (τ : Trace C U)
    (O : PartialObservation A D U) (a b : Formula A D n) (ρ : Environment U n) (t : Nat)
    (hadef : a.Defined τ O ρ t)
    (hpos : a.denote τ O.canonical true ρ t) (hneg : ¬ a.denote τ O.canonical false ρ t) :
    ((a.or b).Satisfies τ O true ρ t ↔ Formula.truth.Satisfies τ O true ρ t) ↔
      b.Defined τ O ρ t := by
  have hden := or_shortCircuit_denote τ O.canonical a b true ρ t hpos hneg
  simp only [Satisfies, Defined, hadef, true_and]
  rw [hden]
  simp [denote, polarity]

-- [proof->req~behavioral-reference-atoms~1]
/-- Both-sign exact D3 characterization for true-LHS `or`: short-circuiting
`a || b` to `truth` preserves `Satisfies` in BOTH source signs **if and only
if** `b.Defined` holds. -/
theorem or_shortCircuit_satisfies_iff_defined (τ : Trace C U)
    (O : PartialObservation A D U) (a b : Formula A D n) (ρ : Environment U n) (t : Nat)
    (hadef : a.Defined τ O ρ t)
    (hpos : a.denote τ O.canonical true ρ t) (hneg : ¬ a.denote τ O.canonical false ρ t) :
    (∀ s : Bool, (a.or b).Satisfies τ O s ρ t ↔ Formula.truth.Satisfies τ O s ρ t) ↔
      b.Defined τ O ρ t := by
  constructor
  · intro h
    exact (or_shortCircuit_satisfies_true_iff_defined τ O a b ρ t hadef hpos hneg).mp (h true)
  · intro hbdef s
    have hden := or_shortCircuit_denote τ O.canonical a b s ρ t hpos hneg
    simp only [Satisfies, Defined, hadef, hbdef, and_self, true_and, hden]

-- [proof->req~behavioral-reference-atoms~1]
theorem or_shortCircuit_satisfies (τ : Trace C U)
    (O : PartialObservation A D U) (a b : Formula A D n) (s : Bool)
    (ρ : Environment U n) (t : Nat)
    (hadef : a.Defined τ O ρ t)
    (hpos : a.denote τ O.canonical true ρ t) (hneg : ¬ a.denote τ O.canonical false ρ t)
    (hbdef : b.Defined τ O ρ t) :
    (a.or b).Satisfies τ O s ρ t ↔ Formula.truth.Satisfies τ O s ρ t :=
  (or_shortCircuit_satisfies_iff_defined τ O a b ρ t hadef hpos hneg).mpr hbdef s

-- [proof->req~behavioral-reference-atoms~1]
theorem or_right_shortCircuit_satisfies_iff_defined (τ : Trace C U)
    (O : PartialObservation A D U) (a b : Formula A D n) (ρ : Environment U n) (t : Nat)
    (hbdef : b.Defined τ O ρ t)
    (hpos : b.denote τ O.canonical true ρ t) (hneg : ¬ b.denote τ O.canonical false ρ t) :
    (∀ s : Bool, (a.or b).Satisfies τ O s ρ t ↔ Formula.truth.Satisfies τ O s ρ t) ↔
      a.Defined τ O ρ t := by
  constructor
  · intro h
    have ht := (h true).mpr ⟨trivial, trivial⟩
    exact ht.1.1
  · intro hadef s
    have hden := or_right_shortCircuit_denote τ O.canonical a b s ρ t hpos hneg
    simp only [Satisfies, Defined, hadef, hbdef, and_self, true_and, hden]

/-! ### Atomic guard specializations (`O.atom g ρ t = some False` / `some True`) -/

private theorem atom_some_false_denote (τ : Trace C U) (O : PartialObservation A D U)
    (g : A n) (ρ : Environment U n) (t : Nat) (h : O.atom g ρ t = some False) :
    (Formula.atom g : Formula A D n).Defined τ O ρ t ∧
    ¬ (Formula.atom g : Formula A D n).denote τ O.canonical true ρ t ∧
    (Formula.atom g : Formula A D n).denote τ O.canonical false ρ t := by
  refine ⟨⟨False, h⟩, ?_, ?_⟩ <;>
    simp [denote, polarity, PartialObservation.canonical, PartialObservation.complete, h]

private theorem atom_some_true_denote (τ : Trace C U) (O : PartialObservation A D U)
    (g : A n) (ρ : Environment U n) (t : Nat) (h : O.atom g ρ t = some True) :
    (Formula.atom g : Formula A D n).Defined τ O ρ t ∧
    (Formula.atom g : Formula A D n).denote τ O.canonical true ρ t ∧
    ¬ (Formula.atom g : Formula A D n).denote τ O.canonical false ρ t := by
  refine ⟨⟨True, h⟩, ?_, ?_⟩ <;>
    simp [denote, polarity, PartialObservation.canonical, PartialObservation.complete, h]

-- [proof->req~behavioral-reference-atoms~1]
theorem implies_atom_false_shortCircuit_satisfies_iff_defined (τ : Trace C U)
    (O : PartialObservation A D U) (g : A n) (b : Formula A D n)
    (ρ : Environment U n) (t : Nat) (hg : O.atom g ρ t = some False) :
    (∀ s : Bool, ((Formula.atom g).implies b).Satisfies τ O s ρ t ↔
        Formula.truth.Satisfies τ O s ρ t) ↔
      b.Defined τ O ρ t := by
  obtain ⟨hdef, hpos, hneg⟩ := atom_some_false_denote τ O g ρ t hg
  exact implies_shortCircuit_satisfies_iff_defined τ O (.atom g) b ρ t hdef hpos hneg

-- [proof->req~behavioral-reference-atoms~1]
theorem and_atom_false_shortCircuit_satisfies_iff_defined (τ : Trace C U)
    (O : PartialObservation A D U) (g : A n) (b : Formula A D n)
    (ρ : Environment U n) (t : Nat) (hg : O.atom g ρ t = some False) :
    (∀ s : Bool, ((Formula.atom g).and b).Satisfies τ O s ρ t ↔
        Formula.truth.not.Satisfies τ O s ρ t) ↔
      b.Defined τ O ρ t := by
  obtain ⟨hdef, hpos, hneg⟩ := atom_some_false_denote τ O g ρ t hg
  exact and_shortCircuit_satisfies_iff_defined τ O (.atom g) b ρ t hdef hpos hneg

-- [proof->req~behavioral-reference-atoms~1]
theorem or_atom_true_shortCircuit_satisfies_iff_defined (τ : Trace C U)
    (O : PartialObservation A D U) (g : A n) (b : Formula A D n)
    (ρ : Environment U n) (t : Nat) (hg : O.atom g ρ t = some True) :
    (∀ s : Bool, ((Formula.atom g).or b).Satisfies τ O s ρ t ↔
        Formula.truth.Satisfies τ O s ρ t) ↔
      b.Defined τ O ρ t := by
  obtain ⟨hdef, hpos, hneg⟩ := atom_some_true_denote τ O g ρ t hg
  exact or_shortCircuit_satisfies_iff_defined τ O (.atom g) b ρ t hdef hpos hneg

/-! ### Quantifier dead-element pruning under D3 strict definedness -/

-- [proof->req~behavioral-reference-atoms~1]
-- [proof->req~behavioral-formula-denotation~1]
/-- Pruning dead domain elements (`x ∈ SFull \ SPruned`) from `all` preserves
`Satisfies` in BOTH source signs when every pruned element has a defined body
that holds positively and fails negatively. -/
theorem quant_all_prune_dead_satisfies (τ : Trace C U) (O : PartialObservation A D U)
    (dFull dPruned : D n) (body : Formula A D (n + 1)) (s : Bool)
    (ρ : Environment U n) (t : Nat) {SFull SPruned : Set U}
    (hfull : O.domain dFull ρ t = some SFull)
    (hpruned : O.domain dPruned ρ t = some SPruned)
    (hsub : SPruned ⊆ SFull)
    (hdead_def : ∀ x ∈ SFull \ SPruned, body.Defined τ O (ρ.push {x}) t)
    (hdead_pos : ∀ x ∈ SFull \ SPruned, body.denote τ O.canonical true (ρ.push {x}) t)
    (hdead_neg : ∀ x ∈ SFull \ SPruned, ¬ body.denote τ O.canonical false (ρ.push {x}) t) :
    (Formula.quant .all dFull body).Satisfies τ O s ρ t ↔
      (Formula.quant .all dPruned body).Satisfies τ O s ρ t := by
  have hcFull : O.canonical.domain dFull ρ t = SFull := by
    simp [PartialObservation.canonical, PartialObservation.complete, hfull]
  have hcPruned : O.canonical.domain dPruned ρ t = SPruned := by
    simp [PartialObservation.canonical, PartialObservation.complete, hpruned]
  have hdefIff : (Formula.quant .all dFull body).Defined τ O ρ t ↔
      (Formula.quant .all dPruned body).Defined τ O ρ t := by
    simp only [Defined, hfull, hpruned, Option.some.injEq, exists_eq_left']
    constructor
    · intro h x hx; exact h x (hsub hx)
    · intro h x hx
      by_cases hxp : x ∈ SPruned
      · exact h x hxp
      · exact hdead_def x ⟨hx, hxp⟩
  have hdenIff : (Formula.quant .all dFull body).denote τ O.canonical s ρ t ↔
      (Formula.quant .all dPruned body).denote τ O.canonical s ρ t := by
    cases s with
    | true =>
      simp only [denote, ↓reduceIte, hcFull, hcPruned]
      constructor
      · intro h x hx; exact h x (hsub hx)
      · intro h x hx
        by_cases hxp : x ∈ SPruned
        · exact h x hxp
        · exact hdead_pos x ⟨hx, hxp⟩
    | false =>
      simp only [denote, Bool.false_eq_true, ↓reduceIte, hcFull, hcPruned]
      constructor
      · rintro ⟨x, hx, hbf⟩
        by_cases hxp : x ∈ SPruned
        · exact ⟨x, hxp, hbf⟩
        · exact (hdead_neg x ⟨hx, hxp⟩ hbf).elim
      · rintro ⟨x, hx, hbf⟩
        exact ⟨x, hsub hx, hbf⟩
  exact and_congr hdefIff hdenIff

-- [proof->req~behavioral-reference-atoms~1]
/-- Pruning statically-false guarded elements (`g = some False`) from
`all x | (g(x) => b(x))` preserves `Satisfies` in BOTH source signs when `b`
is defined on every pruned element. -/
theorem quant_all_prune_dead_implies_atom_false (τ : Trace C U) (O : PartialObservation A D U)
    (dFull dPruned : D n) (g : A (n + 1)) (b : Formula A D (n + 1)) (s : Bool)
    (ρ : Environment U n) (t : Nat) {SFull SPruned : Set U}
    (hfull : O.domain dFull ρ t = some SFull)
    (hpruned : O.domain dPruned ρ t = some SPruned)
    (hsub : SPruned ⊆ SFull)
    (hg : ∀ x ∈ SFull \ SPruned, O.atom g (ρ.push {x}) t = some False)
    (hbdef : ∀ x ∈ SFull \ SPruned, b.Defined τ O (ρ.push {x}) t) :
    (Formula.quant .all dFull (.implies (.atom g) b)).Satisfies τ O s ρ t ↔
      (Formula.quant .all dPruned (.implies (.atom g) b)).Satisfies τ O s ρ t := by
  refine quant_all_prune_dead_satisfies τ O dFull dPruned (.implies (.atom g) b) s ρ t
    hfull hpruned hsub ?_ ?_ ?_
  · intro x hx
    exact ⟨⟨False, hg x hx⟩, hbdef x hx⟩
  · intro x hx
    obtain ⟨_, hpos, hneg⟩ := atom_some_false_denote τ O g (ρ.push {x}) t (hg x hx)
    exact (implies_shortCircuit_denote τ O.canonical (.atom g) b true (ρ.push {x}) t hpos hneg).mpr trivial
  · intro x hx
    obtain ⟨_, hpos, hneg⟩ := atom_some_false_denote τ O g (ρ.push {x}) t (hg x hx)
    exact (implies_shortCircuit_denote τ O.canonical (.atom g) b false (ρ.push {x}) t hpos hneg).not.mpr
      (by simp [denote, polarity])

-- [proof->req~behavioral-reference-atoms~1]
/-- One-way preservation without dead-element `b.Defined`: satisfaction of the
unpruned quantifier implies satisfaction of the pruned quantifier in both signs.
The converse (needed by a solver that emits a model of the pruned formula)
requires `b.Defined` on every pruned element! -/
theorem quant_all_prune_dead_implies_one_way (τ : Trace C U) (O : PartialObservation A D U)
    (dFull dPruned : D n) (g : A (n + 1)) (b : Formula A D (n + 1)) (s : Bool)
    (ρ : Environment U n) (t : Nat) {SFull SPruned : Set U}
    (hfull : O.domain dFull ρ t = some SFull)
    (hpruned : O.domain dPruned ρ t = some SPruned)
    (hsub : SPruned ⊆ SFull)
    (hg : ∀ x ∈ SFull \ SPruned, O.atom g (ρ.push {x}) t = some False)
    (hsat : (Formula.quant .all dFull (.implies (.atom g) b)).Satisfies τ O s ρ t) :
    (Formula.quant .all dPruned (.implies (.atom g) b)).Satisfies τ O s ρ t := by
  have hbdef : ∀ x ∈ SFull \ SPruned, b.Defined τ O (ρ.push {x}) t := by
    intro x hx
    rcases hsat.1 with ⟨S', hS', hall⟩
    rw [hfull] at hS'
    cases hS'
    exact (hall x hx.1).2
  exact (quant_all_prune_dead_implies_atom_false τ O dFull dPruned g b s ρ t
    hfull hpruned hsub hg hbdef).mp hsat

-- [proof->req~behavioral-reference-atoms~1]
/-- Unsoundness witness condition: if ANY pruned element has `¬ b.Defined`, the
unpruned quantifier fails `Satisfies` in BOTH source signs (so pruning it into
a satisfied formula is unsound). -/
theorem quant_all_prune_dead_undef_fails_both_signs (τ : Trace C U) (O : PartialObservation A D U)
    (dFull : D n) (a b : Formula A D (n + 1)) (ρ : Environment U n) (t : Nat)
    {SFull : Set U} (hfull : O.domain dFull ρ t = some SFull)
    {x : U} (hx : x ∈ SFull) (hundef : ¬ b.Defined τ O (ρ.push {x}) t) :
    ¬ (Formula.quant .all dFull (.implies a b)).Satisfies τ O true ρ t ∧
      ¬ (Formula.quant .all dFull (.implies a b)).Satisfies τ O false ρ t := by
  apply undefined_neither
  rintro ⟨S', hS', hall⟩
  rw [hfull] at hS'
  cases hS'
  exact hundef (hall x hx).2

-- [proof->req~behavioral-reference-atoms~1]
-- [proof->req~behavioral-formula-denotation~1]
/-- Pruning dead domain elements (`x ∈ SFull \ SPruned`) from `some` preserves
`Satisfies` in BOTH source signs when every pruned element has a defined body
that fails positively and holds negatively. -/
theorem quant_some_prune_dead_satisfies (τ : Trace C U) (O : PartialObservation A D U)
    (dFull dPruned : D n) (body : Formula A D (n + 1)) (s : Bool)
    (ρ : Environment U n) (t : Nat) {SFull SPruned : Set U}
    (hfull : O.domain dFull ρ t = some SFull)
    (hpruned : O.domain dPruned ρ t = some SPruned)
    (hsub : SPruned ⊆ SFull)
    (hdead_def : ∀ x ∈ SFull \ SPruned, body.Defined τ O (ρ.push {x}) t)
    (hdead_pos : ∀ x ∈ SFull \ SPruned, ¬ body.denote τ O.canonical true (ρ.push {x}) t)
    (hdead_neg : ∀ x ∈ SFull \ SPruned, body.denote τ O.canonical false (ρ.push {x}) t) :
    (Formula.quant .some dFull body).Satisfies τ O s ρ t ↔
      (Formula.quant .some dPruned body).Satisfies τ O s ρ t := by
  have hcFull : O.canonical.domain dFull ρ t = SFull := by
    simp [PartialObservation.canonical, PartialObservation.complete, hfull]
  have hcPruned : O.canonical.domain dPruned ρ t = SPruned := by
    simp [PartialObservation.canonical, PartialObservation.complete, hpruned]
  have hdefIff : (Formula.quant .some dFull body).Defined τ O ρ t ↔
      (Formula.quant .some dPruned body).Defined τ O ρ t := by
    simp only [Defined, hfull, hpruned, Option.some.injEq, exists_eq_left']
    constructor
    · intro h x hx; exact h x (hsub hx)
    · intro h x hx
      by_cases hxp : x ∈ SPruned
      · exact h x hxp
      · exact hdead_def x ⟨hx, hxp⟩
  have hdenIff : (Formula.quant .some dFull body).denote τ O.canonical s ρ t ↔
      (Formula.quant .some dPruned body).denote τ O.canonical s ρ t := by
    cases s with
    | true =>
      simp only [denote, ↓reduceIte, hcFull, hcPruned]
      constructor
      · rintro ⟨x, hx, hbt⟩
        by_cases hxp : x ∈ SPruned
        · exact ⟨x, hxp, hbt⟩
        · exact (hdead_pos x ⟨hx, hxp⟩ hbt).elim
      · rintro ⟨x, hx, hbt⟩
        exact ⟨x, hsub hx, hbt⟩
    | false =>
      simp only [denote, Bool.false_eq_true, ↓reduceIte, hcFull, hcPruned]
      constructor
      · intro h x hx; exact h x (hsub hx)
      · intro h x hx
        by_cases hxp : x ∈ SPruned
        · exact h x hxp
        · exact hdead_neg x ⟨hx, hxp⟩
  exact and_congr hdefIff hdenIff

-- [proof->req~behavioral-reference-atoms~1]
-- [proof->req~behavioral-formula-denotation~1]
/-- Pruning dead domain elements (`x ∈ SFull \ SPruned`) from `no` preserves
`Satisfies` in BOTH source signs when every pruned element has a defined body
that fails positively and holds negatively. -/
theorem quant_no_prune_dead_satisfies (τ : Trace C U) (O : PartialObservation A D U)
    (dFull dPruned : D n) (body : Formula A D (n + 1)) (s : Bool)
    (ρ : Environment U n) (t : Nat) {SFull SPruned : Set U}
    (hfull : O.domain dFull ρ t = some SFull)
    (hpruned : O.domain dPruned ρ t = some SPruned)
    (hsub : SPruned ⊆ SFull)
    (hdead_def : ∀ x ∈ SFull \ SPruned, body.Defined τ O (ρ.push {x}) t)
    (hdead_pos : ∀ x ∈ SFull \ SPruned, ¬ body.denote τ O.canonical true (ρ.push {x}) t)
    (hdead_neg : ∀ x ∈ SFull \ SPruned, body.denote τ O.canonical false (ρ.push {x}) t) :
    (Formula.quant .no dFull body).Satisfies τ O s ρ t ↔
      (Formula.quant .no dPruned body).Satisfies τ O s ρ t := by
  have hcFull : O.canonical.domain dFull ρ t = SFull := by
    simp [PartialObservation.canonical, PartialObservation.complete, hfull]
  have hcPruned : O.canonical.domain dPruned ρ t = SPruned := by
    simp [PartialObservation.canonical, PartialObservation.complete, hpruned]
  have hdefIff : (Formula.quant .no dFull body).Defined τ O ρ t ↔
      (Formula.quant .no dPruned body).Defined τ O ρ t := by
    simp only [Defined, hfull, hpruned, Option.some.injEq, exists_eq_left']
    constructor
    · intro h x hx; exact h x (hsub hx)
    · intro h x hx
      by_cases hxp : x ∈ SPruned
      · exact h x hxp
      · exact hdead_def x ⟨hx, hxp⟩
  have hdenIff : (Formula.quant .no dFull body).denote τ O.canonical s ρ t ↔
      (Formula.quant .no dPruned body).denote τ O.canonical s ρ t := by
    cases s with
    | true =>
      simp only [denote, ↓reduceIte, hcFull, hcPruned]
      constructor
      · intro h x hx; exact h x (hsub hx)
      · intro h x hx
        by_cases hxp : x ∈ SPruned
        · exact h x hxp
        · exact hdead_neg x ⟨hx, hxp⟩
    | false =>
      simp only [denote, Bool.false_eq_true, ↓reduceIte, hcFull, hcPruned]
      constructor
      · rintro ⟨x, hx, hbt⟩
        by_cases hxp : x ∈ SPruned
        · exact ⟨x, hxp, hbt⟩
        · exact (hdead_pos x ⟨hx, hxp⟩ hbt).elim
      · rintro ⟨x, hx, hbt⟩
        exact ⟨x, hsub hx, hbt⟩
  exact and_congr hdefIff hdenIff

end DeadBranchShortCircuit

/-! ## Section 2: Static singleton and disjoint-bound inequality soundness -/

section StaticSingletonInequality
variable {U : Type u}

-- [proof->req~behavioral-reference-atoms~1]
/-- General disjoint static upper bounds: if `lhs ⊆ A`, `rhs ⊆ B`, and
`Disjoint A B`, then `lhs = rhs` holds **if and only if** both sets are empty. -/
theorem static_disjoint_eq_iff_both_empty {lhs rhs A B : Set U}
    (hlhs : lhs ⊆ A) (hrhs : rhs ⊆ B) (hdisj : Disjoint A B) :
    lhs = rhs ↔ lhs = ∅ ∧ rhs = ∅ := by
  constructor
  · intro heq
    have hsubEmpty : lhs ⊆ ∅ := by
      intro z hz
      have hzA : z ∈ A := hlhs hz
      have hzB : z ∈ B := hrhs (heq ▸ hz)
      exact Set.disjoint_left.mp hdisj hzA hzB
    have hl : lhs = ∅ := Set.subset_empty_iff.mp hsubEmpty
    exact ⟨hl, heq ▸ hl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

-- [proof->req~behavioral-reference-atoms~1]
/-- Static inequality soundness for disjoint upper bounds: if `lhs ⊆ A`,
`rhs ⊆ B`, `Disjoint A B`, and **at least one** of `lhs`, `rhs` is non-empty,
then `lhs ≠ rhs`. -/
theorem static_disjoint_ne {lhs rhs A B : Set U}
    (hlhs : lhs ⊆ A) (hrhs : rhs ⊆ B) (hdisj : Disjoint A B)
    (hne : lhs.Nonempty ∨ rhs.Nonempty) : lhs ≠ rhs := by
  intro heq
  obtain ⟨hl, hr⟩ := (static_disjoint_eq_iff_both_empty hlhs hrhs hdisj).mp heq
  rcases hne with ⟨z, hz⟩ | ⟨z, hz⟩
  · rw [hl] at hz; exact hz
  · rw [hr] at hz; exact hz

-- [proof->req~behavioral-reference-atoms~1]
/-- Static singleton equality characterization (`StaticConstantAnalysis.staticEquality`):
if `lhs ⊆ {x}`, `rhs ⊆ {y}`, and `x ≠ y`, then `lhs = rhs` holds **if and only
if** both `lhs` and `rhs` are empty. -/
theorem static_singleton_eq_iff_both_empty {lhs rhs : Set U} {x y : U}
    (hlhs : lhs ⊆ {x}) (hrhs : rhs ⊆ {y}) (hxy : x ≠ y) :
    lhs = rhs ↔ lhs = ∅ ∧ rhs = ∅ :=
  static_disjoint_eq_iff_both_empty hlhs hrhs (Set.disjoint_singleton.mpr hxy)

-- [proof->req~behavioral-reference-atoms~1]
/-- Static singleton inequality soundness: if `lhs ⊆ {x}`, `rhs ⊆ {y}`,
`x ≠ y`, and **at least one** of `lhs`, `rhs` is non-empty, then `lhs ≠ rhs`. -/
theorem static_singleton_ne {lhs rhs : Set U} {x y : U}
    (hlhs : lhs ⊆ {x}) (hrhs : rhs ⊆ {y}) (hxy : x ≠ y)
    (hne : lhs.Nonempty ∨ rhs.Nonempty) : lhs ≠ rhs :=
  static_disjoint_ne hlhs hrhs (Set.disjoint_singleton.mpr hxy) hne

theorem static_singleton_ne_of_left_nonempty {lhs rhs : Set U} {x y : U}
    (hlhs : lhs ⊆ {x}) (hrhs : rhs ⊆ {y}) (hxy : x ≠ y) (hne : lhs.Nonempty) :
    lhs ≠ rhs :=
  static_singleton_ne hlhs hrhs hxy (Or.inl hne)

theorem static_singleton_ne_of_right_nonempty {lhs rhs : Set U} {x y : U}
    (hlhs : lhs ⊆ {x}) (hrhs : rhs ⊆ {y}) (hxy : x ≠ y) (hne : rhs.Nonempty) :
    lhs ≠ rhs :=
  static_singleton_ne hlhs hrhs hxy (Or.inr hne)

-- [proof->req~behavioral-reference-atoms~1]
/-- Optional empty singleton boundary: when BOTH `lhs` and `rhs` are empty,
`lhs = rhs` holds (`∅ = ∅`) even though `∅ ⊆ {x}` and `∅ ⊆ {y}` for distinct
static target constants `x ≠ y`. -/
theorem static_singleton_optional_both_empty_eq (x y : U) :
    (∅ : Set U) ⊆ {x} ∧ (∅ : Set U) ⊆ {y} ∧ (∅ : Set U) = (∅ : Set U) :=
  ⟨Set.empty_subset _, Set.empty_subset _, rfl⟩

/-! ### Bridge to `PartialObservation.primitives` and dead-branch short-circuiting -/

section PrimitiveBridge
open PrimitiveExpression
variable {k n : Nat} (m : Structural.Core k) (τ : Trace (Fin k) U)
  (R : Constraints.IntegerRealization U)

-- [proof->req~behavioral-reference-atoms~1]
theorem prim_equal_false_of_disjoint_nonempty (ρ : Environment U n) (t : Nat)
    (lhs rhs : CollectionExpr (Fin k) n) {L R' A B : Set U}
    (hl : collection m.toEffectiveCore (Structural.observed m τ) R ρ t lhs = some L)
    (hr : collection m.toEffectiveCore (Structural.observed m τ) R ρ t rhs = some R')
    (hLA : L ⊆ A) (hRB : R' ⊆ B) (hdisj : Disjoint A B)
    (hne : L.Nonempty ∨ R'.Nonempty) :
    (PartialObservation.primitives m τ R).atom (.equal lhs rhs) ρ t = some False := by
  have hneq : L ≠ R' := static_disjoint_ne hLA hRB hdisj hne
  simp [PartialObservation.primitives, Atom.eval, hl, hr, hneq]

-- [proof->req~behavioral-reference-atoms~1]
theorem prim_equal_false_of_singleton_nonempty (ρ : Environment U n) (t : Nat)
    (lhs rhs : CollectionExpr (Fin k) n) {L R' : Set U} {x y : U}
    (hl : collection m.toEffectiveCore (Structural.observed m τ) R ρ t lhs = some L)
    (hr : collection m.toEffectiveCore (Structural.observed m τ) R ρ t rhs = some R')
    (hLx : L ⊆ {x}) (hRy : R' ⊆ {y}) (hxy : x ≠ y)
    (hne : L.Nonempty ∨ R'.Nonempty) :
    (PartialObservation.primitives m τ R).atom (.equal lhs rhs) ρ t = some False :=
  prim_equal_false_of_disjoint_nonempty m τ R ρ t lhs rhs hl hr hLx hRy
    (Set.disjoint_singleton.mpr hxy) hne

-- [proof->req~behavioral-reference-atoms~1]
theorem prim_equal_true_of_both_empty (ρ : Environment U n) (t : Nat)
    (lhs rhs : CollectionExpr (Fin k) n)
    (hl : collection m.toEffectiveCore (Structural.observed m τ) R ρ t lhs = some ∅)
    (hr : collection m.toEffectiveCore (Structural.observed m τ) R ρ t rhs = some ∅) :
    (PartialObservation.primitives m τ R).atom (.equal lhs rhs) ρ t = some True := by
  simp [PartialObservation.primitives, Atom.eval, hl, hr]

-- [proof->req~behavioral-reference-atoms~1]
/-- Composed static-singleton dead-branch law: when `lhs ⊆ {x}`, `rhs ⊆ {y}`,
`x ≠ y`, and at least one side is non-empty, short-circuiting
`(lhs = rhs) => body` to `truth` preserves `Satisfies` in BOTH source signs
**if and only if** `body.Defined` holds. -/
theorem prim_equal_implies_shortCircuit_satisfies_iff_defined (ρ : Environment U n) (t : Nat)
    (lhs rhs : CollectionExpr (Fin k) n)
    (body : Formula (PrimitiveExpression.Atom (Fin k)) (CollectionExpr (Fin k)) n)
    {L R' : Set U} {x y : U}
    (hl : collection m.toEffectiveCore (Structural.observed m τ) R ρ t lhs = some L)
    (hr : collection m.toEffectiveCore (Structural.observed m τ) R ρ t rhs = some R')
    (hLx : L ⊆ {x}) (hRy : R' ⊆ {y}) (hxy : x ≠ y)
    (hne : L.Nonempty ∨ R'.Nonempty) :
    (∀ s : Bool,
      ((Formula.atom (.equal lhs rhs)).implies body).Satisfies
        τ (PartialObservation.primitives m τ R) s ρ t ↔
      Formula.truth.Satisfies τ (PartialObservation.primitives m τ R) s ρ t) ↔
      body.Defined τ (PartialObservation.primitives m τ R) ρ t :=
  implies_atom_false_shortCircuit_satisfies_iff_defined τ (PartialObservation.primitives m τ R)
    (.equal lhs rhs) body ρ t
    (prim_equal_false_of_singleton_nonempty m τ R ρ t lhs rhs hl hr hLx hRy hxy hne)

end PrimitiveBridge
end StaticSingletonInequality

/-! ## Section 3: Symmetric-pair folding (`all`, `some`, `no`; `disj` and non-`disj`) -/

section LinearOrderPairFolding
variable {ι : Type*} [LinearOrder ι]

-- [proof->req~behavioral-formula-denotation~1]
theorem disj_all_symm_iff_lt {R : ι → ι → Prop} (hsymm : ∀ i j, R i j ↔ R j i) :
    (∀ i j : ι, i ≠ j → R i j) ↔ (∀ i j : ι, i < j → R i j) := by
  constructor
  · intro h i j hij
    exact h i j (ne_of_lt hij)
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j hlt
    · exact (hsymm i j).mpr (h j i hgt)

-- [proof->req~behavioral-formula-denotation~1]
theorem nonDisj_all_symm_iff_le {R : ι → ι → Prop} (hsymm : ∀ i j, R i j ↔ R j i) :
    (∀ i j : ι, R i j) ↔ (∀ i j : ι, i ≤ j → R i j) := by
  constructor
  · intro h i j _; exact h i j
  · intro h i j
    rcases le_total i j with hle | hge
    · exact h i j hle
    · exact (hsymm i j).mpr (h j i hge)

-- [proof->req~behavioral-formula-denotation~1]
theorem disj_some_symm_iff_lt {R : ι → ι → Prop} (hsymm : ∀ i j, R i j ↔ R j i) :
    (∃ i j : ι, i ≠ j ∧ R i j) ↔ (∃ i j : ι, i < j ∧ R i j) := by
  constructor
  · rintro ⟨i, j, hij, hR⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, hR⟩
    · exact ⟨j, i, hgt, (hsymm i j).mp hR⟩
  · rintro ⟨i, j, hij, hR⟩
    exact ⟨i, j, ne_of_lt hij, hR⟩

-- [proof->req~behavioral-formula-denotation~1]
theorem nonDisj_some_symm_iff_le {R : ι → ι → Prop} (hsymm : ∀ i j, R i j ↔ R j i) :
    (∃ i j : ι, R i j) ↔ (∃ i j : ι, i ≤ j ∧ R i j) := by
  constructor
  · rintro ⟨i, j, hR⟩
    rcases le_total i j with hle | hge
    · exact ⟨i, j, hle, hR⟩
    · exact ⟨j, i, hge, (hsymm i j).mp hR⟩
  · rintro ⟨i, j, _, hR⟩
    exact ⟨i, j, hR⟩

-- [proof->req~behavioral-formula-denotation~1]
theorem disj_no_symm_iff_lt {R : ι → ι → Prop} (hsymm : ∀ i j, R i j ↔ R j i) :
    (¬ ∃ i j : ι, i ≠ j ∧ R i j) ↔ (¬ ∃ i j : ι, i < j ∧ R i j) :=
  not_congr (disj_some_symm_iff_lt hsymm)

-- [proof->req~behavioral-formula-denotation~1]
theorem nonDisj_no_symm_iff_le {R : ι → ι → Prop} (hsymm : ∀ i j, R i j ↔ R j i) :
    (¬ ∃ i j : ι, R i j) ↔ (¬ ∃ i j : ι, i ≤ j ∧ R i j) :=
  not_congr (nonDisj_some_symm_iff_le hsymm)

/-! ### Indexed finite-domain specializations (`xs : Fin m → U`) -/

section FinRange
variable {U : Type u} {m : Nat}

theorem range_disj_all_symm_iff_lt (xs : Fin m → U) (hinj : Function.Injective xs)
    {P : U → U → Prop} (hsymm : ∀ a b, P a b ↔ P b a) :
    (∀ u ∈ Set.range xs, ∀ v ∈ Set.range xs, u ≠ v → P u v) ↔
      (∀ i j : Fin m, i < j → P (xs i) (xs j)) := by
  have hidx : (∀ u ∈ Set.range xs, ∀ v ∈ Set.range xs, u ≠ v → P u v) ↔
      (∀ i j : Fin m, i ≠ j → P (xs i) (xs j)) := by
    constructor
    · intro h i j hij
      exact h (xs i) ⟨i, rfl⟩ (xs j) ⟨j, rfl⟩ (fun he => hij (hinj he))
    · rintro h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ huv
      exact h i j (fun he => huv (congrArg xs he))
  exact hidx.trans (disj_all_symm_iff_lt (fun i j => hsymm (xs i) (xs j)))

theorem range_nonDisj_all_symm_iff_le (xs : Fin m → U)
    {P : U → U → Prop} (hsymm : ∀ a b, P a b ↔ P b a) :
    (∀ u ∈ Set.range xs, ∀ v ∈ Set.range xs, P u v) ↔
      (∀ i j : Fin m, i ≤ j → P (xs i) (xs j)) := by
  have hidx : (∀ u ∈ Set.range xs, ∀ v ∈ Set.range xs, P u v) ↔
      (∀ i j : Fin m, P (xs i) (xs j)) := by
    constructor
    · intro h i j; exact h (xs i) ⟨i, rfl⟩ (xs j) ⟨j, rfl⟩
    · rintro h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j
  exact hidx.trans (nonDisj_all_symm_iff_le (fun i j => hsymm (xs i) (xs j)))

theorem range_disj_some_symm_iff_lt (xs : Fin m → U) (hinj : Function.Injective xs)
    {P : U → U → Prop} (hsymm : ∀ a b, P a b ↔ P b a) :
    (∃ u ∈ Set.range xs, ∃ v ∈ Set.range xs, u ≠ v ∧ P u v) ↔
      (∃ i j : Fin m, i < j ∧ P (xs i) (xs j)) := by
  have hidx : (∃ u ∈ Set.range xs, ∃ v ∈ Set.range xs, u ≠ v ∧ P u v) ↔
      (∃ i j : Fin m, i ≠ j ∧ P (xs i) (xs j)) := by
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, huv, hP⟩
      exact ⟨i, j, fun he => huv (congrArg xs he), hP⟩
    · rintro ⟨i, j, hij, hP⟩
      exact ⟨xs i, ⟨i, rfl⟩, xs j, ⟨j, rfl⟩, fun he => hij (hinj he), hP⟩
  exact hidx.trans (disj_some_symm_iff_lt (fun i j => hsymm (xs i) (xs j)))

theorem range_nonDisj_some_symm_iff_le (xs : Fin m → U)
    {P : U → U → Prop} (hsymm : ∀ a b, P a b ↔ P b a) :
    (∃ u ∈ Set.range xs, ∃ v ∈ Set.range xs, P u v) ↔
      (∃ i j : Fin m, i ≤ j ∧ P (xs i) (xs j)) := by
  have hidx : (∃ u ∈ Set.range xs, ∃ v ∈ Set.range xs, P u v) ↔
      (∃ i j : Fin m, P (xs i) (xs j)) := by
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hP⟩; exact ⟨i, j, hP⟩
    · rintro ⟨i, j, hP⟩; exact ⟨xs i, ⟨i, rfl⟩, xs j, ⟨j, rfl⟩, hP⟩
  exact hidx.trans (nonDisj_some_symm_iff_le (fun i j => hsymm (xs i) (xs j)))

theorem range_disj_no_symm_iff_lt (xs : Fin m → U) (hinj : Function.Injective xs)
    {P : U → U → Prop} (hsymm : ∀ a b, P a b ↔ P b a) :
    (¬ ∃ u ∈ Set.range xs, ∃ v ∈ Set.range xs, u ≠ v ∧ P u v) ↔
      (¬ ∃ i j : Fin m, i < j ∧ P (xs i) (xs j)) :=
  not_congr (range_disj_some_symm_iff_lt xs hinj hsymm)

theorem range_nonDisj_no_symm_iff_le (xs : Fin m → U)
    {P : U → U → Prop} (hsymm : ∀ a b, P a b ↔ P b a) :
    (¬ ∃ u ∈ Set.range xs, ∃ v ∈ Set.range xs, P u v) ↔
      (¬ ∃ i j : Fin m, i ≤ j ∧ P (xs i) (xs j)) :=
  not_congr (range_nonDisj_some_symm_iff_le xs hsymm)

end FinRange
end LinearOrderPairFolding

/-! ### Formula-level symmetric-pair folding under D3 strict `Satisfies` (both signs) -/

section FormulaPairFolding
variable {A D : Nat → Type} {C : Type} {U : Type u} {n m : Nat}

-- [impl->req~behavioral-formula-denotation~1]
/-- Signed truth symmetry of a 2-binder formula body over all pairs in `S`. -/
def BodyTruthSymm (τ : Trace C U) (O : Observation A D U)
    (body : Formula A D (n + 2)) (ρ : Environment U n) (t : Nat) (S : Set U) : Prop :=
  ∀ s : Bool, ∀ a ∈ S, ∀ b ∈ S,
    body.denote τ O s ((ρ.push {a}).push {b}) t ↔
      body.denote τ O s ((ρ.push {b}).push {a}) t

-- [impl->req~behavioral-formula-denotation~1]
/-- Signed truth symmetry of a 2-binder formula body over distinct pairs in `S`. -/
def BodyDisjTruthSymm (τ : Trace C U) (O : Observation A D U)
    (body : Formula A D (n + 2)) (ρ : Environment U n) (t : Nat) (S : Set U) : Prop :=
  ∀ s : Bool, ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    (body.denote τ O s ((ρ.push {a}).push {b}) t ↔
      body.denote τ O s ((ρ.push {b}).push {a}) t)

-- [impl->req~behavioral-reference-atoms~1]
/-- Strict D3 definedness symmetry of a 2-binder formula body over all pairs in `S`. -/
def BodyDefinedSymm (τ : Trace C U) (O : PartialObservation A D U)
    (body : Formula A D (n + 2)) (ρ : Environment U n) (t : Nat) (S : Set U) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S,
    (body.Defined τ O ((ρ.push {a}).push {b}) t ↔
      body.Defined τ O ((ρ.push {b}).push {a}) t)

-- [impl->req~behavioral-reference-atoms~1]
/-- Strict D3 definedness symmetry of a 2-binder formula body over distinct pairs in `S`. -/
def BodyDisjDefinedSymm (τ : Trace C U) (O : PartialObservation A D U)
    (body : Formula A D (n + 2)) (ρ : Environment U n) (t : Nat) (S : Set U) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
    (body.Defined τ O ((ρ.push {a}).push {b}) t ↔
      body.Defined τ O ((ρ.push {b}).push {a}) t)

-- [proof->req~behavioral-reference-atoms~1]
/-- Under D3 strict definedness, folding a disjoint nested quantifier from
`S \ {xs i}` (`i ≠ j`) to `{xs j | i < j}` preserves `Defined` whenever the
body is definedness-symmetric on distinct pairs. -/
theorem quant2_disj_defined_symm_fold_iff (τ : Trace C U) (O : PartialObservation A D U)
    (q₁ q₂ : Quantifier) (dOuter : D n) (dDisj dLt : D (n + 1))
    (body : Formula A D (n + 2)) (ρ : Environment U n) (t : Nat)
    (xs : Fin m → U) (hinj : Function.Injective xs)
    (hOuter : O.domain dOuter ρ t = some (Set.range xs))
    (hDisj : ∀ i : Fin m, O.domain dDisj (ρ.push {xs i}) t = some (Set.range xs \ {xs i}))
    (hLt : ∀ i : Fin m, O.domain dLt (ρ.push {xs i}) t = some {y | ∃ j : Fin m, i < j ∧ y = xs j})
    (hDefSymm : BodyDisjDefinedSymm τ O body ρ t (Set.range xs)) :
    (Formula.quant q₁ dOuter (.quant q₂ dDisj body)).Defined τ O ρ t ↔
      (Formula.quant q₁ dOuter (.quant q₂ dLt body)).Defined τ O ρ t := by
  have h1 : (Formula.quant q₁ dOuter (.quant q₂ dDisj body)).Defined τ O ρ t ↔
      ∀ i j : Fin m, i ≠ j → body.Defined τ O ((ρ.push {xs i}).push {xs j}) t := by
    simp only [Defined, hOuter, Option.some.injEq, exists_eq_left']
    constructor
    · intro h i j hij
      obtain ⟨T, hT, hall⟩ := h (xs i) ⟨i, rfl⟩
      rw [hDisj i] at hT
      cases hT
      exact hall (xs j) ⟨⟨j, rfl⟩, fun he => hij (hinj he.symm)⟩
    · rintro h _ ⟨i, rfl⟩
      refine ⟨Set.range xs \ {xs i}, hDisj i, ?_⟩
      rintro _ ⟨⟨j, rfl⟩, hne⟩
      exact h i j (fun he => hne (congrArg xs he.symm))
  have h2 : (Formula.quant q₁ dOuter (.quant q₂ dLt body)).Defined τ O ρ t ↔
      ∀ i j : Fin m, i < j → body.Defined τ O ((ρ.push {xs i}).push {xs j}) t := by
    simp only [Defined, hOuter, Option.some.injEq, exists_eq_left']
    constructor
    · intro h i j hij
      obtain ⟨T, hT, hall⟩ := h (xs i) ⟨i, rfl⟩
      rw [hLt i] at hT
      cases hT
      exact hall (xs j) ⟨j, hij, rfl⟩
    · rintro h _ ⟨i, rfl⟩
      refine ⟨{y | ∃ j : Fin m, i < j ∧ y = xs j}, hLt i, ?_⟩
      rintro _ ⟨j, hij, rfl⟩
      exact h i j hij
  rw [h1, h2]
  exact disj_all_symm_iff_lt (fun i j => by
    by_cases hij : i = j
    · subst hij; exact Iff.rfl
    · exact hDefSymm (xs i) ⟨i, rfl⟩ (xs j) ⟨j, rfl⟩ (fun he => hij (hinj he)))

-- [proof->req~behavioral-reference-atoms~1]
/-- One-way definedness monotonicity without definedness symmetry: full
disjoint definedness always implies folded `i < j` definedness. -/
theorem quant2_disj_defined_implies_folded (τ : Trace C U) (O : PartialObservation A D U)
    (q₁ q₂ : Quantifier) (dOuter : D n) (dDisj dLt : D (n + 1))
    (body : Formula A D (n + 2)) (ρ : Environment U n) (t : Nat)
    (xs : Fin m → U) (hinj : Function.Injective xs)
    (hOuter : O.domain dOuter ρ t = some (Set.range xs))
    (hDisj : ∀ i : Fin m, O.domain dDisj (ρ.push {xs i}) t = some (Set.range xs \ {xs i}))
    (hLt : ∀ i : Fin m, O.domain dLt (ρ.push {xs i}) t = some {y | ∃ j : Fin m, i < j ∧ y = xs j})
    (hFull : (Formula.quant q₁ dOuter (.quant q₂ dDisj body)).Defined τ O ρ t) :
    (Formula.quant q₁ dOuter (.quant q₂ dLt body)).Defined τ O ρ t := by
  rcases hFull with ⟨S, hS, hall⟩
  rw [hOuter] at hS
  cases hS
  refine ⟨Set.range xs, hOuter, ?_⟩
  rintro _ ⟨i, rfl⟩
  obtain ⟨T, hT, hinner⟩ := hall (xs i) ⟨i, rfl⟩
  rw [hDisj i] at hT
  cases hT
  refine ⟨{y | ∃ j : Fin m, i < j ∧ y = xs j}, hLt i, ?_⟩
  rintro _ ⟨j, hij, rfl⟩
  exact hinner (xs j) ⟨⟨j, rfl⟩, fun he => (ne_of_lt hij) (hinj he.symm)⟩

-- [proof->req~behavioral-reference-atoms~1]
/-- Under D3 strict definedness, folding a non-disjoint nested quantifier from
`S` to `{xs j | i ≤ j}` preserves `Defined` whenever the body is
definedness-symmetric on all pairs. -/
theorem quant2_nonDisj_defined_symm_fold_iff (τ : Trace C U) (O : PartialObservation A D U)
    (q₁ q₂ : Quantifier) (dOuter : D n) (dAll dLe : D (n + 1))
    (body : Formula A D (n + 2)) (ρ : Environment U n) (t : Nat)
    (xs : Fin m → U)
    (hOuter : O.domain dOuter ρ t = some (Set.range xs))
    (hAll : ∀ i : Fin m, O.domain dAll (ρ.push {xs i}) t = some (Set.range xs))
    (hLe : ∀ i : Fin m, O.domain dLe (ρ.push {xs i}) t = some {y | ∃ j : Fin m, i ≤ j ∧ y = xs j})
    (hDefSymm : BodyDefinedSymm τ O body ρ t (Set.range xs)) :
    (Formula.quant q₁ dOuter (.quant q₂ dAll body)).Defined τ O ρ t ↔
      (Formula.quant q₁ dOuter (.quant q₂ dLe body)).Defined τ O ρ t := by
  have h1 : (Formula.quant q₁ dOuter (.quant q₂ dAll body)).Defined τ O ρ t ↔
      ∀ i j : Fin m, body.Defined τ O ((ρ.push {xs i}).push {xs j}) t := by
    simp only [Defined, hOuter, Option.some.injEq, exists_eq_left']
    constructor
    · intro h i j
      obtain ⟨T, hT, hall⟩ := h (xs i) ⟨i, rfl⟩
      rw [hAll i] at hT
      cases hT
      exact hall (xs j) ⟨j, rfl⟩
    · rintro h _ ⟨i, rfl⟩
      refine ⟨Set.range xs, hAll i, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact h i j
  have h2 : (Formula.quant q₁ dOuter (.quant q₂ dLe body)).Defined τ O ρ t ↔
      ∀ i j : Fin m, i ≤ j → body.Defined τ O ((ρ.push {xs i}).push {xs j}) t := by
    simp only [Defined, hOuter, Option.some.injEq, exists_eq_left']
    constructor
    · intro h i j hij
      obtain ⟨T, hT, hall⟩ := h (xs i) ⟨i, rfl⟩
      rw [hLe i] at hT
      cases hT
      exact hall (xs j) ⟨j, hij, rfl⟩
    · rintro h _ ⟨i, rfl⟩
      refine ⟨{y | ∃ j : Fin m, i ≤ j ∧ y = xs j}, hLe i, ?_⟩
      rintro _ ⟨j, hij, rfl⟩
      exact h i j hij
  rw [h1, h2]
  exact nonDisj_all_symm_iff_le (fun i j => hDefSymm (xs i) ⟨i, rfl⟩ (xs j) ⟨j, rfl⟩)

private theorem canonical_domain_eq (O : PartialObservation A D U)
    {k : Nat} (d : D k) (ρ : Environment U k) (t : Nat) {S : Set U}
    (h : O.domain d ρ t = some S) : O.canonical.domain d ρ t = S := by
  simp [PartialObservation.canonical, PartialObservation.complete, h]

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Disjoint `all` symmetric-pair folding under D3 strict `Satisfies` (both
source signs `s = true` and `s = false`): requires BOTH signed truth symmetry
AND definedness symmetry on distinct pairs. -/
theorem quant_all_disj_symm_fold_satisfies (τ : Trace C U) (O : PartialObservation A D U)
    (dOuter : D n) (dDisj dLt : D (n + 1)) (body : Formula A D (n + 2))
    (s : Bool) (ρ : Environment U n) (t : Nat)
    (xs : Fin m → U) (hinj : Function.Injective xs)
    (hOuter : O.domain dOuter ρ t = some (Set.range xs))
    (hDisj : ∀ i : Fin m, O.domain dDisj (ρ.push {xs i}) t = some (Set.range xs \ {xs i}))
    (hLt : ∀ i : Fin m, O.domain dLt (ρ.push {xs i}) t = some {y | ∃ j : Fin m, i < j ∧ y = xs j})
    (hTruthSymm : BodyDisjTruthSymm τ O.canonical body ρ t (Set.range xs))
    (hDefSymm : BodyDisjDefinedSymm τ O body ρ t (Set.range xs)) :
    (Formula.quant .all dOuter (.quant .all dDisj body)).Satisfies τ O s ρ t ↔
      (Formula.quant .all dOuter (.quant .all dLt body)).Satisfies τ O s ρ t := by
  refine and_congr
    (quant2_disj_defined_symm_fold_iff τ O .all .all dOuter dDisj dLt body ρ t
      xs hinj hOuter hDisj hLt hDefSymm) ?_
  have hcOuter := canonical_domain_eq O dOuter ρ t hOuter
  have hcDisj := fun i => canonical_domain_eq O dDisj (ρ.push {xs i}) t (hDisj i)
  have hcLt := fun i => canonical_domain_eq O dLt (ρ.push {xs i}) t (hLt i)
  cases s with
  | true =>
    have h1 : (Formula.quant .all dOuter (.quant .all dDisj body)).denote τ O.canonical true ρ t ↔
        ∀ i j : Fin m, i ≠ j → body.denote τ O.canonical true ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, ↓reduceIte, hcOuter]
      constructor
      · intro h i j hij
        have hi := h (xs i) ⟨i, rfl⟩
        rw [hcDisj i] at hi
        exact hi (xs j) ⟨⟨j, rfl⟩, fun he => hij (hinj he.symm)⟩
      · rintro h _ ⟨i, rfl⟩
        rw [hcDisj i]
        rintro _ ⟨⟨j, rfl⟩, hne⟩
        exact h i j (fun he => hne (congrArg xs he.symm))
    have h2 : (Formula.quant .all dOuter (.quant .all dLt body)).denote τ O.canonical true ρ t ↔
        ∀ i j : Fin m, i < j → body.denote τ O.canonical true ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, ↓reduceIte, hcOuter]
      constructor
      · intro h i j hij
        have hi := h (xs i) ⟨i, rfl⟩
        rw [hcLt i] at hi
        exact hi (xs j) ⟨j, hij, rfl⟩
      · rintro h _ ⟨i, rfl⟩
        rw [hcLt i]
        rintro _ ⟨j, hij, rfl⟩
        exact h i j hij
    rw [h1, h2]
    exact disj_all_symm_iff_lt (fun i j => by
      by_cases hij : i = j
      · subst hij; exact Iff.rfl
      · exact hTruthSymm true (xs i) ⟨i, rfl⟩ (xs j) ⟨j, rfl⟩ (fun he => hij (hinj he)))
  | false =>
    have h1 : (Formula.quant .all dOuter (.quant .all dDisj body)).denote τ O.canonical false ρ t ↔
        ∃ i j : Fin m, i ≠ j ∧ body.denote τ O.canonical false ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, Bool.false_eq_true, ↓reduceIte, hcOuter]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, y, hy, hb⟩
        rw [hcDisj i] at hy
        rcases hy with ⟨⟨j, rfl⟩, hne⟩
        exact ⟨i, j, fun he => hne (congrArg xs he.symm), hb⟩
      · rintro ⟨i, j, hij, hb⟩
        refine ⟨xs i, ⟨i, rfl⟩, xs j, ?_, hb⟩
        rw [hcDisj i]
        exact ⟨⟨j, rfl⟩, fun he => hij (hinj he.symm)⟩
    have h2 : (Formula.quant .all dOuter (.quant .all dLt body)).denote τ O.canonical false ρ t ↔
        ∃ i j : Fin m, i < j ∧ body.denote τ O.canonical false ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, Bool.false_eq_true, ↓reduceIte, hcOuter]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, y, hy, hb⟩
        rw [hcLt i] at hy
        rcases hy with ⟨j, hij, rfl⟩
        exact ⟨i, j, hij, hb⟩
      · rintro ⟨i, j, hij, hb⟩
        refine ⟨xs i, ⟨i, rfl⟩, xs j, ?_, hb⟩
        rw [hcLt i]
        exact ⟨j, hij, rfl⟩
    rw [h1, h2]
    exact disj_some_symm_iff_lt (fun i j => by
      by_cases hij : i = j
      · subst hij; exact Iff.rfl
      · exact hTruthSymm false (xs i) ⟨i, rfl⟩ (xs j) ⟨j, rfl⟩ (fun he => hij (hinj he)))

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Non-disjoint `all` symmetric-pair folding under D3 strict `Satisfies` (both
source signs): requires BOTH signed truth symmetry AND definedness symmetry. -/
theorem quant_all_nonDisj_symm_fold_satisfies (τ : Trace C U) (O : PartialObservation A D U)
    (dOuter : D n) (dAll dLe : D (n + 1)) (body : Formula A D (n + 2))
    (s : Bool) (ρ : Environment U n) (t : Nat) (xs : Fin m → U)
    (hOuter : O.domain dOuter ρ t = some (Set.range xs))
    (hAll : ∀ i : Fin m, O.domain dAll (ρ.push {xs i}) t = some (Set.range xs))
    (hLe : ∀ i : Fin m, O.domain dLe (ρ.push {xs i}) t = some {y | ∃ j : Fin m, i ≤ j ∧ y = xs j})
    (hTruthSymm : BodyTruthSymm τ O.canonical body ρ t (Set.range xs))
    (hDefSymm : BodyDefinedSymm τ O body ρ t (Set.range xs)) :
    (Formula.quant .all dOuter (.quant .all dAll body)).Satisfies τ O s ρ t ↔
      (Formula.quant .all dOuter (.quant .all dLe body)).Satisfies τ O s ρ t := by
  refine and_congr
    (quant2_nonDisj_defined_symm_fold_iff τ O .all .all dOuter dAll dLe body ρ t
      xs hOuter hAll hLe hDefSymm) ?_
  have hcOuter := canonical_domain_eq O dOuter ρ t hOuter
  have hcAll := fun i => canonical_domain_eq O dAll (ρ.push {xs i}) t (hAll i)
  have hcLe := fun i => canonical_domain_eq O dLe (ρ.push {xs i}) t (hLe i)
  cases s with
  | true =>
    have h1 : (Formula.quant .all dOuter (.quant .all dAll body)).denote τ O.canonical true ρ t ↔
        ∀ i j : Fin m, body.denote τ O.canonical true ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, ↓reduceIte, hcOuter]
      constructor
      · intro h i j
        have hi := h (xs i) ⟨i, rfl⟩
        rw [hcAll i] at hi
        exact hi (xs j) ⟨j, rfl⟩
      · rintro h _ ⟨i, rfl⟩
        rw [hcAll i]
        rintro _ ⟨j, rfl⟩
        exact h i j
    have h2 : (Formula.quant .all dOuter (.quant .all dLe body)).denote τ O.canonical true ρ t ↔
        ∀ i j : Fin m, i ≤ j → body.denote τ O.canonical true ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, ↓reduceIte, hcOuter]
      constructor
      · intro h i j hij
        have hi := h (xs i) ⟨i, rfl⟩
        rw [hcLe i] at hi
        exact hi (xs j) ⟨j, hij, rfl⟩
      · rintro h _ ⟨i, rfl⟩
        rw [hcLe i]
        rintro _ ⟨j, hij, rfl⟩
        exact h i j hij
    rw [h1, h2]
    exact nonDisj_all_symm_iff_le (fun i j => hTruthSymm true (xs i) ⟨i, rfl⟩ (xs j) ⟨j, rfl⟩)
  | false =>
    have h1 : (Formula.quant .all dOuter (.quant .all dAll body)).denote τ O.canonical false ρ t ↔
        ∃ i j : Fin m, body.denote τ O.canonical false ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, Bool.false_eq_true, ↓reduceIte, hcOuter]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, y, hy, hb⟩
        rw [hcAll i] at hy
        rcases hy with ⟨j, rfl⟩
        exact ⟨i, j, hb⟩
      · rintro ⟨i, j, hb⟩
        refine ⟨xs i, ⟨i, rfl⟩, xs j, ?_, hb⟩
        rw [hcAll i]
        exact ⟨j, rfl⟩
    have h2 : (Formula.quant .all dOuter (.quant .all dLe body)).denote τ O.canonical false ρ t ↔
        ∃ i j : Fin m, i ≤ j ∧ body.denote τ O.canonical false ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, Bool.false_eq_true, ↓reduceIte, hcOuter]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, y, hy, hb⟩
        rw [hcLe i] at hy
        rcases hy with ⟨j, hij, rfl⟩
        exact ⟨i, j, hij, hb⟩
      · rintro ⟨i, j, hij, hb⟩
        refine ⟨xs i, ⟨i, rfl⟩, xs j, ?_, hb⟩
        rw [hcLe i]
        exact ⟨j, hij, rfl⟩
    rw [h1, h2]
    exact nonDisj_some_symm_iff_le (fun i j => hTruthSymm false (xs i) ⟨i, rfl⟩ (xs j) ⟨j, rfl⟩)

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Disjoint `some` symmetric-pair folding under D3 strict `Satisfies` (both
source signs). -/
theorem quant_some_disj_symm_fold_satisfies (τ : Trace C U) (O : PartialObservation A D U)
    (dOuter : D n) (dDisj dLt : D (n + 1)) (body : Formula A D (n + 2))
    (s : Bool) (ρ : Environment U n) (t : Nat)
    (xs : Fin m → U) (hinj : Function.Injective xs)
    (hOuter : O.domain dOuter ρ t = some (Set.range xs))
    (hDisj : ∀ i : Fin m, O.domain dDisj (ρ.push {xs i}) t = some (Set.range xs \ {xs i}))
    (hLt : ∀ i : Fin m, O.domain dLt (ρ.push {xs i}) t = some {y | ∃ j : Fin m, i < j ∧ y = xs j})
    (hTruthSymm : BodyDisjTruthSymm τ O.canonical body ρ t (Set.range xs))
    (hDefSymm : BodyDisjDefinedSymm τ O body ρ t (Set.range xs)) :
    (Formula.quant .some dOuter (.quant .some dDisj body)).Satisfies τ O s ρ t ↔
      (Formula.quant .some dOuter (.quant .some dLt body)).Satisfies τ O s ρ t := by
  refine and_congr
    (quant2_disj_defined_symm_fold_iff τ O .some .some dOuter dDisj dLt body ρ t
      xs hinj hOuter hDisj hLt hDefSymm) ?_
  have hcOuter := canonical_domain_eq O dOuter ρ t hOuter
  have hcDisj := fun i => canonical_domain_eq O dDisj (ρ.push {xs i}) t (hDisj i)
  have hcLt := fun i => canonical_domain_eq O dLt (ρ.push {xs i}) t (hLt i)
  cases s with
  | true =>
    have h1 : (Formula.quant .some dOuter (.quant .some dDisj body)).denote τ O.canonical true ρ t ↔
        ∃ i j : Fin m, i ≠ j ∧ body.denote τ O.canonical true ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, ↓reduceIte, hcOuter]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, y, hy, hb⟩
        rw [hcDisj i] at hy
        rcases hy with ⟨⟨j, rfl⟩, hne⟩
        exact ⟨i, j, fun he => hne (congrArg xs he.symm), hb⟩
      · rintro ⟨i, j, hij, hb⟩
        refine ⟨xs i, ⟨i, rfl⟩, xs j, ?_, hb⟩
        rw [hcDisj i]
        exact ⟨⟨j, rfl⟩, fun he => hij (hinj he.symm)⟩
    have h2 : (Formula.quant .some dOuter (.quant .some dLt body)).denote τ O.canonical true ρ t ↔
        ∃ i j : Fin m, i < j ∧ body.denote τ O.canonical true ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, ↓reduceIte, hcOuter]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, y, hy, hb⟩
        rw [hcLt i] at hy
        rcases hy with ⟨j, hij, rfl⟩
        exact ⟨i, j, hij, hb⟩
      · rintro ⟨i, j, hij, hb⟩
        refine ⟨xs i, ⟨i, rfl⟩, xs j, ?_, hb⟩
        rw [hcLt i]
        exact ⟨j, hij, rfl⟩
    rw [h1, h2]
    exact disj_some_symm_iff_lt (fun i j => by
      by_cases hij : i = j
      · subst hij; exact Iff.rfl
      · exact hTruthSymm true (xs i) ⟨i, rfl⟩ (xs j) ⟨j, rfl⟩ (fun he => hij (hinj he)))
  | false =>
    have h1 : (Formula.quant .some dOuter (.quant .some dDisj body)).denote τ O.canonical false ρ t ↔
        ∀ i j : Fin m, i ≠ j → body.denote τ O.canonical false ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, Bool.false_eq_true, ↓reduceIte, hcOuter]
      constructor
      · intro h i j hij
        have hi := h (xs i) ⟨i, rfl⟩
        rw [hcDisj i] at hi
        exact hi (xs j) ⟨⟨j, rfl⟩, fun he => hij (hinj he.symm)⟩
      · rintro h _ ⟨i, rfl⟩
        rw [hcDisj i]
        rintro _ ⟨⟨j, rfl⟩, hne⟩
        exact h i j (fun he => hne (congrArg xs he.symm))
    have h2 : (Formula.quant .some dOuter (.quant .some dLt body)).denote τ O.canonical false ρ t ↔
        ∀ i j : Fin m, i < j → body.denote τ O.canonical false ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, Bool.false_eq_true, ↓reduceIte, hcOuter]
      constructor
      · intro h i j hij
        have hi := h (xs i) ⟨i, rfl⟩
        rw [hcLt i] at hi
        exact hi (xs j) ⟨j, hij, rfl⟩
      · rintro h _ ⟨i, rfl⟩
        rw [hcLt i]
        rintro _ ⟨j, hij, rfl⟩
        exact h i j hij
    rw [h1, h2]
    exact disj_all_symm_iff_lt (fun i j => by
      by_cases hij : i = j
      · subst hij; exact Iff.rfl
      · exact hTruthSymm false (xs i) ⟨i, rfl⟩ (xs j) ⟨j, rfl⟩ (fun he => hij (hinj he)))

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Non-disjoint `some` symmetric-pair folding under D3 strict `Satisfies` (both
source signs). -/
theorem quant_some_nonDisj_symm_fold_satisfies (τ : Trace C U) (O : PartialObservation A D U)
    (dOuter : D n) (dAll dLe : D (n + 1)) (body : Formula A D (n + 2))
    (s : Bool) (ρ : Environment U n) (t : Nat) (xs : Fin m → U)
    (hOuter : O.domain dOuter ρ t = some (Set.range xs))
    (hAll : ∀ i : Fin m, O.domain dAll (ρ.push {xs i}) t = some (Set.range xs))
    (hLe : ∀ i : Fin m, O.domain dLe (ρ.push {xs i}) t = some {y | ∃ j : Fin m, i ≤ j ∧ y = xs j})
    (hTruthSymm : BodyTruthSymm τ O.canonical body ρ t (Set.range xs))
    (hDefSymm : BodyDefinedSymm τ O body ρ t (Set.range xs)) :
    (Formula.quant .some dOuter (.quant .some dAll body)).Satisfies τ O s ρ t ↔
      (Formula.quant .some dOuter (.quant .some dLe body)).Satisfies τ O s ρ t := by
  refine and_congr
    (quant2_nonDisj_defined_symm_fold_iff τ O .some .some dOuter dAll dLe body ρ t
      xs hOuter hAll hLe hDefSymm) ?_
  have hcOuter := canonical_domain_eq O dOuter ρ t hOuter
  have hcAll := fun i => canonical_domain_eq O dAll (ρ.push {xs i}) t (hAll i)
  have hcLe := fun i => canonical_domain_eq O dLe (ρ.push {xs i}) t (hLe i)
  cases s with
  | true =>
    have h1 : (Formula.quant .some dOuter (.quant .some dAll body)).denote τ O.canonical true ρ t ↔
        ∃ i j : Fin m, body.denote τ O.canonical true ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, ↓reduceIte, hcOuter]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, y, hy, hb⟩
        rw [hcAll i] at hy
        rcases hy with ⟨j, rfl⟩
        exact ⟨i, j, hb⟩
      · rintro ⟨i, j, hb⟩
        refine ⟨xs i, ⟨i, rfl⟩, xs j, ?_, hb⟩
        rw [hcAll i]
        exact ⟨j, rfl⟩
    have h2 : (Formula.quant .some dOuter (.quant .some dLe body)).denote τ O.canonical true ρ t ↔
        ∃ i j : Fin m, i ≤ j ∧ body.denote τ O.canonical true ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, ↓reduceIte, hcOuter]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, y, hy, hb⟩
        rw [hcLe i] at hy
        rcases hy with ⟨j, hij, rfl⟩
        exact ⟨i, j, hij, hb⟩
      · rintro ⟨i, j, hij, hb⟩
        refine ⟨xs i, ⟨i, rfl⟩, xs j, ?_, hb⟩
        rw [hcLe i]
        exact ⟨j, hij, rfl⟩
    rw [h1, h2]
    exact nonDisj_some_symm_iff_le (fun i j => hTruthSymm true (xs i) ⟨i, rfl⟩ (xs j) ⟨j, rfl⟩)
  | false =>
    have h1 : (Formula.quant .some dOuter (.quant .some dAll body)).denote τ O.canonical false ρ t ↔
        ∀ i j : Fin m, body.denote τ O.canonical false ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, Bool.false_eq_true, ↓reduceIte, hcOuter]
      constructor
      · intro h i j
        have hi := h (xs i) ⟨i, rfl⟩
        rw [hcAll i] at hi
        exact hi (xs j) ⟨j, rfl⟩
      · rintro h _ ⟨i, rfl⟩
        rw [hcAll i]
        rintro _ ⟨j, rfl⟩
        exact h i j
    have h2 : (Formula.quant .some dOuter (.quant .some dLe body)).denote τ O.canonical false ρ t ↔
        ∀ i j : Fin m, i ≤ j → body.denote τ O.canonical false ((ρ.push {xs i}).push {xs j}) t := by
      simp only [denote, Bool.false_eq_true, ↓reduceIte, hcOuter]
      constructor
      · intro h i j hij
        have hi := h (xs i) ⟨i, rfl⟩
        rw [hcLe i] at hi
        exact hi (xs j) ⟨j, hij, rfl⟩
      · rintro h _ ⟨i, rfl⟩
        rw [hcLe i]
        rintro _ ⟨j, hij, rfl⟩
        exact h i j hij
    rw [h1, h2]
    exact nonDisj_all_symm_iff_le (fun i j => hTruthSymm false (xs i) ⟨i, rfl⟩ (xs j) ⟨j, rfl⟩)

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Disjoint `no` (`no disj u; v | body`, desugared as `no u | some v ≠ u | body`)
symmetric-pair folding under D3 strict `Satisfies` (both source signs). -/
theorem quant_no_disj_symm_fold_satisfies (τ : Trace C U) (O : PartialObservation A D U)
    (dOuter : D n) (dDisj dLt : D (n + 1)) (body : Formula A D (n + 2))
    (s : Bool) (ρ : Environment U n) (t : Nat)
    (xs : Fin m → U) (hinj : Function.Injective xs)
    (hOuter : O.domain dOuter ρ t = some (Set.range xs))
    (hDisj : ∀ i : Fin m, O.domain dDisj (ρ.push {xs i}) t = some (Set.range xs \ {xs i}))
    (hLt : ∀ i : Fin m, O.domain dLt (ρ.push {xs i}) t = some {y | ∃ j : Fin m, i < j ∧ y = xs j})
    (hTruthSymm : BodyDisjTruthSymm τ O.canonical body ρ t (Set.range xs))
    (hDefSymm : BodyDisjDefinedSymm τ O body ρ t (Set.range xs)) :
    (Formula.quant .no dOuter (.quant .some dDisj body)).Satisfies τ O s ρ t ↔
      (Formula.quant .no dOuter (.quant .some dLt body)).Satisfies τ O s ρ t := by
  have hdual : ∀ (d : D (n + 1)),
      (Formula.quant .no dOuter (.quant .some d body)).Satisfies τ O s ρ t ↔
        (Formula.quant .some dOuter (.quant .some d body)).Satisfies τ O (!s) ρ t := by
    intro d
    cases s <;> rfl
  rw [hdual dDisj, hdual dLt]
  exact quant_some_disj_symm_fold_satisfies τ O dOuter dDisj dLt body (!s) ρ t
    xs hinj hOuter hDisj hLt hTruthSymm hDefSymm

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Non-disjoint `no` (`no u; v | body`, desugared as `no u | some v | body`)
symmetric-pair folding under D3 strict `Satisfies` (both source signs). -/
theorem quant_no_nonDisj_symm_fold_satisfies (τ : Trace C U) (O : PartialObservation A D U)
    (dOuter : D n) (dAll dLe : D (n + 1)) (body : Formula A D (n + 2))
    (s : Bool) (ρ : Environment U n) (t : Nat) (xs : Fin m → U)
    (hOuter : O.domain dOuter ρ t = some (Set.range xs))
    (hAll : ∀ i : Fin m, O.domain dAll (ρ.push {xs i}) t = some (Set.range xs))
    (hLe : ∀ i : Fin m, O.domain dLe (ρ.push {xs i}) t = some {y | ∃ j : Fin m, i ≤ j ∧ y = xs j})
    (hTruthSymm : BodyTruthSymm τ O.canonical body ρ t (Set.range xs))
    (hDefSymm : BodyDefinedSymm τ O body ρ t (Set.range xs)) :
    (Formula.quant .no dOuter (.quant .some dAll body)).Satisfies τ O s ρ t ↔
      (Formula.quant .no dOuter (.quant .some dLe body)).Satisfies τ O s ρ t := by
  have hdual : ∀ (d : D (n + 1)),
      (Formula.quant .no dOuter (.quant .some d body)).Satisfies τ O s ρ t ↔
        (Formula.quant .some dOuter (.quant .some d body)).Satisfies τ O (!s) ρ t := by
    intro d
    cases s <;> rfl
  rw [hdual dAll, hdual dLe]
  exact quant_some_nonDisj_symm_fold_satisfies τ O dOuter dAll dLe body (!s) ρ t
    xs hOuter hAll hLe hTruthSymm hDefSymm

/-! ### Disjoint guard (`u ≠ v => body`) vs domain restriction (`v ∈ S \ {u}`) -/

-- [proof->req~behavioral-reference-atoms~1]
/-- Under strict D3 semantics, rewriting `all u ∈ S | all v ∈ S | (u ≠ v => body)`
into domain-restricted `all u ∈ S | all v ∈ S \ {u} | body` preserves `Satisfies`
in BOTH source signs when `body` is defined on all diagonal pairs `(u, u)`.
If `body(u, u)` is undefined (e.g., `10 / (u - v) > 0`), the guarded form is
undefined while the domain-restricted `disj` form never evaluates `(u, u)`. -/
theorem quant_all_disj_guard_vs_domain_satisfies (τ : Trace C U) (O : PartialObservation A D U)
    (dOuter : D n) (dAll dDisj : D (n + 1)) (neqAtom : A (n + 2))
    (body : Formula A D (n + 2)) (s : Bool) (ρ : Environment U n) (t : Nat)
    {S : Set U}
    (hOuter : O.domain dOuter ρ t = some S)
    (hAll : ∀ a ∈ S, O.domain dAll (ρ.push {a}) t = some S)
    (hDisj : ∀ a ∈ S, O.domain dDisj (ρ.push {a}) t = some (S \ {a}))
    (hNeq : ∀ a ∈ S, ∀ b ∈ S,
      O.atom neqAtom ((ρ.push {a}).push {b}) t = some (a ≠ b))
    (hDiagDef : ∀ a ∈ S, body.Defined τ O ((ρ.push {a}).push {a}) t) :
    (Formula.quant .all dOuter (.quant .all dAll (.implies (.atom neqAtom) body))).Satisfies
        τ O s ρ t ↔
      (Formula.quant .all dOuter (.quant .all dDisj body)).Satisfies τ O s ρ t := by
  have hcOuter := canonical_domain_eq O dOuter ρ t hOuter
  have hcAll := fun a ha => canonical_domain_eq O dAll (ρ.push {a}) t (hAll a ha)
  have hcDisj := fun a ha => canonical_domain_eq O dDisj (ρ.push {a}) t (hDisj a ha)
  have hdef :
      (Formula.quant .all dOuter (.quant .all dAll (.implies (.atom neqAtom) body))).Defined
          τ O ρ t ↔
        (Formula.quant .all dOuter (.quant .all dDisj body)).Defined τ O ρ t := by
    simp only [Defined, hOuter, Option.some.injEq, exists_eq_left']
    constructor
    · intro h a ha
      obtain ⟨T, hT, hall⟩ := h a ha
      rw [hAll a ha] at hT
      cases hT
      exact ⟨S \ {a}, hDisj a ha, fun b hb => (hall b hb.1).2⟩
    · intro h a ha
      obtain ⟨T, hT, hdisj⟩ := h a ha
      rw [hDisj a ha] at hT
      cases hT
      refine ⟨S, hAll a ha, fun b hb => ⟨⟨a ≠ b, hNeq a ha b hb⟩, ?_⟩⟩
      by_cases hab : b = a
      · subst hab; exact hDiagDef b hb
      · exact hdisj b ⟨hb, hab⟩
  have hden :
      (Formula.quant .all dOuter (.quant .all dAll (.implies (.atom neqAtom) body))).denote
          τ O.canonical s ρ t ↔
        (Formula.quant .all dOuter (.quant .all dDisj body)).denote τ O.canonical s ρ t := by
    cases s with
    | true =>
      simp only [denote, ↓reduceIte, hcOuter]
      constructor
      · intro h a ha
        have hi := h a ha
        rw [hcAll a ha] at hi
        rw [hcDisj a ha]
        rintro b ⟨hb, hba⟩
        have hba' : a ≠ b := fun he => hba he.symm
        rcases hi b hb with hnot | hbody
        · simp [polarity, PartialObservation.canonical, PartialObservation.complete,
            hNeq a ha b hb, hba'] at hnot
        · exact hbody
      · intro h a ha
        have hi := h a ha
        rw [hcDisj a ha] at hi
        rw [hcAll a ha]
        intro b hb
        by_cases hba : b = a
        · subst hba
          left
          simp [polarity, PartialObservation.canonical, PartialObservation.complete,
            hNeq b hb b hb]
        · exact Or.inr (hi b ⟨hb, hba⟩)
    | false =>
      simp only [denote, Bool.false_eq_true, ↓reduceIte, hcOuter]
      constructor
      · rintro ⟨a, ha, b, hb, hneq, hbf⟩
        rw [hcAll a ha] at hb
        have hab : a ≠ b := by
          simpa [polarity, PartialObservation.canonical, PartialObservation.complete,
            hNeq a ha b hb] using hneq
        refine ⟨a, ha, b, ?_, hbf⟩
        rw [hcDisj a ha]
        exact ⟨hb, fun he => hab he.symm⟩
      · rintro ⟨a, ha, b, hb, hbf⟩
        rw [hcDisj a ha] at hb
        rcases hb with ⟨hbS, hba⟩
        refine ⟨a, ha, b, ?_, ?_, hbf⟩
        · rw [hcAll a ha]; exact hbS
        · simp [polarity, PartialObservation.canonical, PartialObservation.complete,
            hNeq a ha b hbS, Ne.symm hba]
  exact and_congr hdef hden

/-! ### Composed symmetric-pair folding + dead-pair pruning -/

-- [proof->req~behavioral-formula-denotation~1]
-- [proof->req~behavioral-reference-atoms~1]
/-- Composing symmetric-pair folding (`i ≠ j` → `i < j`) with dead-pair pruning
(dropping upper-triangular pairs where `g` is statically false) preserves
`Satisfies` in BOTH source signs when:
1. `g => b` is truth-symmetric and definedness-symmetric on distinct pairs, and
2. `b` is defined on every pruned dead pair (`i < j`, `¬ alive i j`). -/
theorem quant_all_disj_symm_fold_and_prune_satisfies (τ : Trace C U) (O : PartialObservation A D U)
    (dOuter : D n) (dDisj dLt dAliveLt : D (n + 1))
    (g : A (n + 2)) (b : Formula A D (n + 2))
    (s : Bool) (ρ : Environment U n) (t : Nat)
    (xs : Fin m → U) (hinj : Function.Injective xs)
    (alive : Fin m → Fin m → Prop)
    (hOuter : O.domain dOuter ρ t = some (Set.range xs))
    (hDisj : ∀ i : Fin m, O.domain dDisj (ρ.push {xs i}) t = some (Set.range xs \ {xs i}))
    (hLt : ∀ i : Fin m, O.domain dLt (ρ.push {xs i}) t = some {y | ∃ j : Fin m, i < j ∧ y = xs j})
    (hAliveLt : ∀ i : Fin m, O.domain dAliveLt (ρ.push {xs i}) t =
      some {y | ∃ j : Fin m, i < j ∧ alive i j ∧ y = xs j})
    (hTruthSymm : BodyDisjTruthSymm τ O.canonical (.implies (.atom g) b) ρ t (Set.range xs))
    (hDefSymm : BodyDisjDefinedSymm τ O (.implies (.atom g) b) ρ t (Set.range xs))
    (hDeadGuard : ∀ i j : Fin m, i < j → ¬ alive i j →
      O.atom g ((ρ.push {xs i}).push {xs j}) t = some False)
    (hDeadBodyDef : ∀ i j : Fin m, i < j → ¬ alive i j →
      b.Defined τ O ((ρ.push {xs i}).push {xs j}) t) :
    (Formula.quant .all dOuter (.quant .all dDisj (.implies (.atom g) b))).Satisfies τ O s ρ t ↔
      (Formula.quant .all dOuter (.quant .all dAliveLt (.implies (.atom g) b))).Satisfies
        τ O s ρ t := by
  have hfold := quant_all_disj_symm_fold_satisfies τ O dOuter dDisj dLt (.implies (.atom g) b)
    s ρ t xs hinj hOuter hDisj hLt hTruthSymm hDefSymm
  rw [hfold]
  have hcOuter := canonical_domain_eq O dOuter ρ t hOuter
  have hinnerDef : ∀ i : Fin m,
      (Formula.quant .all dLt (.implies (.atom g) b)).Defined τ O (ρ.push {xs i}) t ↔
        (Formula.quant .all dAliveLt (.implies (.atom g) b)).Defined τ O (ρ.push {xs i}) t := by
    intro i
    simp only [Defined, hLt i, hAliveLt i, Option.some.injEq, exists_eq_left']
    constructor
    · rintro h _ ⟨j, hij, _, rfl⟩; exact h (xs j) ⟨j, hij, rfl⟩
    · rintro h _ ⟨j, hij, rfl⟩
      by_cases ha : alive i j
      · exact h (xs j) ⟨j, hij, ha, rfl⟩
      · exact ⟨⟨False, hDeadGuard i j hij ha⟩, hDeadBodyDef i j hij ha⟩
  have houterDef :
      (Formula.quant .all dOuter (.quant .all dLt (.implies (.atom g) b))).Defined τ O ρ t ↔
        (Formula.quant .all dOuter (.quant .all dAliveLt (.implies (.atom g) b))).Defined τ O ρ t := by
    simp only [Defined, hOuter, Option.some.injEq, exists_eq_left']
    constructor
    · rintro h _ ⟨i, rfl⟩; exact (hinnerDef i).mp (h (xs i) ⟨i, rfl⟩)
    · rintro h _ ⟨i, rfl⟩; exact (hinnerDef i).mpr (h (xs i) ⟨i, rfl⟩)
  refine and_congr houterDef ?_
  cases s with
  | true =>
    simp only [denote, ↓reduceIte, hcOuter]
    constructor
    · rintro h _ ⟨i, rfl⟩
      have hi := h (xs i) ⟨i, rfl⟩
      have hcLt := canonical_domain_eq O dLt (ρ.push {xs i}) t (hLt i)
      have hcAlive := canonical_domain_eq O dAliveLt (ρ.push {xs i}) t (hAliveLt i)
      simp only [hcLt, hcAlive] at hi ⊢
      rintro _ ⟨j, hij, _, rfl⟩
      exact hi (xs j) ⟨j, hij, rfl⟩
    · rintro h _ ⟨i, rfl⟩
      have hi := h (xs i) ⟨i, rfl⟩
      have hcLt := canonical_domain_eq O dLt (ρ.push {xs i}) t (hLt i)
      have hcAlive := canonical_domain_eq O dAliveLt (ρ.push {xs i}) t (hAliveLt i)
      simp only [hcLt, hcAlive] at hi ⊢
      rintro _ ⟨j, hij, rfl⟩
      by_cases ha : alive i j
      · exact hi (xs j) ⟨j, hij, ha, rfl⟩
      · obtain ⟨_, hpos, hneg⟩ := atom_some_false_denote τ O g ((ρ.push {xs i}).push {xs j}) t
          (hDeadGuard i j hij ha)
        exact (implies_shortCircuit_denote τ O.canonical (.atom g) b true
          ((ρ.push {xs i}).push {xs j}) t hpos hneg).mpr trivial
  | false =>
    simp only [denote, Bool.false_eq_true, ↓reduceIte, hcOuter]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      have hcLt := canonical_domain_eq O dLt (ρ.push {xs i}) t (hLt i)
      have hcAlive := canonical_domain_eq O dAliveLt (ρ.push {xs i}) t (hAliveLt i)
      simp only [hcLt] at hi
      rcases hi with ⟨_, ⟨j, hij, rfl⟩, hbf⟩
      by_cases ha : alive i j
      · refine ⟨xs i, ⟨i, rfl⟩, ?_⟩
        simp only [hcAlive]
        exact ⟨xs j, ⟨j, hij, ha, rfl⟩, hbf⟩
      · obtain ⟨_, hpos, hneg⟩ := atom_some_false_denote τ O g ((ρ.push {xs i}).push {xs j}) t
          (hDeadGuard i j hij ha)
        have hfalse := (implies_shortCircuit_denote τ O.canonical (.atom g) b false
          ((ρ.push {xs i}).push {xs j}) t hpos hneg).mp hbf
        simp [denote, polarity] at hfalse
    · rintro ⟨_, ⟨i, rfl⟩, hi⟩
      have hcLt := canonical_domain_eq O dLt (ρ.push {xs i}) t (hLt i)
      have hcAlive := canonical_domain_eq O dAliveLt (ρ.push {xs i}) t (hAliveLt i)
      simp only [hcAlive] at hi
      rcases hi with ⟨_, ⟨j, hij, _, rfl⟩, hbf⟩
      refine ⟨xs i, ⟨i, rfl⟩, ?_⟩
      simp only [hcLt]
      exact ⟨xs j, ⟨j, hij, rfl⟩, hbf⟩

end FormulaPairFolding

/-! ## Section 4: Three concrete soundness boundaries -/

section SoundnessBoundaries

/-! ### Boundary 1: `one` and `lone` counting quantifiers fail under pair folding -/

section CountingQuantifierBoundary
variable {U : Type u}

-- [proof->req~behavioral-formula-denotation~1]
/-- Universal impossibility for `one disj u; v | P u v` on any symmetric
predicate `P`: every satisfying ordered distinct pair `(u, v)` has a distinct
twin `(v, u)`, so the satisfying ordered pair count can never be `1`. -/
theorem one_disj_symm_always_false (S : Set U) {P : U → U → Prop}
    (hsymm : ∀ a b, P a b ↔ P b a) :
    ¬ Quantifier.one.eval {p : U × U | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2} (fun p => P p.1 p.2) := by
  rintro ⟨⟨a, b⟩, ⟨⟨ha, hb, hab⟩, hPab⟩, huniq⟩
  have hba : (b, a) ∈ {p : U × U | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2} ∧ P b a :=
    ⟨⟨hb, ha, hab.symm⟩, (hsymm a b).mp hPab⟩
  have heq := huniq (b, a) hba
  exact hab (congrArg Prod.fst heq).symm

-- [proof->req~behavioral-formula-denotation~1]
/-- For any symmetric predicate `P`, `lone disj u; v | P u v` collapses to
`no disj u; v | P u v` (0 pairs), NOT to `lone (i < j)` (≤ 1 unordered pair). -/
theorem lone_disj_symm_iff_no (S : Set U) {P : U → U → Prop}
    (hsymm : ∀ a b, P a b ↔ P b a) :
    Quantifier.lone.eval {p : U × U | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2} (fun p => P p.1 p.2) ↔
      Quantifier.no.eval {p : U × U | p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2} (fun p => P p.1 p.2) := by
  constructor
  · intro hlone
    rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hPab⟩
    have heq := hlone (a, b) ⟨ha, hb, hab⟩ (b, a) ⟨hb, ha, hab.symm⟩ hPab ((hsymm a b).mp hPab)
    exact hab (congrArg Prod.fst heq)
  · intro hno p hp _ _ hPp _
    exact (hno ⟨p, hp, hPp⟩).elim

-- [proof->req~behavioral-formula-denotation~1]
/-- Concrete 2-element separation for BOTH `one` and `lone`: on `{a, b}` with
`a ≠ b` and symmetric `P` holding on `(a, b)`, both `one disj` and `lone disj`
are FALSE (2 ordered pairs `(a, b)` and `(b, a)`), whereas the folded `i < j`
domain has only 1 pair `(a, b)` and makes BOTH `one` and `lone` TRUE! -/
theorem one_and_lone_disj_pair_fold_unsound {a b : U} (hab : a ≠ b)
    {P : U → U → Prop} (hsymm : ∀ x y, P x y ↔ P y x) (hPab : P a b) :
    let xs : Fin 2 → U := fun i => if i = 0 then a else b
    let disjPairs : Set (U × U) := {p | p.1 ∈ ({a, b} : Set U) ∧ p.2 ∈ ({a, b} : Set U) ∧ p.1 ≠ p.2}
    let foldPairs : Set (U × U) := {p | ∃ i j : Fin 2, i < j ∧ p = (xs i, xs j)}
    ¬ Quantifier.one.eval disjPairs (fun p => P p.1 p.2) ∧
    Quantifier.one.eval foldPairs (fun p => P p.1 p.2) ∧
    ¬ Quantifier.lone.eval disjPairs (fun p => P p.1 p.2) ∧
    Quantifier.lone.eval foldPairs (fun p => P p.1 p.2) := by
  intro xs disjPairs foldPairs
  have hfold_eq : foldPairs = {(a, b)} := by
    ext ⟨u, v⟩
    simp only [foldPairs, xs, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨i, j, hij, rfl, rfl⟩
      have hi : i = 0 := by omega
      have hj : j = 1 := by omega
      simp [hi, hj]
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, 1, by decide, rfl, rfl⟩
  have hnot_one : ¬ Quantifier.one.eval disjPairs (fun p => P p.1 p.2) :=
    one_disj_symm_always_false {a, b} hsymm
  have hone_fold : Quantifier.one.eval foldPairs (fun p => P p.1 p.2) := by
    rw [hfold_eq]
    refine ⟨(a, b), ⟨rfl, hPab⟩, ?_⟩
    rintro p ⟨hp, _⟩
    exact hp
  have hnot_lone : ¬ Quantifier.lone.eval disjPairs (fun p => P p.1 p.2) := by
    rw [lone_disj_symm_iff_no {a, b} hsymm]
    intro hno
    exact hno ⟨(a, b), ⟨Or.inl rfl, Or.inr rfl, hab⟩, hPab⟩
  have hlone_fold : Quantifier.lone.eval foldPairs (fun p => P p.1 p.2) := by
    rw [hfold_eq]
    intro p hp q hq _ _
    exact hp.trans hq.symm
  exact ⟨hnot_one, hone_fold, hnot_lone, hlone_fold⟩

-- [proof->req~behavioral-formula-denotation~1]
/-- Nested `Formula.quant .one` and `Formula.quant .lone` fail identically on
a 2-element domain `{a, b}` with `a ≠ b`:
- `one u | one v ≠ u | body`: unfolded has 2 satisfying outer bindings (`a` and
  `b`, FALSE), whereas folded `i < j` has only 1 (`a`, TRUE).
- `lone u | some v ≠ u | body`: unfolded has 2 satisfying outer bindings (`a`
  and `b`, FALSE), whereas folded `i < j` has only 1 (`a`, TRUE).
(Compare `one_and_lone_disj_pair_fold_unsound` for multi-variable pair-counting
`one`/`lone disj u; v | body`.) -/
theorem formula_one_and_lone_disj_fold_unsound {A D : Nat → Type} {C : Type} {n : Nat}
    (τ : Trace C U) (O : PartialObservation A D U)
    (dOuter : D n) (dDisj dLt : D (n + 1)) (body : Formula A D (n + 2))
    (ρ : Environment U n) (t : Nat)
    {a b : U} (hab : a ≠ b)
    (hOuter : O.domain dOuter ρ t = some {a, b})
    (hDisjA : O.domain dDisj (ρ.push {a}) t = some {b})
    (hDisjB : O.domain dDisj (ρ.push {b}) t = some {a})
    (hLtA : O.domain dLt (ρ.push {a}) t = some {b})
    (hLtB : O.domain dLt (ρ.push {b}) t = some ∅)
    (hDefAB : body.Defined τ O ((ρ.push {a}).push {b}) t)
    (hDefBA : body.Defined τ O ((ρ.push {b}).push {a}) t)
    (hRawAB : body.raw τ O.canonical ((ρ.push {a}).push {b}) t)
    (hRawBA : body.raw τ O.canonical ((ρ.push {b}).push {a}) t) :
    ¬ (Formula.quant .one dOuter (.quant .one dDisj body)).Satisfies τ O true ρ t ∧
    (Formula.quant .one dOuter (.quant .one dLt body)).Satisfies τ O true ρ t ∧
    ¬ (Formula.quant .lone dOuter (.quant .some dDisj body)).Satisfies τ O true ρ t ∧
    (Formula.quant .lone dOuter (.quant .some dLt body)).Satisfies τ O true ρ t := by
  have hcOuter := canonical_domain_eq O dOuter ρ t hOuter
  have hcDisjA := canonical_domain_eq O dDisj (ρ.push {a}) t hDisjA
  have hcDisjB := canonical_domain_eq O dDisj (ρ.push {b}) t hDisjB
  have hcLtA := canonical_domain_eq O dLt (ρ.push {a}) t hLtA
  have hcLtB := canonical_domain_eq O dLt (ρ.push {b}) t hLtB
  have hInnerOneDisjA : (Formula.quant .one dDisj body).raw τ O.canonical (ρ.push {a}) t := by
    simp only [Formula.raw, Quantifier.eval, hcDisjA]
    exact ⟨b, ⟨rfl, hRawAB⟩, fun y hy => hy.1⟩
  have hInnerOneDisjB : (Formula.quant .one dDisj body).raw τ O.canonical (ρ.push {b}) t := by
    simp only [Formula.raw, Quantifier.eval, hcDisjB]
    exact ⟨a, ⟨rfl, hRawBA⟩, fun y hy => hy.1⟩
  have hInnerOneLtA : (Formula.quant .one dLt body).raw τ O.canonical (ρ.push {a}) t := by
    simp only [Formula.raw, Quantifier.eval, hcLtA]
    exact ⟨b, ⟨rfl, hRawAB⟩, fun y hy => hy.1⟩
  have hInnerOneLtB : ¬ (Formula.quant .one dLt body).raw τ O.canonical (ρ.push {b}) t := by
    simp only [Formula.raw, Quantifier.eval, hcLtB]
    rintro ⟨y, ⟨hy, _⟩, _⟩
    exact hy
  have hInnerSomeDisjA : (Formula.quant .some dDisj body).raw τ O.canonical (ρ.push {a}) t := by
    simp only [Formula.raw, Quantifier.eval, hcDisjA]
    exact ⟨b, rfl, hRawAB⟩
  have hInnerSomeDisjB : (Formula.quant .some dDisj body).raw τ O.canonical (ρ.push {b}) t := by
    simp only [Formula.raw, Quantifier.eval, hcDisjB]
    exact ⟨a, rfl, hRawBA⟩
  have hInnerSomeLtB : ¬ (Formula.quant .some dLt body).raw τ O.canonical (ρ.push {b}) t := by
    simp only [Formula.raw, Quantifier.eval, hcLtB]
    rintro ⟨_, hy, _⟩
    exact hy
  have hDefLt : ∀ q₁ q₂ : Quantifier,
      (Formula.quant q₁ dOuter (.quant q₂ dLt body)).Defined τ O ρ t := by
    intro q₁ q₂
    refine ⟨{a, b}, hOuter, ?_⟩
    rintro x (rfl | rfl)
    · exact ⟨{b}, hLtA, fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hDefAB⟩
    · exact ⟨∅, hLtB, fun _ hy => hy.elim⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hsat
    have hden := hsat.2
    simp only [denote, polarity, ↓reduceIte, Quantifier.eval, hcOuter] at hden
    rcases hden with ⟨u, ⟨_, _⟩, huniq⟩
    have ha := huniq a ⟨Or.inl rfl, hInnerOneDisjA⟩
    have hb := huniq b ⟨Or.inr rfl, hInnerOneDisjB⟩
    exact hab (ha.trans hb.symm)
  · refine ⟨hDefLt .one .one, ?_⟩
    simp only [denote, polarity, ↓reduceIte, Quantifier.eval, hcOuter]
    refine ⟨a, ⟨Or.inl rfl, hInnerOneLtA⟩, ?_⟩
    rintro x ⟨rfl | rfl, hx⟩
    · rfl
    · exact (hInnerOneLtB hx).elim
  · intro hsat
    have hden := hsat.2
    simp only [denote, polarity, ↓reduceIte, Quantifier.eval, hcOuter] at hden
    exact hab (hden a (Or.inl rfl) b (Or.inr rfl) hInnerSomeDisjA hInnerSomeDisjB)
  · refine ⟨hDefLt .lone .some, ?_⟩
    simp only [denote, polarity, ↓reduceIte, Quantifier.eval, hcOuter]
    rintro x (rfl | rfl) y (rfl | rfl) hx hy
    · rfl
    · exact (hInnerSomeLtB hy).elim
    · exact (hInnerSomeLtB hx).elim
    · rfl

end CountingQuantifierBoundary

/-! ### Boundary 2: Truth-symmetric yet definedness-asymmetric body -/

section DefinednessAsymmetryBoundary
variable {A D : Nat → Type} {C : Type} {U : Type u} {n : Nat}

-- [proof->req~behavioral-reference-atoms~1]
/-- Folding a disjoint `all` quantifier over a 2-element domain `{xs 0, xs 1}`
is UNSOUND when the body is truth-symmetric in both signs yet defined on
`(xs 0, xs 1)` and undefined on `(xs 1, xs 0)`: the folded `i < j` form drops
`(xs 1, xs 0)` and satisfies `Satisfies true`, whereas the unfolded `i ≠ j`
form is undefined and fails `Satisfies` in BOTH source signs! -/
theorem truth_symm_defined_asymm_fold_unsound (τ : Trace C U) (O : PartialObservation A D U)
    (dOuter : D n) (dDisj dLt : D (n + 1)) (body : Formula A D (n + 2))
    (ρ : Environment U n) (t : Nat)
    (xs : Fin 2 → U) (hinj : Function.Injective xs)
    (hOuter : O.domain dOuter ρ t = some (Set.range xs))
    (hDisj : ∀ i : Fin 2, O.domain dDisj (ρ.push {xs i}) t = some (Set.range xs \ {xs i}))
    (hLt : ∀ i : Fin 2, O.domain dLt (ρ.push {xs i}) t = some {y | ∃ j : Fin 2, i < j ∧ y = xs j})
    (hTruthSymm : BodyDisjTruthSymm τ O.canonical body ρ t (Set.range xs))
    (hDef01 : body.Defined τ O ((ρ.push {xs 0}).push {xs 1}) t)
    (hTrue01 : body.denote τ O.canonical true ((ρ.push {xs 0}).push {xs 1}) t)
    (hUndef10 : ¬ body.Defined τ O ((ρ.push {xs 1}).push {xs 0}) t) :
    BodyDisjTruthSymm τ O.canonical body ρ t (Set.range xs) ∧
    (Formula.quant .all dOuter (.quant .all dLt body)).Satisfies τ O true ρ t ∧
    ¬ (Formula.quant .all dOuter (.quant .all dDisj body)).Satisfies τ O true ρ t ∧
    ¬ (Formula.quant .all dOuter (.quant .all dDisj body)).Satisfies τ O false ρ t := by
  have hcOuter := canonical_domain_eq O dOuter ρ t hOuter
  have hcLt := fun i => canonical_domain_eq O dLt (ρ.push {xs i}) t (hLt i)
  have hFoldDef : (Formula.quant .all dOuter (.quant .all dLt body)).Defined τ O ρ t := by
    refine ⟨Set.range xs, hOuter, ?_⟩
    rintro _ ⟨i, rfl⟩
    refine ⟨{y | ∃ j : Fin 2, i < j ∧ y = xs j}, hLt i, ?_⟩
    rintro _ ⟨j, hij, rfl⟩
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi; subst hj
    exact hDef01
  have hFoldDen : (Formula.quant .all dOuter (.quant .all dLt body)).denote τ O.canonical true ρ t := by
    simp only [denote, ↓reduceIte, hcOuter]
    rintro _ ⟨i, rfl⟩
    rw [hcLt i]
    rintro _ ⟨j, hij, rfl⟩
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi; subst hj
    exact hTrue01
  have hFullUndef : ¬ (Formula.quant .all dOuter (.quant .all dDisj body)).Defined τ O ρ t := by
    rintro ⟨S, hS, hall⟩
    rw [hOuter] at hS
    cases hS
    obtain ⟨T, hT, hinner⟩ := hall (xs 1) ⟨1, rfl⟩
    rw [hDisj 1] at hT
    cases hT
    have h01ne : xs 0 ≠ xs 1 := fun he => by
      have := hinj he; omega
    exact hUndef10 (hinner (xs 0) ⟨⟨0, rfl⟩, h01ne⟩)
  exact ⟨hTruthSymm, ⟨hFoldDef, hFoldDen⟩, undefined_neither τ O _ ρ t hFullUndef⟩

end DefinednessAsymmetryBoundary

/-! ### Boundary 3: Non-associative commutative operation breaking swap symmetry -/

section NonAssociativeBoundary

-- [proof->req~behavioral-formula-denotation~1]
/-- Positive algebraic rule: if a binary operation `op` is BOTH commutative AND
associative, then the 3-way left-associated expression `(u ⊗ c) ⊗ v` is
swap-symmetric in `(u, v)`. -/
theorem comm_assoc_swap_symm {α : Type*} (op : α → α → α)
    (hcomm : ∀ x y, op x y = op y x)
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z))
    (c u v : α) :
    op (op u c) v = op (op v c) u := by
  calc
    op (op u c) v = op v (op u c) := hcomm _ _
    _ = op v (op c u) := by rw [hcomm u c]
    _ = op (op v c) u := (hassoc v c u).symm

-- [impl->req~behavioral-reference-atoms~1]
/-- Fixed-point 1-decimal-digit half-up rounded multiplication on values scaled
by 10 (`round((x * y) / 10)`): models fixed-point decimal `product_values` on
`(0.4, 0.6, 0.7)` represented as `(4, 6, 7)`. -/
def roundMul10 (x y : Nat) : Nat := (x * y + 5) / 10

-- [impl->req~behavioral-reference-atoms~1]
/-- Signed `Int` version matching `Clafer.Behavioral.Arithmetic` (`Int.tdiv`) on
nonnegative scaled decimal values. -/
def roundMul10Int (x y : Int) : Int := (x * y + 5).tdiv 10

-- [proof->req~behavioral-formula-denotation~1]
/-- `roundMul10` is commutative: commutativity alone does NOT imply 3-way swap
symmetry! -/
theorem roundMul10_comm (x y : Nat) : roundMul10 x y = roundMul10 y x := by
  simp [roundMul10, Nat.mul_comm]

theorem roundMul10Int_comm (x y : Int) : roundMul10Int x y = roundMul10Int y x := by
  simp [roundMul10Int, Int.mul_comm]

-- [proof->req~behavioral-formula-denotation~1]
/-- Non-associativity witness: `(0.4 ⊗ 0.6) ⊗ 0.7 = 0.2 ⊗ 0.7 = 0.1`, whereas
`0.4 ⊗ (0.6 ⊗ 0.7) = 0.4 ⊗ 0.4 = 0.2`. -/
theorem roundMul10_not_assoc :
    roundMul10 (roundMul10 4 6) 7 = 1 ∧
    roundMul10 4 (roundMul10 6 7) = 2 ∧
    roundMul10 (roundMul10 4 6) 7 ≠ roundMul10 4 (roundMul10 6 7) := by
  decide

-- [proof->req~behavioral-formula-denotation~1]
/-- 3-way swap asymmetry witness (modeling non-associative decimal
`product_values ((u ++ c) ++ v)` with `c = 0.6`, `u = 0.4`, `v = 0.7`):
`(4 ⊗ 6) ⊗ 7 = 1 ≠ 2 = (7 ⊗ 6) ⊗ 4`. -/
theorem roundMul10_swap_asymm :
    roundMul10 (roundMul10 4 6) 7 = 1 ∧
    roundMul10 (roundMul10 7 6) 4 = 2 ∧
    roundMul10 (roundMul10 4 6) 7 ≠ roundMul10 (roundMul10 7 6) 4 := by
  decide

theorem roundMul10Int_swap_asymm :
    roundMul10Int (roundMul10Int 4 6) 7 = 1 ∧
    roundMul10Int (roundMul10Int 7 6) 4 = 2 ∧
    roundMul10Int (roundMul10Int 4 6) 7 ≠ roundMul10Int (roundMul10Int 7 6) 4 := by
  decide

-- [proof->req~behavioral-formula-denotation~1]
/-- Folding `all disj u; v : {4, 7} | ((u ⊗ 6) ⊗ v = 1)` to `i < j` is UNSOUND:
folded `i < j` checks only `(4, 7)` (gives `1 = 1`, TRUE), while unfolded
`i ≠ j` also checks `(7, 4)` (gives `2 = 1`, FALSE). -/
theorem roundMul10_disj_fold_unsound :
    let xs : Fin 2 → Nat := fun i => if i = 0 then 4 else 7
    let P : Nat → Nat → Prop := fun u v => roundMul10 (roundMul10 u 6) v = 1
    (∀ i j : Fin 2, i < j → P (xs i) (xs j)) ∧
    ¬ (∀ i j : Fin 2, i ≠ j → P (xs i) (xs j)) := by
  intro xs P
  constructor
  · intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi; subst hj
    decide
  · intro h
    have hbad : roundMul10 (roundMul10 7 6) 4 = 1 := h 1 0 (by decide)
    exact (by decide : roundMul10 (roundMul10 7 6) 4 ≠ 1) hbad

end NonAssociativeBoundary
end SoundnessBoundaries
end QuantifierPruning
end Clafer.Behavioral
