-- Standalone canonical Lean comparison oracle for bend/Clafer/Behavioral/IndexedSequence/Comparison.bend (#443).
import Clafer.Behavioral.IndexedSequenceExamples

open Clafer.Behavioral.IndexedSequence
open Clafer.Behavioral.IndexedSequenceExamples

private def accept {P : Prop} (_ : P) : Nat := 1
private def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [utest->req~behavioral-structural-compatibility~1]
-- [utest->req~behavioral-integer-aggregates~1]
def observations : List Nat :=
  [ -- 0. 2x3 row-major flattening bijection, partial trailing subscripts, and 0-sized dimension collapse
    accept (And.intro grid2x3_witness zero_dim_collapse_witness),
    -- 1. Balanced binary union agrees with indexed union, empty slice collapses to ∅, and relational join distributes
    accept balanced_union_and_join_witness,
    -- 2. Pairwise-disjoint slice [0..2]: cardinality 3 and sum 15 agree between balancedUnion and per-slot foldSlots
    accept disjoint_slice_fold_witness,
    -- 3. Aliasing/collision counterexample: deduplicated balancedUnion disagrees with per-slot foldSlots
    reject aliasing_counterexample.2.2.2.2,
    -- 4. Naive own-scope-only expansion collides with inherited superScope name ("x_0") and fails HygienicExpansion
    reject superScope_collision_merges_declarations.2.1,
    -- 5. Full ownNames ∪ superNames hygiene preserves inherited and immediate declarations and resolves fresh slots
    accept hygienic_superScope_preserves_all,
    -- 6. Per-monomorph independent abstract multiplicity vs. single shared abstract multiplicity separates both ways
    accept monomorph_abstract_multiplicity_boundary,
    -- 7. Temporal 2-slot final/initial slice: additive EverLive/WithinScope decomposition and head stability
    accept temporal_slice_witness,
    -- 8. Inclusive forRange (1..3 = [1, 2, 3], 3..1 = []) and inclusive slice [0..2] cardinality/sum preservation
    accept (And.intro for_loop_unroll_witness disjoint_slice_fold_witness),
    -- 9. Zero-length array non-instantiation (`requestIfNonEmpty`) keeps `arr[0] : Word<0>` SAT vs. eager UNSAT
    accept zero_dim_eager_monomorph_unsat_boundary,
    -- 10. Naive one-way check fails bidirectional hygiene when `Base` allocates `Inner_2` after `Sub`
    reject reverse_order_subtype_monomorph_collision.2.1,
    -- 11. Bidirectional hygiene (`ownNames ∪ superNames ∪ subNames`) prevents reverse-order subtype collision
    accept reverse_order_subtype_monomorph_collision,
    -- 12. Scope-qualified type keys (`C1.Local` vs `C2.Local`) and canonicalized constant-index keys (`n[1+1] = n[2]`)
    accept (And.intro scoped_type_arg_witness canonical_indexed_arg_witness),
    -- 13. Empty-slice neutral aggregate (`sum = 0`, `product = 1`) and empty `.dref = ∅` for `hi < lo` and `n = 0`
    accept empty_slice_neutral_and_dref_witness
  ]

def main : IO Unit :=
  IO.println s!"[{String.intercalate ", " (observations.map toString)}]"
