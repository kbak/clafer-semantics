# Bend

Parallel formalization on the `bend` integration branch; topic PRs target `bend`.
Lean remains the priority on `main`. The [shared intent](../docs/intent.md),
[requirements](../docs/spec.md) and [source map](../docs/sources.md) own the semantics.
The [roadmap](https://github.com/kbak/clafer-semantics/issues/220) orders the remaining
work through DPGraph, FormalCD and Clafer. CPU only; performance work is deferred.

| Lean correspondence | Bend declarations | Delivered boundary |
| --- | --- | --- |
| `Quiver`, `Prefunctor` / [Signature](../DPGraph/Signature.lean) | [Graph](DPGraph/Graph.bend) | Unbundled vertex type and dependent edge family; arbitrary carriers, incidence-preserving maps, identity and composition |
| `Prefunctor` unit/associativity laws | [LAWS](DPGraph/LAWS.bend), [PROOF](DPGraph/PROOF.bend) | Pointwise vertex/edge units and whole-map associativity; whole-map units remain open |
| [Formula](../DPGraph/Formula.lean), `translate`, `translate_comp` | [Formula](DPGraph/Formula.bend) and the same laws/proofs | Full bindings, including isolated vertices and parallel arrows; translation composition |
| [Interpretation.Satisfies / satisfies_translate](../DPGraph/Semantics.lean) | [Semantics](DPGraph/Semantics.bend) and the same laws/proofs | Both directions for arbitrary predicates on full arity diagrams; no whole-model reduct or category packaging yet |
| [BendFoundation](../DPGraph/BendFoundation.lean) | [Examples](DPGraph/Examples.bend), [Fixture](DPGraph/Fixture.bend) | Concrete full-binding comparison; the parallel-arrow mutation challenges the supplied map's observation law |
| [BendMultiplicity](../Clafer/Examples/BendMultiplicity.lean) | Root model/checker/laws/proofs | [Local multiplicity contract](../docs/bend-multiplicity.md) |
| [BendInitializer](../Clafer/Examples/BendInitializer.lean) | [initializer](initializer/model.bend) | [Initializer guard contract](../docs/bend-initializer.md) |

Graph carriers need not be finite, decidable or `Data`. Graph maps contain affine
functions; concrete observation code reconstructs maps for repeated runtime use.
Bend's single universe and proof types are not a translation of Lean's independent
universe parameters and `Prop`. At the pinned revision, a whole-map identity proof
accepted by the front end fails BendTT; pointwise unit laws and whole-map
associativity pass. No extensionality axiom is assumed. This unresolved obligation
is retained in the [whole-map identity issue](https://github.com/kbak/clafer-semantics/issues/222).
Bend artifacts link to the same semantic requirements as Lean. The table and
issues record delivered clauses and remaining gaps; a trace link does not mean
that an entire requirement is delivered in each language. Bounded comparison
does not establish cross-language equivalence.

After the normal Lean build, run `python3 bend/check.py` from the repository root.
The [setup instructions](../CONTRIBUTING.md#bend-validation) and existing
[toolchain assurance notes](../docs/bend-multiplicity.md#toolchain-and-assurance)
apply to every slice. The runner preserves `LAWS.bend`, rechecks with BendTT,
compares Lean observations, challenges isolated mutations and rechecks originals.
Tools and evidence stay outside source; `--cache`/`--out` or
`CLAFER_BEND_CACHE`/`CLAFER_BEND_EVIDENCE` select their locations.
