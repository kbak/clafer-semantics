# Bend local multiplicity

The [Bend implementation](../bend/README.md) specializes the shared
[structural satisfaction](spec.md#whole-model-structural-satisfaction-and-interpretation)
and [finite checker](spec.md#finite-structural-checker-and-input-protocol) contracts
to basic containment. This note records its representation and proof/comparison
limits; it does not expand the delivered [structural checker](structural-checker.md)
fragment. Its boundary examples trace to the existing
[checker witnesses](spec.md#structural-checker-boundary-and-mutation-witnesses).

## Domain and independent meaning

A candidate is a finite list of natural child counts. Parent identities are list
positions; the children of parent `p` have identities `(p, i)` for `i < count[p]`.
This canonically represents finite basic containment forests with distinct
parents, distinct children and exactly one owner per child. Zero-child parents
remain present. Empty parent collections are admitted. The representation builds
in ownership and disjointness, but never the multiplicity being checked.

Each parent must have zero or one child in optional mode, or exactly one child
in mandatory mode. `Model.Allowed` states this as natural-number equalities;
`Model.Every` supplies one proof per parent as a recursive product. It is
independent of checker output. `Laws.sound` and `Laws.complete` prove
`check counts mode = true` iff this meaning holds, for arbitrary finite list
lengths and natural counts. Counts use `Nat`, not wrapping machine integers.
The checker uses Bend's parallel-call notation for independent local and
remaining-parent checks, without a performance claim.

Source: SoSyM §§5.3–5.4 and §6.2.3/Figure 23, via the
[published source mapping](sources.md#published-locators-and-legacy-aliases),
the existing `Configuration.Multiplicities` predicate, and the
[phone/camera walkthrough](../Clafer/Examples/Walkthrough.lean).
References, groups, inheritance, malformed ownership, arbitrary object labels,
expressions, initializers and temporal behavior are outside this slice.

## Lean comparison and mutation

[BendMultiplicity](../Clafer/Examples/BendMultiplicity.lean) expands the same
count vector to Lean's actual `Candidate` object and containment tables. A fresh
root owns every parent; parent multiplicity is unrestricted and child
multiplicity selects `optional` or `one`. The existing `Verification.check`
evaluates the complete candidate. Model validity/support and concrete outcomes
are kernel checked, and `verdict_correct` applies the existing checker theorem.

The [comparison runner](../bend/check.py) enumerates both modes,
zero through three parents, and zero through three children per parent. It
compares exact results from Bend and the Lean checker with independently stated
fixture expectations. This finite enumeration is evidence of agreement, not a
proof that the encodings or full formalizations coincide.

The mandatory `[1, 1]` candidate accepts, while `[2, 0]` rejects despite their
equal totals. In an isolated copy, the runner replaces only the checker with a
global-total check. It first verifies that the mutant is valid Bend code and
actually accepts both candidates. It then requires the unchanged general proof
to fail at `Laws.sound`, with expected/observed types rather than a parse error,
missing tool or timeout. Meaning, laws and proof bytes must be unchanged. The
original proof is checked again afterward. Optional phone counts `0`, `1`, `2`
and the empty-parent boundary also have direct checked witnesses.

## Toolchain and assurance

[toolchain.json](../bend/toolchain.json) pins Bend source, Bun and the
[eta-kernel reference](https://github.com/sebastian-griego/bend/tree/5fae949141e14d25415815c36bec736f63a7a997/research/kernel-eta)
by checksum, plus the kernel's Lean toolchain. The runner verifies cached
downloads and restores source from them on every run. Kernel binary reuse requires
a matching source/toolchain/build receipt and safety-audit log. Bend's TypeScript
checker and `--verdict` both accept the proof and example files; the latter checks
the elaboration with this separately pinned kernel. The elaborated input, diagnostics,
fixtures and results are retained outside source. No proof holes, open laws,
unsafe definitions or foreign effects belong to the proof dependency closure.

The stock kernel lacks function eta under constructor fields
([upstream #1623](https://github.com/bendlang/bend/issues/1623)), which prevents
whole-map identity proofs without changing the representation or theorem.
The reference extends conversion with eta and erases lambda/application quantity
tags for comparison; function-type quantities and runtime liveness remain checked.
Its complete Lean development proves checker soundness, substitution, runtime
preservation, progress, termination, consistency and Data safety. The local
[adequacy patch](../bend/kernel-adequacy.patch) additionally proves that a closed,
live, typed equality proof has convertible sides under this revised conversion,
with the same premises as current BendTT's adequacy theorem. It changes no checker
code. The mandatory build checks the full development with warnings as errors and
audits these proofs for only Lean's existing `propext`, `Classical.choice` and
`Quot.sound` axioms. It introduces no Bend axiom or additional Lean axiom.

This reference is not an upstream production release and lacks the newer
rigid-first comparison strategy; compatibility with all Bend programs is not
claimed. [Kernel regressions](../bend/kernel_checks.py) check constructor eta and
direct rejection of unequal function fields, distinct values and differing
function-type quantities. All slice proofs, Lean comparisons and mutation gates
remain required. The reference is Apache-2.0 licensed and downloaded outside
source with its complete proofs; its [license](https://github.com/sebastian-griego/bend/blob/5fae949141e14d25415815c36bec736f63a7a997/LICENSE)
applies to that dependency.

The upstream [Bend guide](https://github.com/bendlang/bend/blob/7ac3ae514b9b3f7caf9ba579e3a3fab012072554/guide/GUIDE.md)
and [kernel](https://github.com/bendlang/bend/blob/7ac3ae514b9b3f7caf9ba579e3a3fab012072554/bend2/bendtt.lean)
describe its live/dead distinction. Neither the kernel safety development nor
these checks prove the elaborator correct or verify the Bun/native runtime.
The Lean comparison's runtime results are not fresh per-candidate kernel proofs.

Full [repository validation](../CONTRIBUTING.md#setup-and-checks) runs this
slice as a required gate. Native IntentBond Bend comment importing retains
coverage links at their original declarations; it does not itself check Bend
proofs. The same scope and coverage obligations apply to both languages.
