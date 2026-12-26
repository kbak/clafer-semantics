# Sources and open decisions

For a concise reading companion, see [SoSyM paper corrections and clarifications](sosym-errata.md).

This map connects the Lean formalization to exact paper passages, accepted
corrections and supplementary evidence. Its claims are bounded by the inspected
sources; it is not a complete literature audit. The
[architecture](architecture.md#roadmap-and-validation-accounting) explains the
implemented results and their proof limits.

Browse the source map by topic:

- **Editions and evidence:** [primary source](#primary-source),
  [locator crosswalk](#published-locators-and-legacy-aliases),
  [supporting sources and licenses](#supporting-sources-and-licenses) and
  [open decisions](#question-dispositions-and-validation-tasks).
- **DPGraph:** [span composition](#span-composition-and-relational-reduction),
  [predicate contracts](#predicate-contracts-and-the-accepted-q8-correction) and
  [generalized sketches](#generalized-sketches-and-model-reduct-coherence).
- **FormalCD:** [structure](#formalcd-structure-and-selected-morphisms),
  [Figure 21c](#figure-21c-metamodel),
  [realization](#metamodel-realization-and-translational-semantics) and
  [Figure 21b](#figure-21b-and-the-accepted-q7-correction).
- **Clafer structure:** [syntax and Shapes](#resolved-2014-clafer-and-individual-shapes),
  [MCS](#figure-23-and-appendix-5-mcs-discipline),
  [Compile](#structural-compile-contract), [gluing](#mcs-gluing-and-the-approved-q4-rule)
  and [declaration disjointness](#declaration-disjointness-clarification).
- **Constraint meaning and models:** [integer extraction](#integer-extraction-and-appendix-6-version-operands),
  [inherited realization](#appendix-6-inherited-realization-clarification),
  [denotation](#independent-constraint-meaning-and-appendix-6-elaboration),
  [preservation](#selected-constraint-preservation),
  [representative models](#representative-compilation-and-gluing) and
  [complete telematics](#complete-appendix-6-model).
- **Verification and reuse:** [compiler audit](#pinned-compiler-compatibility-audit),
  [finite semantics](#finite-structural-candidate-semantics),
  [importer](#pinned-resolved-importer) and
  [shared foundations](#reusable-semantic-foundations).

The decision history is retained in the
[formalization roadmap issue](https://github.com/gsdlab/clafer-semantics/issues/2) and
[source-audit review PR](https://github.com/gsdlab/clafer-semantics/pull/40), the
[supporting-source issue](https://github.com/gsdlab/clafer-semantics/issues/41) and
[assessment PR](https://github.com/gsdlab/clafer-semantics/pull/43), and the
[graph representation issue](https://github.com/gsdlab/clafer-semantics/issues/13) and
[design review PR](https://github.com/gsdlab/clafer-semantics/pull/39).
The [self-description and telematics PR](https://github.com/gsdlab/clafer-semantics/pull/38)
records the bounded metamodel and Figure 21b implementation. Further source
acquisition remains conditional on a necessary claim lacking adequate evidence.

## Primary source

Kacper Bąk, Zinovy Diskin, Michał Antkiewicz, Krzysztof Czarnecki and Andrzej
Wąsowski, *Clafer: unifying class and feature modeling*, **Software & Systems
Modeling 15, 811–845 (2016)**,
[DOI 10.1007/s10270-014-0441-1](https://doi.org/10.1007/s10270-014-0441-1).
The [publisher record](https://link.springer.com/article/10.1007/s10270-014-0441-1)
dates online publication to 13 December 2014. References to the 2014 language
continue to mean that publication's language, not later compiler extensions.

The primary inspected source is the publisher's personal e-offprint, **37 PDF
pages**, SHA-256
`653fc7868637680c44b6176d8ff643ec20149534fe1681ea4fc4ce636db76f2d`.
Its first two pages are cover/copyright sheets; the article begins on PDF page 3.
It has no printed journal pagination. **PDF page numbers below and in maintained
citations are one-based positions in this exact e-offprint**, including both
cover sheets. The bibliographic range 811–845 is publisher metadata, not the
page numbering displayed in the supplied copy. No per-page journal offset is
asserted without inspecting an issue-paginated PDF. The personal copy remains
outside the repository and is not redistributed.

The [freely accessible author preprint](https://gsd.uwaterloo.ca/sites/default/files/2014-Bak-Clafer-Unifying-Class-Feature-Modeling%28SOSYM%29.pdf)
is an access alternative and the historical source of earlier audits: 34 pages,
SHA-256 `56b1c18e74807fb7646c0e89cb2fc306f4178affb41fee52fcebde09b031b2fb`.
Its printed pages equal its PDF positions. Frozen records keep that identity.
The bounded comparison format `52-S/v1` also retains its original `paper_sha256`
pin: it identifies that historical contract, not the current preferred citation;
changing it would reject existing replay artifacts.

### Published locators and legacy aliases

Main sections and subsections, Figures 1–28, Tables 1–8, Definitions 1–10 and
Theorems 1–3 retain their numbers. Appendices A–F become **1–6**. Appendix
subheadings lose their numbers: there is no printed published “B.4” or “D.4.2”.
For compact existing trace links and source comments, dotted labels such as
`A.1`, `B.4` and `D.4.2` remain **legacy aliases** for the named published
headings below. They do not select the preprint as semantic authority.
Requirement IDs and legacy heading anchors retain their spelling. Model-based
module names are independent of appendix numbering: `Clafer.Examples.Telematics`
formalizes the full model in Appendix 6, while `FormalCD.Telematics` formalizes
Figure 21. The [telematics guide](telematics.md) distinguishes the full model from
its structural projection and expression environments. New citations use
numbered appendices.

| Legacy locator | Published appendix and heading | E-offprint PDF pages |
| --- | --- | --- |
| A; A.1; A.2 | 1, Notation and terminology; Mappings; Shapes and fonts | 28 |
| B | 2, Semantics and syntax of DP-graphs (formal CDs) | 28–31 |
| B.1 | Semantic universe: mappings | 28–30 |
| B.1.1 / Definitions 1–2 | Multi-relations or spans | 28–29; definitions 29 |
| B.1.2 / Definitions 3–5 | Multi-valued functions | 29 |
| B.1.3 / Theorem 1 | Spans and functions together: mappings | 29–30; theorem 30 |
| B.1.4 / Theorem 2 | Set-valued mappings | 30 |
| B.2; B.2.1; B.2.2 | Semantic universe: operations on mappings; (Sequential) Mapping composition; Inversion | 30 |
| B.3 | Semantic universe: configurations of mappings and their properties | 30; predicate catalogue in Table 3 on 13 |
| B.4; B.4.1; B.4.2 | Syntax: DP-graphs; Graphs; DP-graphs | 30–31; Definitions 6–10 on 31 |
| B.5 / Theorem 3 | Syntax and semantics together | 31 |
| C | 3, Clafer concrete syntax | 31–32 |
| D; D.1 | 4, Clafer constraint language; Grammar | 32 |
| D.2 | Name resolution rules | 32–33 |
| D.3; D.3.1; D.3.2 | Type rules; Expressions; Set expressions | 33 |
| D.4 | Semantics | 33–34 |
| D.4.1; D.4.2 | Semantics of expressions; Semantics of set expressions | 34 |
| E | 5, MCS constraints | 34; Tables 5–6 on 22 and 7–8 on 23 |
| F | 6, Full telematics model | 34 |

Tables 5–8 are physically in §6.2.3, despite the published prose still saying
they are in Appendix 5. Cite their table numbers and PDF pages, using Appendix 5
for the short statement that all four constraint families apply. References move
after Appendix 6 (PDF pp.35–37); author biographies are added on PDF pp.36–37.

| Item number(s), unchanged | Preprint page(s), respectively | E-offprint PDF page(s), respectively |
| --- | --- | --- |
| 1, 2, 3–5 | 3, 4, 5 | 5, 6, 7 |
| 6, 7, 8, 9 | 7, 7, 8, 9 | 8, 9, 10, 10 |
| 10–12, 13, 14 | 9, 10, 11 | 11, 11, 12 |
| 15, 16, 17, 18 | 12, 13, 15, 14 | 14, 14, 16, 17 |
| 19, 20, 21, 22, 23 | 16, 16, 17, 20, 21 | 17, 18, 19, 21, 22 |
| 24, 25, 26, 27–28 | 22, 23, 30, 31 | 24, 26, 31, 32 |
| Table 1, 2, 3, 4 | 8, 11, 12, 13 | 10, 13, 13, 15 |
| Tables 5–6, 7–8 | 33, 33 | 22, 23 |

The following spans locate the listed passages; enclosing section numbers mark
their opening text, with later subsections listed separately.

| Section opening / subsection(s), unchanged | E-offprint PDF pages |
| --- | --- |
| 1; 2; 3 / 3.1 / 3.1.1; 3.1.2 | 3–5; 5–6; 6–7; 7–8 |
| 3.2–3.3; 4 / 4.1; 4.2 / 4.2.1–2; 4.2.3; 4.3 | 8; 8–9; 9; 10; 10–11 |
| 5; 5.1; 5.2; 5.3 / 5.3.1; 5.3.2–5 | 11; 12–14; 14; 14; 15 |
| 5.4–5.5; 5.6; 6 / 6.1 / 6.1.1 | 17; 17–18; 18–19 |
| 6.1.2; 6.1.3; 6.2 / 6.2.1; 6.2.2 | 19–20; 20–21; 21; 21–22 |
| 6.2.3; 6.2.4–5; 6.3; 7; 8; 9 | 22–23; 23; 24; 24–26; 26–27; 27–28 |

### Edition comparison and semantic disposition

Comparison of the complete extracted texts, the numbered-item inventory and
visual checks of the formalization's diagrams, tables, rules and full telematics
model found **no substantive correction requiring a change to the current Lean
semantics**. Text extraction alone is not reliable for mathematical glyphs or
embedded figure contents. The checked formal material includes Tables 2–8,
Figures 8, 16, 18, 21–23, 27–28, Definitions 1–10, Theorems 1–3, the constraint
rules and the Appendix 6 declaration/constraint inventory. This is an edition
comparison, not a new proof of every mathematical claim in either paper.

The publisher corrects spelling (including “moprhisms” in Definition 6) and the
duplicated “from” in the universal-quantification explanation, with no change to
the associated definitions or equation. The accepted span-composition, common-target
disjointness, abstract-head, guarded-version and seven-association ownership
corrections all remain necessary. The version prose error is now on PDF p.18,
while Figure 21a is on PDF p.19. The intersection symbol in Appendix 4 remains
`∩`; the mixed evaluator subscripts and arithmetic-rule notation also remain.
The [reader companion](sosym-errata.md) gives the corrected readings and their
implementation links. Existing clarification decisions retain their status.

### Foundation correspondence

Appendix B.1 Definitions 1–5 and Theorems 1–2, B.2.1–2 (with the adopted
correction below), B.4 Definitions 6–10 and the abstract restriction argument of
B.5 Theorem 3 ground this slice:

| Source | Lean correspondence |
| --- | --- |
| B.1 Definitions 1–5, mappings and equivalences | `Span`, `Span.Iso`, `IndexedFamily`, `IndexedFamily.Equivalence`, `Span.toFamily`, `IndexedFamily.toSpan`, `Span.red`, `Span.ofRelation` |
| B.1 Theorem 1, relation correspondence | `Span.red_toFamily`, `IndexedFamily.red_toSpan`, `Span.red_ofRelation` |
| B.1 Theorem 2, set-valuedness | `Span.jointlyInjective_iff_fiberwise`, `Span.jointlyInjective_iff_iso_relation` |
| B.2.1–2, mapping operations | `Span.comp`, `IndexedFamily.comp`, `Span.leftUnit`, `Span.rightUnit`, `Span.associator`, `Span.inverse`; corrected comparison is detailed below |
| Definition 6, graphs and graph morphisms | Mathlib `Quiver`, `Quiv`, `Prefunctor`; [representation decision and dependency tradeoff](architecture.md#dp-graph-representation-decision) |
| Definition 7, signature | `DPGraph.Signature` |
| Definition 8, formula | `DPGraph.Formula` |
| Definition 9, DP-graph | `DPGraph` |
| Definition 10, DP morphism | `Formula.translate`, `Hom`, `Hom.id`, `Hom.comp`, their laws and `DPGraph.category` |
| B.5, satisfaction and Theorem 3 | `Interpretation.Satisfies`, `IsModel`, `isModel_reduct`, `Model`, `reduct` and its laws |

The finite arrow-list notation is shorthand, not a generic finiteness restriction.
Formula arguments are graph maps. The structural examples introduce syntax-only
names; `SemanticsExamples` separately supplies an illustrative interpretation.

The abstract interface for B.5 takes each symbol's meaning to be a set of its
arity diagrams in a fixed semantic graph. A formula holds when its binding
composed with a candidate model belongs to that set. A target model restricts along `F : S → T` because `F` sends every
source declaration to a target declaration; graph-map associativity identifies
the two evaluations. This proves the abstract reduct direction of Theorem 3,
without extra closure or invariance assumptions on predicate meanings.

Concrete
span predicates use the selected contracts below in a bounded graph of subsets
and spans; no all-universes SetMap is asserted. The formula-level
satisfaction equivalence does not assert whole-model reflection.
The [semantics module](../DPGraph/Semantics.lean) states and proves these laws.

## Supporting sources and licenses

Mathlib is pinned to [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
(v4.36.0), with the same Lean v4.36.0 pin. Inspected APIs:
[Quiver.Basic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Quiver/Basic.lean),
[Quiver.Prefunctor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Quiver/Prefunctor.lean),
[Category.Basic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Basic.lean),
[Category.Quiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Quiv.lean),
and [Equiv.Basic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/Basic.lean).
Mathlib's Apache-2.0 license was checked; it is consumed as a pinned dependency,
without vendoring its source. Paper definitions are independently formalized with
citations; publication text and figures are not reproduced.

The supporting comparison uses the inspected author-uploaded Diskin & Wolter (2008),
[DOI 10.1016/j.entcs.2008.10.041](https://doi.org/10.1016/j.entcs.2008.10.041),
[full-text rendering](https://www.researchgate.net/publication/220368840_A_Diagrammatic_Logic_for_Object-Oriented_Visual_Modeling).
The upload is headed ACCAT 2006; use its numbered statements rather than
assuming the journal's pagination. The comparison below identifies the relevant
syntax and semantics separately. A downloaded PDF identity for this upload has
not been established; browser section excerpts are distinct from a complete file.
The inspected Diskin, Easterbrook & Dingel (2008) §3 formal-CD/mapping discussion
and §5 association examples support retaining link identity and distinguishing
extensional and navigational views; the full-text identity is recorded below.

The audit limits for the other requested sources are specific:

| Source | Available evidence | Remaining audit |
| --- | --- | --- |
| Diskin & Kadish (2003), *Variable set semantics for keyed generalized sketches*, [DOI 10.1016/S0169-023X(03)00047-8](https://doi.org/10.1016/S0169-023X(03)00047-8), pp. 1–59 | Bibliographic record, abstract and publisher section snippets; inspected scholarly indexes supplied no downloadable copy | Full text not obtained; technical object-identity definitions remain unaudited. The criticality assessment below defers further acquisition unless an active claim needs them and no inspected primary alternative establishes it. The abstract does not select Clafer label identity. |
| Diskin, Kadish, Piessens & Johnson (2000), [Universal Arrow Foundations for Visual Modeling](https://researchers.mq.edu.au/en/publications/universal-arrow-foundations-for-visual-modeling/), pp. 345–360, [DOI 10.1007/3-540-44590-0_30](https://doi.org/10.1007/3-540-44590-0_30) | User-recovered Google Books previews: pp. 345–348, 350, 352–357 and 359, as a two-page PDF and ten page images. Page 345 identifies the title, authors and Diagrams 2000 / LNAI 1889 publication. | Partial source acquired: pp. 349, 351, 358 and 360 are missing. Only the recovered passages are assessed. Further acquisition is conditional on a necessary claim, as recorded below; this is not a complete-paper audit. |

The [bounded library assessment](#lean-library-assessment) identifies reusable
foundations, without establishing a ready-made generalized-sketch dependency or
proving that none exists. The maintained Haskell
compiler does not select the formalization's semantics; supplementary use must pin a commit,
check licensing and distinguish post-2014 constructs. Acquired publications
remain outside the repository.

### Universal Arrow Foundations: partial-source assessment

Google Books previews provided a partial copy of *Universal Arrow Foundations
for Visual Modeling* after author links and other full-text searches did not
yield a complete copy. The available material covers pp. 345–348, 350, 352–357
and 359; pp. 349, 351, 358 and 360 remain unavailable.

The inspected passages inform the comparisons of keys, names and marked arities
below. Detailed provenance and file identities are retained with the research
evidence tracked by the [supporting-source assessment issue](https://github.com/gsdlab/clafer-semantics/issues/41).

| Inspected locator | Finding and applicability boundary |
| --- | --- |
| §2.1, p. 348 | The separating-family example uses an injective tuple map of ordinary functions. It motivates the derived `key_ofFunction_iff` and `key_total_singleValued_iff` in [FunctionalKey.lean](../DPGraph/Predicates/FunctionalKey.lean), whose span formulation explicitly assumes totality and single-valuedness. It does not identify the 2000 set-valued notation with unrestricted SoSyM bags. Table 1 is not among the recovered pages. |
| Predicate-declaration discussion, p. 350 | Bindings are incidence-preserving graph maps. Arity shapes may themselves carry predicate markers, and bindings must preserve them. This supports the [hierarchical-arity alternative (A2)](architecture.md#design-a2); it is not an identification with the 2008 predicate/dependency category or the delivered ordinary graph arities. |
| §3.1–3.2, pp. 352–353 | Class structure is expressed by outgoing arrows and constraints. Optional/multivalued references use pm-functions with separate single-valuedness and totality markers. The set-valued notation does not provide the multiplicity-bearing links of SoSyM B.1; these examples do not replace the span interpretation. |
| §3.3, pp. 353–354, Figure 1; §3.5, p. 356 | Repeated marriages motivate a key on `(wife, husb, mdate)` rather than the spouses alone. [Examples/FunctionalKey.lean](../DPGraph/Predicates/Examples/FunctionalKey.lean) checks two marriages with equal spouse values and distinct dates: `Remarriage.spouses_not_key` and `Remarriage.spouseDate_key`. This is a finite witness, not an unrestricted marriage identity theorem. Page 354 distinguishes unconstraining names from semantic markers for predefined domains, without choosing Clafer's same-label congruence ([Q4](sources.md#mcs-gluing-and-the-approved-q4-rule)). |
| §3.4, pp. 354–355, Figure 2; §3.5, pp. 356–357 | Association-class and qualification visualizations abbreviate explicit sketch structures. This supports preserving underlying bindings rather than inferring identity from a drawing; no general endpoint-based link identification follows. |

The missing pages interrupt Table 1 and the category-theory discussion in §2.3,
and omit part of the conclusion and references. The recovered material does not
complete a universal-arrow foundation or pullback-coherence audit. The broad
expressiveness discussion in §4, p. 357, is not a theorem delivered by this library.

### Additional Diskin sources and applicability

Accessible alternatives support particular questions; they do not establish the
unread 2003 definitions or missing 2000 passages, or settle Clafer's label congruence ([Q4](sources.md#mcs-gluing-and-the-approved-q4-rule)).

| Inspected source | Applicable statements and limits |
| --- | --- |
| Wolter & Diskin, *From Indexed to Fibred Semantics — The Generalized Sketch File*, Bergen report 361 (2007), [author-uploaded full-text rendering](https://www.researchgate.net/publication/264922657_From_Indexed_to_Fibred_Semantics_--_The_Generalized_Sketch_File) | §3 Definitions 6–7 use an ordinary signature; Remark 4 explicitly sets aside the dependency-category extension. §4 Definition 11 / Proposition 3 give models into a semantic universe and precomposition reduction. §7 Definitions 18–19 / Proposition 5 give isomorphism-closed meanings and pullback reduction, with canonical coherence at the section opening. §6 treats the graph semantic universe; Remark 13 flags additional identity loops in that construction. This is relevant background for [signatures and arities (A2)](architecture.md#design-a2), not a proved bridge for the delivered bounded span semantics. Browser-rendered statements were inspected; no complete PDF hash is claimed. |
| Diskin, Dingel & Liang, *Scenario Integration via Higher-Order Graphs*, Queen's report 2006-517, [PDF](https://research.cs.queensu.ca/TechReports/Reports/2006-517.pdf) | §3.1–3.3, printed pp. 9–13, separate names from denotations, specify correspondences by spans, merge by generated equivalence, and lift the construction to graphs. Correspondence discovery is an input, not a derived identity rule. The closing sketch/constraint caveat prevents treating graph merge alone as constrained-model integration. Useful for formulating [Q4](sources.md#mcs-gluing-and-the-approved-q4-rule)'s alternatives, without selecting a Clafer congruence. Acquired 23-page PDF SHA-256: `7da666e6016f5c1c4d2b261922990ac009bce090d4bff10243e41402b2d704c7`. |
| Diskin, *Mappings, maps, atlases and tables: a formal semantics for associations in UML 2*, [Toronto report CSRG-566](https://ftp.cs.toronto.edu/pub/reports/csrg/566/TR-566-umlAssons.pdf) | The acquired 48-page version credits Diskin alone. Definition 5.1, p. 34, distinguishes role labels from class names and permits repeated classes in a context. Construction 5.2 fixes one common state; Definition 5.4, pp. 35–36, separates mapping schemas from their concrete names. Construction 5.6 separates duplicate elimination from the original mapping. These support explicit role/context data; they do not determine Clafer's gluing congruence or supply general dynamic identity semantics. SHA-256: `837e177f6fd7e7ce8dcdf6565edbe7c7bd9dd670391ddf89311c23030a33391b`. |
| Diskin, Easterbrook & Dingel, *Engineering Associations* (2008), and Diskin's *Model Synchronization* tutorial (2011) | The [Q1 source comparison](#span-composition-q1-research-for-4) records their PDF hashes and locators. They support link identity, association views and span composition; neither selects Clafer's label congruence. Both full PDFs were acquired and their recorded hashes verified. |

## Generalized sketches and model-reduct coherence

`impl~supporting-source-assessment~1`

The [partial-source assessment](#universal-arrow-foundations-partial-source-assessment) and
comparison below support the [research requirement](spec.md#supporting-source-and-coherence-research).
The missing 2003 full text and 2000 page gaps remain unaudited; the bounded
disposition below states when further acquisition is needed.
No mathematical implementation or new theorem is delivered by this comparison.

Covers:
- `req~supporting-source-research~1`

| Concern | SoSyM B.4–B.5 and the delivered API | Diskin & Wolter author upload |
| --- | --- | --- |
| Signature and consequences | Definition 7 / `Signature`: symbols with graph arities; Definition 9 / `DPGraph`: a declaration set without inference closure. | §4.1 Definition 4.1 uses a predicate/dependency category and an arity functor. Definition 4.5 (Inf) closes declarations: a dependency `r : Q → P` carries `P(d)` to `Q(α(r) ; d)`. |
| Models and satisfaction | A map from the carrier to fixed `Ω`; `Interpretation.meaning` selects satisfying arity maps. | §4.2 Definitions 4.7/4.9 use instances typed into a carrier and satisfaction by pullback. Meanings are isomorphism-closed and consistent with dependency pullbacks. |
| Restriction and its laws | B.5 Theorem 3 / `isModel_reduct` restricts by precomposition. `reduct_id` and `reduct_comp` prove equalities of model values. | §4.3 Lemma 4.13, Proposition 4.14 and Corollary 4.15 use chosen pullbacks, coherent natural isomorphisms and isomorphism-closed meanings. Theorem 4.19 packages the sketch instance pseudofunctor. |

The comparison does not identify these two model representations. A future
typed-instance bridge needs an explicit construction and correspondence theorem
with its size and semantic hypotheses. The existing precomposition laws require
neither pullback choices nor extra axioms on meanings; they do not establish
strict equality for arbitrary chosen pullback reducts. For a dependency-enriched
extension, separately specify dependency direction, arity functoriality,
declaration closure, interpretation consistency and the intended coherence laws.
That extension and its proofs require a new authorized scope.
The 2007 report above supplies an ordinary-signature comparison; generalized
sketch references do not all assume the 2008 dependency-enriched signature.

### Arity alternatives and semantic compatibility

| Representation | Obligations and present need |
| --- | --- |
| Ordinary graph arities | Delivered `Signature.arity` and `Formula.binding` retain incidence, isolated vertices and repeated arguments. `Hom.preserves` preserves declared formulas. This suffices for the selected SoSyM vocabulary and existing `FormalCD` construction; its explicit disciplines remain separate. |
| Marker-bearing arities, recovered 2000 p. 350 | A binding must preserve marks on the arity as well as its graph. A possible design keeps the ordinary signature and separately specifies prerequisite formulas on each arity, with translated prerequisites required in the carrier's declarations. Translation stability, closure and sound interpretation of those prerequisites would need proofs. No such extension is currently required or implemented. |
| Predicate/dependency category, 2008 §4.1–3 | Also specify dependency composition, an arity functor, inference closure and interpretation consistency. Typed pullback instances add isomorphism closure and coherence. This is a possible future framework, not an equivalence already established for the other two presentations. |

In the possible prerequisite design, let `Req(p)` be formulas on `arity p`.
For `P(d)` declared in `S`, require `ψ.translate d` in `S.declarations` for
each `ψ ∈ Req(P)`. Soundness would additionally require every
`d ∈ I.meaning P` to satisfy those `ψ`. Merely adding declarations does not
establish that entailment. This is a proposed encoding obligation, not a new
Lean declaration or a correspondence theorem attributed to the papers.

There is a concrete compatibility boundary: the 2008 author's Example 4.8
requires total single-valued legs for its binary key. Our `Key` permits bags;
`bagKey_key` and `bagKey_not_setValued`, together with
`singleValued_setValued`, rule out importing that prerequisite for every key
argument. The [ordinary-function special case](spec.md#ordinary-key-correspondence-and-repeated-marriages)
preserves that meaning and states the additional hypotheses explicitly.
Precomposition reduct laws remain as
proved; any future inferred declarations need their own soundness argument.

### Metamodel realization and translational semantics

The [realization investigation](https://github.com/gsdlab/clafer-semantics/issues/100)
separates faithful encoding of CD syntax, semantic self-instantiation of the
particular metamodel, and source-language preservation through Compile/gluing.
The [restricted theorem](metamodel-realization.md) constructs the exact syntax
encoding, characterizes satisfaction by two source hypotheses, and proves
reconstruction and the particular metamodel's self-instance. These are derived
Lean results under the existing meanings, not verbatim paper theorems. The
[literal-key and total-args counterexamples](#literal-key-total-args-and-the-19-obligation)
continue to obstruct unrestricted realizability.

Clafer's original formal semantics was defined through translation to Alloy;
the early [CS886 report](https://gsd.uwaterloo.ca/sites/default/files/cs886report.pdf),
§4, PDF p.8, states this explicitly. That historical translation is semantic
evidence for the language. The [historical recovery below](#historical-translation-evidence)
identifies printed rules separately from a pinned July 2011 implementation;
the exact implementation accompanying the earliest reports remains unidentified.
The original
[compiler comparison](resolved-ir-comparison.md#source-identities-and-audit-boundary)
pins `15adb2216909421bcb5022174d2d84ef2b42307c`; it does not identify the original
translation. Compare generated constraints and their relational meaning
separately from bounded Analyzer search. A disagreement can expose a Lean
omission, a paper ambiguity, language evolution or a compiler defect; choosing a
correction requires evidence and review. SoSyM remains this repository's selected
semantic reference, with its accepted corrections.

At that compiler pin, `Intermediate/Intclafer.hs` retains ordered operands in
`IFunExp`, typed expression containers and global/local bindings.
[`Intermediate/ResolverName.hs`](https://github.com/gsdlab/clafer/blob/15adb2216909421bcb5022174d2d84ef2b42307c/src/Language/Clafer/Intermediate/ResolverName.hs)
supplies constraint context and lexical resolution; `Generator/Alloy.hs`
generates expressions using the resolved path and environment. These static
observations guide checks of repeated/swapped operands, binder domains,
inherited navigation and constraints without navigation. They neither identify
an expression operand list with a DP-graph argument bag nor establish runtime
compiler correctness. The existing finite comparison fragment excludes user
expressions; extending it needs its own contract.

For the theoretical comparison, the inspected 2007 Wolter–Diskin report's
§5 Definition 14 and Remark 8 distinguish persistent model extension from
restriction and explain why noninjective identifications need semantic
agreement. The [2008 comparison above](#generalized-sketches-and-model-reduct-coherence)
supplies dependency consistency and typed-instance coherence obligations;
Example 4.8's total single-valued key remains a restricted comparison with our
bag-sensitive key. These statements inform the restricted hypotheses, without
proving an adapter between the model representations or changing Figure 21c.
The historical PDFs below have acquired file identities and bounded inspected
sections. The Diskin browser renderings remain inspected locators without a
complete PDF hash or full-paper audit.

### Historical translation evidence

These sources recover actual early encoding choices, not just the statement that
Clafer translated to Alloy. Acquired files remain external; no publication text,
figures or historical compiler code is incorporated into the repository.

| Source identity | Inspected evidence and boundary |
| --- | --- |
| Bąk–Lotufo, [CS886 report](https://gsd.uwaterloo.ca/sites/default/files/cs886report.pdf), 25 pages; SHA-256 `1ead8b06659ca8f190519dac6987226dfa76b23f30cf9f3dbc32e4a4d1d9d561` | §4, PDF p.8 identifies translation as formal semantics. PDF creation metadata says 2010-04-27; this is an artifact date, not an authenticated translator release. |
| Bąk, [CS846 report](https://gsd.uwaterloo.ca/sites/default/files/cs846report.pdf), 9 pages; SHA-256 `7f7c4d7c41264f233e469bfa816c876508bb1a6951ee2ab05eff319f0849b474` | §4.2–4.4/Figures 11–13, PDF pp.5–7: common clafer supertype, parent relations, abstract exclusions, resolved `this` navigation, references, groups and primitive wrappers. Creation metadata says 2010-06-29. The printed generated model is recovered evidence; no matching source commit is established. |
| Bąk, [CS744 report](https://gsd.uwaterloo.ca/sites/default/files/cs744report.pdf), dated 2011/7/26, 10 pages; SHA-256 `6b170250a8fdf59d9ff4a2875eb55a0f3aeca2dcd3766db96cb467acc6ce0ad6` | §2.3, pp.3–4 separates encoding from scope-bounded search. §3.1–3.7, pp.4–8 compares name resolution, inheritance, ownership, cardinality, primitive and reference optimizations. §4.4, p.9 explicitly leaves possible configuration-semantics changes as a validity concern. It supplies no general optimization-preservation proof. |

The [June 2010 translator announcement](https://gsd.uwaterloo.ca/node/225.html)
links the [original source directory](http://gsd.uwaterloo.ca/clafer/src);
its HTTPS route returns 404. The inspected GitHub default-branch history query yielded no commit before
2010-06-09. These routes do not identify that original implementation; this is
an acquisition gap, not evidence that the code never existed.

The [July 2011 release announcement](https://gsd.uwaterloo.ca/node/378.html)
links the optimization report and GitHub. A contemporaneous source snapshot is
[`gsdlab/clafer@18ce83101afdc1cb98bf1288fa0ed5d69ecafd88`](https://github.com/gsdlab/clafer/tree/18ce83101afdc1cb98bf1288fa0ed5d69ecafd88),
committed 2011-07-26; acquired archive SHA-256
`1c26168f0875c1a4f020a248c217e1237314fbb0b6b1ef25dcd2479b6f76ab1f`.
This is an independently pinned historical implementation, not a proven match
to the April/June 2010 translator or to every report example. The inspected
source headers license it under **LGPL-3.0-or-later**; the current audited
`15adb221…` pin is MIT. Do not apply the later license to the earlier code.

The following are static observations, not executed expression comparisons.
The existing full validation separately exercises the current compiler's guarded
structural fragment; it does not execute these historical or expression cases:

| Historical source at `18ce831…` | Observation relevant to a proof contract |
| --- | --- |
| [`src/Generator/Alloy.hs`](https://github.com/gsdlab/clafer/blob/18ce83101afdc1cb98bf1288fa0ed5d69ecafd88/src/Generator/Alloy.hs), `genClafer`, `claferDecl`, `genRelations`, `isRef` | Non-overlapping super relations generate `extends`. Nested leaf references can become direct fields with no separate occurrence signature; other reference clafers retain a ref relation. |
| Same file, `genConstraints`, `genParentConst`, `genOptParentConst`, `genGroupConst` | User, parent, group and reference-path constraints are explicit generators. Parent cases depend on global cardinality; an empty child inventory skips group generation. |
| Same file, `genLExp`, `genCmpExp`, `genNumExp`, `genDecl`, `genAExp` | Operand order, integer literals and quantified domains survive structurally. Mixed set/arithmetic comparison has special cases; the source itself flags complex expressions as problematic. This warrants a regression investigation, not a general correctness claim. |
| [`src/Intermediate/ResolverName.hs`](https://github.com/gsdlab/clafer/blob/18ce83101afdc1cb98bf1288fa0ed5d69ecafd88/src/Intermediate/ResolverName.hs), `resolveTerm`, `processDecl`, `resolveBind` | Domains resolve before a binding is pushed; sequential declarations extend the environment; newest matching local binding is selected first. Context and namespace identity are not recovered from an argument bag. |
| [`src/Intermediate/Intclafer.hs`](https://github.com/gsdlab/clafer/blob/18ce83101afdc1cb98bf1288fa0ed5d69ecafd88/src/Intermediate/Intclafer.hs) | Distinct constructors carry ordered comparison/arithmetic operands, declarations and relational navigation. This predates the later `PExp` representation. |

### Named comparisons and unresolved differences

These are source-derived examples and proposed comparison cases, not executed
Alloy witnesses. They inform the [proof obligations](metamodel-realization.md#source-to-obligation-comparison)
without extending the existing finite comparison harness to expressions.

| Case | Historical/current evidence versus the Lean contract | Disposition |
| --- | --- | --- |
| `P(a,b)` and `P(b,a)`, same symbol, unequal full bindings | Historical ordered AST constructors and current `IFunExp` retain positions. SoSyM B.4 Definition 8 retains the binding; Figure 21c's accepted bag key forgets positions. | Paper-level representation ambiguity/limitation, already exposed by `ordered_literal_key_fails`; require separation among declared formulas. Operand order alone does not prove an expression-to-DP encoding. |
| `[1 = 1]` without navigation | Historical `IEInt`/`genAExp` and current `IInt`/`genPExp'` impose no generator requirement for a navigation edge. Generic DP formulas permit zero arrows; Figure 21c total args and structural Compile's positive support do not. | Deliberate restriction in Lean's current bridges, not a language-wide prohibition. Whole-pipeline acceptance of this source text was not run. |
| Equal arrow bags, different isolated vertex bindings | B.4's full definition retains vertices; its arrow shorthand has extra hypotheses. Neither translator's expression syntax establishes injectivity of this projection. | Existing formalization preserves the distinction; `Separated` rejects the conflicting declared pair even when another arity arrow makes args total. |
| Two reference occurrences at the same target | The 2011 leaf-reference optimization uses a binary relation; current reified references and `genSetUniquenessConstraint` distinguish occurrences from set-reference uniqueness. Lean counts occurrence heads and keeps bag links. | Representation/feature evolution to investigate by fragment and mode; direct relational storage cannot retain duplicate identical tuples. Never infer bag identity from an optimized field. |
| Nested binder reuses a name; a later domain refers to an earlier binder | Both inspected resolver versions push bindings after resolving their domains. Current `SEnv`, `processDecl`, `resolveBind` and `genDecl` retain lexical context. Lean uses explicit typed binders. | Static alignment of mechanism, not an alpha-equivalence or shadowing correctness theorem. Fresh executable witnesses need a separate expression relation. |
| Inherited context and an explicit replacement group bound | CS846 §4.3 describes replacement of inherited group bounds. The selected [group contract](group-compilation.md) retains its own inherited/effective policy; current `findHierarchy`/`genGroupConst` supply separate evidence. | Possible language evolution or early-report ambiguity; do not infer one policy from another version. Review a concrete differing-bound example before changing the contract. |
| Positive group lower bound with no children | Both inspected generators skip empty groups; the adopted Lean contract counts literal zero. | Retained deliberate departure, already recorded in the group contract; unrelated to repairing total args. |
| Two component versions required to differ | CS846 Figure 13 uses one integer wrapper shared through version fields. CS744 §3.6 shows changed primitive storage; current code uses Int/ref paths, while Lean's selected contract uses mathematical Int and explicit singleton extraction. | The printed early encoding cannot supply two independent version values through that wrapper. Possible early limitation/report or compiler defect plus later evolution; no unbounded-integer equivalence follows from Analyzer results. |

For current expression handling, immutable loci are
[`Intclafer.hs`](https://github.com/gsdlab/clafer/blob/15adb2216909421bcb5022174d2d84ef2b42307c/src/Language/Clafer/Intermediate/Intclafer.hs#L175-L228),
[`ResolverName.hs`](https://github.com/gsdlab/clafer/blob/15adb2216909421bcb5022174d2d84ef2b42307c/src/Language/Clafer/Intermediate/ResolverName.hs#L143-L169),
and [`Alloy.hs`](https://github.com/gsdlab/clafer/blob/15adb2216909421bcb5022174d2d84ef2b42307c/src/Language/Clafer/Generator/Alloy.hs#L425-L562).
`_pid` identifies an expression occurrence where supplied, not its denotation;
`ClaferBinding` distinguishes global UID, local name and unresolved data.
`adjustPExp`/`genDecl` route navigation with the active path; this inspection does
not certify every inherited binder-domain adjustment. Repeated operands such
as `x + x`, swapped subtraction operands and shadowed names must remain distinct
test obligations if a future executable comparison is authorized.

The recovered material is sufficient to formulate the restricted syntax theorem;
it does not settle historical source-language equivalence. The original source
snapshot, historical integer/overflow settings, and executed expression witnesses
remain explicitly unestablished. No disagreement above authorizes a semantic
change to Lean, a key reinterpretation, or a new predicate dependency.

### Project-critical source disposition

Research follows the claims needed by an increment, using accessible primary
alternatives when they establish the exact point. Further recovery of the
2003 paper and missing 2000 pages is deferred unless such a claim cannot be
supported otherwise. These texts are not treated as read or as replaced in full.

| Needed claim or decision | Evidence and remaining owner |
| --- | --- |
| Ordinary-key correspondence | SoSyM B.1 and the delivered `Key` supply the semantics of the derived [ordinary-key correspondence](spec.md#ordinary-key-correspondence-and-repeated-marriages); the recovered p. 348 example and the restricted 2008 key explain the comparison. Its proof and finite marriage witness need no further acquisition. |
| Resolved identities versus repeated names | SoSyM §6.2.4 explicitly adds indices for uniqueness; recovered p. 354 and CSRG-566 Definition 5.1 support separating names and roles. The [resolved syntax](#resolved-2014-clafer-and-individual-shapes) and [Compile contract](compile.md) use this identity distinction. No general theory of object persistence is needed for that contract. |
| Which MCS roles denote one class or map | SoSyM §6.2.5 requires a graph/DP morphism. The [MCS representation](mcs-invariants.md) preserves independent role identities, resolved class/map referents and displayed names; repeated strings do not identify arrows. The approved [Q4](sources.md#mcs-gluing-and-the-approved-q4-rule) resolved-referent congruence and its incidence/declaration-preservation proofs are in [MCS gluing](#mcs-gluing-and-the-approved-q4-rule). This is a design decision, not a requirement to obtain one particular paper. |
| Closure or typed-instance coherence | The 2007 report and inspected 2008 definitions establish the relevant alternative frameworks. The present ordinary API needs neither extension. Reopen this design only for a concrete increment requiring marked arities or a typed-instance bridge, with size and interpretation hypotheses stated. |

The research assessment can be reviewed without completing the bibliography.
Revisit a deferred source when a named active claim depends on an unaudited
definition; record that claim, attempted alternatives and its issue owner.

### Lean library assessment

The bounded search inspected the full `Mathlib/` tree at the pin above for
`sketch`, `generalized/generalised sketch` and `institution`, followed relevant
category-theory modules, and checked GitHub repository queries
`sketch language:Lean` and `"generalized sketches"`, web/Reservoir discovery,
and the candidate README/manifests below. Keyword hits included proof outlines
and *Sketches of an Elephant* citations; they did not identify a sketch API.
Search results and compatibility are separate: none of the external candidates
was built against this project's Lean/Mathlib pins or added as a dependency.

| Inspected source | Relevant content and suitability limit |
| --- | --- |
| [Mathlib revision inspected](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) | `CategoryTheory/Limits/Shapes/Pullback/`, `FiberedCategory/`, `Grothendieck.lean` and `Bicategory/Functor/Pseudofunctor.lean` provide foundations. They do not supply the selected predicate/dependency signature, closure and satisfaction package together; those obligations remain to be specified. |
| [sinhp/LeanFibredCategories at a58604a](https://github.com/sinhp/LeanFibredCategories/tree/a58604a389544523aa171daf890386fb8317568b) | Fibers, Cartesian lifts and Grothendieck examples; README describes upstreaming foundations to Mathlib. Manifest pins Lean v4.4.0-rc1. Relevant background, without the required generalized-sketch layer. |
| [jacobneu/GeneralizedAlgebra at d2f4029](https://github.com/jacobneu/GeneralizedAlgebra/tree/d2f402944052f7d93d2f600ab1131c13d92d4351) | Generalized algebraic-theory signatures and generated algebra descriptions; Lean v4.13.0. A different specification language, without an inspected DP-sketch interpretation/reduct adapter. |
| [b-mehta/topos at c9032b1](https://github.com/b-mehta/topos/tree/c9032b11789e36038bc841a1e2b486972421b983) | Topos/pullback foundations; `leanpkg.toml` pins Lean 3.24.0. This is not a directly compatible Lean 4 dependency or a delivered diagram-predicate package. |

Retain the existing Mathlib dependency and ordinary `DPGraph` signature. Before
adopting an external library, check its license, exact API, maintained toolchain
compatibility and a compiling adapter with meaningful satisfaction/closure laws.
The scoped negative search cannot rule out other libraries or later versions.

<a id="span-composition-q1-research-for-4"></a>

## Span composition and relational reduction

The [span-library issue](https://github.com/gsdlab/clafer-semantics/issues/4) covers SoSyM B.1 Definitions
1–5, Theorems 1–2 and B.2.1–2. Its accepted implementation scope adopts the
correction below. The [span library](../DPGraph/Span.lean) implements that law and
its exact stronger-isomorphism criterion. This is a selected correction, not a
verbatim paper theorem. The abstract B.4/B.5 interpretation interface remains
independent of concrete predicate meanings.

### Source comparison

SoSyM B.1 distinguishes link identity, span isomorphism and relation reduction.
B.2.1, PDF p.30, first defines set-valued composition by union, then defines
span composition by a pullback of links. Its assertion that these coincide up to
isomorphism for relational inputs conflicts with its immediately following
two-path example. B.2.2 defines inversion by swapping legs.

Supporting full texts inspected for this question:

- Bąk, *Modeling and Analysis of Software Product Line Variability in Clafer*
  (2013), [Waterloo record](https://hdl.handle.net/10012/8039),
  [PDF](https://uwspace.uwaterloo.ca/bitstreams/fe498b08-4ee2-4247-9f2e-c1b3fc67d0ee/download),
  Appendix A.2.2, printed pp. 120–121 (PDF pp. 134–135). It repeats both the
  coincidence assertion and counterexample; it supplies no correction.
  SHA-256: `c623e685481a777b3387b8feb5aff9f9f62f431936318fba1830a75b3105b689`.
- Diskin, Easterbrook & Dingel, *Engineering Associations: From Models to Code
  and Back through Semantics* (2008),
  [author-hosted PDF](https://www.cs.toronto.edu/~sme/papers/2008/zTOOLS-08.pdf),
  §3.2–3.4, printed pp. 7–8. Labeled links retain repeated endpoint pairs;
  set-valuedness is a constraint. Inverse association ends have isomorphic
  extensions. This supports preserving links but does not establish the disputed
  composition claim.
  SHA-256: `34ed4bf6c4014e58445605392f03c5e638950dac6be07f3f0e7d485215b0d4cd`.
- Diskin, *Model Synchronization, Mappings, Tile Algebra, and Categories* (2011),
  [author-hosted manuscript](https://gsd.uwaterloo.ca/sites/default/files/zGttse11_0.pdf),
  Appendix B, manuscript pp. 61–63, Figure 32. It composes spans by pullback and
  explains associativity up to canonical isomorphism, or on isomorphism classes.
  Its application restricts both legs to injections. That restriction is stronger
  than jointly injective endpoint pairs and must not be imported into general
  Clafer mappings. §7.1, manuscript p. 45, also warns that a relational treatment
  loses structure carried by matching links.
  SHA-256: `0fdfb6cd9b6ff5006c9f6726ea6f105ea975079b5ef5a70c15f6581c6608153c`.

These texts are cited and independently analyzed; no publication text, figures
or third-party implementation are incorporated. SoSyM remains the primary
authority. The older thesis and the synchronization tutorial do not override it.

### Adopted correction and exact assumptions

Write `q ⋆ r` for **span composition** in source-to-target order, and `R ; S` for
**relational composition**. For spans `q : A ↛ B` and `r : B ↛ C`, let

```text
P = { (l, m) : Lq × Lr | tq(l) = sr(m) }
e(l, m) = (sq(l), tr(m))
red(q)(a, b) ↔ ∃ l : Lq, sq(l) = a ∧ tq(l) = b.
```

The adopted compatibility theorem, proved as `Span.red_comp` for arbitrary spans, is

```text
red(q ⋆ r) = red(q) ; red(r).
```

Proof: a composable link pair supplies the intermediate object `tq(l) = sr(m)`.
Conversely, an intermediate object and witnesses for the two reduced relations
supply a composable pair. This equates endpoint membership, not link types.
It requires no finiteness, decidable equality or injectivity assumptions.

The map from `P` onto the head of the relation span for the right-hand side sends
`(l,m)` to `e(l,m)`. It is surjective by the same argument. It is a bijection
exactly when `e` is injective, equivalently when for every `(a,c)` there is at
most one composable **link pair** with those endpoints. This is also necessary
and sufficient for the composite span to be isomorphic to that relation span.

When both inputs are relations (their endpoint pairings are injective), this
condition simplifies to at most one intermediate `b` for each `(a,c)` satisfying
`red(q)(a,b) ∧ red(r)(b,c)`. Sufficient special cases are that `q` is single-valued
or that the converse of `r` is single-valued; neither needs totality. For arbitrary
spans, uniqueness of `b` alone is insufficient because parallel input links can
still yield several link pairs.

For the counterexample, take `A={a}`, `B={b₁,b₂}` with `b₁≠b₂`, `C={c}`,
`q={(a,b₁),(a,b₂)}`, `r={(b₁,c),(b₂,c)}`. The pullback head has two elements,
while the relational composite has one. There is no bijection and hence no span
isomorphism. Both inputs are relations; `r` is even a total single-valued function.
Relational inputs therefore do not suffice, nor does single-valuedness of the
second input. The adopted correction preserves this example and replaces the
unqualified coincidence assertion with equality after reduction.

### Delivered implementation boundary and proof references

The operations and equivalences are independently available through `import DPGraph`.
Names below are relative to `DPGraph`; annotations beside the actual declarations
link their [requirements and proof obligations](traceability.md).

| Construct | Implementation and proof references |
| --- | --- |
| Spans and isomorphisms | [Basic.lean](../DPGraph/Span/Basic.lean): `Span`, `Span.Iso`, `Span.Iso.refl`, `.symm`, `.trans`, `.red_eq` |
| Indexed families and conversions | [IndexedFamily.lean](../DPGraph/Span/IndexedFamily.lean): `IndexedFamily`, `.Equivalence`, `.toSpan`, `Span.toFamily`, `Span.familySpanIso`, `IndexedFamily.spanFamilyEquivalence` |
| Relation membership (Theorem 1) | [IndexedFamily.lean](../DPGraph/Span/IndexedFamily.lean): `Span.red_toFamily`, `IndexedFamily.red_toSpan`; [Relation.lean](../DPGraph/Span/Relation.lean): `Span.red_ofRelation` |
| Set-valuedness (Theorem 2) | [Relation.lean](../DPGraph/Span/Relation.lean): `Span.jointlyInjective_iff_fiberwise`, `.jointlyInjective_iff_iso_relation`, `.relationIso` |
| Composition and laws | [Composition.lean](../DPGraph/Span/Composition.lean): `Span.comp`, `.identity`, `.leftUnit`, `.rightUnit`, `.associator`, `IndexedFamily.compSpanIso`, `Span.compFamilyEquivalence` |
| Inversion | [Basic.lean](../DPGraph/Span/Basic.lean): `Span.inverse`, `.inverse_inverse`, `.red_inverse` |
| Adopted reduction law and exact criterion | [Relation.lean](../DPGraph/Span/Relation.lean): `Span.red_comp`, `.compToRelation_surjective`, `.comp_iso_relation_iff`, `.comp_jointlyInjective_iff_uniqueIntermediate`, `.relations_comp_jointlyInjective_iff` |
| Sufficient conditions, without totality | [Relation.lean](../DPGraph/Span/Relation.lean): `Span.relations_comp_injective_of_first_singleValued`, `.relations_comp_injective_of_converse_second_singleValued` |
| Counterexamples | [Examples.lean](../DPGraph/Span/Examples.lean): `Span.Examples.twoPaths`, `.oneReducedPair`, `.second_singleValued_not_sufficient`, `.parallel_uniqueIntermediate`, `.parallel_composite_not_iso` |

Universe bounds remain compatible with the category and model-restriction
contract recorded in the [semantics issue](https://github.com/gsdlab/clafer-semantics/issues/15):
the family-to-span head lies in the maximum of source and index universes, and
the relation head in the maximum of the endpoint universes. A roundtrip need not
return a head in the original syntactic universe. Explicit joins and the mixed-universe
examples track these bounds without imposing one global universe or a resizing axiom.

The span library requires no bicategory, quotient of all spans, global finiteness
or executable object generation. The predicate contracts below, accepted in the
[concrete-predicates issue](https://github.com/gsdlab/clafer-semantics/issues/16),
interpret Table 3 commutation and inverse using link-preserving isomorphism;
equality of reduced relations alone does not establish these predicates.

## Audit coverage and remaining decisions

`impl~formalization-roadmap-sources~1`

The table extends the exact `DPGraph` mapping above through the two upper layers.
Future representations and obligations are proposals for their owning increments,
not additional promises of implemented mathematics. The [architecture](architecture.md)
links the delivered modules and states their theorem boundaries.
The [supporting-source audit limits](#supporting-sources-and-licenses) and
[Q1–Q8 dispositions](#question-dispositions-and-validation-tasks) supply the
remaining research obligations for this source-map artifact.

Covers:
- `req~formalization-roadmap~1`

| Construct and exact SoSyM locator | Representation and obligations | Implemented result and decision history |
| --- | --- | --- |
| Predicate catalogue: B.3 Table 3, §6.1.1–2, A.1 Table 2 | Separate typed arities and span meanings; invariance, multiplicity and empty/repeated-family boundaries; [common-target disjointness correction (Q8)](sources.md#predicate-contracts-and-the-accepted-q8-correction) | Selected vocabulary is proved; the [predicate implementation PR](https://github.com/gsdlab/clafer-semantics/pull/34) records delivery. Unsupported predicates remain deferred. |
| Formal CD: §6.1.1–3, Figure 21a–b | Raw/bundled CD, registry, naming and effective defaults; name-preserving morphisms are an explicit library specialization | Structure and morphisms are implemented in the [formal-CD PR](https://github.com/gsdlab/clafer-semantics/pull/35); whole Figure 21b models and guarded version comparison are implemented in the [telematics PR](https://github.com/gsdlab/clafer-semantics/pull/38). |
| Metamodel: §6.1.3, Figure 21c | Compatible vocabulary, nd/ad disciplines, full graph bindings; separate syntactic self-description from semantic instantiation | The [metamodel PR](https://github.com/gsdlab/clafer-semantics/pull/36) implements these disciplines. [Bounded self-description](architecture.md#bounded-self-description-and-figure-21b) retains the literal-key and argument-totality limits below. |
| Syntax and individual Shapes: §5.2 Figure 16, §6.2.2 Figure 22, Appendix 3 | Resolved deep AST and individual Shapes; IDs, containment, inheritance, references, abstractness, root/domains and finite traversal | [resolved syntax and Shapes issue](https://github.com/gsdlab/clafer-semantics/issues/3), [syntax](../Clafer/Syntax.lean) and [Shapes](../Clafer/Shape.lean) |
| MCS: §6.2.3 Figure 23, Tables 5–8 (see Appendix 5) | Accepted guarded incidence/naming and analogous expansion, preserving exact Shape presence rules and distinct identity levels; see the [inventory](mcs-invariants.md). The accepted [Q9](mcs-invariants.md#figure-23-source-multiplicity-correction) correction applies source `0..1` to the four ordinary-map and three inclusion-role associations, retaining exact Shape presence. | The [MCS disciplines issue](https://github.com/gsdlab/clafer-semantics/issues/20) records accepted guards and ownership bounds; role/referent/name separation is retained. |
| Constraints: Appendix D.1–D.4 | Resolved typed core, lexical binders, both joins, explicit inheritance widening and finite graph support; meaning remains distinct from syntax | The [core-typing issue](https://github.com/gsdlab/clafer-semantics/issues/21) records delivery; Appendix 4 notation decisions appear below. |
| Compile: §6.2.4 | [Structural Compile](compile.md): finite resolved-AST-to-MCS construction; derived termination, freshness, incidence, cojoining and kind/name preservation under explicit input well-formedness | The [Compile issue](https://github.com/gsdlab/clafer-semantics/issues/22) records delivery. Its construction depends on resolved syntax, MCS disciplines and typed constraint support. |
| Gluing: §6.2.5 and B.4 Definition 10 | Used-referent graph with approved [Q4](sources.md#mcs-gluing-and-the-approved-q4-rule) incidence/metadata consistency, exact declaration image and DP labeling; separate CD validity under naming/default completeness | [resolved-referent gluing issue](https://github.com/gsdlab/clafer-semantics/issues/23), [construction and proofs](#mcs-gluing-and-the-approved-q4-rule); no global pushout existence |
| Integration: Appendix 6 and selected earlier figures | [Representative examples](representative-models.md) exercise Compile/gluing with explicit coverage limits; the [complete Appendix 6 model](telematics.md) separately satisfies all twelve bodies | [representative integration issue](https://github.com/gsdlab/clafer-semantics/issues/24) and [complete Appendix 6 model issue](https://github.com/gsdlab/clafer-semantics/issues/64), delivered under their distinct contracts |

### Question dispositions and validation tasks

Q1–Q9 name the source questions in this table; [A1–A9](architecture.md#nine-architectural-decision-areas)
name design areas; [D1–D8](resolved-ir-comparison.md#decisions-accepted-locations-and-dependency-boundaries)
name compiler-comparison decisions. These project IDs are separate from the
paper's section numbering.
An accepted correction is a bounded decision, not permission to fill unrelated
source gaps. Keep the original issue discussions as the decision history.

| Question | Disposition and alternatives | Validation and owner |
| --- | --- | --- |
| Q1 — B.2.1 composition | Accepted: retain pullback links and prove equality after reduction. The unqualified relational-span isomorphism is false. | The [span implementation PR](https://github.com/gsdlab/clafer-semantics/pull/32) supplies `Span.red_comp`, the exact endpoint-injectivity criterion and two-path/parallel-link counterexamples; [source comparison](#span-composition-q1-research-for-4). |
| Q2 — Appendix 5 analogous clauses | Accepted: incidence/naming equations apply only to present roles; existing Shape rules separately require or forbid each role. The analogous expansion includes Sing/root, every supported primitive domain, the accepted parentless exception and both directions of canonical naming equivalences. | The [complete Table 5–8 inventory](mcs-invariants.md#appendix-e-inventory) enumerates the guards. The inventory links definitions and positive/negative witnesses; the accepted Figure 23 multiplicity correction is [Q9](mcs-invariants.md#figure-23-source-multiplicity-correction). |
| Q3 — Appendix 4 notation | Resolved for the selected core: ordinary common-element intersection is already printed as ∩ in D.4.2. D.4.1 equates E and S on set expressions, reconciling the mixed subscripts. D.1–D.3 govern typing; the implementation boundary is enumerated below. | [Core constraint typing](spec.md#resolved-core-constraint-typing) supplies typed syntax and explicit inheritance paths. The [denotation extension](constraint-denotation.md) supplies independent core meanings, local finite cardinality and the [singleton-extraction bridge](integer-extraction.md); no compiler-preservation theorem follows from a signature. |
| Q4 — labels and identity | Accepted MCS representation: preserve role identities separately from resolved class/map referents and displayed names, and state the identity level of cojoining equalities. Repeated parent/dref/isA strings do not identify arrows. Approved [Q4](sources.md#mcs-gluing-and-the-approved-q4-rule): identify exactly equal class/map referents; equal map referents require equal endpoint class referents, and identified roles require equal names, predefined identities/kinds and modes. Reject conflicts. | The [MCS representation](mcs-invariants.md) retains the data needed for intended identifications and repeated-name witnesses; [resolved-referent gluing](architecture.md#mcs-gluing) implements this congruence and proves endpoint/declaration preservation, then separate CD validity under explicit default assumptions. [Structural Compile](compile.md) retains generated identities. Existing `FormalCD` names remain metadata. |
| Q5 — self-description | Bounded syntactic representation and a separate restricted semantic self-instance are delivered. Universal every-CD realizability and a universe fixpoint remain outside scope. | The [bounded self-description proof](../FormalCD/SelfDescription.lean) establishes representation/well-formedness in explicit `CDOver` parameters. Preserve the ordered/isolated/repeated binding witnesses and literal key/total-args limits below. The [realization contract](metamodel-realization.md) supplies explicit source support/separation and proves the particular self-instance without changing those limits. |
| Q6 — acquisition and visual completeness | Partial audit: 2003 full text missing; twelve recovered 2000 pages inspected with four page gaps. The criticality assessment above records alternate evidence and conditional acquisition. Visual inspection alone does not replace a construct-by-construct inventory. | The [supporting-source assessment issue](https://github.com/gsdlab/clafer-semantics/issues/41) records the bounded assessment and reviewed source disposition. The [syntax correspondence](#resolved-2014-clafer-and-individual-shapes), [MCS inventory](mcs-invariants.md) and [representative coverage](representative-models.md) pair Figures 16/22/23 and Appendix 6 with text, labels, incidence and examples. Reopen acquisition for a named necessary claim lacking adequate primary evidence; never mark unread definitions audited. |
| Q7 — VC order and guard | Accepted: display.version ≥ server.version, guarded by a nonempty server fiber. Contrary adjacent PDF p.18 prose is the discrepancy. | The [guarded correspondence and whole-model proofs](#figure-21b-and-the-accepted-q7-correction) establish these cases: greater/equal pass, lower fails VC, absent server passes. No remaining implementation task for this correction. |
| Q8 — disjointness shape | Accepted: §6.1.2/Figure 21 common-target maps with nonoverlapping images; Table 3's common-source shape is erroneous. | The [predicate proofs](../DPGraph/Predicates/Examples.lean) establish typed arity, interpretation and overlap/repeated-nonempty-binding failures. [Contract below](#predicate-contracts-and-the-accepted-q8-correction); no second predicate or source-object inequality. |
| Q9 — Figure 23 source multiplicities | Accepted source correction: source `0..1` on the four ordinary-map and three inclusion-role associations means unique ownership within each image. The printed lower bounds force every MapRole into both parent_map and dref_map images, contradicting their distinct Table 8 names. | Shape/inheritance guards still require or forbid roles exactly. Head-class and formula source `1` are unchanged. The [correction and proof map](mcs-invariants.md#figure-23-source-multiplicity-correction) link the typed representation and nonempty witnesses. |

The accepted source/design cross-check and bounded supporting-source assessment
leave the named source gaps unaudited and further acquisition conditional.
The [architecture](architecture.md#roadmap-and-validation-accounting) records the
design rationale and proof-status boundaries separately from ticket completion.

<a id="appendix-d-rule-dispositions-q3"></a>

### Appendix 4 rule dispositions (Q3)

The published article identified above places D.1/Figure 28 on PDF p.32,
D.2 on PDF pp.32–33,
and D.3–D.4 on PDF pp.33–34. The [core constraint typing issue](https://github.com/gsdlab/clafer-semantics/issues/21)
disposition follows D.1–D.3 for typing and the maintainer's Alloy-inspired
relational set reading. Alloy is supplementary guidance, not a replacement
specification. No compiler implementation or third-party code is incorporated.

**Intersection and evaluator notation.** Visual inspection of D.4.2 confirms
that the intersection equation prints **∩**. Text extraction of this PDF
misidentifies the glyph. Ordinary
common-element intersection is the intended operation. D.4.1 explicitly identifies
E(SetExp, env) with S(SetExp, env), so the E subscript on right operands of
D.4.2's union, difference and intersection is reconciled by that equation. It is
not necessary to invent a conversion or change the meaning of either operand.
For example, intersection of {a,b} and {b,c} is {b}, while their difference is
{a}; intersection with the empty set is empty. The denotation witnesses check these ordinary intersection boundaries in the
actual typed core.

| Locator | Source contract | Delivered typing boundary |
| --- | --- | --- |
| D.1/Figure 28; D.3.1 | Universal quantification, conjunction, negation, comparison, arithmetic, cardinality, and embedded set expressions | `Expr` has Boolean/integer terms and class-indexed unary/binary collections. Boolean literals and integer literals are resolved core conveniences. `all` has a unary domain and a Boolean body; its variable has the element class and is intended to denote a singleton. Tuple quantification is not implemented. |
| D.3.1, Comparison / Arithmetic operator | Comparison requires a common type; arithmetic lists addition and subtraction although the conclusion displays only addition | Equality accepts any common core sort; less-than, addition and subtraction currently support integers. The integer-extraction extension supplies a partial singleton bridge with explicit domain evidence; string/other primitive operations remain implementation limits, not paper prohibitions. Cardinality yields an integer for either collection shape; no finiteness or evaluator theorem is asserted. |
| D.3.2, Set operators / Subsetting | Equal operand types; union, difference, intersection; Boolean subsetting | Both unary sets and binary relations have distinct union/difference/intersection constructors with a common shape, and Boolean subsetting. Explicit widening can first move inheritance-compatible operands to a chosen common class or endpoint pair. |
| D.3.2, Relational join | Binary–binary composition and unary–binary image, with matching middle type | Both joins are supported; `Path.navigate` builds endpoint-checked unary navigation. Widening is available before a join, so inherited members are not excluded. Reversed or unrelated endpoints require valid evidence and cannot be silently equated. |
| D.2, Descendants; §5.5 inheritance | Lookup takes inherited clafers into account | Widening records equal resolved identities or paths of actual super edges in the support graph. Both relation endpoints may be widened. The caller selects the common type; no least-common-supertype algorithm or name resolver is claimed. |
| Appendix 4 introductory prose; D.4.1, Set expression | Bare navigation defaults to `some`; no/one/lone/some test cardinality | Explicit typed syntax helpers express these tests using cardinality and integer comparison. A resolved input inserts the default helper; a collection is not itself a Boolean term. The denotation extension proves the helper equations and manually elaborates c01–c12; general textual desugaring correctness remains separate. |

D.2's reserved names, binder lookup and model lookup remain an upstream resolution
obligation. `this` is tied to the enclosing support vertex; head, parent,
dereference and target maps have resolved owners and checked endpoints. Display
names are metadata. Local variables use lexical positions and retain independent
binder IDs; duplicate names are allowed, while active IDs must be fresh. A domain
is outside its new binder's scope, and the body is inside it. External boundary
binders are outermost first and are reversed into the nearest-first typed context.

The finite support graph includes all maps and classes available to an expression,
including isolated/repeated occurrences and intermediate inheritance vertices.
Boundary scope and domain occurrence bags are retained separately; they are not
asserted to be an automatically extracted minimal support. A full graph binding
is required for a future predicate declaration (§6.2.2). This is an interface,
not a translation or a meaning proof.

The [independent denotation](constraint-denotation.md) now supplies `Expr`
meanings, explicit environments, local finite cardinality and explicit span
reduction. Substitution, a solver, parser, resolver and executable evaluator remain
outside this extension. In particular, `<` on arbitrary object sets is not justified by the schematic τ
in D.3.1; only the integer fragment is implemented. The interface does not settle
string ordering, automatic coercion selection, or tuple binders. The integer
extraction extension uses mathematical `Int` without overflow.
Those extensions require concrete source/semantic contracts before implementation.
The [requirements](spec.md#resolved-core-constraint-typing) and
[typed expression definitions](../Clafer/Constraints/Typing.lean) state
exactly the implemented claims. The [typing rejection witnesses](../Clafer/Constraints/Examples.lean)
that use `fail_if_success` check that invalid expressions cannot be elaborated.
Their enclosing `True` conclusions do not prove semantic impossibility;
expression truth and definedness belong to the separate denotation.

<a id="integer-extraction-and-appendix-f-version-operands"></a>

## Integer extraction and Appendix 6 version operands

The [integer-extraction contract](integer-extraction.md), accepted in the
[primitive-navigation issue](https://github.com/gsdlab/clafer-semantics/issues/67), extends the D.3–D.4
boundary with an explicit partial unary collection-to-integer operation. This is
a selected implementation contract for the primitive bridge, not a claim that
the paper spells out a runtime error API. Success requires an exact singleton of
a realized integer; invalid results are undefined (`none`). The integer-domain
encoding/decoder is reused from Figure 21, without using its VC predicate to
interpret general expressions. [The conversion contract](integer-extraction.md)
and [integer binding](../Clafer/Constraints/Integer.lean) state its limits.

The primary PDF above was used for Appendix 6 PDF p.34, D.3–D.4 and §6.1/Figure 21.
The selected Appendix 6 declarations have these navigation consequences:

| Source fragment | Resolved/semantic consequence |
| --- | --- |
| `comp` owns `version` referring to integer | version head from comp to reference objects, followed by a total functional dereference to the integer domain |
| ECU and display extend comp | separate inclusion maps justify inherited version access, preserving ambient objects |
| display owns `server` referring to ECU | server head and dereference lead to ECU before inherited version access |
| omitted version and server multiplicities | default 1..1, unlike Figure 21's 0..1 server; singleton results are derived from link bounds |
| display comparison | display.version >= server.version, with no additional guard |
| `plaDisplay` specializes display and constrains server to parent | a further whole-model restriction; the selected operand-definedness theorem does not assume it or implement all inherited structures |

The Lean fragment retains reference objects instead of identifying head maps
with the combined Figure 21 maps. Its semantic theorem assumes the selected
multiplicity/reference/inclusion discipline and derives singleton operands;
structural Compile alone does not discharge those assumptions. The concrete
examples include five structural objects and **all** integers. No bounded Alloy
arithmetic or compiler evidence is used. The [denotation extension](constraint-denotation.md) consumes this interface
and retains these singleton obligations.

## Predicate contracts and the accepted Q8 correction

The [predicate-vocabulary issue](https://github.com/gsdlab/clafer-semantics/issues/16) selects Table 3
(PDF p.13), §6.1.1–2 and Figure 21 (PDF pp.18–20), Appendix A.1 (PDF p.28),
and B.1–3 (PDF pp.28–30) of the hashed published article above. The maintainer accepted
§6.1.2/Figure 21's common-target disjointness meaning: distinct family members
have nonoverlapping target images. Table 3's common-source shape and its
source-inequality condition are erroneous. In particular, two inclusions
containing the same ambient object overlap even at equal source values;
repeated nonempty bindings fail disjointness. No common-source alternative is
part of this vocabulary.

The selected interpretation of Table 3 inverse and equality uses B.1 Definition 2
link-renaming equivalence, B.2.2 leg-swapping inversion and B.2.1 pullback
composition. Equality is triangular commutation up to span isomorphism.
The [span-composition correction (Q1)](sources.md#span-composition-q1-research-for-4) continues to distinguish this from equality after reduction.
Key compares finite tuples of bags using target-preserving source-fiber
equivalences, including multiplicity; Figure 21c permits a bag-valued argument.
Cover and corrected disjointness compare reachable target values and require
no set-valuedness. Zero-member key requires a subsingleton source, cover an
empty target, and disjointness is vacuous; the central arity vertex remains.

B.1.4/Theorem 2 gives set-valuedness as joint endpoint injectivity. A.1,
Table 2 and §6.1.1 give totality and single-valuedness as source surjectivity
and injectivity respectively. Single-valuedness excludes duplicate copies.
Literal inclusion (A.1, §6.1.1) additionally fixes the underlying ambient
object and supplies exactly one link per source. An arbitrary injection,
or a permutation moving an object, is insufficient.

Table 3 mult-trg/mult-src and B.1 indexed families count actual outgoing/incoming
links. Finite bounds are embeddings to/from `Fin`; an unbounded upper limit
adds no finiteness condition. Under set-valuedness, fiber evaluation is a
bijection onto distinct reachable values. Source bounds are target bounds
of the inverse. These are bounded semantic graphs over subsets of a specified
ambient type, with an explicit link universe, not an all-universes SetMap.
No automatic set-valued default is imposed.

The generic built-in vocabulary excludes VC, arbitrary path equations beyond
the triangle, and `FormalCD`/`Clafer`-specific predicates. `FormalCD` supplies the
separate corrected VC extension described below.

| Source locator | Concrete declarations (namespace `DPGraph.Predicates`) |
| --- | --- |
| Table 3 inv/= (PDF p.13); B.1 Definition 2, B.2.1–2 (PDF pp.29–30) | `Inverse`, `Commutation`, `inverse_symmetry`, `inverse_iff`, `commutation_iff`; `Span.Iso.inverse`, `.comp` |
| Table 3 key (PDF p.13); Figure 21c (PDF p.19) | `BagEquiv`, `Key`, `BagEquiv.transport`, `key_iff`, `key_zero` |
| Derived from B.1 Definitions 1–5 / Theorems 1–2 (PDF pp.29–30), Table 3 key and Figure 21c; comparison with Diskin et al. (2000) §2.1 p.348 | `Span.ofFunction`, `bagEquiv_ofFunction_iff`, `key_ofFunction_iff`, `targetValue`, `targetValue_eq_of_source`, `red_iff_targetValue_eq`, `functionalSpanIso`, `key_total_singleValued_iff`, `tuple_injective_zero_iff` |
| Finite witness motivated by Diskin et al. (2000) §3.3 pp.353–354 / Figure 1 and §3.5 p.356 | `Examples.Remarriage.same_spouses_different_dates`, `spouses_not_key`, `spouseDate_key` |
| Table 3 cover (PDF p.13); §6.1.2 (PDF pp.19–20) | `Cover`, `cover_iff`, `cover_zero` |
| §6.1.2/Figure 21 (PDF pp.19–20), accepted [common-target disjointness correction (Q8)](sources.md#predicate-contracts-and-the-accepted-q8-correction) | `Disjoint`, `disjoint_iff`, `disjoint_zero` |
| A.1 (PDF p.28), Table 2 (PDF p.13), §6.1.1 (PDF pp.18–19), B.1.4/Theorem 2 (PDF p.30) | `SetValued`, `Total`, `SingleValued`, `Inclusion`; fiber characterizations and `inclusion_subset`, `inclusion_identity` |
| Table 3 mult-trg/mult-src (PDF p.13), B.1 indexed families (PDF pp.29–30) | `InRange`, `TargetMultiplicity`, `SourceMultiplicity`, `distinctValuesEquiv`, multiplicity invariance/duality/distinct-value theorems |
| B.4 Definitions 6–9 and B.5 (PDF p.31) | `signature`, `semanticGraph`, `interpretation`; generic `Interpretation.Satisfies` and `.reduct` |

Annotations beside the [predicate definitions](../DPGraph/Predicates/Meaning.lean)
and [acceptance witnesses](../DPGraph/Predicates/Examples.lean) link them to the
current mathematical requirements. Transport and
invariance results are derived library statements for these selected contracts,
not additional claims attributed verbatim to the paper.

## FormalCD structure and selected morphisms

The [formal-CD structure issue](https://github.com/gsdlab/clafer-semantics/issues/17) adopts
the structural contract from the same hashed published SoSyM article, §6.1.1–3 and Figure
21b–c (PDF p.19; explanation PDF pp.20–21), over B.4 Definitions 6–10. The correspondence is:

| Source / selected contract | `FormalCD` declarations |
| --- | --- |
| §6.1.1 classes, maps, inclusion identities/names | `Raw.className`, `Raw.mapName`, `MapMode`, `RawOver.WellFormed.inclusion_name` |
| §6.1.2 typed predicates; B.4 Definitions 6–9 | Existing `DPGraph`, `Formula`, `Predicates.signature`; `arrowBinding`, `inclusionFormula`, `setValuedFormula` |
| §6.1.3 predefined naming discipline | `Registry`, `PredefinedKind`, `Raw.predefined`, `RawOver.WellFormed.predefined_name`, `.user_name`, `.unique_predefined` |
| §6.1.1–3 defaults; Figure 21c explicit bag-valued args | `Raw.mode`, `RawOver.WellFormed.inclusion_decl`, `.ordinary_decl`; `Examples.no_bag_default`, `.explicit_bag_wellFormed` |
| Adopted name/annotation/mode-preserving specialization of B.4 Definition 10 | `Hom`, `.id`, `.comp`, `.ext`, `.comp_assoc`, `.id_comp`, `.comp_id`, `.toDPHom` |
| Existing abstract B.5 reduct after forgetting | `Hom.reduct`, `.reduct_id`, `.reduct_comp`; `Examples.restrictedModel` |

The extra metadata equalities are an accepted library contract, not a verbatim
theorem about arbitrary DP morphisms. Class identities are vertices and map
identities are arrows; strings need not be globally injective. Different inclusion
arrows may both be named isA. A selected predefined identifier has one realization
at most, but no predefined entry is compulsory. Registry kinds distinguish the
singleton vocabulary from primitive domains without implementing their object sets.

WellFormed requires default membership in the authoritative effective declaration
set; it adds no generic `DPGraph` defaults or inference closure. Inclusion and bag
are separate modes. Inclusion's semantic consequences come from its already delivered
literal span meaning. User declarations are retained, including explicit bag
setValued constraints. Structural validity alone implies neither satisfaction nor
model existence; an explicit interpretation and a model proof remain necessary.
This increment reuses the supported predicate vocabulary, preserving [span composition (Q1)](sources.md#span-composition-q1-research-for-4) and [common-target disjointness (Q8)](sources.md#predicate-contracts-and-the-accepted-q8-correction).
The metamodel extension below adds nd/ad and Figure 21c construction; a general
constraint language and complete primitive/object-diagram semantics remain open.
Figure 21b supplies a bounded integer realization for its separate VC extension.

The [structural examples](../FormalCD/Examples.lean) and
[semantic examples](../FormalCD/SemanticsExamples.lean) exercise these contracts;
source annotations connect the declarations to their requirements.

## Figure 21c metamodel

The metamodel implementation, specified in the
[Figure 21c issue](https://github.com/gsdlab/clafer-semantics/issues/18), independently formalizes
§6.1.1–3, Figure 21c on PDF p.19, the explanation on PDF p.21 and B.4 Definition 8
on PDF p.31 of the 37-page publisher e-offprint with SHA-256
`653fc7868637680c44b6176d8ff643ec20149534fe1681ea4fc4ce636db76f2d`.
The figure and prose jointly determine the following inventory; no publication
images or text are vendored. Lean names below are in `FormalCD.Metamodel`.

The eleven distinct `Node` identities are Classifier, Class, Map, Incl, Predef,
SING, Dom, String, PredefStr, Formula and Signature. `SingletonClass.sing` describes
the modeled predefined class Sing, and `SingletonObject.star` its object; neither
is the metaclass `Node.sing`. The underlined SING node is the singleton annotation
in the metamodel's own small metadata registry. Concrete assignments to String,
PredefStr and Signature belong to interpretation context. Merely naming a node
Class or Signature supplies no universal collection of Lean types or signatures.

| Edge identity | Source → target | Displayed name and effective declarations |
| --- | --- | --- |
| predefStrIn | PredefStr → String | isA; inclusion |
| classIn | Class → Classifier | isA; inclusion |
| mapIn | Map → Classifier | isA; inclusion |
| predefIn | Predef → Class | isA; inclusion |
| singIn | SING → Predef | isA; inclusion |
| domIn | Dom → Predef | isA; inclusion |
| inclIn | Incl → Map | isA; inclusion |
| name | Classifier → String | name; ordinary setValued, total, singleValued |
| predefName | Predef → PredefStr | name; ordinary setValued, total, singleValued |
| so | Map → Class | so; ordinary setValued, total, singleValued |
| ta | Map → Class | ta; ordinary setValued, total, singleValued |
| args | Formula → Map | args; explicit bag, total; no setValued default |
| pred | Formula → Signature | pred; ordinary setValued, total, singleValued |

`classifiers` binds cover/disjoint to (classIn,mapIn), and `predefinedKinds` binds
them to (singIn,domIn), with the accepted common-target [Q8](sources.md#predicate-contracts-and-the-accepted-q8-correction) meaning. `keyBinding`
binds the literal key to (args,pred). The 30 `Declaration` cases enumerate seven
inclusions, five set defaults, six total and five single-valued annotations,
four cover/disjoint annotations, and key/nd/ad. Inclusion's existing meaning
already implies a total identity-valued function, without extra synthetic tokens.

The drawing omits dashed attachments for nd/ad. The following are **inferred
bindings**, justified by the selected constraint, not claims of hidden incidence:

- `nameShape` uses the nine left-hand nodes and exactly the seven inclusions and
  two name arrows. Canonical/user naming, optional predefined identity/kinds,
  inclusion naming and restriction along Predef→Class→Classifier and
  PredefStr→String need these nodes/maps. It omits so/ta, args and pred.
- `arityShape` has Formula, Signature, Map and Class and exactly args, pred, so, ta.
  Selecting a symbol, indexing its arguments and checking both endpoints requires
  this incidence. Extra arity vertices and occurrence labels are explicitly
  supplied data; they are not invented arrows in Figure 21c.

`NameContext` decodes names/identifiers and embeds strings into a bounded U.
`NameDiscipline` checks actual name links, reserved strings, realized optional
identifiers and kinds, unique identifier realization, isA names and the commuting
name-restriction square as a span isomorphism. It permits repeated classifier
names. The generic built-in inclusion declarations separately require identity
on the underlying ambient objects.

`ArityContext` supplies an independently bounded signature σ, graph G and explicit
embeddings of symbols, vertices and total arrows into U. `ArityDescriptor` provides
optional candidates for actual formula objects and optional occurrence indices.
`ArityDiscipline` checks domain sets, so/ta endpoints, a valid complete candidate,
a bijection from each actual args fiber to all arity arrows, the argument values,
and the selected pred value. Missing/invalid descriptions are rejected. Candidate
validity itself is equivalent to the existing typed Formula representation, by
`Candidate.formulaEquiv`; it is not supplied as a validity assumption by Context.

Every arity vertex remains in the candidate, including isolated ones. The graph
alone cannot recover this descriptor; interpretation is explicitly parameterized
by it. The bounded span links use `Type (max z w)` for `U : Type z`, with semantic
arrows in `Type (max z w + 1)`; signature/carrier universes remain independent.

<a id="literal-key-total-args-and-the-19-obligation"></a>

### Literal keys, argument totality and self-description

B.4 Definition 8 defines a formula as a symbol and a **full graph morphism**.
Its arrow-list shorthand explicitly assumes finitely many arrows and no isolated
nodes. The generic library does not impose those hypotheses. The PDF p.21 prose uses
indexed families for arguments, while the accepted Table 3 key compares bags by
fiber equivalence. These are different observations of a formula. The accepted
[formal-CD metamodel](architecture.md#figure-21c-and-compatible-vocabularies) contract preserves both; it does not reinterpret the generic key as indexed
identity or quotient existing formulas. Symbol plus all vertex/arrow actions
characterizes formula equality; bag-key satisfaction is an additional condition.

| Checked witness | Literal key | Total args | Exact conclusion |
| --- | --- | --- | --- |
| `ordered` pair | fails | holds | Same symbol and equivalent arrow bags, different positions/full bindings |
| `isolated` pair | fails | fails | Same symbol and empty arrow projection, different isolated vertex images |
| `repeated` singleton formula | holds | holds | Two distinct occurrences have the same arrow value; not set-valued |
| `fragmentModel` | holds | holds | Actual extended-interpretation model of ad/key/total with repeated args |
| `nameDiagram false/true` | not a formula/key fragment | not an args fragment | nd holds for user/canonical predefined naming respectively |

The ordered/isolated span witnesses are projections of the displayed full
bindings. They are not asserted to be full Figure 21c models. `fragmentModel`
checks an explicit declaration fragment; the separate name witnesses check nd.
The metamodel `diagram` is syntactically well-formed, which does not assert its
own semantic satisfaction. The separate
[canonical realization](../FormalCD/Metamodel/Realization/Self.lean)
proves whole-metamodel satisfaction under `context diagram`; no universal
every-CD-is-an-instance theorem is claimed.

The total bullet on args excludes an empty outgoing fiber for a realized formula.
Zero-arrow arities (with isolated vertices) remain valid generic formulas but
cannot satisfy that totality with their complete indexed argument representation.
This restriction is retained rather than erasing the figure annotation.

The bounded result in [SelfDescription.lean](../FormalCD/SelfDescription.lean)
reuses `Metamodel.diagram`, its well-formedness and inventory in the small
`CDOver` family with the concrete nd/ad vocabulary and SING registry. Its full
formula representation is the existing `Candidate.formulaEquiv`. This states
that MCD is representable as a formal CD; it claims no semantic self-instantiation,
universal realizability or self-containing universe. Literal key and total args
remain separate instance conditions, with the projection failures above intact.

## Figure 21b and the accepted Q7 correction

The [telematics issue](https://github.com/gsdlab/clafer-semantics/issues/19) selects the corrected
inequality **display.version ≥ server.version**. Figure 8 line 9 (PDF p.10), its
accompanying §4.2.3 discussion and Appendix 6 (PDF p.34) support this direction.
Section 4.3 (PDF pp.10–11) supplies the configuration context.
The paragraph accompanying Figure 8 describes the display's version as not lower
than the server's. Figure 21a (PDF p.19) explicitly guards the comparison by
`self.server->notEmpty()`: a display without a server satisfies VC vacuously.
Equality passes. The nearby PDF p.18 prose instead says the ECU's version is not
lower than the display's; that discrepancy is retained as a source error, not
an alternative interpretation. The rendering and original publication remain
reference inputs, not repository content.

The Figure 21b construction follows §6.1.1–3 and the exact twelve-formula list
on PDF p.21, with B.4 Definitions 7–9 supplying signature/formula/DP-graph structure:

| Identity | Incidence | Name / declarations |
| --- | --- | --- |
| i1 | ECU → Comp | isA; inclusion |
| i2 | Display → Comp | isA; inclusion |
| server | Display → ECU | server; 0..1, setValued |
| display | ECU → Display | display; 0..5, setValued |
| version | Comp → Int | version; 1..1, setValued |

Together with disjoint(i1,i2), cover(i1,i2), inverse(server,display) and
VC(server,i1,i2,version), these are twelve effective formulas, proved distinct.
Class identities are exactly Comp, ECU, Display and Int. Int has the canonical
primitive registry annotation; the example selects no Sing class. The registry
API still permits optional entries. The italic Comp label adds no separate
constraint: cover/disjointness impose the partition. The bullet/open arrowheads
on version are accounted for by 1..1; server's open head is accounted for by
0..1 and does not imply totality. Display remains a general map bounded by 0..5.

`FormalCD.Telematics.vocabulary` adds VC through the compatible extension API,
leaving `DPGraph.Predicates` and its [Q8](sources.md#predicate-contracts-and-the-accepted-q8-correction) common-target/inverse/multiplicity meanings
unchanged. VC has a real four-arrow arity with all four vertex images. Its
interpretation checks an explicit integer-domain realization and follows the
inclusion/version links for every server link. The theorem
`satisfies_vc_iff_guarded` connects actual formula satisfaction to the selected
integer comparison under inclusion and 1..1 version hypotheses.

The example models in `FormalCD.Telematics.Examples` realize all integers in
`Bool ⊕ Int`. `model_iff` characterizes all twelve declarations for arbitrary
ECU/display integers and a present/absent server link. Greater and equal cases
pass, lower fails only VC, and an absent server passes with a faithful 0..1
multiplicity. These are whole Figure 21b model claims, distinct from the bounded
syntactic self-description theorem and the Figure 21c fragment witnesses.

## Resolved 2014 Clafer and individual Shapes

The syntax and Shapes implementation, specified in the
[resolved-syntax issue](https://github.com/gsdlab/clafer-semantics/issues/3), covers selected
constructs from the same 37-page publisher e-offprint (SHA-256
`653fc7868637680c44b6176d8ff643ec20149534fe1681ea4fc4ce636db76f2d`).
Figures 16, 22 and 23 were visually cross-checked against their accompanying
text. The formalization is independent; no publication figures/text or compiler
implementation are vendored. The paper supplies this slice's semantic foundation;
the explicitly adopted child-default evolution below uses the pinned Haskell
compiler as supplementary implementation evidence.

| Source locator | Selected contract and Lean correspondence |
| --- | --- |
| §5.3.1–3/Table 4 (PDF pp.14–15), Figure 22 (PDF p.21) | `Reference`, `Kind`: basic, reference set and reference bag; resolved target IDs |
| §5.3.4–5 (PDF p.15)/§5.4 (PDF p.17), §6.2.2 (PDF p.21) | `Origin`, `Declaration`, `Tree`, `AST.WellFormed`: distinguished root, selected int/string/bool domains, nested and top-level abstract declarations, deep containment |
| §5.5 (PDF p.17), Figure 18 | `Kind.CanExtend`, `inheritance_kind`, `inheritance_parent`: no basic-over-reference or bag-over-set; equal parents when super is parented; local inclusion roles |
| Appendix 3/Figure 27 (PDF pp.31–32) | `Multiplicity`, `GroupCard`, `GroupMultiplicity`, `Defaults`: authored/effective intervals, unbounded upper limit, xor/or/mux/opt, explicit child overrides, inherited group provenance |
| §6.2.2/Figure 22 (PDF p.21), D.2 boundary (PDF pp.32–33) | `ConstraintBoundary`, `Binder`: resolved context, repeated scope/domain occurrences and separate binder identities; the [typed core](#appendix-d-rule-dispositions-q3) is supplied separately |
| §5.2/Figure 16/Table 4 (PDF pp.14–15), §6.2.3/Figure 23 (PDF pp.22–23) | `Roles.Class`, `Roles.Arrow`, `Shape`, local `Shape.diagram`: typed optional roles, inverse/triangle/multiplicity/set/key declarations using `FormalCD` and `DPGraph` |
| §5.5/Figure 18, Table 6's local inclusion endpoints (PDF p.22) | `Shape.SharedClass`, `Shape.Inclusions`, `Shape.OptionalInclusions`: head inclusion and source/target inclusions where both endpoints exist; global cojoining belongs to the [MCS layer](mcs-invariants.md) |
| §5.4 and §6.2.4 traversal (PDF pp.17,23) | `Tree.fold`, `Tree.child_smaller`, `AST.every_entry_indexed`, `parent_wellFounded`: derived finite representation/termination basis; no compilation correctness claim |

The resolved boundary accepts IDs, not textual resolution requests. `Defaults`
checks explicit values and the effective values supplied by an elaborator.
Clafer multiplicity sugar is already numeric at this boundary: `?` is 0..1,
`+` is 1..*, and `*` is 0..*. Authored values record whether an interval was
explicit, without preserving the original token spelling.

Group keywords retain their provenance through inheritance so their child-default
policy remains inspectable. The [current child-default policy](#current-child-default-policy)
distinguishes numeric 0..* from opt even though their group ranges agree.
Effective bounds must be valid; root/domain metadata is
separate from user defaulting. Acyclic inheritance uses an explicit rank witness
as a selected well-formed-input condition, not a theorem attributed verbatim to
Figure 22. Reference cycles are permitted and do not enter containment recursion.

### Current child-default policy

`GroupCard.childDefault` and `Defaults` adopt the numeric-group policy selected in
[the defaulting decision](https://github.com/gsdlab/clafer-semantics/issues/118).
An unannotated child has multiplicity `0..1` under `xor`, `or`, `mux`, `opt`,
or a numeric group other than exactly `0..*`. A numeric `0..*` group gives
`1..1`; an omitted group inherits its super's complete effective group, or uses
numeric `0..*` if there is no inherited group. Explicit child bounds override
these defaults. Keyword provenance survives inheritance: `opt` and numeric
`0..*` have the same group range but different child defaults.

This deliberately evolves Appendix 3/Figure 27 (PDF pp.31–32), whose general
`1..1` child default has an exception for keyword groups. Numeric groups followed
that general default when the SoSyM paper was completed. The
[historical SoSyM checkpoint](https://github.com/gsdlab/clafer-semantics/tree/sosym)
at `8a300bff11af2f458af70d56394f1899815455e9` preserves that convention together
with the accepted paper corrections. The numeric change is language evolution,
not a paper erratum or a claim about the paper's original meaning.

The supplementary implementation evidence is Haskell 0.5.4's
[`analyzeCard`, lines 221–230](https://github.com/gsdlab/clafer/blob/6750e6f591b2131549122c13dee94d3d2257eaea/src/Language/Clafer/Intermediate/ResolverInheritance.hs#L221-L230).
Its numeric exception makes choice groups usable without marking every child
optional. The adopted change concerns child defaults only: abstractness,
explicit overrides, group counting, resolved-input guards and theorem assumptions
retain their separate contracts. Matching defaults on the tested common domain
does not establish general Haskell frontend equivalence. The
[comparison audit](resolved-ir-comparison.md#compiler-054-compatibility) retains
its historical observations and current admission boundary.

**Accepted top-level abstract correction.** Section 5.3.4, PDF p.15, says
that a parentless abstract's CS excludes the *head* class. Section 6.2.3, PDF p.22,
says the head is always present, and Figure 23 gives the head-class role total
multiplicity.

The maintainer's accepted interpretation retains the head and
removes the source and parent-dependent maps. A top-level abstract reference
therefore has head, target and dereference, with no head map, parent map or
target map. The basic-source-present statement in Table 7 (PDF p.23) is read with
this top-level abstract exception (and its separate synthetic-root rule).
Source/target inclusion roles are likewise omitted when either endpoint is
absent; head inclusion remains. This is an explicit correction, not a claim that
the conflicting sentence says the same thing. The publication and historical
accepted snapshots remain unchanged.

The MCS structural implementation follows the [Q2](mcs-invariants.md#appendix-e-inventory) guards/analogous expansion,
[Q4](sources.md#mcs-gluing-and-the-approved-q4-rule) identity separation and [Q9](mcs-invariants.md#figure-23-source-multiplicity-correction) source correction in the [MCS inventory](mcs-invariants.md).
The typed constraint extension and [Q3](sources.md#appendix-d-rule-dispositions-q3) disposition are described above. The
[independent core denotation](constraint-denotation.md) supplies constraint meaning
and the Appendix 6 expansions; the [selected preservation bridge](constraint-preservation.md)
connects them to generated predicate meanings. [Structural Compile](compile.md)
and [resolved-referent gluing](#mcs-gluing-and-the-approved-q4-rule) have separate
input contracts; [representative models](representative-models.md) check their integration.

<a id="figure-23-and-appendix-e-mcs-discipline"></a>

## Figure 23 and Appendix 5 MCS discipline

The [MCS inventory](mcs-invariants.md) maps every applicable Tables 5–8 row and
analogous clause to definitions/propositions and boundary proofs. The source is
the same published article, §6.2.3/Figure 23 (PDF pp.22–23), Appendix 5 (PDF p.34), Tables 5–8 (PDF pp.22–23).
[MCS/Metamodel.lean](../Clafer/MCS/Metamodel.lean) gives a typed graph for the
nine nodes and twenty arrows, with the accepted seven-association source-bound
correction. Its nd/ad symbols explicitly attach to the whole structural context;
this binding choice makes all required data available without claiming that the
paper drew those dashed attachments. [MCS/Basic.lean](../Clafer/MCS/Basic.lean)
and [Laws.lean](../Clafer/MCS/Laws.lean) separate structural validity from
formula generation and gluing. Cojoining equates role-graph vertices. Arrow slots,
resolved referents and repeated names remain separate.

The [sample](../Clafer/MCS/Examples.lean) validates a nonempty family including
int/string/bool, basic/set/bag, parentless abstracts and guarded inheritance.
No third-party implementation or publication text is copied into these modules.

## Pinned compiler compatibility audit

The [resolved-IR comparison contract](resolved-ir-comparison.md) records the
documentation/source audit specified in the [compiler compatibility audit issue](https://github.com/gsdlab/clafer-semantics/issues/49),
under the [bounded semantic comparison project issue](https://github.com/gsdlab/clafer-semantics/issues/48), against compiler commit
[`15adb2216909421bcb5022174d2d84ef2b42307c`](https://github.com/gsdlab/clafer/tree/15adb2216909421bcb5022174d2d84ef2b42307c)
(package 0.5.3), with its MIT license inspected. Its matrix maps exact compiler
passes/fields to SoSyM §§5.3–5.5, 6.1–6.2/Figures 16/22/23, Appendices 1–3/5
and current Lean declarations. Compiler behavior is supplementary evidence,
not a replacement semantic authority. The original documentation-only audit
incorporated no compiler code or fixtures.

The audit retains the accepted [span composition (Q1)](sources.md#span-composition-q1-research-for-4), [common-target disjointness (Q8)](sources.md#predicate-contracts-and-the-accepted-q8-correction) and top-level abstract corrections. The
[comparison decisions D1–D8](resolved-ir-comparison.md#decisions-accepted-locations-and-dependency-boundaries) distinguish effective/default provenance, nested
abstractness, parentless abstract-reference keys/global cards, inheritance
refinement, hidden backend state, group interpretation, harness location and
structural prerequisites. They distinguish accepted interfaces from deferred extensions and compatibility
limits; they are not additional source corrections. Follow the contract's decision table
and example inventory before extending the supported fragment. In particular,
local Shapes and the B.5 reduct do not establish whole-model comparison;
the [structural semantics and checker bridges](structural-checker.md) supply the
separate whole-model interpretation and finite correctness results.

The default structural executable dependency is
[`f6ca5b887d7bacc09915c6fc0278064c8371beac`](https://github.com/gsdlab/clafer/tree/f6ca5b887d7bacc09915c6fc0278064c8371beac)
(package 0.5.7, merged PR #113). Its MIT license was inspected. The
[0.5.7 assessment](resolved-ir-comparison.md#compiler-057-compatibility) records
the full delta from the retained
[0.5.4 profile](resolved-ir-comparison.md#compiler-054-compatibility).
The [import guide](resolved-import.md) owns current archive/schema/build identities;
old capture imports retain their exact producer pin. This static adapter choice
leaves the separately qualified behavioral profiles unchanged. The paper remains
semantic authority.

## Structural Compile contract

[Compile](compile.md) implements the preorder traversal and unique-identifier
construction of SoSyM §6.2.4 (PDF p.23), with the existing Figure 23/Appendix 5
Tables 5–8 disciplines (PDF pp.22–23). It uses the accepted [guarded Appendix 5 clauses (Q2)](mcs-invariants.md#appendix-e-inventory) and [resolved-referent identity (Q4)](sources.md#mcs-gluing-and-the-approved-q4-rule) representation
and [Q9](mcs-invariants.md#figure-23-source-multiplicity-correction) presence/ownership corrections without selecting a gluing quotient.
Repeated references to one uniquely declared `DeclId` share its resolved class;
separate declaration heads retain fresh identities even when names coincide.
This sharing contract was accepted in the
[Compile issue](https://github.com/gsdlab/clafer-semantics/issues/22) and is consistent with §6.2.5's one class in multiple roles. The inspected
2000 p.354 passage supports the name/semantic-marker distinction but does not
settle general [Q4](sources.md#mcs-gluing-and-the-approved-q4-rule) gluing.

The accepted Compile-specific precondition `0 < support.mapCount` excludes
zero-map constraints from this transformation, preserving generic constraint
input and `DPGraph` arities and the existing MCS total-args promise. Constraint
symbols use the delivered occurrence-indexed signature, with no expression
interpretation. Generated local predicates are exactly the existing individual
Shape inventory plus guarded inclusion predicates; group/abstract semantic
translation and full constraint preservation remain outside this increment.

The [accepted group-inheritance contract](group-compilation.md) extends this structural
result through a separate generated component. Abstract groups are inheritable
bounds, applied at concrete contexts over the union of own and super-hierarchy
child heads. This follows the pinned compiler's `genGroupConst`, `analyzeGCard`,
`findHierarchy` and inheritance regressions, while empty inventories deliberately
retain literal count zero instead of the compiler's skip. The contract records
all six immutable compiler links and the comparison with §4.2.2, §6.2.2, D.4 and
Appendix 3.

The authored/effective default policy is unchanged. Vertex-only formulas use B.4
Definition 8 without claiming Figure 23 total args for the complete union.
The [finite structural semantics](structural-checker.md) supplies the selected
count/representation interface; [inherited realization](inherited-realization.md)
establishes inherited fields and commuting restrictions. Typed relation/count and exact union
gluing proofs establish the bounded correspondence, not whole-language semantics.

## MCS gluing and the approved Q4 rule

Primary source: SoSyM §6.2.5 (PDF p.23) describes labeling from class/map roles to
the classes/maps they denote and preservation of predicate declarations.
Appendix B.4 Definition 10 (PDF p.31) supplies the declaration-preserving DP-morphism
condition. The [resolved-referent gluing issue](https://github.com/gsdlab/clafer-semantics/issues/23)
selects the equality rule: equal classReferent/mapReferent values, with endpoint
and metadata consistency required of the input. This is an explicit adopted
interpretation of the paper's labels, not a theorem deriving identity from names.

The recovered Diskin et al. (2000) §3.3 p.354 distinction between names and
predefined semantic markers and CSRG-566 Definitions 5.1/5.4 (pp.34–36) support
keeping names, roles and semantic identities separate. Their exact provenance
and audit limits remain [recorded above](#universal-arrow-foundations-partial-source-assessment).
Neither supporting passage alone selects [Q4](sources.md#mcs-gluing-and-the-approved-q4-rule). No third-party text or code is
copied into the new modules.

| Source/decision | Lean implementation and proof |
| --- | --- |
| §6.2.5, approved [Q4](sources.md#mcs-gluing-and-the-approved-q4-rule) | [Gluing.lean](../Clafer/MCS/Gluing.lean): `Incidence`, `Compatible`, used `Class`/`Map`, `source_label`, `target_label`, `classLabel_eq_iff`, `labeledArrow_eq_iff`, `label` |
| B.4 Definitions 8–10 | `diagram`, `declared_iff`, `labelHom`, `translated_vertex`, `translated_arrow`: exact translated image and complete binding postcomposition |
| §6.1.1–3, Table 8 (see Appendix 5) | `raw_wellFormed`, `cd`; [Origins.lean](../Clafer/MCS/Gluing/Origins.lean): `originAnnotation`, `annotations_head`, `naming_of_valid`, `ofValid` |
| [Q4](sources.md#mcs-gluing-and-the-approved-q4-rule) acceptance boundaries | [Examples.lean](../Clafer/MCS/Gluing/Examples.lean) and [Boundaries.lean](../Clafer/MCS/Gluing/Boundaries.lean): intentional merges, repeated names, distinct parallel maps, conflicts, source-key/target-collision and DP/CD-default distinctions |

The input's effective defaults are explicit hypotheses, since arbitrary valid
MCS formula banks need not contain ordinary setValued or inclusion declarations.
The exact image is never silently completed. Bag mode and source key/total-args
semantics remain unchanged. No compiler integration, general constraint semantics,
model-existence theorem or global pushout claim follows.

## Finite structural candidate semantics

The accepted [structural comparison boundary](resolved-ir-comparison.md) uses the same primary
published SoSyM article and the existing [span composition (Q1)](sources.md#span-composition-q1-research-for-4), [common-target disjointness (Q8)](sources.md#predicate-contracts-and-the-accepted-q8-correction), parentless-abstract and Appendix 5
corrections. Effective input retains identity and numeric bounds without
reconstructing source/default provenance. The compiler pin remains comparison
context only; its Alloy facts do not define the Lean relation.

| Source | Structural obligation |
| --- | --- |
| §§5.3.1–3, 5.4; Table 4; A.1 | Finite supplied objects, containment/reference tables, exact parent/dereference multiplicity, local lower/upper bounds and set/bag reference occurrences |
| §5.3.4–5, §5.5; Figure 18; Appendix 5 | Root and abstract membership, shared-object subtype inclusion, abstract cover and common-target sibling disjointness; finite acyclic hierarchies establish containment reachability |
| Appendix 3; §6.2.2 | Effective own-child group bounds count the union of child head objects; inherited/abstract group extensions remain unsupported |
| B.1 Definitions 1–5/Theorems 1–2, B.2.1–2 | Ordinary relation-tuple links and link-isomorphic representation; composite target spans preserve composable occurrences under [Q1](sources.md#span-composition-q1-research-for-4) |
| §6.1–6.2, B.4 Definitions 6–10/B.5 | Interpretation into the existing bounded subset/span graph and explicit connection with the selected compiled structural declarations; global clauses supplement the local bank |

The shared ambient carrier represents unrelated overlap as well as subtype
sharing. Clafer satisfaction adds the declaration-disjointness clarification below;
generic `DPGraph`/`FormalCD` models remain unrestricted. No primitive value domain
or authored/default theorem is introduced. The [requirements](spec.md#whole-model-structural-satisfaction-and-interpretation)
and [structural checker contract](structural-checker.md) distinguish definitions,
correctness proofs and whole-model boundary tests.

The [small Lean walkthrough](getting-started.md) specializes this existing
contract to a manually resolved phone with an optional camera. Its
[checked declarations](../Clafer/Examples/Walkthrough.lean) exercise containment
and local cardinality with zero, one and two cameras. The displayed Clafer text
is explanatory input, not evidence of a verified parser or elaborator.

## Declaration disjointness clarification

The [declaration-disjointness issue](https://github.com/gsdlab/clafer-semantics/issues/87) adopts the static Alloy
translation's declaration-identity rule: distinct resolved declaration extents
are disjoint unless one declaration reaches the other through super edges.
This includes nested declarations and different inheritance trees. Containment
ancestry, equal names and reference targets do not establish comparability.
Subtype and supertype membership share the same object. Inherited context views
restrict existing field objects and links and are not fresh declarations.

The primary source correspondence has these limits:

| Passage | What it supplies; limit of the correspondence |
| --- | --- |
| §5.3.1–3/Table 4, PDF pp.14–15; §5.3.4–5, PDF p.15 and §5.4, PDF p.17 | Basic/reference declaration structure, abstract realization, root and containment. These do not state the global partition of all incomparable declaration heads. |
| §5.5/Figures 18–19, PDF p.17 | Identity-preserving inheritance, inclusion and inherited features. Super chains share objects; containment and repeated names are different relations. |
| §6.1.2/Figure 21, PDF pp.19–20; §6.2.3–5/Figure 23; Tables 6–8 (see Appendix 5), PDF pp.22–23 | Explicit inclusion and abstract-family cover/disjointness with accepted [Q8](sources.md#predicate-contracts-and-the-accepted-q8-correction). Local Shapes do not supply global disjointness between arbitrary unrelated heads. |
| B.5, PDF p.31; Appendix 6, PDF p.34 | Shared subset/span interpretation and inherited component/version/options views. Generic subset/span objects are not partitioned; a field's context restriction keeps its object/link identity. |

The paper does not uniquely determine the additional global rule. This is a
maintainer-adopted clarification, consistent with the selected translation, not a
theorem inferred from compiler agreement. Supplementary evidence is
[`Generator/Alloy.hs`](https://github.com/gsdlab/clafer/blob/15adb2216909421bcb5022174d2d84ef2b42307c/src/Language/Clafer/Generator/Alloy.hs#L144-L156)
(`claferDecl`/`genExtends`, lines 144–156), at the existing MIT-licensed
pin `15adb2216909421bcb5022174d2d84ef2b42307c`. The
[Alloy language reference, signatures](https://alloytools.org/spec.html#signatures)
specifies disjoint top-level signatures and disjoint sibling `extends` signatures;
subtypes are subsets of their parents. The accepted comparison profile remains
Alloy 6.2.0. These constraints propagate to incomparable descendants; inherited
fields remain relations over their existing signature objects.

The independent `Configuration.DeclarationDisjoint` obligation and its finite
ancestry decision implement this rule. Compile/gluing and arbitrary-span
normalization expose it as a global condition alongside the actual generated
bank. Admission, raw representation, exact pins and enumeration keep overlapping
candidates; the [bounded comparison regression](bounded-comparison.md) requires `agree_violates`. Reference
occurrences may still share targets according to the existing per-parent set/bag
rules. Group unions, inherited views, [span composition (Q1)](sources.md#span-composition-q1-research-for-4) and [common-target disjointness (Q8)](sources.md#predicate-contracts-and-the-accepted-q8-correction) retain their meanings.

<a id="appendix-f-inherited-realization-clarification"></a>

## Appendix 6 inherited realization clarification

The accepted nested-abstractness, inheritance and group combinations, together
with the Appendix 6 source inventory, are recorded in
[inherited realization](inherited-realization.md). This separate extension
preserves the finite checker's guarded domain: ordinary effective-abstract fields
are realized by their parents, explicit abstracts retain direct-subtype cover
and [Q8](sources.md#predicate-contracts-and-the-accepted-q8-correction) disjointness, and inherited maps restrict shared objects and links.
The equal-parent declaration rule remains in force; broader refinement is
unsupported. The linked contract records all 26 declarations, seven super edges,
five explicit abstract families, three xor inventories and twelve conjuncts,
with the pinned primary and supplementary source identities.

<a id="independent-constraint-meaning-and-appendix-f-elaboration"></a>

## Independent constraint meaning and Appendix 6 elaboration

The primary source is the same SHA-256-identified published SoSyM article, Appendix
D.1–D.4/Figure 28 PDF pp.32–34 and Appendix 6 PDF p.34. [Q3](sources.md#appendix-d-rule-dispositions-q3) selects ordinary
intersection; [Q7](sources.md#figure-21b-and-the-accepted-q7-correction) retains display >= server with no Appendix 6 optional-server
guard. The [denotation contract](constraint-denotation.md) describes the exact
partiality and local finite-cardinality boundary. The [inherited inventory](inherited-realization.md#constraint-scope-handoff)
records every c01–c12 expansion; `Telematics.Expressions.inventory` supplies its
typed body and checked support against that same complete structural AST.
Global abstract navigation uses a resolved extent, since a parentless abstract
has no synthetic-root head map. This is a resolved-core representation choice;
no general textual resolver or frontend correctness is asserted.

B.1/B.2 link identities remain in model spans. `ambientRelation`, `image_span`
and `join_span` make the D.4 relational reduction explicit, while head counts
retain different reference objects at equal targets. Source operations do not
justify imposing a finite universe of primitive values. The complete integer
realization and partial singleton extraction therefore have their own
[contract](integer-extraction.md). The expression environments reuse the
[inherited realization](inherited-realization.md) nonprimitive carrier; the
[selected preservation bridge](constraint-preservation.md) states the additional
primitive and admissible-model assumptions needed to compose these meanings. No supplementary compiler
claim or third-party implementation is introduced by these equations.

## Representative compilation and gluing

The [coverage matrix](representative-models.md) connects §6.2.4–5, selected
Figures 16, 18, 21–23 and Appendix 6 PDF p.34 to concrete checked examples. It reuses
the published article and the [d01–d26/c01–c12 inventory](inherited-realization.md),
without adding source interpretations or copying third-party material.
`Examples.Integration` applies Compile/gluing correctness and generated xor
predicates to concrete witnesses. `Examples.VersionCompilation` retains the
mandatory, unguarded c02 comparison and connects its navigation hypotheses to
emitted local declarations under an explicit integer-domain interpretation.
Structural attachment and operand definedness do not establish general expression
preservation or full Appendix 6 satisfaction. The independent expression meanings
are supplied by the [denotation contract](constraint-denotation.md); their compiled
bridge is supplied by the [selected preservation contract](constraint-preservation.md),
with the [complete fixture](telematics.md) supplying simultaneous satisfaction.

## Selected constraint preservation

The [preservation contract](constraint-preservation.md) connects SoSyM §6.2.2–5
and Appendix D.4 to B.4 Definition 10/B.5 using the actual generated support
bindings and label map. Predicate meanings universally evaluate typed bodies at
context objects; explicit external domains are closed by the existing universal
constructor. Original links, complete arities and [source decisions Q1–Q9](sources.md#question-dispositions-and-validation-tasks) remain unchanged. The
whole-model result composes the generated local/group/inherited/abstract bank
with these fixed meanings and retains its selected configuration assumptions.
It is not a universal source-text compiler-correctness result.

The twelve [Appendix 6 bodies](inherited-realization.md#constraint-scope-handoff)
all observe real navigation maps, so positive Compile support needs no dummy
edge. The finite structural projection's primitive `1..1` placeholder is separate
from the complete integer domain required by [integer extraction](integer-extraction.md)
and [constraint denotation](constraint-denotation.md). Section 5.3.5 PDF p.15 identifies
a primitive head with its value class; a complete integer-bearing fixture needs
an unrestricted primitive-head bound and actual root containment. The existing
resolved contract already permits those explicit fields; ordinary version/server
bounds and the [guarded finite checker](structural-checker.md) are unchanged. No combined model is inferred
by replacing only the primitive set in the old finite structural witness.

<a id="complete-appendix-f-model"></a>

## Complete Appendix 6 model

[The complete model](telematics.md) reuses the reviewed d01–d26 and c01–c12
inventory, including the manually checked PDF p.34 indentation and final selections.
It retains the accepted source corrections and inherited-field/group policies,
reference-head counts, global plaECU extents, c07's
implication vacuity and c02's unguarded display ≥ server comparison. The selected
primitive correction gives int unrestricted bounds and actual root containment;
it preserves mandatory version/server bounds and the mathematical Int domain.
No additional source interpretation or supplementary compiler claim is introduced.
The kernel-checked correspondence concerns this hand-authored resolved input;
source parsing, name resolution, default insertion and coercion elaboration
remain manually reviewed boundaries.

<a id="pinned-resolved-importer-51"></a>

## Pinned resolved importer

[The import protocol](resolved-import.md) implements the accepted effective-core
boundary from SoSyM §§5.3–5.5 and §6.2.2/Figure 22, with the selected [structural
interpretation](structural-checker.md). Appendix 3 explains the authored/default metadata gap; imported
effective values do not establish historical provenance or default correctness.

Compiler evidence is selected by the exact reviewed
[structural profile](resolved-ir-comparison.md#compiler-058-compatibility), with
historical captures replayed using their original repository revision and tools.
The default import adapter supports only the selected 0.5.8 revision. It retains
the obligations introduced by the earlier 0.5.7 merge:
`Intermediate/UIDs.hs`, `Generator/AlloyNames.hs` and
`ScopeAnalysis.withEmptyAbstracts` add the identity/zero-scope obligations.
`Intermediate/Intclafer.hs` owns the serialized types; `Language/Clafer.hs`
`analyze`/`generate` fixes the paired boundary. `Common.createUidIClaferMap`,
`Optimizer.optimizeModule`/`optimizeClafer`/`makeZeroUnusedAbs`, and
`Generator/Alloy.hs` `genModule`, `genRelations`, `genOptCard`, `genParentConst`,
`genGroupConst` and `genSetUniquenessConstraint` identify the retained hidden-state
and backend-processing obligations. `Front/AbsClafer.hs` and `LexClafer.x` supply
the pre-desugaring constructor/token audit. The original lts-22.44 resolver uses
`nikomi/json-builder@fef4700b53da502f8d70d2106c9f4b65e1a69b3f` and
`gsdlab/StringMap@2ce0adb947adaa5581d347ce8555ec76db44d815`.

The compiler archive hash and extraction trust boundary are in the import guide.
The exact copied upstream fixture retains [MIT attribution](../tests/fixtures/importer/LICENSE-upstream).
The external observational generator copy retains its upstream license header.
Kernel-checked importer representation is separate from upstream parser/type/
optimization correctness and from the separate [bounded Alloy comparison](bounded-comparison.md).

## Clafer Tools 0.6.1 reference boundary

The merged 0.6.1
[Haskell compiler](https://github.com/gsdlab/clafer/tree/41563e6a3bfd61b89d6fbf603e4e7d89f8cea501)
(`nightly-2026-12-04`, GHC 9.12.4) supplies the JSON producer, and the matching
[claferIG release](https://github.com/gsdlab/claferIG/tree/7989bd0dba77056c7040ecdb409dc3653c2c2084)
supplies the instance encoding exercised by the metadata probe. The merged 0.6.1
[Java tools](https://github.com/gsdlab/chocosolver/tree/7b190027b0eaacedf8be7dddcf60f40c944f94d7)
(Java 21, Choco solver 6.0.2, Alloy 6.2.0 and `clafer-z3`) supply a Java-only
toolchain without Haskell fallbacks:
[`claferc`](https://github.com/gsdlab/chocosolver/blob/7b190027b0eaacedf8be7dddcf60f40c944f94d7/frontend/src/main/java/org/clafer/frontend/ClaferCommand.java)
emits Alloy (with metadata and `.map.json` source maps), HTML (preserving
`[alloy| ... |]` and `[choco| ... |]` escape blocks), diagrams, rich/core JSON
and explicit models natively while retiring `-m choco`, `-m AlloyLtl` and
`clafersg --haskell-frontend`; `clafersg` solves static and temporal models
across Choco, Alloy and Z3 backends; and `clafer-ls` supplies the language
server. The 0.6.1
[VS Code extension](https://github.com/gsdlab/clafer-vscode/blob/bd52b51938f7b13306e44e31c3a1138f04a75a32/extension.js)
starts `clafer-ls.jar`, defaults to `claferc` for compilation and runs
`clafersg` with selectable backends (`auto`, `choco`, `alloy`, `z3`) or explicit
Alloy mode.

In 0.6.1 Haskell IR,
[`Intclafer.hs`](https://github.com/gsdlab/clafer/blob/41563e6a3bfd61b89d6fbf603e4e7d89f8cea501/src/Language/Clafer/Intermediate/Intclafer.hs#L143-L279)
retains `_modifiers._enum` and adds `CapturedBind` and `ILet` for evaluated-set
`let` capture, while
[`LexClafer.x`](https://github.com/gsdlab/clafer/blob/41563e6a3bfd61b89d6fbf603e4e7d89f8cea501/src/Language/Clafer/Front/LexClafer.x#L18-L21)
accepts Unicode in comments, strings and escape blocks without broadening the
ASCII/Latin-1 identifier grammar. The
[opt-in 0.6.1 importer](resolved-import.md#061-capture-and-replay) validates
the paired exporter, `generic-aeson-0.6.1/1` export schema, registry and
rebuilt backend UID map, while rejecting enums, constraints (including `let`)
and cross-profile receipts. The default structural profile stays on 0.5.8;
revisiting the separate behavioral temporal-`let` comparison exclusion remains a
future task.

## Clafer Tools 0.6.0 reference boundary

The tagged
[Haskell compiler](https://github.com/gsdlab/clafer/tree/6ca00eae77186514f344f2317b45441d37b5b069)
supplies the JSON producer. The matching
[claferIG tag](https://github.com/gsdlab/claferIG/tree/c2e677bcab3c7ef2d4bcb0eb55de3c934e564112)
supplies the instance encoding exercised by the metadata probe. The
[Java tools](https://github.com/gsdlab/chocosolver/tree/01078a7eb357deb7dcb7948d31fbf7e529f8d9b0)
supply `claferc` for rich/core text and native Alloy output, `clafersg` for
static Choco instances and temporal Alloy traces, and the `clafer-ls` language
server. The [VS Code extension](https://github.com/gsdlab/clafer-vscode/blob/26045bf0870395d6f0b744966ee048169c6fd187/extension.js)
starts that server, invokes Haskell `clafer` for its compile command and offers
both `clafersg` and `claferIG` for generation. HTML, JSON and Alloy generation
with an Alloy escape use the Haskell fallback in
[`claferc`](https://github.com/gsdlab/chocosolver/blob/01078a7eb357deb7dcb7948d31fbf7e529f8d9b0/frontend/src/main/java/org/clafer/frontend/ClaferCommand.java).

In Haskell `-m json` output, an ordinary declaration carries
`_modifiers._enum = false`. In `enum E = a | b`, the head and both literals
carry `true`. The [serialized declaration](https://github.com/gsdlab/clafer/blob/6ca00eae77186514f344f2317b45441d37b5b069/src/Language/Clafer/Intermediate/Intclafer.hs#L143-L152)
therefore differs even on inputs in the guarded structural fragment.
The [opt-in 0.6.0 importer](resolved-import.md#060-capture-and-replay)
checks the paired exporter, registry and backend UID map. It rejects enum-bearing
input and mixed-generation receipts. The default profile still requires the
exact 0.5.8 modifier record and compiler identity. Decimal optimization and temporal trace generation
also lie outside this structural import contract.

## Compiler 0.5.8 adapter sources

The [candidate build contract](resolved-import.md#candidate-build-qualification)
selects immutable compiler
[`dbc06d37ef23eb9186d1016e3bf678858621e92d`](https://github.com/gsdlab/clafer/tree/dbc06d37ef23eb9186d1016e3bf678858621e92d)
and claferIG
[`7942789d84939e98da38d4219cefbbd5b9e0d184`](https://github.com/gsdlab/claferIG/tree/7942789d84939e98da38d4219cefbbd5b9e0d184).
The [source/profile adoption](#qualified-058-source-and-comparison-profile) uses
this qualified build for current structural captures. Behavioral source identity
is updated with explicit dispositions; its independent meanings and proof
boundaries remain unchanged.

At the compiler pin, `Common.UIDIClaferMap` and
`ResolverInheritance` use `Data.Map`; `createUidIClaferMap` and the generator's
consumed-map branch retain the existing extraction obligations. The
[map implementation](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/src/Language/Clafer/Common.hs)
changes the map representation; ascending `toList` order is checked against live
0.5.7 receipts. `stack.yaml` selects `nightly-2026-11-11` and GHC 9.12.4 with module
parallelism eight. Its generated lock identifies the exact snapshot; no Git
extra dependencies remain. The accepted 0.5.7 resolver and its two Git dependencies
above remain historical build facts.

[`JSONMetaData.hs`](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/src/Language/Clafer/JSONMetaData.hs)
uses aeson's ordered `pairs`/`list` encodings for map/scope metadata, preserving
field sequence and entry sorting. The matching
[`JSONGenerator.hs`](https://github.com/gsdlab/claferIG/blob/7942789d84939e98da38d4219cefbbd5b9e0d184/src/Language/Clafer/IG/JSONGenerator.hs)
uses ordered `Series`, optional super/reference/value fields and nested elements.
The boundary probe compiles these original MIT-licensed sources externally;
no third-party implementation is copied into the repository.

The pinned [compiler changelog](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/CHANGES.md)
reports output equivalence for its positive models and case studies and support
for both GHC 9.12.4 and 9.6.7. Those are upstream reports. Local qualification
builds the Stack/GHC 9.12.4 route, compares the repository's common structural
fixtures with 0.5.7, and exercises the metadata and IG encoders directly. The
legacy metadata comparison confirms equal decoded strings but different bytes
for synthetic backspace/form-feed (`\b`/`\f` versus `\u0008`/`\u000c`). Thus the
reports do not establish byte equality for all encoder inputs. The candidate
parser's EOF `ErrorCall` is retained as an execution-error boundary.

These observations establish neither compiler preservation nor general
0.5.8 semantic agreement. Initializer, temporal `let`, absent-reference and
resolution changes retain the [profile dispositions](#qualified-058-source-and-comparison-profile).
The structural comparison also checks exact group-layout candidates. SoSyM
§§5.3–5.5 and §6.2.2/Figure 22 still ground the accepted structural interpretation.

## Qualified 0.5.8 source and comparison profile

`impl~compiler-058-profile-disposition~1`

The current source profile is **behavioral-0.5.8/v2**, based on immutable
[`gsdlab/clafer@dbc06d37ef23eb9186d1016e3bf678858621e92d`](https://github.com/gsdlab/clafer/tree/dbc06d37ef23eb9186d1016e3bf678858621e92d)
and the existing independently defined meanings, D1–D5 decisions and
[hard-initializer contract](behavioral-initializers.md). This is the merged 0.5.8
release. It supplies the sole current structural import/comparison pin;
the [build contract](resolved-import.md#candidate-build-qualification) fixes the
exporter, Stack/GHC, dependency lock and claferIG JSON boundary. Other source
revisions require a new delta review. No version label admits different source bytes.
The prior `behavioral-0.5.8/v1` profile at
`fca0deb9c766261f5c0d2ae57af4ba9b07e1279a` retains its historical evidence.

The release review compares exact source contents with the previously admitted
`fca0deb9c766261f5c0d2ae57af4ba9b07e1279a`, independently of the squash-merge
history in [upstream PR #119](https://github.com/gsdlab/clafer/pull/119). The
original adoption also compared exact source endpoints: structural
`f6ca5b887d7bacc09915c6fc0278064c8371beac` and behavioral
`af858ec0fe3ce2ceacb7fd120947c058233086d6`. The behavioral history diverges, so a
merge-base diff alone would not identify that endpoint's changes. The historical
[0.5.7 behavioral sources](#behavioral-profile-sources),
[PR113 comparisons](#pr113-root-binding-and-final-comparison-disposition),
SoSyM checkpoint and saved capture identities remain unchanged.

| Area / classification | Selected revision and disposition |
| --- | --- |
| Initializer T14 — semantic | `Desugarer.desugarInit` now emits hard constraints and uses a static-first pass. Adopt the already proved initializer contract, including independent declaration presence guards, original RHS environments, inherited clocks, collection scope, global initialization and scalar admission. Neither static output equality nor this source implementation proves agreement on undefined RHSs or all supported abstract forms. Initializers remain excluded from structural captures. |
| Parent-context RHS — semantic / frontend | `ResolverName.resolvePExp` retains `initvalue` around temporal RHSs; `ResolverType` preserves its type and `AlloyLtl` evaluates its operators using the fixed parent instance and original temporal attachment ([upstream #123](https://github.com/gsdlab/clafer/issues/123)). `Desugarer`/`ChocoModel` erase the marker only for display. This addresses the accepted temporal-condition counterexample at source level. Our transport still preserves the entire partial observation, including captures; general frontend/backend proof remains with compiler #126. |
| Conjunctive inheritance and finality — semantic | The initializer account records A and retention of the initial value under `finalref`/`final`. Keep both inherited and own equations; conflicts can force optional absence. Per-instance `:=`/`=` agreement still needs within-life RHS stability and admission assumptions. Collections keep their different clock. |
| Inherited-`=` warning — frontend diagnostic | `fixedInitialValues`/`showFixedInitialValues` now states that both equations hold: an equal value repeats the inherited one and a conflicting value leaves no instance ([upstream #124](https://github.com/gsdlab/clafer/issues/124)). It no longer claims “no effect.” The warning does not compare RHSs or remove an equation; targeted semantic diagnostics retain their proof obligations. |
| Parent-birth collections and bags — semantic | Explicit multivalued multiplicity selects parent initialization in the compiler. The release CheatSheet records that each inherited initializer retains its own per-instance or parent clock, following #170. Preserve the accepted classifier's authored/default provenance, full inherited declaration scope and distinct-target bag equality. Parentless/scalar rules and undefined-RHS agreement remain explicit source decisions, not claimed Haskell validation. |
| `let` — semantic / comparison boundary | Capture-avoiding substitution fixes parsing/elaboration, but re-evaluates changing expressions and erases unused undefined bindings. Preserve D1/D3 and the [executed temporal-let exclusions](#temporal-let-substitution). Defined same-state and stable-domain cases retain their stated agreement conditions. |
| Absent references — semantic / comparison boundary | `AlloyLtl.genConstraints` adds `always (this not in alive_x implies no this.@x_ref)` for declared references ([upstream #122](https://github.com/gsdlab/clafer/issues/122)), including abstract owners of inherited references. This implements the accepted empty-relation absence policy and removes the previous hidden-tuple defect at source level. Preserve the [accepted absence consequences](behavioral-formulas.md#absent-references-and-value-obligations), strict definedness and parent cancellation. Exact temporal value-obligation/replacement comparisons still need their own execution and domain qualification. |
| Group-cardinality/layout — adapter / frontend | `LayoutResolver` inserts a sibling-line separator; a leading `2..3` belongs to that line's group, not the preceding declaration. Same-indent expression continuation is rejected. Capture effective bounds without inventing authored provenance or changing Lean defaults; `group_layout` tests exact positive/negative candidates, and the capture tests retain the syntax rejection. |
| Ambiguous super diagnostics — frontend | `ResolverInheritance.resolveN` carries ancestor paths into uniqueness checking. Missing/ambiguous names remain compiler rejections, distinct from unsupported input and semantic violations. The importer still admits only its guarded resolved hierarchy. |
| Qualified supers and name precedence — frontend / comparison boundary | `resolveNSuper` chooses enclosing/global path roots, own before inherited children, and sibling before inherited plain-name supers. The source audit rejects qualified type paths; nested abstract/inherited lookup is outside S. The broader adoption/audit belongs to [compiler #129](https://github.com/gsdlab/clafer-compiler-lean/issues/129) and #128. Concrete supers remain permitted by richer Lean semantics despite the Haskell abstract-only check (S10). |
| S9 resolution order — frontend | The updated static errata records the accepted [Ancestors-before-Targets decision](https://github.com/gsdlab/clafer-semantics/issues/121). The resolved semantic API does not implement lookup. This established decision is distinct from the newer qualified-super audit. |
| Maps, JSON and dependencies — adapter | `Data.Map` replaces StringMap, preserving ascending UID extraction; aeson replaces json-builder. The [adapter assessment](#compiler-058-adapter-sources) records metadata order and decoded-string agreement, including differing backspace/form-feed escape bytes. The qualified route uses Stack 3.11.1/GHC 9.12.4 and its exact nightly lock; regenerated lexer/parser and removed dependencies do not relax identity checks. |
| Static Alloy — oracle | `Common.setReferenceKey` selects the own or nearest inherited set reference, excludes at-most-one multiplicities and top-level abstracts, and is shared by both Alloy generators ([upstream #121](https://github.com/gsdlab/clafer/issues/121)/[upstream #125](https://github.com/gsdlab/clafer/issues/125)). Thus different subclafers may share a target without an abstract global key. The exporter passes the consumed UID map. Reference-bearing abstracts and inherited references remain outside S, so the strict receipt equations and Lean admission stay unchanged; fresh direct set/bag comparisons and raw out-of-fragment key observations exercise the boundary. |
| Patterns and reference modifiers since the behavioral baseline — semantic correspondence | The [PR113 corrections](#pr113-modifier-and-pattern-revisions) are present: response-between covers later triggers, precedence-after uses the first opener, finaltarget fixes parent images, and combined modifiers survive. They align with the existing D2/D5 meanings. Historical mutant witnesses remain; source inspection does not supply unrestricted temporal backend agreement. |
| Root, empty collections, names and explicit output since the behavioral baseline — frontend / oracle | Preserve the [PR113 root/union disposition](#pr113-root-binding-and-final-comparison-disposition), UID/Alloy-name separation and existing empty-collection meaning. `noclafer`, static `clafer`, normalized navigation and explicit output do not expand the structural capture whitelist. Temporal explicit normalization and complete trace decoding remain downstream. |
| Previously retained temporal discrepancies — oracle boundary | The release adds live reference-refinement inclusion in `AlloyLtl.genConstraints` ([upstream #120](https://github.com/gsdlab/clafer/issues/120)) and inherited set keys ([upstream #121](https://github.com/gsdlab/clafer/issues/121)), addressing those reported defects at source level. Union-dead-target and unsupported root-navigation comparisons are not repaired by this delta. Preserve temporal `let` and partial-definedness limitations; source fixes do not establish full temporal agreement. |
| Choco declaration ordering — oracle-only | `Generator/Choco.hs` separates supers, references and constraints so later-declared reference targets can be refined. Current captures generate JSON/static Alloy, not Choco. No Choco backend or Choco equivalence claim is added. |
| Graph/HTML quoting and links — outside this repository's semantic implementation | DOT output quotes names/labels and HTML fixes qualified-super links. These output modes are outside the import/comparison options and add no semantic capability here. |
| Decimal/string arithmetic, optimizations and tooling — outside the selected profiles | Earlier 0.5.7 pipeline changes include decimal registry/options and explicit output; the existing exclusions and fixed options still apply. No new primitive, optimization, parser, scope-inference or solver support follows. Upstream prose about formalization is a secondary account, not evidence of unrestricted correctness or absence of defects. |

The behavioral paper §5 Definitions 1–5 and §§6.1–6.2 remains the primary
behavioral meaning; SoSyM §§5.3–5.5, §6.2.2/Figure 22 and Appendix 3 ground the
unchanged structural fragment. T1–T13 and S1–S12 retain their reviewed
qualifications; T14 is accounted for by B32 and the hard-initializer extension.
The selected errata's expanded finality explanation matches D5. Its added
formalization summaries do not strengthen any theorem's assumptions or scope.

The exact selected bytes below supplement the retained historical source table.
The complete source archive and tree identities are in the
[build contract](resolved-import.md#candidate-build-qualification).
The compiler and associated documentation are MIT licensed; the profile and
matrix are independently authored.

| Source at selected revision | SHA-256 | Role |
| --- | --- | --- |
| [temporal-semantics-errata.md](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/doc/temporal-semantics-errata.md) | `cc0196d5ede3fcf961364100995ec546ae4f5f0aaab0126ad15d61f813740ca7` | T1–T14 and finality clarification |
| [static-semantics-errata.md](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/doc/static-semantics-errata.md) | `e4857625ce309061621dcb200bcc7dba45a79cf1505517a80ff1c4815fc195aa` | S1–S12 and accepted S9 lookup order |
| [CheatSheet.md](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/doc/CheatSheet.md) | `794d3a909721698807d56bea07ceac2566d22681f7910df95c76b27ec2838c90` | Surface inventory |
| [initial-value.md](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/doc/initial-value.md) | `4e1c0047b657b6d61879cbb3c1ff84f257520992981550e173aa8af6ab88072a` | Supplementary initializer account |
| [AlloyLtl.hs](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/src/Language/Clafer/Generator/AlloyLtl.hs) | `b4c413c9522d14bf71859a0e00c37a7ee39535e896f836a50d0a1f80d25ff886` | Temporal generator and retained comparison boundaries |
| [Desugarer.hs](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/src/Language/Clafer/Intermediate/Desugarer.hs) | `f357d83735bc7a1da6bcef1d3428d9a728fde6804a732506f3be8307c30308d6` | Initializer clocks, patterns and let substitution |
| [ResolverInheritance.hs](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/src/Language/Clafer/Intermediate/ResolverInheritance.hs) | `0a5978364250d65d32e90db9d7f017f4c4c528157032c31eb8a0d7fd41156ce8` | Super lookup and multiplicity defaults |
| [ResolverName.hs](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/src/Language/Clafer/Intermediate/ResolverName.hs) | `1a7cb47b7bf4fcec98d8dfc9f4f5a0e84c374c4f70d70838cb3e775eb790c191` | Original-name resolution and parent rebasing |
| [Common.hs](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/src/Language/Clafer/Common.hs) | `0bef392268bf77ce57aa0791f65823cf6b026ae6d895f94291120302197243e2` | Shared parent-local set-key selection |
| [Alloy.hs](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/src/Language/Clafer/Generator/Alloy.hs) | `55de24092ebc792d11f5cd6c80ef2cf50e473b09e9c12deb3a9c44d926088e08` | Static set keys and observational adapter boundary |
| [ResolverType.hs](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/src/Language/Clafer/Intermediate/ResolverType.hs) | `73cc35c6db87595ace96a1b098d066b9939e9ee4ed6c348a9b7a7cb7c45f0c41` | Initializer marker type preservation |
| [Clafer.hs](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/src/Language/Clafer.hs) | `7274332dbb551cf3e28d079a5b5b7dacf652488dfae7d12ab29d8602b2dd50db` | Inherited-initializer warning |
| [ChocoModel.hs](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/src/Language/Clafer/Generator/ChocoModel.hs) | `41d7649488983f13f97ecbbadf947afa69502d44a67a2cb351a0aa3715a2e323` | Initializer marker display |
| [CHANGES.md](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/CHANGES.md) | `ccb3fbba29d723abb181ffb45d1a31f8891dd6425dc75f0aadeb61e0b523ffd4` | Release corrections and declared release date |
| [LICENSE](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/LICENSE) | `c630ca360518868845360498ff7b2ba02c6bd39cc718ff403e5eef4d875667be` | MIT terms |

Current full validation executes live 0.5.8 captures, guarded exact-candidate
Alloy comparisons and current replay. Paired fixtures compare the immutable
0.5.7 producer without admitting its manifests. Historical comparison replay
uses the original repository revision and tools, never rewritten receipts.
The [import protocol](resolved-import.md) and [bounded comparison contract](bounded-comparison.md)
retain source-stability, solver, arithmetic and representation assumptions.

Downstream [compiler #128](https://github.com/gsdlab/clafer-compiler-lean/issues/128)
consumes the accepted immutable semantics commit, this profile and the build
identities, retaining its separate lookup prerequisite. Compiler
[#125](https://github.com/gsdlab/clafer-compiler-lean/issues/125),
[#126](https://github.com/gsdlab/clafer-compiler-lean/issues/126) and
[#127](https://github.com/gsdlab/clafer-compiler-lean/issues/127) own absent-reference
adoption, initializer elaboration and final feature qualification.
This profile does not complete those tasks or prove Haskell
preservation.

Covers:
- `req~behavioral-profile~1`
- `req~behavioral-source-correspondence~1`
- `req~resolved-ir-comparison-contract~1`
- `req~clafer-resolved-import~1`
- `req~clafer-bounded-comparison~1`
- `req~clafer-comparison-replay~1`

## Reusable semantic foundations

The [span laws](../DPGraph/Predicates/Relational.lean) and
[navigation laws](../DPGraph/Predicates/Navigation.lean) are derived from Appendix 2 mappings (legacy B.1 Definitions 1–5), composition
(Q1), Table 3 and Appendix 1. Moving these statements into DPGraph adds no
functionality, finiteness or identity hypothesis to generic spans.
The [exact-image law](../DPGraph/Semantics.lean)
is a specialization of Appendix 2 satisfaction under translation (legacy B.5),
with explicit equality of declaration images; it is not unrestricted model reflection.

[Referent graph construction](../DPGraph/Gluing.lean) and
[metadata descent](../FormalCD/Gluing.lean) factor the existing §6.2.5 construction
and §§6.1.1–3 validity proof. Equal-referent identification remains the accepted
Q4 policy in Clafer; the generic construction takes referents as parameters and
inserts no defaults. It asserts no new global pushout or object-diagram equivalence.

[Integer realization](../FormalCD/Integer.lean) factors the explicit §6.1/Figure 21
domain and the accepted Appendix 4 partial-singleton bridge. Its extraction error
API remains a selected library contract, not a verbatim paper definition. The
Figure 21 guarded VC meaning and Clafer expression meanings retain their separate
source obligations. No source correction, supported fragment or comparison pin changes.

## Behavioral profile sources

`impl~behavioral-profile-sources~1`

The historical `behavioral-0.5.7-candidate/v1` profile used source candidate
`gsdlab/clafer@af858ec0fe3ce2ceacb7fd120947c058233086d6`, the unmerged candidate
of [release PR 113](https://github.com/gsdlab/clafer/pull/113).
These exact bytes remain the provenance for the original semantic decisions
and historical regression mutants. The [current source/profile disposition](#qualified-058-source-and-comparison-profile)
records their endpoint comparison with 0.5.8. The historical SoSyM identity and
all recorded execution identities remain unchanged.

The behavioral primary reference is Juodisius, Sarkar, Mukkamala, Antkiewicz,
Czarnecki and Wąsowski, *Clafer: Lightweight Modeling of Structure, Behaviour,
and Variability*, The Art, Science, and Engineering of Programming 3(1), article
2 (2019), [DOI](https://doi.org/10.22152/programming-journal.org/2019/3/2),
[arXiv 1807.08576v1](https://arxiv.org/abs/1807.08576v1). Locators use its printed
`2:n` article pages: §5 Definitions 1–5 and expression equations, pp. 2:23–28;
§6.1 defaults/sugar, pp. 2:29–32; §6.2 historical implementation, p. 2:32.
Sections 8–9 supply design/related-work context. This is a focused audit, not a
claim to have reviewed the entire paper or its entire model collection.
The paper is CC BY 4.0 (license notice on its first page). Its file remains
external; the contract gives attributed paraphrases and mathematical obligations.
SoSyM remains the structural primary reference; this paper does not supersede
its recorded corrections or the static comparison contract.

All compiler paths below are at the immutable candidate above. The source is
MIT licensed; preserve its copyright/license notice if incorporating code or
substantial documentation. The profile is independently authored, and compiler
implementations supply comparison evidence rather than definitions by fiat.

| Source | SHA-256 of inspected bytes | Role |
| --- | --- | --- |
| [Behavioral paper PDF](https://arxiv.org/pdf/1807.08576v1) | `b5c03f295e490e7c97878cdb3b9f2ec6aa3f6b667de19988a48c59faba76bb06` | Primary behavioral definitions and source-sugar account |
| [Temporal errata](https://github.com/gsdlab/clafer/blob/af858ec0fe3ce2ceacb7fd120947c058233086d6/doc/temporal-semantics-errata.md) | `d42a6f72ddfc70e3ef628e7d7ad2c3ae99e468185fdb5a7056fe80d38e861d4d` | T1–T13, including deliberate changes and correction classifications |
| [Static errata](https://github.com/gsdlab/clafer/blob/af858ec0fe3ce2ceacb7fd120947c058233086d6/doc/static-semantics-errata.md) | `0e3aa5c138c70773709fd13f210301100d7116f091482518ab2f5fe0a4080d8c` | S1–S12 prerequisites, differences and unresolved resolution order |
| [CheatSheet](https://github.com/gsdlab/clafer/blob/af858ec0fe3ce2ceacb7fd120947c058233086d6/doc/CheatSheet.md) | `d8de22fc45850ca87dc080121fcf1a1421db86c4951ea9f56ec5e9ba6f14ee5e` | Behavioral surface inventory and aliases |
| [AlloyLtl.hs](https://github.com/gsdlab/clafer/blob/af858ec0fe3ce2ceacb7fd120947c058233086d6/src/Language/Clafer/Generator/AlloyLtl.hs) | `68423e38d8002f6875bc72ebe267959cc5f44b2d0a5077446e304ae6e1a5057a` | `pushNegations`, `genPExp'`, `thisAlive`, `parentRel`, `genIFunExp`, finality and scope comparison |
| [Desugarer.hs](https://github.com/gsdlab/clafer/blob/af858ec0fe3ce2ceacb7fd120947c058233086d6/src/Language/Clafer/Intermediate/Desugarer.hs) | `8fbe866a70521a25dfe75ad191dc0737887376877ccfb37921c26a4901e68ad7` | `desugarClaferTrans`, `desugarTrans'`, `desugarSequence`, `translateTmpPatterns`, `desugarInit` |
| [Compiler LICENSE](https://github.com/gsdlab/clafer/blob/af858ec0fe3ce2ceacb7fd120947c058233086d6/LICENSE) | `c630ca360518868845360498ff7b2ba02c6bd39cc718ff403e5eef4d875667be` | MIT terms for compiler and associated documentation |

The errata, CheatSheet, AlloyLtl and compiler-license digests above are the exact
Git-blob bytes. Earlier acquisition copies had one appended LF; removing that
acquisition artifact changes their digests without changing source content or
the pinned compiler revision.

The following public decisions explain the candidate; their corresponding
immutable source text above controls reproducibility:

- [Parent-lifetime transition qualification](https://github.com/gsdlab/clafer/issues/107#issuecomment-6636750785): stable and replaceable machines need different properties.
- [Inherited reference modifiers](https://github.com/gsdlab/clafer/issues/109#issuecomment-6641695619): final/finalref/finaltarget must apply to inherited references too.
- [Signed temporal normalization](https://github.com/gsdlab/clafer/issues/110#issuecomment-6636751499): normalize negations before lifetime bounds, retaining one/lone barriers.
- [Errata review dispositions](https://github.com/gsdlab/clafer/issues/111#issuecomment-6636751998): trace-wide scopes, fixed parent across lifetimes, transition attachment and effective-group change.
- [Root and parent correction](https://github.com/gsdlab/clafer/issues/112#issuecomment-6641299178): synthetic static root versus temporal root, actual parents of abstract instances and explicit backend limits.

The [adopted D1 disposition](https://github.com/gsdlab/clafer-semantics/issues/123#issuecomment-6684849831)
selects captured identities/sets with current navigation, including the distinct
standalone-this and direct-navigation behavior. The
[formula contract](behavioral-formulas.md) records that deliberate departure from
the paper's snapshot-pair evaluator and checked changing-reference witnesses.
Pattern and encoding obligations remain separate from the delivered source adapters.
The [contract decision register](behavioral-profile.md#decisions-requiring-contract-review)
keeps those differences visible before any new definition. The existing
[structural comparison](resolved-ir-comparison.md) and historical SoSyM checkpoint
remain separate profiles with their original source identities.

The [structural prerequisite audit](behavioral-structure.md) records exact API
reuse domains, the pinned compiler's off-live reference comparison limit, and
the adopted arithmetic/partial-domain and initializer decisions (D3/D4),
with richer admission and exact common-fragment agreement.

Covers:
- `req~behavioral-profile~1`
- `req~formalization-roadmap~1`

## Behavioral structural and partial-atom correspondence

The [structural contract](behavioral-structure.md) covers SoSyM §5.3.4/§5.5,
§6.2.2 and Appendix 4 together with behavioral §5 Definitions 1–3 and the
expression equations (pp. 2:23–28). It adopts S6's nested abstract/refined-parent
change, S3/S4/T11's inherited child-head counting, S7's actual-parent observation
and S9/T8's inherited references. Authored abstract types remain distinct from
ordinary inherited fields. S10 explicitly classifies abstract-super-only compiler
support as a limitation; source concrete inheritance remains permitted.

Behavioral Definition 2 gives a single partial link function on identities;
the explanation following Definition 3 contrasts this with association-indexed
relations. `Structural.ReferenceCoherent` retains that shared target across
refined reference annotations. At the pinned compiler revision,
[Alloy.hs lines 294–312](https://github.com/gsdlab/clafer/blob/af858ec0fe3ce2ceacb7fd120947c058233086d6/src/Language/Clafer/Generator/Alloy.hs#L294)
implements `genRefSubrelationConstriant`, while
[AlloyLtl.hs genConstraints](https://github.com/gsdlab/clafer/blob/af858ec0fe3ce2ceacb7fd120947c058233086d6/src/Language/Clafer/Generator/AlloyLtl.hs#L278)
does not emit its counterpart. This observed code difference is a comparison
obligation, not a reproduced end-to-end backend failure or authority to weaken
source reference coherence. The file hashes remain in the source tables.

The [reviewed partial-domain disposition](https://github.com/gsdlab/clafer-semantics/issues/126#issuecomment-6687520296)
adds strict definedness to the adopted partial mathematical arithmetic. It checks
all Boolean operands and domain members and all active observations in a temporal
operator's uninterrupted parent interval; next checks only its next state,
anchors only their trigger. This is a deliberate extension, not a claim that the
paper or either backend specifies partial temporal arithmetic. Completion
independence and exact total/static compatibility are proved separately from
source signed truth and from future bounded encoding.

The same review explicitly excludes declaration `:=` from the historical base profile.
The pinned [CheatSheet initializers](https://github.com/gsdlab/clafer/blob/af858ec0fe3ce2ceacb7fd120947c058233086d6/doc/CheatSheet.md#L128)
says default initializers lack backend support; `desugarInit`/`desugarInitHow`
([Desugarer.hs lines 195–211](https://github.com/gsdlab/clafer/blob/af858ec0fe3ce2ceacb7fd120947c058233086d6/src/Language/Clafer/Intermediate/Desugarer.hs#L195))
emits an assertion for `:=`, which supplies no override/default semantics.
Constant `=` retains its presence-guarded equation at every live enclosing
attachment state. Behavioral §6.1 p.2:29 does not make it a birth-only initializer.
That base profile requires an unsupported-form diagnostic and preserved resolved
presence/value views; the extension below supersedes its initializer restriction.
All implementations and proofs are independently authored.

The later [initializer definedness decision](https://github.com/gsdlab/clafer-semantics/issues/169)
and [collection presence-guard extension](https://github.com/gsdlab/clafer-semantics/issues/170)
select declaration-level definedness guards for both single references and
collections. The [candidate equations and exact proof boundary](behavioral-structure.md#candidate-initializer-equations)
combine behavioral §5 Definitions 3–5 and §6.1 with T7/T9 birth/attachment
semantics. The partial-definedness guard is an adopted extension, not a rule
derived from the paper. The source comparison is pinned to
[`initial-value.md` at fca0deb](https://github.com/gsdlab/clafer/blob/fca0deb9c766261f5c0d2ae57af4ba9b07e1279a/doc/initial-value.md)
and [T14](https://github.com/gsdlab/clafer/blob/fca0deb9c766261f5c0d2ae57af4ba9b07e1279a/doc/temporal-semantics-errata.md#t14-the-initializer--is-the-initial-value-of-a-reference-change).
Their static output-equivalence examples do not establish partial-arithmetic
agreement. The production initializer extension adopts the reviewed decisions while
retaining the historical strict API and installed compiler pin.

## Initializer supported-form decisions

The [initializer contract](behavioral-initializers.md) consolidates the accepted
#170 decisions: [inherited clocks and bag target sets](https://github.com/gsdlab/clafer-semantics/issues/170#issuecomment-6828814089),
[narrowing and explicit abstract multiplicities](https://github.com/gsdlab/clafer-semantics/issues/170#issuecomment-6829541813),
[global initialization and scalar RHSs](https://github.com/gsdlab/clafer-semantics/issues/170#issuecomment-6831046961),
and [ordinary defaulting and diagnostics](https://github.com/gsdlab/clafer-semantics/issues/170#issuecomment-6831423636).
The clock/lifecycle foundation is behavioral §5 Definitions 2–5 and §6.1, T7/T9;
structural heads, reference keys and multiplicities retain SoSyM §§5.3–5.5 and
Appendix 3, with the separately adopted child-default evolution above.

Global time-zero initialization for parentless abstracts, scalar-only admission
for per-instance abstract initializers, and rejection of other authored parentless
bounds in shorthand are explicit accepted supported-form decisions. They are not consequences
claimed verbatim from either paper. Existing parentless Shapes acquire no source
map or global key. The source comparison remains pinned to
[`fca0deb9c766261f5c0d2ae57af4ba9b07e1279a`](https://github.com/gsdlab/clafer/tree/fca0deb9c766261f5c0d2ae57af4ba9b07e1279a);
`Desugarer.desugarInit`, `ResolverInheritance.analyzeCard` and the initializer
account are supplementary evidence. The accepted scalar admission/diagnostic
policy is not a claim that the inspected compiler enforces it.

`InitializerBounds` proves conditional scalar soundness against the existing
partial evaluator and aggregate/singleton agreement with one shared RHS environment.
`InitializerClassification` preserves authored provenance and inherited obligations.
The focused contract records exact assumptions and fixture scope. Production
elaboration now composes these results with original-context transport and
conditional finality agreement; the historical SoSyM profile is unchanged.

The [completed environment review](https://github.com/gsdlab/clafer-semantics/issues/171)
fixes conjunctive inheritance, original RHS environments and temporal attachment,
and the within-lifetime finality conditions. Its source provenance includes
[`d275c97`](https://github.com/gsdlab/clafer/commit/d275c97c8b537a9bfb419b7c3ef2a01cf7cea18c)
for conjunctive inheritance and
[`98682b8`](https://github.com/gsdlab/clafer/commit/98682b8f6e30ec7dba50d3e614f7604945031ef6)
for the finality correction. Value conditions retain the complete formula's raw
truth and strict domain, as exposed by the pinned
[compiler condition evaluator](https://github.com/gsdlab/clafer-compiler-lean/blob/7c1f78ff7dc17c488e7d645a67d1441cffadc3b6/ClaferCompiler/SemanticsBridge/Behavioral/Expression.lean).
The independent `InitializerTransport` constructor and its partial-observation
proof cover that domain without adopting compiler code. These are semantic
source correspondences, not executed backend comparisons or a full 0.5.8 upgrade.

## Explicit initializer clock selection

[Issue #194](https://github.com/gsdlab/clafer-semantics/issues/194) selects authored
per-instance/per-collection clocks independently of multiplicity. Behavioral §5
Definitions 3–5 and §6.1 supply births, repeated lifetimes and temporal constraints;
they do not supply this syntax extension. SoSyM §5.2, §5.3.4 and §5.5 continue to
ground bounds, abstract heads and shared inheritance identity, with the
[aggregate abstract extension](#aggregate-abstract-multiplicity) independently
bounding the complete parentless view. The **initializer-clocks/v1** interface
preserves historical shorthand and keeps keyword parsing downstream.

The [clock contract](behavioral-initializers.md#explicit-clocks-and-static-agreement)
records the static boundary for newly expressible plural concrete per-instance
forms: each head’s singleton target must equal the entire RHS observation, so a
multi-target RHS is an admitted constraint conflict. Such a form need not agree
with aggregate `=` even on a constant trace. The old scalar/head-bound theorem
retains its premises; the unconditional constant-trace theorem states per-head
meaning. This disposition is recorded for
[semantic review](https://github.com/gsdlab/clafer-semantics/issues/194#issuecomment-6950965748),
not attributed to the papers or the pinned Haskell compiler.

## Absent-reference decision and consequences

The [accepted absent-reference decision](https://github.com/gsdlab/clafer-semantics/issues/168#issuecomment-6812362878)
selects no reference tuples for absent instances, including never-live identities.
Its A–F cases qualify the original examples: relational next-state equality
retains the same identity and requires its presence when its parent survives;
empty-set inequality can hold during absence, and a model without a pending
obligation may allow disappearance. Their combination establishes model
unsatisfiability when every candidate must issue a value obligation and then lose
that child while its parent survives.
Later child rebirth cannot repair the missed next state; a parent gap permanently
cancels that obligation. Numeric coercion remains the separate D3 empty-to-zero
policy, so these relational claims do not apply to every arithmetic comparison.

Behavioral §5 Definitions 2–3 (pp. 2:25–26) supply state/link validity;
Definitions 4–5 (pp. 2:27–28) and §6.1 (pp. 2:29–32), amended by T2/T7/T11,
supply identity, attachment and lifetime meaning. The decision makes their
absent-reference interaction explicit. It requires no change to the existing
Lean definitions: `ReferenceObservation.absent_head_no_deref`,
`InheritedReference.absent_head`, `Structural.StateValid.typed`, current
navigation and the parent interval already provide the premises.
[AbsentReference](../Clafer/Behavioral/AbsentReference.lean) proves the derived
empty-image, literal equality, strict-domain, counter and whole-model
consequences; the [formula contract](behavioral-formulas.md#absent-references-and-value-obligations)
states the hypotheses and fixture limits.

The [comparison recorded on the decision](https://github.com/gsdlab/clafer-semantics/issues/168#issuecomment-6807930922)
reports that `AlloyLtl.genConstraints` at
`gsdlab/clafer@d275c97c8b537a9bfb419b7c3ef2a01cf7cea18c` still guards reference
constraints by head presence without imposing absent-head emptiness. This is
retained comparison provenance, not a new compiler run or an updated source pin.
The Lean proofs are independent of that translation. Compiler adoption and
initializer semantics retain their separate owners. Removing hidden tuples
does not establish elimination of other symmetry-equivalent traces.

## Behavioral arithmetic comparison

The [D3 conversion decision](https://github.com/gsdlab/clafer-semantics/issues/126#issuecomment-6685233729)
and [scalar arithmetic decision](https://github.com/gsdlab/clafer-semantics/issues/126#issuecomment-6685442865)
select finite integer-set sums and mathematical scalar arithmetic, with division
and remainder undefined at zero. The [comparison audit](https://github.com/gsdlab/clafer-semantics/issues/126#issuecomment-6685412556)
records backend differences and the limits of its executable evidence.

Additional files from the same pinned Clafer candidate:

| Source | SHA-256 | Role |
| --- | --- | --- |
| [Choco.hs](https://github.com/gsdlab/clafer/blob/af858ec0fe3ce2ceacb7fd120947c058233086d6/src/Language/Clafer/Generator/Choco.hs) | `337e886c9e7e30c44732a15f0242cecf9b2f3f91db8cc0a18212f72ff4d8c733` | Arithmetic operator translation and reference-head aggregation |
| [ResolverType.hs](https://github.com/gsdlab/clafer/blob/af858ec0fe3ce2ceacb7fd120947c058233086d6/src/Language/Clafer/Intermediate/ResolverType.hs) | `7e65c4ee18206357ea014de7535b50b33f7d72b8604939b3b08e3af67337ddfd` | Integer conversion and distribution of explicit aggregates over syntactic union |

The supplementary Choco backend is
`gsdlab/chocosolver@c08d4a5d36ce9759240c7ed547953a5c32348cb5` (release version
0.5.6, Choco Solver dependency 6.0.2, Java 21). It is not an alternate primary
language specification or a new static oracle pin. Its MIT license was inspected;
no third-party source is incorporated here.

| Source | SHA-256 | Role |
| --- | --- | --- |
| [README.md](https://github.com/gsdlab/chocosolver/blob/c08d4a5d36ce9759240c7ed547953a5c32348cb5/README.md) | `b3bb958cc79cd4eb57b37e694d5a0141a4a39aefac045260f168866642169f24` | Integer scopes versus Alloy bit widths and machine limits |
| [pom.xml](https://github.com/gsdlab/chocosolver/blob/c08d4a5d36ce9759240c7ed547953a5c32348cb5/pom.xml) | `fbbedfb3be859314d719762f42909695eeceb5ce9782c0ba623225e4cfe1d379` | Build/dependency identities |
| [AstCompiler.java](https://github.com/gsdlab/chocosolver/blob/c08d4a5d36ce9759240c7ed547953a5c32348cb5/src/main/java/org/clafer/ast/compiler/AstCompiler.java) | `90298ca1903f7fede4e40d153b02c4a79a50875e4b245f0142ad9902eb2d85d5` | `asInt`, guarded division, empty extrema and occurrence-sensitive sums/products |
| [Irs.java](https://github.com/gsdlab/chocosolver/blob/c08d4a5d36ce9759240c7ed547953a5c32348cb5/src/main/java/org/clafer/ir/Irs.java) | `ba91666a133674b94c83f658ba8ec2eb8995afa2f51ec9a7408740d2a28165ef` | Zero-numerator simplification, zero-divisor rejection and Java integer constant folding |
| [IrCompiler.java](https://github.com/gsdlab/chocosolver/blob/c08d4a5d36ce9759240c7ed547953a5c32348cb5/src/main/java/org/clafer/ir/compiler/IrCompiler.java) | `4c93e5cbd1c7b3fc996e9f320f2de1f080de60b5032c7ae83a9b78d73265ce8c` | Solver division/modulo constraints |
| [ArithmeticTest.java](https://github.com/gsdlab/chocosolver/blob/c08d4a5d36ce9759240c7ed547953a5c32348cb5/src/test/java/org/clafer/ArithmeticTest.java) | `6f68ab459b72eddee55decd33bc9fd502a77f6799d984981e47273994f5db45d` | Signed division, repeated-reference sums and product boundary regressions |
| [LICENSE](https://github.com/gsdlab/chocosolver/blob/c08d4a5d36ce9759240c7ed547953a5c32348cb5/LICENSE) | `91276db973f25602d1aa43491f59cbc84cb88e6f151e1d0cc82a755563ce0195` | MIT terms |

The comparison built that unchanged backend and exercised its public AST API;
it did not run an end-to-end Clafer-to-Choco compiler proof. Witnesses include
constant and variable zero divisors, negative operands, absent numeric heads,
empty extrema/aggregates, modeled scope bounds and Java overflow. Alloy 6.2.0
was tested with satisfiable witness commands under default and `--nooverflow`
settings. Earlier assertion checks under `--nooverflow` cannot establish admitted
zero-divisor values: rejection can make an assertion hold vacuously. The audit
explicitly corrects that inference. These results justify stated agreement
conditions, not unconditional equivalence between the backends.

## Behavioral identity and snapshot correspondence

The [trace foundation](behavioral-traces.md) implements the accepted profile's
foundational slice: Juodisius et al. §5 Definition 2/static typing (p. 2:25),
Definition 3 (pp. 2:25–26) and Definition 5.1/5.3 (p. 2:28), with T1/T7/T11/T13
from the immutable [behavioral source ledger](#behavioral-profile-sources).
T1 replaces no-reappearance and requires the same actual parent across all
lifetimes. T7 supplies time-zero and repeated start/end boundaries. T11's
set-only key and head-object counting use the existing guarded structural
meaning, not a new unrestricted effective-group semantics. T13 imposes no
finite identity/step bound on the source trace.

The [trace definitions](../Clafer/Behavioral/Trace.lean) and
[snapshot bridge](../Clafer/Behavioral/Snapshot.lean) carry their source annotations. Snapshot projection uses live subtypes;
the converse explicitly requires exact static direct-type/head and parent
correspondence. It does not establish existence of those witnesses for every
structural model. Definition 5.4 (constraints), richer inherited references,
primitive atoms and lasso correctness have separate owning contracts; the
[structural atom contract](behavioral-structure.md) supplies the richer admission
and partial-atom bridges, and the separate
[finite correspondence](#behavioral-finite-correspondence) supplies lasso correctness.
No source pin, historical SoSyM checkpoint or static oracle is changed.

## Empty-collection language extension

The adopted [empty-set decision](https://github.com/gsdlab/clafer-semantics/issues/134)
extends SoSyM Appendix 4/Figure 28 with an explicit typed empty collection.
[Alloy's Subtypes and Relational Expressions sections](https://alloytools.org/spec.html)
and [Edwards, Jackson and Torlak (2004), §4](https://groups.csail.mit.edu/sdg/pubs/2004/typeSystem.pdf)
distinguish bottom element typing from arity and ill-typed expressions: Alloy
`none` is unary, while `none -> none` is binary. Clafer uses reserved `noclafer`
to preserve existing models that use `none` as a name. The implementation is original;
no Alloy or publication source is copied. The semantic contract is in
[constraint denotation](constraint-denotation.md#empty-collections). This is a
language evolution, not a correction attributed to the SoSyM paper. Existing
partial scalar extraction and mathematical integers are retained. The executable
comparison uses Alloy 6.2.0, source `794226dd07b536fe35c5ca44b529417183cd629b`.

## Behavioral formula correspondence

The [formula contract](behavioral-formulas.md) and
[normalization proofs](../Clafer/Behavioral/Normalization.lean) cover
Juodisius et al. §5 Definition 4 (pp. 2:27–28), Definition 5.4 and §6.1
(pp. 2:30–32), with deliberate T2 parent-bounded signed negation and the T3
attachment distinction. T7 supplies initial/last-live anchors. D1 selects
identity/set capture with current relations instead of the paper's snapshot-pair
navigation; the public disposition and concrete changing-reference witness
remain linked from the contract. Existing static meanings are not reused or
changed by this formula core. The [structural atom contract](behavioral-structure.md)
provides independently justified primitive/static adapters with strict definedness.

At the immutable [candidate in the source ledger](#behavioral-profile-sources),
`AlloyLtl.hs` lines 445–489 (`genPExp`, `pushNegations`, `hasTemporal`) provide
supplementary normalization evidence; lines 504–558 and 578–604 give variable,
this, parent-bound and anchor generation, and lines 173–185 give `parentRel`.
The implementation is independently authored, with interval-based source meaning
and a separate ordinary temporal core. one/lone retain the complete raw body,
matching the normalizer's fallback; all/some/no propagate signs. Distributing
classical temporal-free subtrees is justified by `temporalFree_polarity`, not a
claim that generated ASTs are identical. Source anchor meaning uses actual
`Starts`/`Ends` as required by T7; no unrestricted equality to generator output
on absent contexts or arbitrary raw ASTs is asserted.

`normalize_lower_agrees` proves this source-to-core translation. It is not a
preservation theorem for the pinned Haskell compiler, source surface sugar,
partial atoms or a finite lasso checker. The normalizer's source dualities do not
turn source negation into classical complement after lifetime cancellation.

## Behavioral finite correspondence

The [finite verification contract](behavioral-verification.md) implements an
analysis representation for the independent source definitions: behavioral
paper §5 Definitions 2–5 (pp. 2:25–28) and §6.2 (p. 2:32), amended by pinned
T1/T2/T7/T13 in the [source ledger](#behavioral-profile-sources). T1 fixes identity
and parent information across lifetimes; T7 requires initial history and the
last-live endpoint; T2 cancellation is inherited through the independently
proved source normalization/lowering. The proof covers the accepted total
observation core and its D1 set adapter, with explicit finite evidence for any
additional atom adapter. The
[qualification composition](behavioral-qualification.md#finite-composition-and-its-boundaries)
adds the reviewed strict D3 partial domain through independently proved domain
translation and optional finite observations. It preserves undefined outcomes;
concrete richer primitive adapters retain explicit finite-carrier/range limits.

The [Alloy 6 reference](https://alloytools.org/alloy6.html), sections “Instances
are traces”, “Time horizon” and “Meaning of temporal connectives”, provides the
comparison interpretation of a finite sequence with a final-to-earlier loop and
ordinary future operators. The implementation and finite-orbit proof are original;
no solver output or Haskell generator supplies the definition of truth. A finite
clock retains the previous position, so the first visit and repeated loop visits
need not share `Starts`. The [finite verification contract](behavioral-verification.md)
identifies the kernel-checked correspondence and actual finite checks.
T13's analysis limit remains: exact-lasso agreement is not completeness over
all infinite traces or an inferred-scope guarantee. Static oracle/source pins
and the independent structural checker profile are unchanged.

## Behavioral surface correspondence

The [surface contract](behavioral-surface.md) covers B15–B29's source semantics;
parsing, resolution and target preservation retain their separate owners.
The baseline comparison uses the immutable [behavioral ledger](#behavioral-profile-sources);
the [PR113 revision comparison](#pr113-modifier-and-pattern-revisions) below
records later supplementary corrections without adopting their compiler pin.

- Behavioral §§4.1–4.2 and §6.1 pp.2:30–32 supply attachment, anchors,
  transition/pattern sugar and finality; §§4.5/6.1 concern assertions/scenarios.
  T2–T9 and T12 amend polarity, chaining, scenario quantification, births,
  inherited reference modifiers, pattern attachment and syntax.
- Pinned `Desugarer.hs` lines 214–252 (`desugarClaferTrans`, `desugarTrans'`,
  `desugarSequence`, `precondition`, `step`) distinguishes declaration attachment,
  entry guards and required suffixes. Lines 414–457 (`translateTmpPatterns`)
  supply the complete comparison inventory, not an assumed correctness oracle.
- D2's [response-between correction](https://github.com/gsdlab/clafer-semantics/issues/127#issuecomment-6689325093)
  moves the p implication inside the interval obligation. The
  [after-precedence correction](https://github.com/gsdlab/clafer-semantics/issues/127#issuecomment-6689399331)
  prevents selecting a later q to discard a violation. `Patterns.response_interval`
  and `first_opener` give event-level characterizations; `PatternExamples`
  reproduces the distinguishing behavior of both pinned expansion shapes.
- Behavioral §§6.1–6.2 p.2:32 supplies `final` child equality and lifetime scope.
  It does not define `finalref` or `finaltarget`. T8/CheatSheet introduces their
  distinction and inherited-reference application without complete equations.
  D5 explicitly completes it: per-head reference stability versus parent target
  image stability. Pinned `AlloyLtl.hs` lines 303–313 (`finalConsts`) emits
  per-head equality for both reference modifiers, including inherited lookup.
  `ModifierExamples.swap_finaltarget` / `swap_not_finalref` separates the meanings;
  `inherited_ref_mutation` and `inherited_shallow_final` retain owner and depth
  boundaries. This is a documented compiler mismatch, not paper equivalence.

The [accepted finality reduction](https://github.com/gsdlab/clafer-semantics/issues/192)
uses behavioral §5 Definitions 3–5 and §§6.1–6.2 p.2:32 together with that D5
completion. `ModifierLowering` reuses the existing adjacent-stability and
expansion proofs, then eliminates rich modifiers and lifetime anchors into
checked ordinary core obligations. Its independent-meaning equivalence assumes
richer structural validity and the proved total inherited-set observation;
arbitrary partial observations retain the expanded strict domain. The
[surface contract](behavioral-surface.md#common-temporal-core) records the exact
core boundary and witnesses. The
[compiler discussion](https://github.com/gsdlab/clafer/issues/127) motivates this
reduction but supplies neither its correctness definition nor an attribution of
`finalref`/`finaltarget` to the paper. Executable lowering and interchange remain
[downstream work](https://github.com/gsdlab/clafer-compiler-lean/issues/143).

The direct interval/sequence meanings and syntax expansions are separately defined
and proved equal for both source signs. The complete thirty-cell finite witnesses
are transported to infinite source meaning through the accepted lasso theorem.
They do not execute Haskell, prove source parsing, cover every possible temporal
valuation by enumeration, or establish bounded-search completeness. Modifier
reduction assumes richer structural validity and total set observations; partial
transition/pattern/property reduction retains the original source domain.

## Temporal let substitution

<!-- [impl->req~behavioral-source-correspondence~1] -->

Behavioral paper §5 Definition 4 (pp. 2:26–28) and §6.1 are interpreted through
adopted D1 evaluated-set capture and D3 strict definedness, as specified in the
[formula contract](behavioral-formulas.md#let-capture-and-substitution). The paper's
snapshot-tagged environment, the accepted identity/current-navigation completion,
and compiler syntactic substitution are distinct meanings.

The supplementary 0.5.8 candidate at
[`fca0deb9c766261f5c0d2ae57af4ba9b07e1279a`](https://github.com/gsdlab/clafer/tree/fca0deb9c766261f5c0d2ae57af4ba9b07e1279a)
retains the `let` change introduced by
[`5504c86e4253aead4ead5d80f0ac55b5dd1a047f`](https://github.com/gsdlab/clafer/commit/5504c86e4253aead4ead5d80f0ac55b5dd1a047f).
`Desugarer.hs` lines 592–638 implement `desugarLet`/`substName`: substitute at
free occurrences, stop below a binder of the substituted name, and rename
intervening binders whose names occur in the replacement expression. Temporal
operators receive the substituted expression, not a stored value; an unused
binding expression disappears. The static `let_binding` fixture establishes no
temporal capture contract by itself.

The [delta from the issue's d275c97c snapshot](https://github.com/gsdlab/clafer/compare/d275c97c8b537a9bfb419b7c3ef2a01cf7cea18c...fca0deb9c766261f5c0d2ae57af4ba9b07e1279a)
contains four commits concerning inherited-initializer warnings, super-path
resolution and HTML links, and documentation. It changes neither this substitution
implementation nor the let fixture. This immutable candidate is marked unreleased
in its `CHANGES.md`; it does not replace the accepted behavioral or structural
compiler pins.

| Candidate source | SHA-256 | Role |
| --- | --- | --- |
| [Desugarer.hs](https://github.com/gsdlab/clafer/blob/fca0deb9c766261f5c0d2ae57af4ba9b07e1279a/src/Language/Clafer/Intermediate/Desugarer.hs) | `9e5a26f4e8a7549ddcac6f8d4ff7b21766cc5801b6aa520ece2a643c343171ab` | Capture-avoiding expression substitution |
| [let_binding.cfr](https://github.com/gsdlab/clafer/blob/fca0deb9c766261f5c0d2ae57af4ba9b07e1279a/test/positive/let_binding.cfr) | `6333d0ce7f2974f78341356f639a570dfd9911db53d1971ff618769abd040ebd` | Static navigation, arithmetic, shadowing and renamed-binder cases |
| [CHANGES.md](https://github.com/gsdlab/clafer/blob/fca0deb9c766261f5c0d2ae57af4ba9b07e1279a/CHANGES.md) | `ca12632d4aac9a8b700a15c31a6b617b78f256dcc3f6213a8f118ae660c10183` | Unreleased source identity and change descriptions |
| [LICENSE](https://github.com/gsdlab/clafer/blob/fca0deb9c766261f5c0d2ae57af4ba9b07e1279a/LICENSE) | `c630ca360518868845360498ff7b2ba02c6bd39cc718ff403e5eef4d875667be` | MIT terms; the new Lean laws and comparison inputs are original |

**Disposition:** retain the accepted D1/D3 language meaning. This candidate is
excluded as a general equivalence oracle for time-spanning `let` and unused
undefined bindings. Defined same-state examples and stable-domain cases remain
useful comparisons with their hypotheses explicit. A source/profile upgrade must
carry these exclusions, or review a compiler correction that preserves binding-time
values and strict RHS definedness. Changing the normative language meaning would
require a separate explicit decision; this source comparison does not supply one.

[Issue #174](https://github.com/gsdlab/clafer-semantics/issues/174) owns the investigation
and execution evidence; [the 0.5.8 upgrade](https://github.com/gsdlab/clafer-semantics/issues/175)
consumes this disposition. The [retained comparison inputs](../tests/fixtures/temporal-let/README.md)
identify the distinguishing models and replay assumptions. The checked
`Formula.letSet_next_of_stable` law is limited to
total observations; `LetCaptureExamples.target_capture_distinguishes` supplies an
admitted relational counterexample. Neither proves Haskell preservation or
unrestricted agreement for named substitution. Strict-unused-binding failure is
separate from temporal re-evaluation and backend arithmetic conventions.

## PR113 modifier and pattern revisions

The primary meaning remains behavioral §5 Definitions 2–5 and §§6.1–6.2,
with the accepted [D2/D5 dispositions](behavioral-profile.md#decisions-requiring-contract-review).
The following immutable compiler patches are supplementary, MIT-licensed source
comparisons. They do not rewrite `behavioral-0.5.7-candidate/v1` or the historical
`af858ec0fe3ce2ceacb7fd120947c058233086d6` source and oracle identities.

| Boundary | At historical pin `af858ec0fe3ce2ceacb7fd120947c058233086d6` | Later inspected correction and retained regression |
| --- | --- | --- |
| Response between | `translateTmpPatterns` tests p only at q. | [`b2875f35916337f4b7945ab6451b019c59fbbc76`](https://github.com/gsdlab/clafer/commit/b2875f35916337f4b7945ab6451b019c59fbbc76) moves the implication inside the until interval in `Desugarer.hs`; `pinnedBetween` and `between_late_trigger_regression` retain the old shape. |
| Precedence after | `translateTmpPatterns` may choose a later q. | The same `b2875f3` patch requires the first q. `pinnedAfterPrecedence` and `first_opener_regression` retain the historical shape; `root_attachment_not_initially` distinguishes repeated root evaluations from one anchored evaluation. |
| Parent target image | `AlloyLtl.hs` emits per-head equality for both reference modifiers. | `b2875f3` adds parent-scoped image equality and keeps per-head equality for finalref, including inherited owner lookup. Existing swap witnesses and `ModifierBoundaryExamples` distinguish assignments, target sets, multiplicities, and head replacement. |
| Combined reference modifiers | `desugarRefModifier` retains only the first reference modifier, represented by `Maybe` fields. | [`8a12ae70b7c44a10ee45bcf34f45cd5abe335e60`](https://github.com/gsdlab/clafer/commit/8a12ae70b7c44a10ee45bcf34f45cd5abe335e60) changes direct/inherited IR fields to lists, deduplicates parsed modifiers and checks membership in the generator. Lean's semantic input is already a set; effective obligations are conjoined. Spelling order and repeated-token parsing belong to [compiler modifier elaboration](https://github.com/gsdlab/clafer-compiler-lean/issues/76). |

The [`96b5264452a6c82b53e24c22160bfcf1b48a31bd` fixture patch](https://github.com/gsdlab/clafer/commit/96b5264452a6c82b53e24c22160bfcf1b48a31bd)
adds `finalref finaltarget` to an inherited reference and the reverse spelling to
a direct reference in `test/positive/tmp_final_inherited_reference.cfr`. Its
singleton assertions do not distinguish swaps, multiplicity changes or replacement;
the admitted Lean witnesses supply those boundaries without claiming parser tests.

[`9a0f16ed18bdfb5277bedcc6577731f4b422be77`](https://github.com/gsdlab/clafer/commit/9a0f16ed18bdfb5277bedcc6577731f4b422be77)
adds temporal explicit output and containment-qualified nested assertion domains.
Explicit normalization belongs to [the downstream compiler task](https://github.com/gsdlab/clafer-compiler-lean/issues/86);
this comparison adds no semantics parser or external UID/schema migration.
Reading these patches is not execution of the newer Haskell compiler or adoption
of its toolchain. Historical mutant names, source pins and execution receipts
remain reproducible; fresh downstream comparison requires its own source-matched
execution evidence.

## PR113 root binding and final comparison disposition

`impl~behavioral-integration-sources~1`

This historical comparison retained the primary `behavioral-0.5.7-candidate/v1` at
`af858ec0fe3ce2ceacb7fd120947c058233086d6`, including the adopted D1–D5
dispositions. The separate compiler comparison profile
`behavioral-pr113-c7a2fb7/v1` pins
[`c7a2fb7d0ba601f52efeac459d12f859a40580fe`](https://github.com/gsdlab/clafer/commit/c7a2fb7d0ba601f52efeac459d12f859a40580fe).
Its immutable [downstream source ledger](https://github.com/gsdlab/clafer-compiler-lean/blob/b68c30b765756adc508cde7485061fa2aaed8966/docs/sources.md#pr113-union-and-root-binding-delta)
and [workflow comparison contract](https://github.com/gsdlab/clafer-compiler-lean/blob/b68c30b765756adc508cde7485061fa2aaed8966/docs/behavioral-source.md#source-candidate-and-haskell-comparison-disposition)
retain the complete revision inventory, tool identities and comparison boundaries.
The [accepted compiler qualification](https://github.com/gsdlab/clafer-compiler-lean/issues/79)
owns the execution and acceptance records; they are not fresh execution of those
compiler revisions by this semantics repository.

| Supplementary revision | Source disposition |
| --- | --- |
| [`2c8022631fa5f214df32b40e28af5d642ba87212`](https://github.com/gsdlab/clafer/commit/2c8022631fa5f214df32b40e28af5d642ba87212) | Union reference field types use signature unions. This is a target-representation correction, not adoption of expression-valued reference targets in the Lean frontend. |
| [`8298fbd8a7701351268615824d10140f02205299`](https://github.com/gsdlab/clafer/commit/8298fbd8a7701351268615824d10140f02205299) | CLI validation propagates failures and checks explicit output. Corpus execution still needs its own receipts. |
| [`67324c57e7ccf3ac95b41c0607b865d845c33e48`](https://github.com/gsdlab/clafer/commit/67324c57e7ccf3ac95b41c0607b865d845c33e48) | Compact explicit navigation, exact regression comparison and parallel positive tests. The downstream ledger retains the invalid-worker false-success limitation. |
| `c7a2fb7d0ba601f52efeac459d12f859a40580fe` | Root facts/assertions bind `this` directly to the singleton root while retaining `always`; nested instance quantification and live guards remain. Actual Analyzer warning receipts, including old-output positive controls, belong to the downstream comparison. |

The root change is consistent with `Properties.Constraint.root_holds`,
`Anchors.root_recurrence` and `PatternExamples.root_attachment_not_initially`.
Removing an unused binder does not remove recurrence, bind nested `this` to root,
or change strict definedness. The accepted downstream comparison retains three
limitations: the `union-dead-target` original-SAT/explicit-UNSAT discrepancy,
the ill-typed `root-navigation-unsupported` output, and the exact `inherited-set`
candidate with two concrete reference heads sharing one target. Accepted
`Structural.Keys` and the Lean target reject that last candidate; Haskell accepts
it because the generated inherited concrete-fiber set key is missing. These
outcomes remain discrepancies, not evidence of agreement or a reason to weaken
source semantics. The full source observer used downstream is tested Python
reference code, separate from the kernel-proved compiler theorems and first-slice
checker. The native workflow emits Alloy directly; Haskell explicit normalization
and unrestricted original/explicit equivalence are outside that workflow.

The later inspected head
[`8cfa0f3740f1cfb515f9862bc8993b826fa08a67`](https://github.com/gsdlab/clafer/commit/8cfa0f3740f1cfb515f9862bc8993b826fa08a67)
adds exactly two commits after `c7a2fb7`: build configuration
[`eb2f653a02979d0db35451ed6abf131eaf7c355a`](https://github.com/gsdlab/clafer/commit/eb2f653a02979d0db35451ed6abf131eaf7c355a)
sets GHC's module parallelism to eight, and `8cfa0f3` adds root documentation,
five negative static-root fixtures and a changelog entry. The generator, errata,
semantic definitions and MIT license are unchanged in this two-commit delta.
The [root analysis](https://github.com/gsdlab/clafer/blob/8cfa0f3740f1cfb515f9862bc8993b826fa08a67/doc/root.md)
distinguishes static backend root restrictions from the temporal singleton;
it does not select a new root encoding. These are source-review observations,
not new build, solver or fixture execution evidence. The comparison pin remains
`c7a2fb7`; its receipts are not relabelled for the newer build configuration.
Release PR #113 was open at this inspection. No final release is adopted; any
subsequent delta needs its own review. All historical SoSyM and static oracle
identities remain unchanged, and no third-party source is copied here.

Covers:
- `req~behavioral-source-correspondence~1`
- `req~behavioral-main-integration~1`

## Behavioral qualification correspondence

`impl~behavioral-qualification-sources~1`

The [qualification inventory](behavioral-qualification.md#complete-source-and-witness-inventory)
accounts for all B01–B32/T1–T13 source obligations at the immutable
[behavioral source pin](#behavioral-profile-sources). Composition follows
behavioral §5 Definitions 3–5 and §6.1, with the accepted D1–D5 dispositions:
shared identities, current observations, strict partial definedness, signed
parent-lifetime truth and effective surface modifiers. The added core-domain
translation is an original proof of the accepted D3 contract, not a newly
attributed paper equation. Full-model and finite-composition theorems retain
structural, context, inventory and finite-observation assumptions.

The [source disposition](behavioral-qualification.md#source-disposition-and-acceptance)
records the historical comparison to `b6c38617b203c17f57b994546172801ddaaf88c2`
and links the [later root-binding and comparison disposition](#pr113-root-binding-and-final-comparison-disposition).
Neither replaces the adopted
`af858ec0fe3ce2ceacb7fd120947c058233086d6` pin, qualify a final release or claim
compiler preservation. Historical static and SoSyM identities remain unchanged.

Covers:
- `req~behavioral-source-correspondence~1`

## Past-time extension

The [past-time contract](behavioral-past.md) extends the behavioral paper §5
Definitions 3–5 / §6.1 with independently defined history intervals. The
[selected lifetime decision](https://github.com/gsdlab/clafer-semantics/issues/187)
bounds history by the original attachment's parent's current lifetime. This
mirrors the existing future attachment and permits events before a child's birth;
an absent parent separates histories. Context-lifetime anchors retain their
existing meanings. The birth-test theorem states its stable-selection and
enclosing-presence hypotheses rather than identifying the two lifetime policies.

The [Alloy 6 connective reference](https://alloytools.org/alloy6.html#meaning-of-temporal-connectives)
supplies ordinary previous, once, historically and since. Triggered uses the
conventional `¬(¬a since ¬b)` dual, including the right operand at the current
state. Source interval definitions, guarded encoding theorems and boundary
witnesses are original Lean artifacts; no third-party source is copied.

Supplementary compiler evidence is pinned to
[`gsdlab/clafer@186d8e0a350e4c8895b1c489eb587fa3a1bc2b61`](https://github.com/gsdlab/clafer/tree/186d8e0a350e4c8895b1c489eb587fa3a1bc2b61):
[`Intermediate/Initializers.hs`](https://github.com/gsdlab/clafer/blob/186d8e0a350e4c8895b1c489eb587fa3a1bc2b61/src/Language/Clafer/Intermediate/Initializers.hs)
retains the parent frame and generates the captured previous-membership test;
[`test/patterns/check-patterns.py`](https://github.com/gsdlab/clafer/blob/186d8e0a350e4c8895b1c489eb587fa3a1bc2b61/test/patterns/check-patterns.py)
records the independent monitor comparison;
[`doc/rich-and-core-explicit.md`](https://github.com/gsdlab/clafer/blob/186d8e0a350e4c8895b1c489eb587fa3a1bc2b61/doc/rich-and-core-explicit.md)
describes the representation boundary. These source observations do not establish
Lean/compiler agreement or qualify a newer Haskell release. The existing
[selected compiler/profile](#qualified-058-source-and-comparison-profile) is unchanged.

The [selected integration](https://github.com/gsdlab/clafer-semantics/issues/188#issuecomment-6924419619)
adds signed source/core preservation, strict partial history domains, guarded
initializer lowering and finite machines with exact reachable-orbit search.
Ordinary implication still cannot erase source definedness, and equal lasso slots
are not identified when their history states differ. The independent interval
meanings, kernel-checked composition theorems and executable regressions are
separate evidence. [Downstream adoption](https://github.com/gsdlab/clafer-compiler-lean/issues/141)
must preserve the same attachment and partial-domain assumptions.

## Aggregate abstract multiplicity

<!-- [impl->req~behavioral-source-correspondence~1] -->

The [aggregate abstract contract](abstract-multiplicity.md) implements the
accepted [issue #193 decision](https://github.com/gsdlab/clafer-semantics/issues/193)
and [proposal/paper comparison](https://github.com/gsdlab/clafer/issues/129#issuecomment-6921561554).
SoSyM §5.2 (PDF p.14) supplies interval multiplicity; §5.3.4 (PDF p.15)
and §5.5 (PDF p.17) supply abstract views and shared-object inheritance.
The corrected parentless Shape retains its head but lacks parent-dependent
maps. The extension bounds that entire head, including nested realizations
under multiple actual parents. This is an accepted language extension beyond
[D3](resolved-ir-comparison.md#decision-d3), not merely the journal's root-child
count and not a claim that the paper already supplies this global predicate.
Nested bounds retain the ordinary declared-parent fiber meaning.

Behavioral §5 Definitions 1, 3 and 5 (pp. 2:23–28) provide the structural and
every-state setting. `Always` requires the new independent static obligation
at every state; source identities are shared across inherited views and distinct
reference heads remain distinct even at one target. The cardinality bridges
state local finite representation hypotheses without constraining generic
DPGraph/FormalCD carriers. The source projection keeps authored abstract bounds
separate from effective optimizer data and finite search scopes.

Historical **behavioral-0.5.8/v2** and static S/importer/checker contracts keep
their recorded admission. The separately selected **abstract-multiplicity/v1**
API is independently authored and does not assert agreement with the pinned
Haskell backend. [Explicit initializer clocks](behavioral-initializers.md) compose
with this count profile; downstream compiler encoding requires an accepted
semantic pin.
