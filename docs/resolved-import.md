# Pinned resolved import

The importer checks resolved compiler JSON inside
`Clafer/Verification/`, with external capture/protocol code under
`scripts/verification/`, as specified in the
[resolved-import issue](https://github.com/gsdlab/clafer-semantics/issues/51). It targets the accepted S fragment in the
[comparison contract](resolved-ir-comparison.md), using the
[effective core and finite checker](structural-checker.md). The [bounded comparison
harness](bounded-comparison.md) supplies candidate pinning, scoped solver execution,
command replacement and replay; these remain outside the importer theorem. Broader Appendix 6
realization does not enlarge the import whitelist.

## 0.6.1 capture and replay

Select `--profile 0.6.1` on `runtime.py` or `build.py` to build the exporter and
metadata probe, and use the same selector on `capture.py capture` and
`capture.py import`. The profile pairs the merged 0.6.1
[compiler](https://github.com/gsdlab/clafer/tree/41563e6a3bfd61b89d6fbf603e4e7d89f8cea501)
(`nightly-2026-12-04`, GHC 9.12.4) and
[claferIG](https://github.com/gsdlab/claferIG/tree/7989bd0dba77056c7040ecdb409dc3653c2c2084).
An explicitly configured 0.6.1 exporter uses `CLAFER_061_CAPTURE`.

The profile reuses `Export060.hs`, `Metadata.hs` and `clafer-generation/3` under
the separate export schema `generic-aeson-0.6.1/1`, because 0.6.1 adds `ILet`
and `CapturedBind` to `Intclafer.hs` alongside `_modifiers._enum`. The guarded
structural fragment remains unchanged: enum declarations, constraints (including
`let` bindings) and temporal forms are excluded, `_enum` must be `false` on user
declarations and registry entries, unused abstract leaves lower to `[0, 0]` only
in the backend IR, and the rebuilt backend UID map is checked unconditionally.
Unicode comments permitted by 0.6.1's lexer pass through the comment token audit
while identifiers retain the ASCII and Latin-1 grammar. Cross-profile bundles
between `0.6.1`, `0.6.0`, `0.6.0-candidate` and `0.5.8` are rejected in every
direction. See the
[pinned 0.6.1 generator](https://github.com/gsdlab/clafer/blob/41563e6a3bfd61b89d6fbf603e4e7d89f8cea501/src/Language/Clafer.hs#L634-L718).

## 0.6.0 capture and replay

Select `--profile 0.6.0` on `runtime.py` or `build.py` to build the exporter and
metadata probe, and use the same selector on `capture.py capture` and
`capture.py import`. The profile pairs the tagged [compiler](https://github.com/gsdlab/clafer/tree/6ca00eae77186514f344f2317b45441d37b5b069)
and [claferIG](https://github.com/gsdlab/claferIG/tree/c2e677bcab3c7ef2d4bcb0eb55de3c934e564112).
An explicitly configured release exporter uses `CLAFER_060_RELEASE_CAPTURE`.

### 0.6.0 candidate capture and replay

Use `--profile 0.6.0-candidate` for bundles made with the earlier
[compiler](https://github.com/gsdlab/clafer/tree/a7c58d30a4c04c566e9a53b03d013cff19f192f0)
and [claferIG](https://github.com/gsdlab/claferIG/tree/4c66e9e90c392d4d97c5c849d3fad8043833df38)
pair. Each tag has the same source tree as its respective candidate.
The exporter and wire schemas are shared. Each selector requires its own exact
compiler commit, compiler archive and claferIG identity on replay.
The default importer and bounded comparison use the accepted 0.5.8 profile.

Both 0.6.0 profiles check rich JSON and static Alloy from one library invocation.
Every declaration and implicit registry entry has a Boolean `_enum` modifier.
Only `false` is admissible. The source audit also excludes enum declarations
before desugaring. The exporter records the rich/core and provenance options.
For the guarded fragment, the allowed rich-to-backend change before renaming
is a zero card on unused abstract leaves. The returned declarations retain
their rich bounds. The backend always rebuilds its UID map after lowering.
The importer checks this map and the Alloy module returned by the generator
even when every name maps to itself. See the
[pinned generator](https://github.com/gsdlab/clafer/blob/6ca00eae77186514f344f2317b45441d37b5b069/src/Language/Clafer.hs#L632-L710).

## Build and replay

Use Python 3.11+, the pinned Lean toolchain, Stack 3.11.1, GHC 9.12.4 and GMP headers.
On Linux x86_64, the full `bash scripts/check.sh` command provisions the pinned
0.5.8 exporter before running Python tests when neither `CLAFER_CAPTURE` nor a
`clafer-capture` executable on `PATH` is supplied. Install `libgmp-dev` first on
Debian/Ubuntu. Automatic setup downloads hash-checked compiler and Stack archives
and runs the builder below, which obtains the pinned GHC and dependencies.

It uses `$XDG_CACHE_HOME/clafer-capture` (default `~/.cache/clafer-capture`);
`CLAFER_CAPTURE_CACHE` selects another directory outside the repository.
Build logs and identities remain there. Fresh validation snapshots use the same
cache, checking exporter source/binary and compiler/dependency identities before
reuse; a changed builder or exporter rebuilds it. Setup failure stops validation.

The wrapper passes the exporter and build record to the test process, so it does
not depend on environment variables exported by an earlier interactive session.
Explicit exporter settings are checked and take precedence; an invalid explicit
setting fails rather than selecting another producer. Other platforms require
explicit provisioning.

To build explicitly or use the capture commands independently:

Obtain the compiler source archive for
`gsdlab/clafer@dbc06d37ef23eb9186d1016e3bf678858621e92d`, SHA-256
`cce8e723fce067687ec9434682b445edc364698dece8fdf49d22b8184bde413c`, and
the matching claferIG archive identified below. This is the immutable 0.5.8 release merged through
[upstream PR #119](https://github.com/gsdlab/clafer/pull/119); moving branches and
other revisions are not admitted automatically.
Build outside the checkout:

```sh
python3 scripts/verification/build.py --archive /path/to/compiler.tar.gz \
  --ig-archive /path/to/claferIG.tar.gz \
  --stack /path/to/stack --work /path/to/scratch
export CLAFER_CAPTURE=/path/to/scratch/clafer-capture
export CLAFER_CAPTURE_BUILD=/path/to/scratch/build.json
```

The builder checks the archive, every original source before and after building,
GHC/Stack versions, original `nightly-2026-11-11` resolver and dependency lock. It
retains the source-tree digest, original generated lockfile digest, exporter
source/binary digests and build log. The compiler library sources remain unchanged.
An observational copy of `Generator/Alloy.hs` exposes its private helpers by
changing only the module header; its MIT header remains intact. The exporter
compares the complete assembly of that observer's fragments with the original
library's emitted Alloy. This is executable extraction validation, not a proof
of the Haskell generator.

Supply a JSON bounds object mapping **every** user UID to a natural bound and
`root` to 1. Bounds are explicit experiment metadata; they are not inferred from
`_glCard`, and no claim of their adequacy for a solver follows.

```sh
python3 scripts/verification/capture.py capture model.cfr /path/to/new-bundle \
  --exporter "$CLAFER_CAPTURE" --build "$CLAFER_CAPTURE_BUILD" \
  --bounds bounds.json
python3 scripts/verification/capture.py import /path/to/new-bundle
python3 scripts/verification/capture.py import /path/to/new-bundle --candidate candidate.json
bash scripts/check.sh
```

Full validation prepares or checks the exporter above. Python tests run actual pinned
exports and Lean admission, plus deterministic malformed/unsupported mutations;
no missing-compiler skip is treated as a pass. Test fixtures retain upstream MIT
attribution. The cached ordinary compiler CLI can additionally exercise exports;
its separate output files cannot establish a generation receipt.

## Candidate build qualification

The [release adoption](https://github.com/gsdlab/clafer-semantics/issues/185)
uses the [qualified build route](https://github.com/gsdlab/clafer-semantics/issues/167)
for the selected 0.5.8 release in default import and bounded comparison. The
original `0.5.8-candidate` selector remains a build alias for the
same immutable identity; its name grants no additional source admission. The
[source/profile disposition](sources.md#qualified-058-source-and-comparison-profile)
records the adopted boundaries and retained semantic differences.
Historical receipts remain unchanged; `Export057.hs` preserves the original
0.5.7 exporter bytes. `Export.hs` uses `Data.Map.Strict.toList` for the candidate's
source, consumed and implicit maps, retaining ascending UID order and the same
`clafer-generation/2` representation. Its set-key observation passes the actual
consumed UID map to the release generator helper. Reference-bearing abstracts
and inherited references remain outside the admitted structural fragment; live
raw-capture regressions inspect their corrected keys without admitting them.

| Build input | Qualified identity |
| --- | --- |
| Compiler | `gsdlab/clafer@dbc06d37ef23eb9186d1016e3bf678858621e92d` (0.5.8 release) |
| Compiler archive SHA-256 | `cce8e723fce067687ec9434682b445edc364698dece8fdf49d22b8184bde413c` |
| Original source-tree SHA-256 | `d6822ede588ed020045e1630872c186361b61aa6538c64198da1cf2edc4ac0a1` |
| Stack / GHC | `3.11.1` / `9.12.4` |
| Resolver | `nightly-2026-11-11` |
| Snapshot SHA-256 | `d128a107636f374493c7cea23dde8ba9fb2235a0ba9eff15be208c43f64a4033` |
| Generated Stack lock SHA-256 | `4176b38a3b52684cb49761cfa8f98ee251c3a82ed6f03ce7c80c45125dc67b32` |
| JSON instance boundary | `gsdlab/claferIG@7942789d84939e98da38d4219cefbbd5b9e0d184` |
| claferIG archive SHA-256 | `bf8e409c6612d81545eb300a7773448faa35b1ccd20d61875f66fba73e903cdd` |

The selected Stack route uses the upstream source configuration unchanged. The
snapshot pins the remaining dependencies, including the probe's HaXml and
polyparse packages; neither `data-stringmap` nor `json-builder` is needed.
Cabal/GHC 9.6.7 support is an upstream claim, not a locally qualified build route.
The builder checks source archives/trees, Stack/GHC versions and the generated
lock before adapter compilation and checks original sources and the lock again
afterwards. Stack's archive and executable retain their existing hash checks.

The candidate build also compiles `Metadata.hs` against the unchanged claferIG
JSON generator, model and XML data modules. This exercises the real encoding
boundary without launching its solver. The build receipt includes both source
archives, the exporter and probe source/binary identities. Cache reuse checks
these identities, executable permissions and the selected build recipe. Default
settings use `CLAFER_CAPTURE` and `CLAFER_CAPTURE_BUILD`. The
original candidate selector retains `CLAFER_058_CAPTURE` and
`CLAFER_058_CAPTURE_BUILD`; both validate the same exact producer and probe.
Historical `--profile 0.5.7` uses `CLAFER_057_CAPTURE` and
`CLAFER_057_CAPTURE_BUILD` and a separate cache identity. A legacy or unreviewed
producer supplied as the current exporter fails before capture.

For automatic provisioning and qualification on Linux x86_64:

```sh
python3 scripts/verification/runtime.py \
  python3 -m unittest discover -s tests -p test_candidate_capture.py -v
```

The tests also prepare the historical 0.5.7 exporter for paired fixture comparisons.
For an explicit build, use the candidate compiler and claferIG archives above:

```sh
python3 scripts/verification/build.py --profile 0.5.8 \
  --archive /path/to/compiler.tar.gz --ig-archive /path/to/claferIG.tar.gz \
  --stack /path/to/stack --work /path/to/candidate-scratch
```

The resulting `clafer-capture input.cfr` emits the raw generation receipt;
`metadata-probe input.cfr` emits metadata, and `metadata-probe --synthetic` checks
encoder-only cases. With its default profile, `capture.py` requires the selected 0.5.8
manifest/build/schema combination, including the exact metadata source and IG
archive identities. The full validation suite executes live qualification and
retains fresh raw captures and metadata externally; `CLAFER_CANDIDATE_EVIDENCE`
selects their parent directory. CI retains these with the build and IntentBond
results. Missing tools or qualification failures fail validation.

The common structural fixtures compare JSON, Alloy and all UID-map lists with
live 0.5.7 exports, check deterministic repetition and validate the same strict
receipt relation. Negative cases preserve unsupported source audits and compiler
rejections. An incomplete expression can throw an upstream `ErrorCall`; the
candidate exporter forces the receipt before writing and reports `status=error`,
never a compiler rejection or a semantic verdict. The group-layout regression
checks effective bounds and exact satisfying/violating candidates without
changing Lean defaults. Qualified super paths remain rejected by the source audit;
concrete supers retain the Haskell rejection and the richer Lean source meaning.

The metadata checks preserve `.cfr-map` fields `fqName`, `lpqName`, `uid`,
`.cfr-scope` fields `lpqName`, `scope`, sorted entries, and claferIG's ordered
`ident`, `uid`, optional `super`/`reference`, `cardMin`, `cardMax`, optional `value`,
`elements` fields. Nested instances, empty collections, signed integers, alias
strings, Unicode and escaping are exercised against independent expected JSON.
Local legacy/candidate metadata comparisons match on the common source fixtures.
For arbitrary encoder inputs, backspace/form-feed change from `\b`/`\f` to
`\u0008`/`\u000c`; decoded strings are identical, but unrestricted byte equivalence
is false. Synthetic encoder cases do not extend the accepted identifier grammar,
primitive support or instance-generation scope. The [source assessment](sources.md#compiler-058-adapter-sources)
separates these local observations from upstream equivalence reports.

## Artifacts and deterministic admission

`manifest.json` uses schema `clafer-import/1`. The importer checks every field against
the selected profile. Omitting the selector uses `0.5.8`.

| Profile | Compiler commit | Export schema | Generation receipt |
| --- | --- | --- | --- |
| `0.5.8` | `dbc06d37ef23eb9186d1016e3bf678858621e92d` | `generic-aeson-0.5.8/1` | `clafer-generation/2` |
| `0.6.0` | `6ca00eae77186514f344f2317b45441d37b5b069` | `generic-aeson-0.6.0/1` | `clafer-generation/3` |
| `0.6.0-candidate` | `a7c58d30a4c04c566e9a53b03d013cff19f192f0` | `generic-aeson-0.6.0/1` | `clafer-generation/3` |
| `0.6.1` | `41563e6a3bfd61b89d6fbf603e4e7d89f8cea501` | `generic-aeson-0.6.1/1` | `clafer-generation/3` |

Other revisions, including the earlier 0.5.8 prerelease
`fca0deb9c766261f5c0d2ae57af4ba9b07e1279a`, 0.5.7 and 0.5.4, and mixed schemas
are rejected. The version string alone does not identify an admitted producer.
Historical evidence keeps its original compiler, adapter and runtime identities. To import
or replay a historical bundle, use the repository revision and matching tools
recorded with that evidence; the [pre-upgrade adapter](https://github.com/gsdlab/clafer-semantics/tree/c183c1c2e4cc22cc9f41ea78733a20fc3610b50b/scripts/verification)
retains the 0.5.4 implementation. Do not relabel old captures as current evidence.
The last 0.5.8 prerelease adapter is retained at
[the prerelease adoption](https://github.com/gsdlab/clafer-semantics/tree/e96284c98b103fe0871c00eb96210a40e5c1ea67).
The last 0.5.7 adapter is retained at [the pre-upgrade revision](https://github.com/gsdlab/clafer-semantics/tree/a18890612e38872f3fb5842ed323042aea34e1ed);
replay additionally requires the exact original source snapshot recorded with
each bundle, which may predate that revision. Current regression tests execute fresh 0.5.8 captures and
reject legacy identities; paired producer checks keep the historical exporter
bytes unchanged. The downstream compiler adopts this immutable semantics API and
its comparison tools under [compiler issue #128](https://github.com/gsdlab/clafer-compiler-lean/issues/128),
with initializer/absence qualification remaining separately owned.
The capture manifest hashes raw bytes of `input.cfr`, `analyzed.json`, `model.als`, `generation.json`
and `build.json`, and carries explicit bounds. It does not hash itself.
The receipt retains post-analysis/post-string-pass IR, actual backend-consumed
UID map, fixed implicit registry, effective options, AST constructor/token audit,
empty string maps, exact recorded scopes, generated fragments and per-declaration backend facts.
Canonical SHA-256 hashes also identify both IR states, the consumed map,
implicit registry and source audit inside the raw-byte-hashed receipt.
Original Alloy bytes and the generated `run show for 1` command are retained,
including 0.5.7's mandatory `but 0 Name` scopes for unused abstracts. Under S,
these are precisely abstract leaf declarations without concrete descendants;
all other inferred scopes remain unsupported. Requested comparison bounds stay
independent experiment metadata.

`Export.hs` parses once, audits the typed AST and non-parser tokens before
desugaring, compiles once, and requests `[JSON, Alloy]` in one `generate` call.
It rejects enums, initializers, assertions/goals/constraints, temporal forms,
escapes, source option directives and non-direct type expressions. The decoder
checks every constructor/field, duplicate JSON keys, scalar types, bindings and
type hierarchies, source/receipt options, root conventions and output ownership.
The 0.5.8 exporter can annotate a super with just its immediate nested abstract
target when that target has an ancestor. The importer reports this observed
shape as `unsupported:abstract_fragment` before instance checking. Every super
and reference in the admitted fragment still requires the complete hierarchy.
See the upstream [gi67](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/test/positive/gi67-extending-nested-abstract.cfr)
and [gi78](https://github.com/gsdlab/clafer/blob/dbc06d37ef23eb9186d1016e3bf678858621e92d/test/positive/gi78-extending-nested-abstract.cfr) models.

Unknown forms are rejected. Reference cycles do not trigger hierarchy traversal.
Parent/super cycles, dangling/reserved IDs and backend-symbol collisions fail.
Display names may repeat.
Latin-1 letters and apostrophes permitted by the pinned lexer remain intact in
display names. The adapter preserves emitted, collision-distinct UIDs,
including escaped apostrophes. UIDs use names and lexical qualification;
the receipt separately records a total UID-to-Alloy-name map, including identity
entries and the fixed registry. The adapter checks coverage, injectivity, reserved
and derived symbol collisions, and exact transport of identity-bearing IR slots.
It never reconstructs a UID from a display name or guesses a removed suffix.
The renamed backend IR, actual consumed map and source map have separate hashes.
Alloy parser/solver acceptance remains outside the import claim.

Positions are either `null` for generated syntax or exact `{start, end}` objects
with positive integer `line`/`column` coordinates and a nondecreasing exclusive end.
They are checked metadata retained in the raw IR/receipt, not semantic bounds or
identity. The single-file library API used here does not populate `inputFiles`,
so its JSON and internal IR share spans without filenames. The compiler CLI's
file-qualified spans are outside this capture schema. Import-related options
must be empty/default and source `//# OPTIONS` directives remain rejected;
multi-file loading is outside this profile.

Compiler `root`, base `clafer` and the primitive registry remain distinct.
The registry includes seven primitive IDs and routes the integer/int hierarchy
through decimal to real. This is checked registry metadata;
it does not admit primitive values. The 0.5.7 declaration modifiers include
`_finalReferences`, and references use `_refModifiers` instead of `_refModifier`.
Both new fields must be lists: known nonempty modifiers are unsupported, unknown
enums or malformed types are malformed, and mixed/extra fields are rejected.
The two additional options are fixed to `explicit_model=false` and
`decimal_digits=null`. Concrete
top-level parents become the synthetic root; abstract top-level `clafer` parents
become absent. Primitive targets are unsupported. Required effective cards use
exact integer endpoints, with only upper `-1` denoting infinity. `_glCard` and
`_isKeyword` remain compiler metadata, never authored/default evidence.

The captured source map predates optimization. Its topology, type bindings, names,
modifiers, groups and child inventories must match the emitted IR. The recorded
exceptions are the compiler's `_glCard` calculation and zeroing an unused
abstract's `[0,-1]` card to `[0,0]`; the latter is admitted only when the guarded
core has no concrete descendant. The receipt retains both records. These
exceptions identify the actual pipeline, without asserting optimizer correctness.
In 0.5.7, `generate` keeps that map when no Alloy names change, but rebuilds it
from the optimized, renamed module when any name changes. The adapter validates
this exact branch, including the synthetic root and registry. Backend observations
use the actual consumed map, while imported core rows retain source UIDs.

External failure categories are `malformed`, `unsupported`, `compiler_rejected`
and `error`. No failed import gets a semantic verdict. Lean independently checks
field preservation, UID uniqueness, interval encodings, ranks and the supported-fragment
certificate before `verify`. Candidate failures retain the [checker](structural-checker.md)'s `malformed`,
`satisfies` and `violates` distinction.

## Representation and proof boundary

`Import.Row` retains UIDs as strings and names as separate metadata. The imported
inventory inserts exactly one synthetic root at index zero. Numeric `DeclId`s
are finite indices; the UID dictionary is explicit and checked injective.
`Represents` relates every ID, root, parent, super, reference mode/target,
abstract flag, name and interval to a semantic `EffectiveCore`. It requires exact
recovery of original UID edges and bound encodings, so failed lookups or invalid
sentinels cannot disappear during normalization.

`admit` checks `bindingChecks`, `coreChecks` and `supportChecks` as data. Successful
admission yields `Accepted.wellFormed`, `Accepted.supported` and
`Accepted.represents`. `uid_identity` proves that distinct UIDs cannot merge even
when names repeat. `representation_unique` proves fieldwise representation
uniquely determines the effective core. `normalization_correspondence` then
preserves independent `StructuralSatisfies` for arbitrary configurations.
`imported_check_correct` and `imported_verify_correct` compose this with
[checker correctness](structural-checker.md). These are semantic statements, not serialization roundtrips.
The existing span and compiled-bank bridges identify the selected interpretation.

Candidate JSON uses natural object labels and string class UIDs. `members` rows
are `[uid, object]`; containment/reference rows are `[uid, [source, target]]`.
`translate_represents` proves a fieldwise `CandidateRepresents` relation using
ordered row correspondence. The translation keeps object labels, including distinct reference
head occurrences with equal parent/target pairs. It never resolves display names
or turns a repeated target into one occurrence. Malformed ordinary duplicate rows
are rejected by the existing protocol; typed structural failures are violations.

The unproved boundary includes the source parser/default/resolver/optimizer,
Haskell capture and observer, Python JSON decoder/protocol/SHA-256 operations,
Lean JSON parsing, compiler/runtime execution and extraction from bytes to typed
records. Hashes bind artifact bytes, not producer authenticity. A forged bundle
is not evidence of a genuine compiler execution merely because its hashes agree.
The reviewed capture program and source-matched execution evidence establish
that provenance. No source-program preservation, authored provenance, native
per-verdict proof certificate, Alloy equivalence or solver result is claimed.

The supported command is `capture.py`. `ImportMain.lean` is its internal adapter
for canonical decoded records, not an alternative compiler-JSON entry point.
Duplicate-key rejection happens in the Python byte parser before canonical
serialization; direct use of Lean's JSON parser does not provide that guarantee.
