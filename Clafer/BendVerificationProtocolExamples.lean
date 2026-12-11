module

public import Clafer.BendVerificationProtocol
public import Clafer.Verification.Examples

/-!
# Finite table protocol and checked core-admission witnesses for Bend

Independent Lean oracle mirroring `bend/Clafer/verification_protocol/` for `#397`
(Milestone 4.2, `Clafer.Verification.{Protocol, Admission, ProtocolProofs}`):
- reuses the exact protocol and admission fixtures of `Clafer.Verification.Examples`
  (`refs`, `refCertificate`, `rawBag`, `rawOverlap`, `inheritance`,
  `inheritanceCertificate`, `separateTrees`, `treeCertificate`, `treeOverlap`,
  `distinctTrees`, `unusedChain`, `unusedCertificate`),
- supplies concrete rejection fixtures `badRankCert`, `unsupportedCore` /
  `dummyCert`, all seven malformed `RawCandidate` error variants derived from
  `rawBag`, `emptyRefs`, and the duplicate-link mutation switch `selectedVerify`,
- proves kernel-checked witnesses connecting `bendRun`, `bendVerify`,
  `bendCoreChecks`, and `bendSupportChecks` to `StructuralSatisfies`,
  `WellFormed`, `Supported`, `BendTablesValid`, and malformed/unsupported
  rejection, and
- exports the exact 18-element executable observation vector `observations`
  verified by kernel reduction (`observations_exact : ... := rfl`) and proved
  equal to the canonical `Verification.{run, verify, coreChecks, supportChecks}`
  vector via `bendRun_eq_run`, `bendVerify_eq_verify`, `bendCoreChecks_iff`,
  and `bendSupportChecks_iff`.
-/

@[expose] public section

namespace Clafer.BendVerificationProtocolExamples

open DPGraph.Predicates
open Clafer.MCS Clafer.Compile Clafer.Semantics Clafer.Verification
open Clafer.Verification.Examples
open Clafer.BendVerificationFinite
open Clafer.BendVerificationProtocol

/-! ## 1. Protocol, admission rejection, and malformed-table fixtures -/

-- [impl->req~clafer-checker-witnesses~1]
/-- Invalid parent-rank certificate derived from `refCertificate`: flat zero
ranks violate strict parent-rank descent on `refs`, yielding `.malformedCore`. -/
def badRankCert : CoreCertificate 3 :=
  { refCertificate with parentRank := fun _ => 0 }

/-- Well-formed 2-declaration core outside the supported guarded fragment:
non-root abstract declaration `1` carries concrete multiplicity `⟨1, .finite 1⟩`,
so `coreChecks` passes under `dummyCert` while `Supported` and `supportChecks` fail. -/
def unsupportedCore : EffectiveCore 2 where
  family := {
    root := 0
    parent _ := none
    reference _ := .basic
    super _ := none
    origin d := if d = 0 then .syntheticRoot else .user
    isAbstract d := d != 0
    name d := if d = 0 then "Sing" else "A"
    multiplicity _ := ⟨1, .finite 1⟩ }
  id d := ⟨d.val⟩
  group _ := unrestricted

/-- Valid structural rank certificate for `unsupportedCore` (`parentRank` and
`superRank` map `0 ↦ 0, 1 ↦ 1`; `unused` is `false`). -/
def dummyCert : CoreCertificate 2 where
  parentRank d := d.val
  superRank d := d.val
  unused _ := false

/-- Duplicate object identity (`10` repeated at head of `rawBag.objects`). -/
def dupObject : RawCandidate :=
  { rawBag with objects := 10 :: rawBag.objects }

/-- Missing root identity (`99` absent from `rawBag.objects`). -/
def missingRoot : RawCandidate :=
  { rawBag with root := 99 }

/-- Duplicate membership tuple (`(⟨0⟩, 10)` repeated in `rawBag.members`). -/
def dupMember : RawCandidate :=
  { rawBag with members := (⟨0⟩, 10) :: rawBag.members }

/-- Duplicate reference link tuple (`(⟨2⟩, 30, 20)` repeated in `rawBag.references`). -/
def dupLink : RawCandidate :=
  { rawBag with references := (⟨2⟩, 30, 20) :: rawBag.references }

/-- Unknown declaration identity (`⟨99⟩` absent from `refs`). -/
def unknownClass : RawCandidate :=
  { rawBag with members := (⟨99⟩, 10) :: rawBag.members }

/-- Dangling object identity (`99` absent from `rawBag.objects` in `members`). -/
def danglingObj : RawCandidate :=
  { rawBag with members := (⟨1⟩, 99) :: rawBag.members }

/-- Ill-typed reference target (`(⟨2⟩, 30, 10)` targets root `10` instead of
a member of target class `1`), matching `Verification.Examples.ill_typed_endpoint`. -/
def illTypedRef : RawCandidate :=
  { rawBag with references := [(⟨2⟩, 30, 10)] }

/-- Well-formed raw candidate with empty reference table (semantic violation,
not malformed input). -/
def emptyRefs : RawCandidate :=
  { rawBag with references := [] }

/-- Canonical-result wrapper around `bendSelectedVerify`: `true` enforces
duplicate-link rejection (matching `verify`), whereas `false` omits the
duplicate-link guard and silently normalizes duplicate link rows away. -/
def selectedVerify (checkDupLinks : Bool) {n : Nat} (m : EffectiveCore n)
    (r : RawCandidate) : Result :=
  (bendSelectedVerify checkDupLinks m (.ofRawCandidate r)).toResult

theorem selectedVerify_true {n : Nat} (m : EffectiveCore n) (r : RawCandidate) :
    selectedVerify true m r = verify m r := by
  unfold selectedVerify
  rw [bendSelectedVerify_true, bendVerify_eq_verify, BendRawCandidate.toRawCandidate_ofRawCandidate]

/-! ## 2. Kernel-checked protocol, admission, and mutation witnesses -/

-- [proof->req~clafer-checker-witnesses~1]
/-- Accepted `rawBag` tables satisfy all raw-table serialization invariants. -/
theorem rawBag_tablesValid :
    BendTablesValid (refs false) (.ofRawCandidate rawBag) :=
  bendSuccess_tablesValid (refs false) (.ofRawCandidate rawBag) (by decide)

/-- Bag-reference raw candidate satisfies independent `StructuralSatisfies`
via `bendRun_correct`. -/
theorem rawBag_satisfies :
    StructuralSatisfies (refs false)
      (realize (bendDecode (.ofRawCandidate rawBag) (refs false)
        rawBag_tablesValid.root).toCandidate) :=
  (bendRun_correct (refs false) (.ofCoreCertificate refCertificate) (.ofRawCandidate rawBag)
    (by decide) (by decide) rawBag_tablesValid (by decide)).mp (by decide)

/-- Set reference semantics rejects repeated `(parent, target)` occurrences
through `bendRun`. -/
theorem rawBag_set_violates :
    bendRun (refs true) (.ofCoreCertificate refCertificate) (.ofRawCandidate rawBag) =
      .candidate .violates := by decide

/-- Unrelated declaration overlap is a semantic violation rather than malformed input. -/
theorem rawOverlap_violates :
    bendRun (refs false) (.ofCoreCertificate refCertificate) (.ofRawCandidate rawOverlap) =
      .candidate .violates := by decide

/-- Separate inheritance trees reject shared-object overlap as a semantic violation. -/
theorem treeOverlap_violates :
    bendRun separateTrees (.ofCoreCertificate treeCertificate) (.ofRawCandidate treeOverlap) =
      .candidate .violates := by decide

/-- Accepted `distinctTrees` tables satisfy all raw-table serialization invariants. -/
theorem distinctTrees_tablesValid :
    BendTablesValid separateTrees (.ofRawCandidate distinctTrees) :=
  bendSuccess_tablesValid separateTrees (.ofRawCandidate distinctTrees) (by decide)

/-- Separate inheritance trees with distinct objects satisfy independent
`StructuralSatisfies` via `bendRun_correct`. -/
theorem distinctTrees_satisfies :
    StructuralSatisfies separateTrees
      (realize (bendDecode (.ofRawCandidate distinctTrees) separateTrees
        distinctTrees_tablesValid.root).toCandidate) :=
  (bendRun_correct separateTrees (.ofCoreCertificate treeCertificate)
    (.ofRawCandidate distinctTrees) (by decide) (by decide)
    distinctTrees_tablesValid (by decide)).mp (by decide)

/-- All seven malformed-input error priorities and the empty-reference semantic violation. -/
theorem dupObject_rejected :
    bendVerify (refs false) (.ofRawCandidate dupObject) = .malformed .duplicateObject := by decide

theorem missingRoot_rejected :
    bendVerify (refs false) (.ofRawCandidate missingRoot) = .malformed .missingRoot := by decide

theorem dupMember_rejected :
    bendVerify (refs false) (.ofRawCandidate dupMember) = .malformed .duplicateMembership := by decide

theorem dupLink_rejected :
    bendVerify (refs false) (.ofRawCandidate dupLink) = .malformed .duplicateLink := by decide

theorem unknownClass_rejected :
    bendVerify (refs false) (.ofRawCandidate unknownClass) = .malformed .unknownClass := by decide

theorem danglingObj_rejected :
    bendVerify (refs false) (.ofRawCandidate danglingObj) = .malformed .danglingObject := by decide

theorem illTypedRef_rejected :
    bendVerify (refs false) (.ofRawCandidate illTypedRef) = .malformed .illTyped := by decide

theorem emptyRefs_violates :
    bendVerify (refs false) (.ofRawCandidate emptyRefs) = .violates := by decide

/-- Invalid parent-rank certificate is rejected as `.malformedCore`. -/
theorem badRankCert_rejected :
    bendRun (refs false) (.ofCoreCertificate badRankCert) (.ofRawCandidate rawBag) =
      .malformedCore := by decide

/-- `unsupportedCore` passes core/rank checks under `dummyCert`. -/
theorem unsupportedCore_coreChecks :
    bendCoreChecks unsupportedCore (.ofCoreCertificate dummyCert) := by decide

/-- `unsupportedCore` lies outside the supported guarded fragment because abstract
declaration `1` carries concrete multiplicity `⟨1, .finite 1⟩`. -/
theorem unsupportedCore_not_supported : ¬ unsupportedCore.Supported := by
  intro h
  have h1 := h.2.1 1 rfl
  rcases h1.2.2.2.2 with hunr | ⟨hzero, _⟩
  · cases hunr
  · cases hzero

/-- Unsupported core receives `.unsupportedOrInvalidCertificate` via `bendUnsupported_rejected`. -/
theorem unsupportedCore_rejected :
    bendRun unsupportedCore (.ofCoreCertificate dummyCert) (.ofRawCandidate rawBag) =
      .unsupportedOrInvalidCertificate :=
  bendUnsupported_rejected unsupportedCore (.ofCoreCertificate dummyCert) (.ofRawCandidate rawBag)
    unsupportedCore_coreChecks unsupportedCore_not_supported

/-- Unused abstract inheritance chain passes both checked core and support obligations. -/
theorem unusedChain_admitted :
    bendCoreChecks unusedChain (.ofCoreCertificate unusedCertificate) ∧
    bendSupportChecks unusedChain (.ofCoreCertificate unusedCertificate) := by decide

theorem unusedChain_wellFormed : unusedChain.WellFormed :=
  bendAdmitted_wellFormed unusedChain (.ofCoreCertificate unusedCertificate)
    unusedChain_admitted.1 unusedChain_admitted.2

theorem unusedChain_supported : unusedChain.Supported :=
  bendAdmitted_supported unusedChain (.ofCoreCertificate unusedCertificate)
    unusedChain_admitted.2

/-- Nested inheritance core passes both checked core and support obligations. -/
theorem inheritance_admitted :
    bendCoreChecks inheritance (.ofCoreCertificate inheritanceCertificate) ∧
    bendSupportChecks inheritance (.ofCoreCertificate inheritanceCertificate) := by decide

-- [utest->req~clafer-finite-checker~1]
/-- Strict protocol verification rejects `dupLink` as `.malformed .duplicateLink`. -/
theorem selectedVerify_true_dupLink :
    selectedVerify true (refs false) dupLink = .malformed .duplicateLink := by decide

/-- Duplicate-link mutation witness: omitting the duplicate-link guard causes
`dupLink` to be silently normalized away and accepted as `.satisfies`. -/
theorem selectedVerify_false_dupLink :
    selectedVerify false (refs false) dupLink = .satisfies := by decide

/-- Combined duplicate-link mutation kill witness matching entries 16–17. -/
theorem dupLink_mutant_killed :
    verify (refs false) dupLink ≠ .satisfies ∧
    selectedVerify true (refs false) dupLink = .malformed .duplicateLink ∧
    selectedVerify false (refs false) dupLink = .satisfies :=
  ⟨by rw [← selectedVerify_true]; simp [selectedVerify_true_dupLink],
   selectedVerify_true_dupLink,
   selectedVerify_false_dupLink⟩

/-! ## 3. Executable 18-Element Comparison Oracle (`Comparison.bend`) -/

def b2n (b : Bool) : Nat := if b then 1 else 0

-- [utest->req~clafer-checker-witnesses~1]
-- [utest->req~clafer-finite-checker~1]
/-- Exact 18-element protocol and core-admission observation vector aligned with
`bend/Clafer/verification_protocol/`. -/
def observations : List Nat :=
  [ b2n (bendRun (refs false) (.ofCoreCertificate refCertificate) (.ofRawCandidate rawBag) ==
      .candidate .satisfies),
    b2n (bendRun (refs true) (.ofCoreCertificate refCertificate) (.ofRawCandidate rawBag) ==
      .candidate .violates),
    b2n (bendRun (refs false) (.ofCoreCertificate refCertificate) (.ofRawCandidate rawOverlap) ==
      .candidate .violates),
    b2n (bendRun separateTrees (.ofCoreCertificate treeCertificate) (.ofRawCandidate treeOverlap) ==
      .candidate .violates),
    b2n (bendRun separateTrees (.ofCoreCertificate treeCertificate) (.ofRawCandidate distinctTrees) ==
      .candidate .satisfies),
    b2n (bendVerify (refs false) (.ofRawCandidate dupObject) == .malformed .duplicateObject),
    b2n (bendVerify (refs false) (.ofRawCandidate missingRoot) == .malformed .missingRoot),
    b2n (bendVerify (refs false) (.ofRawCandidate dupMember) == .malformed .duplicateMembership),
    b2n (bendVerify (refs false) (.ofRawCandidate dupLink) == .malformed .duplicateLink),
    b2n (bendVerify (refs false) (.ofRawCandidate unknownClass) == .malformed .unknownClass),
    b2n (bendVerify (refs false) (.ofRawCandidate danglingObj) == .malformed .danglingObject),
    b2n (bendVerify (refs false) (.ofRawCandidate illTypedRef) == .malformed .illTyped),
    b2n (bendVerify (refs false) (.ofRawCandidate emptyRefs) == .violates),
    b2n (bendRun (refs false) (.ofCoreCertificate badRankCert) (.ofRawCandidate rawBag) ==
      .malformedCore),
    b2n (bendRun unsupportedCore (.ofCoreCertificate dummyCert) (.ofRawCandidate rawBag) ==
      .unsupportedOrInvalidCertificate),
    b2n (decide (bendCoreChecks unusedChain (.ofCoreCertificate unusedCertificate) ∧
      bendSupportChecks unusedChain (.ofCoreCertificate unusedCertificate))),
    b2n (bendVerify (refs false) (.ofRawCandidate dupLink) == .satisfies),
    b2n (bendSelectedVerify true (refs false) (.ofRawCandidate dupLink) ==
      .malformed .duplicateLink) ]

/-- Canonical `Verification.{run, verify, coreChecks, supportChecks}` evaluation
of the exact same 18-element observation vector. -/
def canonicalObservations : List Nat :=
  [ b2n (run (refs false) refCertificate rawBag == .candidate .satisfies),
    b2n (run (refs true) refCertificate rawBag == .candidate .violates),
    b2n (run (refs false) refCertificate rawOverlap == .candidate .violates),
    b2n (run separateTrees treeCertificate treeOverlap == .candidate .violates),
    b2n (run separateTrees treeCertificate distinctTrees == .candidate .satisfies),
    b2n (verify (refs false) dupObject == .malformed .duplicateObject),
    b2n (verify (refs false) missingRoot == .malformed .missingRoot),
    b2n (verify (refs false) dupMember == .malformed .duplicateMembership),
    b2n (verify (refs false) dupLink == .malformed .duplicateLink),
    b2n (verify (refs false) unknownClass == .malformed .unknownClass),
    b2n (verify (refs false) danglingObj == .malformed .danglingObject),
    b2n (verify (refs false) illTypedRef == .malformed .illTyped),
    b2n (verify (refs false) emptyRefs == .violates),
    b2n (run (refs false) badRankCert rawBag == .malformedCore),
    b2n (run unsupportedCore dummyCert rawBag == .unsupportedOrInvalidCertificate),
    b2n (decide (coreChecks unusedChain unusedCertificate ∧
      supportChecks unusedChain unusedCertificate)),
    b2n (verify (refs false) dupLink == .satisfies),
    b2n (selectedVerify true (refs false) dupLink == .malformed .duplicateLink) ]

theorem observations_eq_canonical : observations = canonicalObservations := by
  unfold observations canonicalObservations selectedVerify
  simp only [BendRunResult.beq_eq_toRunResult_beq, BendResult.beq_eq_toResult_beq,
    bendRun_eq_run, bendVerify_eq_verify,
    BendCoreCertificate.toCoreCertificate_ofCoreCertificate,
    BendRawCandidate.toRawCandidate_ofRawCandidate,
    bendCoreChecks_iff, bendSupportChecks_iff]
  rfl

-- [utest->req~clafer-checker-witnesses~1]
-- [utest->req~clafer-finite-checker~1]
theorem observations_exact :
    observations =
      [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1] := rfl

end Clafer.BendVerificationProtocolExamples
