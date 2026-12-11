module

public import Clafer.Verification.ProtocolProofs
public import Clafer.BendVerificationFinite

/-!
# Finite table protocol and checked core-admission correspondence for Bend

SoSyM §§5.3–5.5, §6.1–6.2, Table 3/A.1, Appendix 5 and B.1–B.5 (with `#87`
declaration disjointness), mirroring `bend/Clafer/verification_protocol/`.

Proves mathematical correspondence between the Bend finite table protocol and
checked core-admission layer and canonical `Clafer.Verification.Protocol`,
`Clafer.Verification.Admission`, and `Clafer.Verification.ProtocolProofs`:
- exact round-trip bijections for `BendRawCandidate`, `BendInputError`,
  `BendResult`, `BendCoreCertificate n`, and `BendRunResult` against canonical
  `Verification.{RawCandidate, InputError, Result, CoreCertificate, RunResult}`,
- `bendDecode` into size-indexed `BendCandidate n r.objects.length` with exact
  agreement `bendDecode_eq_decode`,
- deterministic table validation `bendVerify` (and its duplicate-link mutation
  switch `bendSelectedVerify`), exact agreement `bendVerify_eq_verify`,
  serialization validity `BendTablesValid` / `bendTablesValid_iff`, and
  semantic soundness/completeness `bendVerify_correct`, `bendVerify_violation`,
  `bendSuccess_tablesValid`, and `bendMalformed_tables_rejected`,
- checked structural admission predicates `bendCoreChecks` and
  `bendSupportChecks`, exact equivalences `bendCoreChecks_iff` and
  `bendSupportChecks_iff`, well-formedness/support soundness
  `bendAdmitted_wellFormed` and `bendAdmitted_supported`, and completeness
  `bendCertificate_exists`, and
- deterministic top-level entrypoint `bendRun` with `bendRun_eq_run`,
  `bendUnsupported_rejected`, and `bendRun_correct`.
-/

@[expose] public section

namespace Clafer.BendVerificationProtocol

open DPGraph.Predicates
open Clafer.MCS Clafer.Compile Clafer.Semantics Clafer.Verification
open Clafer.BendVerificationFinite

/-! ## 1. Protocol data types and exact round-trip bijections -/

-- [impl->req~clafer-finite-checker~1]
/-- Raw finite candidate tables mirroring `bend/Clafer/verification_protocol/`.
Object IDs and resolved class IDs are independent of record order and names;
ordinary link IDs are typed relation tuples and reference occurrences preserve
head object identities. -/
structure BendRawCandidate where
  objects : List Nat
  root : Nat
  members : List (DeclId × Nat)
  containment : List (DeclId × Nat × Nat)
  references : List (DeclId × Nat × Nat)
  deriving DecidableEq, Repr

namespace BendRawCandidate

/-- Convert `BendRawCandidate` into canonical `Verification.RawCandidate`. -/
def toRawCandidate (r : BendRawCandidate) : RawCandidate where
  objects := r.objects
  root := r.root
  members := r.members
  containment := r.containment
  references := r.references

/-- Package canonical `Verification.RawCandidate` as `BendRawCandidate`. -/
def ofRawCandidate (r : RawCandidate) : BendRawCandidate where
  objects := r.objects
  root := r.root
  members := r.members
  containment := r.containment
  references := r.references

@[simp] theorem toRawCandidate_ofRawCandidate (r : RawCandidate) :
    (ofRawCandidate r).toRawCandidate = r := by
  cases r
  rfl

@[simp] theorem ofRawCandidate_toRawCandidate (r : BendRawCandidate) :
    ofRawCandidate r.toRawCandidate = r := by
  cases r
  rfl

-- [proof->req~clafer-finite-checker~1]
/-- Exact bijection between `BendRawCandidate` and canonical `Verification.RawCandidate`. -/
def rawCandidateEquiv : BendRawCandidate ≃ RawCandidate where
  toFun := toRawCandidate
  invFun := ofRawCandidate
  left_inv := ofRawCandidate_toRawCandidate
  right_inv := toRawCandidate_ofRawCandidate

end BendRawCandidate

-- [impl->req~clafer-finite-checker~1]
/-- Protocol input-validation errors in fixed priority order. -/
inductive BendInputError where
  | duplicateObject
  | missingRoot
  | duplicateMembership
  | duplicateLink
  | unknownClass
  | danglingObject
  | illTyped
  deriving DecidableEq, Repr

namespace BendInputError

/-- Convert `BendInputError` into canonical `Verification.InputError`. -/
def toInputError : BendInputError → InputError
  | .duplicateObject => .duplicateObject
  | .missingRoot => .missingRoot
  | .duplicateMembership => .duplicateMembership
  | .duplicateLink => .duplicateLink
  | .unknownClass => .unknownClass
  | .danglingObject => .danglingObject
  | .illTyped => .illTyped

/-- Package canonical `Verification.InputError` as `BendInputError`. -/
def ofInputError : InputError → BendInputError
  | .duplicateObject => .duplicateObject
  | .missingRoot => .missingRoot
  | .duplicateMembership => .duplicateMembership
  | .duplicateLink => .duplicateLink
  | .unknownClass => .unknownClass
  | .danglingObject => .danglingObject
  | .illTyped => .illTyped

@[simp] theorem toInputError_ofInputError (e : InputError) :
    (ofInputError e).toInputError = e := by
  cases e <;> rfl

@[simp] theorem ofInputError_toInputError (e : BendInputError) :
    ofInputError e.toInputError = e := by
  cases e <;> rfl

-- [proof->req~clafer-finite-checker~1]
/-- Exact bijection between `BendInputError` and canonical `Verification.InputError`. -/
def inputErrorEquiv : BendInputError ≃ InputError where
  toFun := toInputError
  invFun := ofInputError
  left_inv := ofInputError_toInputError
  right_inv := toInputError_ofInputError

end BendInputError

-- [impl->req~clafer-finite-checker~1]
/-- Protocol verification outcome distinguishing malformed tables from
semantic satisfaction and violation. -/
inductive BendResult where
  | malformed (error : BendInputError)
  | satisfies
  | violates
  deriving DecidableEq, Repr

namespace BendResult

/-- Convert `BendResult` into canonical `Verification.Result`. -/
def toResult : BendResult → Result
  | .malformed e => .malformed e.toInputError
  | .satisfies => .satisfies
  | .violates => .violates

/-- Package canonical `Verification.Result` as `BendResult`. -/
def ofResult : Result → BendResult
  | .malformed e => .malformed (BendInputError.ofInputError e)
  | .satisfies => .satisfies
  | .violates => .violates

@[simp] theorem toResult_ofResult (r : Result) :
    (ofResult r).toResult = r := by
  cases r with
  | malformed e => simp [ofResult, toResult]
  | satisfies => rfl
  | violates => rfl

@[simp] theorem ofResult_toResult (r : BendResult) :
    ofResult r.toResult = r := by
  cases r with
  | malformed e => simp [ofResult, toResult]
  | satisfies => rfl
  | violates => rfl

-- [proof->req~clafer-finite-checker~1]
/-- Exact bijection between `BendResult` and canonical `Verification.Result`. -/
def resultEquiv : BendResult ≃ Result where
  toFun := toResult
  invFun := ofResult
  left_inv := ofResult_toResult
  right_inv := toResult_ofResult

@[simp] theorem toResult_eq_iff (a b : BendResult) :
    a.toResult = b.toResult ↔ a = b :=
  resultEquiv.injective.eq_iff

@[simp] theorem beq_eq_toResult_beq (a b : BendResult) :
    (a == b) = (a.toResult == b.toResult) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, toResult_eq_iff]

end BendResult

-- [impl->req~clafer-effective-core~1]
/-- Checked structural certificate for executable core admission, supplying
parent/super acyclicity ranks and a subtype-closed unused-abstract flag. -/
structure BendCoreCertificate (n : Nat) where
  parentRank : Fin n → Nat
  superRank : Fin n → Nat
  unused : Fin n → Bool

namespace BendCoreCertificate

/-- Convert `BendCoreCertificate n` into canonical `Verification.CoreCertificate n`. -/
def toCoreCertificate {n : Nat} (k : BendCoreCertificate n) : CoreCertificate n where
  parentRank := k.parentRank
  superRank := k.superRank
  unused := k.unused

/-- Package canonical `Verification.CoreCertificate n` as `BendCoreCertificate n`. -/
def ofCoreCertificate {n : Nat} (k : CoreCertificate n) : BendCoreCertificate n where
  parentRank := k.parentRank
  superRank := k.superRank
  unused := k.unused

@[simp] theorem toCoreCertificate_ofCoreCertificate {n : Nat} (k : CoreCertificate n) :
    (ofCoreCertificate k).toCoreCertificate = k := by
  cases k
  rfl

@[simp] theorem ofCoreCertificate_toCoreCertificate {n : Nat} (k : BendCoreCertificate n) :
    ofCoreCertificate k.toCoreCertificate = k := by
  cases k
  rfl

-- [proof->req~clafer-effective-core~1]
/-- Exact bijection between `BendCoreCertificate n` and canonical
`Verification.CoreCertificate n`. -/
def coreCertificateEquiv (n : Nat) : BendCoreCertificate n ≃ CoreCertificate n where
  toFun := toCoreCertificate
  invFun := ofCoreCertificate
  left_inv := ofCoreCertificate_toCoreCertificate
  right_inv := toCoreCertificate_ofCoreCertificate

end BendCoreCertificate

-- [impl->req~clafer-finite-checker~1]
/-- Top-level admission and verification outcome distinguishing malformed core
data, unsupported/invalid certificates, and candidate verdicts. -/
inductive BendRunResult where
  | malformedCore
  | unsupportedOrInvalidCertificate
  | candidate (result : BendResult)
  deriving DecidableEq, Repr

namespace BendRunResult

/-- Convert `BendRunResult` into canonical `Verification.RunResult`. -/
def toRunResult : BendRunResult → RunResult
  | .malformedCore => .malformedCore
  | .unsupportedOrInvalidCertificate => .unsupportedOrInvalidCertificate
  | .candidate r => .candidate r.toResult

/-- Package canonical `Verification.RunResult` as `BendRunResult`. -/
def ofRunResult : RunResult → BendRunResult
  | .malformedCore => .malformedCore
  | .unsupportedOrInvalidCertificate => .unsupportedOrInvalidCertificate
  | .candidate r => .candidate (BendResult.ofResult r)

@[simp] theorem toRunResult_ofRunResult (r : RunResult) :
    (ofRunResult r).toRunResult = r := by
  cases r with
  | malformedCore => rfl
  | unsupportedOrInvalidCertificate => rfl
  | candidate x => simp [ofRunResult, toRunResult]

@[simp] theorem ofRunResult_toRunResult (r : BendRunResult) :
    ofRunResult r.toRunResult = r := by
  cases r with
  | malformedCore => rfl
  | unsupportedOrInvalidCertificate => rfl
  | candidate x => simp [ofRunResult, toRunResult]

-- [proof->req~clafer-finite-checker~1]
/-- Exact bijection between `BendRunResult` and canonical `Verification.RunResult`. -/
def runResultEquiv : BendRunResult ≃ RunResult where
  toFun := toRunResult
  invFun := ofRunResult
  left_inv := ofRunResult_toRunResult
  right_inv := toRunResult_ofRunResult

@[simp] theorem toRunResult_eq_iff (a b : BendRunResult) :
    a.toRunResult = b.toRunResult ↔ a = b :=
  runResultEquiv.injective.eq_iff

@[simp] theorem beq_eq_toRunResult_beq (a b : BendRunResult) :
    (a == b) = (a.toRunResult == b.toRunResult) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, toRunResult_eq_iff]

end BendRunResult

/-! ## 2. Raw table decoding, serialization validity, and protocol verification -/

-- [impl->req~clafer-finite-checker~1]
/-- Decode raw candidate tables into a size-indexed `BendCandidate` over
`Fin r.objects.length`. -/
def bendDecode {n : Nat} (r : BendRawCandidate) (m : EffectiveCore n)
    (hroot : r.root ∈ r.objects) : BendCandidate n r.objects.length where
  root := ⟨r.objects.idxOf r.root, List.idxOf_lt_length_of_mem hroot⟩
  head d x := decide ((m.id d, r.objects[x]) ∈ r.members)
  contains d p x := decide ((m.id d, r.objects[p], r.objects[x]) ∈ r.containment)
  deref d x t := decide ((m.id d, r.objects[x], r.objects[t]) ∈ r.references)

-- [proof->req~clafer-finite-checker~1]
/-- Exact decoding correspondence between `bendDecode` and canonical
`RawCandidate.decode`. -/
theorem bendDecode_eq_decode {n : Nat} (r : BendRawCandidate) (m : EffectiveCore n)
    (hroot : r.root ∈ r.objects) :
    (bendDecode r m hroot).toCandidate = r.toRawCandidate.decode m hroot := rfl

-- [impl->req~clafer-finite-checker~1]
/-- Serialization validity for `BendRawCandidate`, independent of semantic
satisfaction. -/
structure BendTablesValid {n : Nat} (m : EffectiveCore n) (r : BendRawCandidate) : Prop where
  objects : r.objects.Nodup
  root : r.root ∈ r.objects
  members : r.members.Nodup
  containment : r.containment.Nodup
  references : r.references.Nodup
  memberClass : ∀ row ∈ r.members, ∃ d, m.id d = row.1
  linkClass : ∀ row ∈ r.containment ++ r.references, ∃ d, m.id d = row.1
  memberObject : ∀ row ∈ r.members, row.2 ∈ r.objects
  linkObjects : ∀ row ∈ r.containment ++ r.references,
    row.2.1 ∈ r.objects ∧ row.2.2 ∈ r.objects

-- [proof->req~clafer-finite-checker~1]
/-- Exact equivalence between `BendTablesValid` and canonical
`Verification.TablesValid`. -/
theorem bendTablesValid_iff {n : Nat} (m : EffectiveCore n) (r : BendRawCandidate) :
    BendTablesValid m r ↔ TablesValid m r.toRawCandidate :=
  ⟨fun h => ⟨h.objects, h.root, h.members, h.containment, h.references,
      h.memberClass, h.linkClass, h.memberObject, h.linkObjects⟩,
   fun h => ⟨h.objects, h.root, h.members, h.containment, h.references,
      h.memberClass, h.linkClass, h.memberObject, h.linkObjects⟩⟩

-- [impl->req~clafer-finite-checker~1]
/-- Deterministic table verification in the fixed error-priority order of
`Clafer.Verification.verify`. Object and link uniqueness checks precede
membership-based normalization. -/
def bendVerify {n : Nat} (m : EffectiveCore n) (r : BendRawCandidate) : BendResult :=
  if ¬ r.objects.Nodup then .malformed .duplicateObject
  else if hroot : r.root ∈ r.objects then
    if ¬ r.members.Nodup then .malformed .duplicateMembership
    else if ¬ r.containment.Nodup ∨ ¬ r.references.Nodup then .malformed .duplicateLink
    else if (∃ row ∈ r.members, ¬ ∃ d, m.id d = row.1) ∨
        (∃ row ∈ r.containment ++ r.references, ¬ ∃ d, m.id d = row.1) then
      .malformed .unknownClass
    else if (∃ row ∈ r.members, row.2 ∉ r.objects) ∨
        (∃ row ∈ r.containment ++ r.references,
          row.2.1 ∉ r.objects ∨ row.2.2 ∉ r.objects) then
      .malformed .danglingObject
    else
      let c := bendDecode r m hroot
      if ¬ (realize c.toCandidate).Typed m then .malformed .illTyped
      else if bendCheck m c then .satisfies else .violates
  else .malformed .missingRoot

/-- Test-only mutation switch for protocol verification: when `checkDupLinks` is
`true`, this coincides with `bendVerify`; when `false`, duplicate containment
and reference tuples are silently normalized away by list membership. -/
def bendSelectedVerify (checkDupLinks : Bool) {n : Nat} (m : EffectiveCore n)
    (r : BendRawCandidate) : BendResult :=
  if ¬ r.objects.Nodup then .malformed .duplicateObject
  else if hroot : r.root ∈ r.objects then
    if ¬ r.members.Nodup then .malformed .duplicateMembership
    else if checkDupLinks && decide (¬ r.containment.Nodup ∨ ¬ r.references.Nodup) then
      .malformed .duplicateLink
    else if (∃ row ∈ r.members, ¬ ∃ d, m.id d = row.1) ∨
        (∃ row ∈ r.containment ++ r.references, ¬ ∃ d, m.id d = row.1) then
      .malformed .unknownClass
    else if (∃ row ∈ r.members, row.2 ∉ r.objects) ∨
        (∃ row ∈ r.containment ++ r.references,
          row.2.1 ∉ r.objects ∨ row.2.2 ∉ r.objects) then
      .malformed .danglingObject
    else
      let c := bendDecode r m hroot
      if ¬ (realize c.toCandidate).Typed m then .malformed .illTyped
      else if bendCheck m c then .satisfies else .violates
  else .malformed .missingRoot

theorem bendSelectedVerify_true {n : Nat} (m : EffectiveCore n) (r : BendRawCandidate) :
    bendSelectedVerify true m r = bendVerify m r := by
  unfold bendSelectedVerify bendVerify
  simp only [Bool.true_and, decide_eq_true_eq]

-- [proof->req~clafer-finite-checker~1]
/-- Exact protocol agreement between `bendVerify` and canonical
`Verification.verify`. -/
theorem bendVerify_eq_verify {n : Nat} (m : EffectiveCore n) (r : BendRawCandidate) :
    (bendVerify m r).toResult = verify m r.toRawCandidate := by
  unfold bendVerify verify
  by_cases ho : r.objects.Nodup
  · have ho' : r.toRawCandidate.objects.Nodup := ho
    rw [ite_eq_right (not_not.mpr ho), ite_eq_right (not_not.mpr ho')]
    by_cases hroot : r.root ∈ r.objects
    · have hroot' : r.toRawCandidate.root ∈ r.toRawCandidate.objects := hroot
      rw [dite_eq_left hroot, dite_eq_right (not_not.mpr hroot')]
      by_cases hm : r.members.Nodup
      · have hm' : r.toRawCandidate.members.Nodup := hm
        rw [ite_eq_right (not_not.mpr hm), ite_eq_right (not_not.mpr hm')]
        by_cases hl : ¬ r.containment.Nodup ∨ ¬ r.references.Nodup
        · have hl' : ¬ r.toRawCandidate.containment.Nodup ∨ ¬ r.toRawCandidate.references.Nodup := hl
          rw [ite_eq_left hl, ite_eq_left hl']
          rfl
        · have hl' : ¬ (¬ r.toRawCandidate.containment.Nodup ∨ ¬ r.toRawCandidate.references.Nodup) := hl
          rw [ite_eq_right hl, ite_eq_right hl']
          by_cases hc : (∃ row ∈ r.members, ¬ ∃ d, m.id d = row.1) ∨
              (∃ row ∈ r.containment ++ r.references, ¬ ∃ d, m.id d = row.1)
          · have hc' : (∃ row ∈ r.toRawCandidate.members, ¬ ∃ d, m.id d = row.1) ∨
                (∃ row ∈ r.toRawCandidate.containment ++ r.toRawCandidate.references,
                  ¬ ∃ d, m.id d = row.1) := hc
            rw [ite_eq_left hc, ite_eq_left hc']
            rfl
          · have hc' : ¬ ((∃ row ∈ r.toRawCandidate.members, ¬ ∃ d, m.id d = row.1) ∨
                (∃ row ∈ r.toRawCandidate.containment ++ r.toRawCandidate.references,
                  ¬ ∃ d, m.id d = row.1)) := hc
            rw [ite_eq_right hc, ite_eq_right hc']
            by_cases he : (∃ row ∈ r.members, row.2 ∉ r.objects) ∨
                (∃ row ∈ r.containment ++ r.references,
                  row.2.1 ∉ r.objects ∨ row.2.2 ∉ r.objects)
            · have he' : (∃ row ∈ r.toRawCandidate.members, row.2 ∉ r.toRawCandidate.objects) ∨
                  (∃ row ∈ r.toRawCandidate.containment ++ r.toRawCandidate.references,
                    row.2.1 ∉ r.toRawCandidate.objects ∨ row.2.2 ∉ r.toRawCandidate.objects) := he
              rw [ite_eq_left he, ite_eq_left he']
              rfl
            · have he' : ¬ ((∃ row ∈ r.toRawCandidate.members, row.2 ∉ r.toRawCandidate.objects) ∨
                  (∃ row ∈ r.toRawCandidate.containment ++ r.toRawCandidate.references,
                    row.2.1 ∉ r.toRawCandidate.objects ∨ row.2.2 ∉ r.toRawCandidate.objects)) := he
              rw [ite_eq_right he, ite_eq_right he']
              by_cases ht : (realize (bendDecode r m hroot).toCandidate).Typed m
              · have ht' : (realize (r.toRawCandidate.decode m
                    (Classical.not_not.mp (not_not.mpr hroot')))).Typed m := ht
                change (if ¬ (realize (bendDecode r m hroot).toCandidate).Typed m then
                    BendResult.malformed .illTyped
                  else if bendCheck m (bendDecode r m hroot) then .satisfies else .violates).toResult =
                  if ¬ (realize (r.toRawCandidate.decode m
                      (Classical.not_not.mp (not_not.mpr hroot')))).Typed m then
                    Result.malformed .illTyped
                  else if check m (r.toRawCandidate.decode m
                      (Classical.not_not.mp (not_not.mpr hroot'))) then .satisfies else .violates
                rw [ite_eq_right (not_not.mpr ht), ite_eq_right (not_not.mpr ht'),
                  bendCheck_eq_check]
                have hdec : (bendDecode r m hroot).toCandidate =
                    r.toRawCandidate.decode m (Classical.not_not.mp (not_not.mpr hroot')) := rfl
                rw [hdec]
                cases check m (r.toRawCandidate.decode m
                    (Classical.not_not.mp (not_not.mpr hroot'))) <;> rfl
              · have ht' : ¬ (realize (r.toRawCandidate.decode m
                    (Classical.not_not.mp (not_not.mpr hroot')))).Typed m := ht
                change (if ¬ (realize (bendDecode r m hroot).toCandidate).Typed m then
                    BendResult.malformed .illTyped
                  else if bendCheck m (bendDecode r m hroot) then .satisfies else .violates).toResult =
                  if ¬ (realize (r.toRawCandidate.decode m
                      (Classical.not_not.mp (not_not.mpr hroot')))).Typed m then
                    Result.malformed .illTyped
                  else if check m (r.toRawCandidate.decode m
                      (Classical.not_not.mp (not_not.mpr hroot'))) then .satisfies else .violates
                rw [ite_eq_left ht, ite_eq_left ht']
                rfl
      · have hm' : ¬ r.toRawCandidate.members.Nodup := hm
        rw [ite_eq_left hm, ite_eq_left hm']
        rfl
    · have hroot' : r.toRawCandidate.root ∉ r.toRawCandidate.objects := hroot
      rw [dite_eq_right hroot, dite_eq_left hroot']
      rfl
  · have ho' : ¬ r.toRawCandidate.objects.Nodup := ho
    rw [ite_eq_left ho, ite_eq_left ho']
    rfl

theorem bendDuplicate_objects_rejected {n : Nat} (m : EffectiveCore n)
    (r : BendRawCandidate) (h : ¬ r.objects.Nodup) :
    bendVerify m r = .malformed .duplicateObject := by
  simp [bendVerify, h]

theorem bendMissing_root_rejected {n : Nat} (m : EffectiveCore n)
    (r : BendRawCandidate) (hn : r.objects.Nodup) (hr : r.root ∉ r.objects) :
    bendVerify m r = .malformed .missingRoot := by
  simp [bendVerify, hn, hr]

theorem bendIllTyped_rejected {n : Nat} (m : EffectiveCore n) (r : BendRawCandidate)
    (h : BendTablesValid m r) (typed : ¬ (realize (bendDecode r m h.root).toCandidate).Typed m) :
    bendVerify m r = .malformed .illTyped := by
  apply BendResult.resultEquiv.injective
  change (bendVerify m r).toResult = Result.malformed .illTyped
  rw [bendVerify_eq_verify]
  exact illTyped_rejected m ((bendTablesValid_iff m r).mp h) typed

-- [proof->req~clafer-finite-checker~1]
/-- Soundness and completeness of `bendVerify` on well-formed, supported cores
with valid, well-typed raw candidate tables. -/
theorem bendVerify_correct {n : Nat} (m : EffectiveCore n) (r : BendRawCandidate)
    (wf : m.WellFormed) (support : m.Supported)
    (h : BendTablesValid m r)
    (typed : (realize (bendDecode r m h.root).toCandidate).Typed m) :
    bendVerify m r = .satisfies ↔
      StructuralSatisfies m (realize (bendDecode r m h.root).toCandidate) := by
  rw [← BendResult.toResult_eq_iff, bendVerify_eq_verify]
  exact verify_correct m wf support ((bendTablesValid_iff m r).mp h) typed

-- [proof->req~clafer-finite-checker~1]
/-- Violation characterization of `bendVerify` on well-formed, supported cores
with valid, well-typed raw candidate tables. -/
theorem bendVerify_violation {n : Nat} (m : EffectiveCore n) (r : BendRawCandidate)
    (wf : m.WellFormed) (support : m.Supported)
    (h : BendTablesValid m r)
    (typed : (realize (bendDecode r m h.root).toCandidate).Typed m) :
    bendVerify m r = .violates ↔
      ¬ StructuralSatisfies m (realize (bendDecode r m h.root).toCandidate) := by
  rw [← BendResult.toResult_eq_iff, bendVerify_eq_verify]
  exact verify_violation m wf support ((bendTablesValid_iff m r).mp h) typed

-- [proof->req~clafer-finite-checker~1]
/-- Every accepted `bendVerify` result satisfies all raw-table serialization
validity invariants. -/
theorem bendSuccess_tablesValid {n : Nat} (m : EffectiveCore n) (r : BendRawCandidate)
    (h : bendVerify m r = .satisfies) : BendTablesValid m r := by
  apply (bendTablesValid_iff m r).mpr
  apply success_tablesValid m
  rw [← bendVerify_eq_verify, h]
  rfl

-- [proof->req~clafer-finite-checker~1]
/-- Any violation of raw-table serialization validity prevents acceptance by
`bendVerify`. -/
theorem bendMalformed_tables_rejected {n : Nat} (m : EffectiveCore n)
    (r : BendRawCandidate) (h : ¬ BendTablesValid m r) :
    bendVerify m r ≠ .satisfies :=
  fun hs => h (bendSuccess_tablesValid m r hs)

/-! ## 3. Checked core admission and top-level runner -/

-- [impl->req~clafer-effective-core~1]
/-- Checked core well-formedness and acyclicity-rank obligations on a Bend
structural certificate. -/
def bendCoreChecks {n : Nat} (m : EffectiveCore n) (k : BendCoreCertificate n) : Prop :=
  Function.Injective m.id ∧
  (∀ d, m.family.origin d = .syntheticRoot ↔ d = m.family.root) ∧
  (m.family.parent m.family.root = none ∧ m.family.reference m.family.root = .basic ∧
    m.family.super m.family.root = none ∧ m.family.isAbstract m.family.root = false) ∧
  (∀ d p, m.family.parent d = some p → k.parentRank p < k.parentRank d) ∧
  (∀ d p, m.family.super d = some p → k.superRank p < k.superRank d) ∧
  (∀ d, ValidRange (m.family.multiplicity d) ∧ ValidRange (m.group d)) ∧
  (∀ d, m.family.parent d = none → d ≠ m.family.root → m.family.isAbstract d = true)

-- [impl->req~clafer-effective-core~1]
/-- Checked guarded-fragment support and subtype-closed unused-abstract
obligations on a Bend structural certificate. -/
def bendSupportChecks {n : Nat} (m : EffectiveCore n) (k : BendCoreCertificate n) : Prop :=
  (∀ d, m.family.origin d = .syntheticRoot ∨ m.family.origin d = .user) ∧
  (∀ d, m.family.isAbstract d = true →
    m.family.parent d = none ∧ m.family.reference d = .basic ∧
    (∀ c, m.family.parent c ≠ some d) ∧ m.group d = unrestricted ∧
    (m.family.multiplicity d = unrestricted ∨
      (m.family.multiplicity d = ⟨0, .finite 0⟩ ∧ k.unused d = true))) ∧
  (∀ d s, m.family.super d = some s →
    m.family.isAbstract s = true ∧ m.family.reference d = .basic) ∧
  (∀ d t, (m.family.reference d).target = some t → m.family.origin t = .user) ∧
  (∀ d, 0 < (m.group d).lower → ∃ c, m.family.parent c = some d) ∧
  (∀ d, k.unused d = true → m.family.isAbstract d = true) ∧
  (∀ d s, m.family.super d = some s → k.unused s = true → k.unused d = true)

instance {n : Nat} (m : EffectiveCore n) (k : BendCoreCertificate n) :
    Decidable (bendCoreChecks m k) := by
  unfold bendCoreChecks Function.Injective
  infer_instance

instance {n : Nat} (m : EffectiveCore n) (k : BendCoreCertificate n) :
    Decidable (bendSupportChecks m k) := by
  unfold bendSupportChecks
  infer_instance

-- [proof->req~clafer-effective-core~1]
/-- Exact equivalence between `bendCoreChecks` and canonical
`Verification.coreChecks`. -/
theorem bendCoreChecks_iff {n : Nat} (m : EffectiveCore n) (k : BendCoreCertificate n) :
    bendCoreChecks m k ↔ coreChecks m k.toCoreCertificate := Iff.rfl

-- [proof->req~clafer-effective-core~1]
/-- Exact equivalence between `bendSupportChecks` and canonical
`Verification.supportChecks`. -/
theorem bendSupportChecks_iff {n : Nat} (m : EffectiveCore n) (k : BendCoreCertificate n) :
    bendSupportChecks m k ↔ supportChecks m k.toCoreCertificate := Iff.rfl

-- [proof->req~clafer-effective-core~1]
/-- Checked core and support certificates imply canonical `EffectiveCore.WellFormed`. -/
theorem bendAdmitted_wellFormed {n : Nat} (m : EffectiveCore n)
    (k : BendCoreCertificate n)
    (hc : bendCoreChecks m k) (hs : bendSupportChecks m k) : m.WellFormed :=
  admitted_wellFormed m k.toCoreCertificate
    ((bendCoreChecks_iff m k).mp hc) ((bendSupportChecks_iff m k).mp hs)

-- [proof->req~clafer-effective-core~1]
/-- Checked support certificates imply canonical `EffectiveCore.Supported`. -/
theorem bendAdmitted_supported {n : Nat} (m : EffectiveCore n)
    (k : BendCoreCertificate n) (hs : bendSupportChecks m k) : m.Supported :=
  admitted_supported m k.toCoreCertificate ((bendSupportChecks_iff m k).mp hs)

-- [proof->req~clafer-effective-core~1]
/-- Admission completeness: every well-formed supported effective core admits a
checked `BendCoreCertificate n`. -/
theorem bendCertificate_exists {n : Nat} (m : EffectiveCore n)
    (wf : m.WellFormed) (support : m.Supported) :
    ∃ k : BendCoreCertificate n, bendCoreChecks m k ∧ bendSupportChecks m k := by
  obtain ⟨k, hc, hs⟩ := certificate_exists m wf support
  exact ⟨BendCoreCertificate.ofCoreCertificate k,
    (bendCoreChecks_iff m _).mpr hc, (bendSupportChecks_iff m _).mpr hs⟩

-- [impl->req~clafer-finite-checker~1]
/-- Deterministic top-level entrypoint checking core/rank certificates, then
guarded-fragment support/unused certificates, then raw candidate tables. -/
def bendRun {n : Nat} (m : EffectiveCore n) (k : BendCoreCertificate n)
    (r : BendRawCandidate) : BendRunResult :=
  if ¬ bendCoreChecks m k then .malformedCore
  else if ¬ bendSupportChecks m k then .unsupportedOrInvalidCertificate
  else .candidate (bendVerify m r)

-- [proof->req~clafer-finite-checker~1]
/-- Exact top-level entrypoint agreement between `bendRun` and canonical
`Verification.run`. -/
theorem bendRun_eq_run {n : Nat} (m : EffectiveCore n) (k : BendCoreCertificate n)
    (r : BendRawCandidate) :
    (bendRun m k r).toRunResult = run m k.toCoreCertificate r.toRawCandidate := by
  unfold bendRun run
  by_cases hc : bendCoreChecks m k
  · have hc' : coreChecks m k.toCoreCertificate := (bendCoreChecks_iff m k).mp hc
    rw [ite_eq_right (not_not.mpr hc), ite_eq_right (not_not.mpr hc')]
    by_cases hs : bendSupportChecks m k
    · have hs' : supportChecks m k.toCoreCertificate := (bendSupportChecks_iff m k).mp hs
      rw [ite_eq_right (not_not.mpr hs), ite_eq_right (not_not.mpr hs')]
      simp only [BendRunResult.toRunResult, bendVerify_eq_verify]
    · have hs' : ¬ supportChecks m k.toCoreCertificate := fun h => hs ((bendSupportChecks_iff m k).mpr h)
      rw [ite_eq_left hs, ite_eq_left hs']
      rfl
  · have hc' : ¬ coreChecks m k.toCoreCertificate := fun h => hc ((bendCoreChecks_iff m k).mpr h)
    rw [ite_eq_left hc, ite_eq_left hc']
    rfl

-- [proof->req~clafer-finite-checker~1]
/-- No unsupported core receives a candidate verdict from `bendRun`. -/
theorem bendUnsupported_rejected {n : Nat} (m : EffectiveCore n)
    (k : BendCoreCertificate n) (r : BendRawCandidate)
    (hc : bendCoreChecks m k) (hs : ¬ m.Supported) :
    bendRun m k r = .unsupportedOrInvalidCertificate := by
  apply BendRunResult.runResultEquiv.injective
  change (bendRun m k r).toRunResult = RunResult.unsupportedOrInvalidCertificate
  rw [bendRun_eq_run]
  exact unsupported_rejected m k.toCoreCertificate r.toRawCandidate
    ((bendCoreChecks_iff m k).mp hc) hs

-- [proof->req~clafer-finite-checker~1]
/-- End-to-end correctness of `bendRun` on checked certificates and valid,
well-typed raw candidate tables. -/
theorem bendRun_correct {n : Nat} (m : EffectiveCore n) (k : BendCoreCertificate n)
    (r : BendRawCandidate)
    (hc : bendCoreChecks m k) (hs : bendSupportChecks m k)
    (h : BendTablesValid m r)
    (typed : (realize (bendDecode r m h.root).toCandidate).Typed m) :
    bendRun m k r = .candidate .satisfies ↔
      StructuralSatisfies m (realize (bendDecode r m h.root).toCandidate) := by
  rw [← BendRunResult.toRunResult_eq_iff, bendRun_eq_run]
  exact run_correct m k.toCoreCertificate
    ((bendCoreChecks_iff m k).mp hc) ((bendSupportChecks_iff m k).mp hs)
    ((bendTablesValid_iff m r).mp h) typed

end Clafer.BendVerificationProtocol
