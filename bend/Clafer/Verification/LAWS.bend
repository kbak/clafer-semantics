import Base
import ../../Common/Logic.bend as Logic
import ../../Common/Nat.bend as NatLib
import ../../Common/Fin.bend as FinLib
import ../../Common/List.bend as ListLib
import ../Core/MCS.bend as MCS
import ./Semantics.bend as Semantics
import ./Finite.bend as Finite
import ./Protocol.bend as Protocol
import ./Import.bend as Import
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# V2-05 Clafer/Verification semantic laws (20 laws matching bend/check.py::CLAFER_VERIFICATION_SPEC.laws).

# [proof->req~clafer-structural-satisfaction~1]
law structural_valid_sound:
  for +n: Nat
  for +nu: Nat
  for +core: MCS.EffectiveCore<n>
  for +cand: Semantics.FinCandidate<n, nu>
  for +h: {Semantics.structural_valid_bool(n, nu, core, cand) == True{} : Bool}
  Semantics.StructuralValid<n, nu, core, cand>

# [proof->req~clafer-structural-satisfaction~1]
law structural_valid_complete:
  for +n: Nat
  for +nu: Nat
  for +core: MCS.EffectiveCore<n>
  for +cand: Semantics.FinCandidate<n, nu>
  for v: Semantics.StructuralValid<n, nu, core, cand>
  {Semantics.structural_valid_bool(n, nu, core, cand) == True{} : Bool}

# [proof->req~clafer-finite-checker~1]
law check_sound:
  for +n: Nat
  for +nu: Nat
  for +core: MCS.EffectiveCore<n>
  for +cand: Semantics.FinCandidate<n, nu>
  for +h: {Finite.check_candidate_bool(n, nu, core, cand) == True{} : Bool}
  Semantics.StructuralValid<n, nu, core, cand>

# [proof->req~clafer-finite-checker~1]
law check_complete:
  for +n: Nat
  for +nu: Nat
  for +core: MCS.EffectiveCore<n>
  for +cand: Semantics.FinCandidate<n, nu>
  for v: Semantics.StructuralValid<n, nu, core, cand>
  {Finite.check_candidate_bool(n, nu, core, cand) == True{} : Bool}

# [proof->req~clafer-finite-checker~1]
law failed_predicates_empty_iff:
  for +n: Nat
  for +nu: Nat
  for +core: MCS.EffectiveCore<n>
  for +cand: Semantics.FinCandidate<n, nu>
  {Finite.is_nil_preds(Finite.failed_predicates(n, nu, core, cand)) ==
   Finite.check_candidate_bool(n, nu, core, cand) : Bool}

# [proof->req~clafer-structural-satisfaction~1]
law rename_preserves_check:
  for +n: Nat
  for +nu: Nat
  for +core: MCS.EffectiveCore<n>
  for +bij: Finite.Bij<nu>
  for +cand: Semantics.FinCandidate<n, nu>
  for +hbij: {Finite.is_bij_bool(nu, bij) == True{} : Bool}
  {Finite.check_candidate_bool(n, nu, core, Finite.rename_candidate(n, nu, bij, cand)) ==
   Finite.check_candidate_bool(n, nu, core, cand) : Bool}

# [proof->req~clafer-finite-checker~1]
law duplicate_objects_rejected:
  for +n: Nat
  for +core: MCS.EffectiveCore<n>
  for +raw: Protocol.RawCandidate
  for h: {ListLib.nodup_nat(Protocol.raw_objects(raw)) == False{} : Bool}
  {Protocol.verify_raw(n, core, raw) == Protocol.VMalformed{Protocol.EDuplicateObject{}} :
   Protocol.VerifyResult}

# [proof->req~clafer-finite-checker~1]
law missing_root_rejected:
  for +n: Nat
  for +core: MCS.EffectiveCore<n>
  for +raw: Protocol.RawCandidate
  for hnodup: {ListLib.nodup_nat(Protocol.raw_objects(raw)) == True{} : Bool}
  for hroot: {ListLib.mem_nat(Protocol.raw_root(raw), Protocol.raw_objects(raw)) == False{} : Bool}
  {Protocol.verify_raw(n, core, raw) == Protocol.VMalformed{Protocol.EMissingRoot{}} :
   Protocol.VerifyResult}

# [proof->req~clafer-finite-checker~1]
law ill_typed_rejected:
  for +n: Nat
  for +core: MCS.EffectiveCore<n>
  for +raw: Protocol.RawCandidate
  for +cand: Semantics.FinCandidate<n, List.length(&2, Nat, Protocol.raw_objects(raw))>
  for +htab: {Protocol.tables_valid_bool(n, core, raw) == True{} : Bool}
  for +hdec: {Protocol.decode_raw(n, core, raw) == Some{cand} :
    Maybe<&2, Semantics.FinCandidate<n, List.length(&2, Nat, Protocol.raw_objects(raw))>>}
  for +htyp: {Semantics.typed_bool(n, List.length(&2, Nat, Protocol.raw_objects(raw)), core, cand) == False{} : Bool}
  {Protocol.verify_raw(n, core, raw) == Protocol.VMalformed{Protocol.EIllTyped{}} :
   Protocol.VerifyResult}

# [proof->req~clafer-finite-checker~1]
law success_tables_valid:
  for +n: Nat
  for +core: MCS.EffectiveCore<n>
  for +raw: Protocol.RawCandidate
  for h: {Protocol.verify_raw(n, core, raw) == Protocol.VSatisfies{} : Protocol.VerifyResult}
  {Protocol.tables_valid_bool(n, core, raw) == True{} : Bool}

# [proof->req~clafer-finite-checker~1]
law verify_correct_sound:
  for +n: Nat
  for +core: MCS.EffectiveCore<n>
  for +raw: Protocol.RawCandidate
  for +cand: Semantics.FinCandidate<n, List.length(&2, Nat, Protocol.raw_objects(raw))>
  for +hdec: {Protocol.decode_raw(n, core, raw) == Some{cand} :
    Maybe<&2, Semantics.FinCandidate<n, List.length(&2, Nat, Protocol.raw_objects(raw))>>}
  for +h: {Protocol.verify_raw(n, core, raw) == Protocol.VSatisfies{} : Protocol.VerifyResult}
  Semantics.StructuralValid<n, List.length(&2, Nat, Protocol.raw_objects(raw)), core, cand>

# [proof->req~clafer-finite-checker~1]
law verify_correct_complete:
  for +n: Nat
  for +core: MCS.EffectiveCore<n>
  for +raw: Protocol.RawCandidate
  for +cand: Semantics.FinCandidate<n, List.length(&2, Nat, Protocol.raw_objects(raw))>
  for +htab: {Protocol.tables_valid_bool(n, core, raw) == True{} : Bool}
  for +hdec: {Protocol.decode_raw(n, core, raw) == Some{cand} :
    Maybe<&2, Semantics.FinCandidate<n, List.length(&2, Nat, Protocol.raw_objects(raw))>>}
  for v: Semantics.StructuralValid<n, List.length(&2, Nat, Protocol.raw_objects(raw)), core, cand>
  {Protocol.verify_raw(n, core, raw) == Protocol.VSatisfies{} : Protocol.VerifyResult}

# [proof->req~clafer-effective-core~1]
law unused_propagates:
  for +n: Nat
  for +core: MCS.EffectiveCore<n>
  for +cert: Protocol.CoreCertificate<n>
  for +d: FinLib.At(n)
  for +s: FinLib.At(n)
  for +hc: {Protocol.core_checks_bool(n, core, cert) == True{} : Bool}
  for +hsup: {MCS.super_of(n, MCS.core_family(n, core), d) == Some{s} : Maybe<&2, FinLib.At(n)>}
  for +hu: {Protocol.unused_of(n, cert, s) == True{} : Bool}
  {Protocol.unused_of(n, cert, d) == True{} : Bool}

# [proof->req~clafer-effective-core~1]
law admitted_well_formed:
  for +n: Nat
  for +core: MCS.EffectiveCore<n>
  for +cert: Protocol.CoreCertificate<n>
  for +hc: {Protocol.core_checks_bool(n, core, cert) == True{} : Bool}
  {MCS.core_well_formed_bool(n, core) == True{} : Bool}

# [proof->req~clafer-effective-core~1]
law admitted_supported:
  for +n: Nat
  for +core: MCS.EffectiveCore<n>
  for +cert: Protocol.CoreCertificate<n>
  for +hc: {Protocol.core_checks_bool(n, core, cert) == True{} : Bool}
  {MCS.core_supported_bool(n, core) == True{} : Bool}

# [proof->req~clafer-finite-checker~1]
law run_correct_sound:
  for +n: Nat
  for +core: MCS.EffectiveCore<n>
  for +cert: Protocol.CoreCertificate<n>
  for +raw: Protocol.RawCandidate
  for +cand: Semantics.FinCandidate<n, List.length(&2, Nat, Protocol.raw_objects(raw))>
  for +hdec: {Protocol.decode_raw(n, core, raw) == Some{cand} :
    Maybe<&2, Semantics.FinCandidate<n, List.length(&2, Nat, Protocol.raw_objects(raw))>>}
  for +h: {Protocol.run_raw(n, core, cert, raw) == Protocol.RCandidate{Protocol.VSatisfies{}} : Protocol.RunResult}
  Logic.And(
    {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    Logic.And(
      {MCS.core_supported_bool(n, core) == True{} : Bool},
      Semantics.StructuralValid<n, List.length(&2, Nat, Protocol.raw_objects(raw)), core, cand>))

# [proof->req~clafer-finite-checker~1]
law run_correct_complete:
  for +n: Nat
  for +core: MCS.EffectiveCore<n>
  for +cert: Protocol.CoreCertificate<n>
  for +raw: Protocol.RawCandidate
  for +cand: Semantics.FinCandidate<n, List.length(&2, Nat, Protocol.raw_objects(raw))>
  for +hc: {Protocol.core_checks_bool(n, core, cert) == True{} : Bool}
  for +htab: {Protocol.tables_valid_bool(n, core, raw) == True{} : Bool}
  for +hdec: {Protocol.decode_raw(n, core, raw) == Some{cand} :
    Maybe<&2, Semantics.FinCandidate<n, List.length(&2, Nat, Protocol.raw_objects(raw))>>}
  for v: Semantics.StructuralValid<n, List.length(&2, Nat, Protocol.raw_objects(raw)), core, cand>
  {Protocol.run_raw(n, core, cert, raw) == Protocol.RCandidate{Protocol.VSatisfies{}} : Protocol.RunResult}

# [proof->req~clafer-resolved-import~1]
law range_data_injective:
  for +a: NatLib.Range
  for +b: NatLib.Range
  for h: {Import.range_data(a) == Import.range_data(b) : Import.BoundPair}
  {a == b : NatLib.Range}

# [proof->req~clafer-checker-witnesses~1]
# [utest->req~clafer-finite-checker~1]
# [utest->req~clafer-checker-witnesses~1]
law candidate_counts_reference_heads:
  {Candidate.check_bag_optional() == False{} : Bool}

# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [itest->req~clafer-effective-core~1]
# [utest->req~clafer-resolved-import~1]
law observations:
  {Comparison.main() ==
   [1n, 0n, 0n, 1n, 0n, 0n, 0n, 1n, 0n, 0n, 0n, 1n, 1n, 0n, 0n, 1n, 0n, 1n, 0n, 2n, 5n, 8n, 1n, 0n, 0n] :
   List<&2, Nat>}
