import Base
import ./Protocol.bend as Protocol
import ./Admission.bend as Admission
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture

# Executable 18-element observation vector mirroring
# Clafer.BendVerificationProtocolExamples.observations.
# Entries 0..16 target Protocol.verify, Admission.run, and core/support checks,
# while entry 17 targets Candidate.selected_verify so single-site mutation of
# Candidate.reject_duplicate_links preserves entries 0..16 while flipping
# entry 17 from 1n to 0n.

def b2n(+b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

def err_tag(e: Protocol.InputError) -> Nat:
  match e:
    case Protocol.DuplicateObject{}: 0n
    case Protocol.MissingRoot{}: 1n
    case Protocol.DuplicateMembership{}: 2n
    case Protocol.DuplicateLink{}: 3n
    case Protocol.UnknownClass{}: 4n
    case Protocol.DanglingObject{}: 5n
    case Protocol.IllTyped{}: 6n

def verify_eq(a: Protocol.VerifyResult, b: Protocol.VerifyResult) -> Bool:
  match a b:
    case Protocol.Malformed{ea} Protocol.Malformed{eb}: Nat.is_eq(err_tag(ea),err_tag(eb))
    case Protocol.Malformed{ea} Protocol.Satisfies{}: False{}
    case Protocol.Malformed{ea} Protocol.Violates{}: False{}
    case Protocol.Satisfies{} Protocol.Malformed{eb}: False{}
    case Protocol.Satisfies{} Protocol.Satisfies{}: True{}
    case Protocol.Satisfies{} Protocol.Violates{}: False{}
    case Protocol.Violates{} Protocol.Malformed{eb}: False{}
    case Protocol.Violates{} Protocol.Satisfies{}: False{}
    case Protocol.Violates{} Protocol.Violates{}: True{}

def run_eq(a: Admission.RunResult, b: Admission.RunResult) -> Bool:
  match a b:
    case Admission.MalformedCore{} Admission.MalformedCore{}: True{}
    case Admission.MalformedCore{} Admission.UnsupportedOrInvalidCertificate{}: False{}
    case Admission.MalformedCore{} Admission.CandidateResult{rb}: False{}
    case Admission.UnsupportedOrInvalidCertificate{} Admission.MalformedCore{}: False{}
    case Admission.UnsupportedOrInvalidCertificate{} Admission.UnsupportedOrInvalidCertificate{}: True{}
    case Admission.UnsupportedOrInvalidCertificate{} Admission.CandidateResult{rb}: False{}
    case Admission.CandidateResult{ra} Admission.MalformedCore{}: False{}
    case Admission.CandidateResult{ra} Admission.UnsupportedOrInvalidCertificate{}: False{}
    case Admission.CandidateResult{ra} Admission.CandidateResult{rb}: verify_eq(ra,rb)

def obs_00() -> Nat:
  b2n(run_eq(
    Admission.run(3n,Fixture.refs_bag(),Fixture.ref_certificate(),Fixture.raw_bag()),
    Admission.CandidateResult{Protocol.Satisfies{}}))

def obs_01() -> Nat:
  b2n(run_eq(
    Admission.run(3n,Fixture.refs_set(),Fixture.ref_certificate(),Fixture.raw_bag()),
    Admission.CandidateResult{Protocol.Violates{}}))

def obs_02() -> Nat:
  b2n(run_eq(
    Admission.run(3n,Fixture.refs_bag(),Fixture.ref_certificate(),Fixture.raw_overlap()),
    Admission.CandidateResult{Protocol.Violates{}}))

def obs_03() -> Nat:
  b2n(run_eq(
    Admission.run(5n,Fixture.separate_trees(),Fixture.tree_certificate(),Fixture.tree_overlap()),
    Admission.CandidateResult{Protocol.Violates{}}))

def obs_04() -> Nat:
  b2n(run_eq(
    Admission.run(5n,Fixture.separate_trees(),Fixture.tree_certificate(),Fixture.distinct_trees()),
    Admission.CandidateResult{Protocol.Satisfies{}}))

def obs_05() -> Nat:
  b2n(verify_eq(
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.dup_object()),
    Protocol.Malformed{Protocol.DuplicateObject{}}))

def obs_06() -> Nat:
  b2n(verify_eq(
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.missing_root()),
    Protocol.Malformed{Protocol.MissingRoot{}}))

def obs_07() -> Nat:
  b2n(verify_eq(
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.dup_member()),
    Protocol.Malformed{Protocol.DuplicateMembership{}}))

def obs_08() -> Nat:
  b2n(verify_eq(
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.dup_link()),
    Protocol.Malformed{Protocol.DuplicateLink{}}))

def obs_09() -> Nat:
  b2n(verify_eq(
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.unknown_class()),
    Protocol.Malformed{Protocol.UnknownClass{}}))

def obs_10() -> Nat:
  b2n(verify_eq(
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.dangling_obj()),
    Protocol.Malformed{Protocol.DanglingObject{}}))

def obs_11() -> Nat:
  b2n(verify_eq(
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.ill_typed_ref()),
    Protocol.Malformed{Protocol.IllTyped{}}))

def obs_12() -> Nat:
  b2n(verify_eq(
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.empty_refs()),
    Protocol.Violates{}))

def obs_13() -> Nat:
  b2n(run_eq(
    Admission.run(3n,Fixture.refs_bag(),Fixture.bad_rank_cert(),Fixture.raw_bag()),
    Admission.MalformedCore{}))

def obs_14() -> Nat:
  b2n(run_eq(
    Admission.run(2n,Fixture.unsupported_core(),Fixture.dummy_cert(),Fixture.raw_bag()),
    Admission.UnsupportedOrInvalidCertificate{}))

def obs_15() -> Nat:
  b2n(Bool.and(
    Admission.core_checks_bool(3n,Fixture.unused_chain(),Fixture.unused_certificate()),
    Admission.support_checks_bool(3n,Fixture.unused_chain(),Fixture.unused_certificate())))

def obs_16() -> Nat:
  b2n(verify_eq(
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.dup_link()),
    Protocol.Satisfies{}))

def obs_17() -> Nat:
  b2n(verify_eq(
    Candidate.selected_verify(3n,Fixture.refs_bag(),Fixture.dup_link()),
    Protocol.Malformed{Protocol.DuplicateLink{}}))

# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [itest->req~clafer-effective-core~1]
def main() -> List<&2,Nat>:
  [obs_00(),obs_01(),obs_02(),obs_03(),obs_04(),obs_05(),obs_06(),obs_07(),
   obs_08(),obs_09(),obs_10(),obs_11(),obs_12(),obs_13(),obs_14(),obs_15(),
   obs_16(),obs_17()]
