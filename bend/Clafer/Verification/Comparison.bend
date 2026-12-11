import Base
import ../../Common/Logic.bend as Logic
import ../../Common/Nat.bend as NatLib
import ./Finite.bend as Finite
import ./Protocol.bend as Protocol
import ./Import.bend as Import
import ./Examples.bend as Examples
import ./Candidate.bend as Candidate

# Executable 25-element observation vector matching tests/bend_clafer_verification_comparison.lean.
# Expected: [1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 5, 8, 1, 0, 0]
# Mutated:  [1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 2, 5, 8, 1, 0, 0]

# ---------------------------------------------------------------------------
# Local comparison helpers (Data-first equality on Protocol outputs)
# ---------------------------------------------------------------------------

def run_code(+r: Protocol.RunResult) -> Nat:
  match r:
    case Protocol.RUnsupportedCore{}: 9n
    case Protocol.RCandidate{vr}: Protocol.verify_code(vr)

def verify_is_satisfies(+r: Protocol.VerifyResult) -> Bool:
  match r:
    case Protocol.VSatisfies{}: True{}
    case _: False{}

def list_nat_eq(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case a <> ta b <> tb: Bool.and(NatLib.nat_eq(a, b), list_nat_eq(ta, tb))
    case _ _: False{}

def list_member_eq(+xs: List<&2, Protocol.MemberRow>, +ys: List<&2, Protocol.MemberRow>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case a <> ta b <> tb: Bool.and(Protocol.member_row_eq(a, b), list_member_eq(ta, tb))
    case _ _: False{}

def list_link_eq(+xs: List<&2, Protocol.LinkRow>, +ys: List<&2, Protocol.LinkRow>) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case a <> ta b <> tb: Bool.and(Protocol.link_row_eq(a, b), list_link_eq(ta, tb))
    case _ _: False{}

def raw_candidate_eq(+a: Protocol.RawCandidate, +b: Protocol.RawCandidate) -> Bool:
  match a b:
    case Protocol.RawCandidate{oa, ra, ma, ca, fa} Protocol.RawCandidate{ob, rb, mb, cb, fb}:
      Bool.and(list_nat_eq(oa, ob),
        Bool.and(NatLib.nat_eq(ra, rb),
          Bool.and(list_member_eq(ma, mb),
            Bool.and(list_link_eq(ca, cb), list_link_eq(fa, fb)))))

def maybe_raw_eq(+a: Maybe<&2, Protocol.RawCandidate>, +b: Maybe<&2, Protocol.RawCandidate>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case Some{x} Some{y}: raw_candidate_eq(x, y)
    case _ _: False{}

# ---------------------------------------------------------------------------
# 25 observations (0-indexed)
# ---------------------------------------------------------------------------

# 0. bag_accepts: check (refs false) bag = true
def obs_00() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(3n, 4n, Examples.refs_bag(), Examples.cand_bag()))

# 1. set_rejects_repetition: check (refs true) bag = false
def obs_01() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(3n, 4n, Examples.refs_set(), Examples.cand_bag()))

# 2. optional_rejects_two / collapse_mutant_killed (routes through Candidate: flips 0n -> 1n)
def obs_02() -> Nat:
  Logic.bool_to_nat(Candidate.check_bag_optional())

# 3. group_three_accepts: check (refs false unrestricted (3..3)) bag = true
def obs_03() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(3n, 4n, Examples.refs_group_three(), Examples.cand_bag()))

# 4. group_two_rejects: check (refs false unrestricted (2..2)) bag = false
def obs_04() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(3n, 4n, Examples.refs_group_two(), Examples.cand_bag()))

# 5. missing_target_violates: check (refs false) missingTarget = false
def obs_05() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(3n, 4n, Examples.refs_bag(), Examples.cand_missing_target()))

# 6. unrelated_overlap_rejected: check (refs false (2..2) (2..2)) overlapping = false
def obs_06() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(3n, 3n, Examples.refs_overlap(), Examples.cand_overlapping()))

# 7. nested_accepts: check inheritance nested = true
def obs_07() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(6n, 4n, Examples.core_inheritance(), Examples.cand_nested()))

# 8. sibling_overlap_rejected: check inheritance siblingOverlap = false
def obs_08() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(6n, 4n, Examples.core_inheritance(), Examples.cand_sibling_overlap()))

# 9. nested_overlap_rejected: check inheritance nestedOverlap = false
def obs_09() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(6n, 3n, Examples.core_inheritance(), Examples.cand_nested_overlap()))

# 10. uncovered_abstract_rejected: check inheritance uncovered = false
def obs_10() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(6n, 4n, Examples.core_inheritance(), Examples.cand_uncovered()))

# 11. reference_cycle_accepts: check cyclic cycle = true
def obs_11() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(3n, 3n, Examples.core_cyclic(), Examples.cand_cycle()))

# 12. set_shared_target_accepts: check twoParents sharedTarget = true
def obs_12() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(3n, 5n, Examples.core_two_parents(), Examples.cand_shared_target()))

# 13. multiple_parents_rejected: check twoParents multipleParents = false
def obs_13() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(3n, 5n, Examples.core_two_parents(), Examples.cand_multiple_parents()))

# 14. multiple_targets_rejected: check twoParents multipleTargets = false
def obs_14() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(3n, 5n, Examples.core_two_parents(), Examples.cand_multiple_targets()))

# 15. unused_chain_satisfies: admitted unusedChain and check unusedChain onlyRoot = true
def obs_15() -> Nat:
  Logic.bool_to_nat(
    Bool.and(
      Protocol.core_checks_bool(3n, Examples.core_unused_chain(), Examples.unused_certificate()),
      Finite.check_candidate_bool(3n, 1n, Examples.core_unused_chain(), Examples.cand_only_root())))

# 16. missing_child_group_rejected: check inheritance missingChild = false
def obs_16() -> Nat:
  Logic.bool_to_nat(Finite.check_candidate_bool(6n, 3n, Examples.core_inheritance(), Examples.cand_missing_child()))

# 17. protocol_accepts: run (refs false) refCertificate rawBag = RCandidate VSatisfies (1)
def obs_17() -> Nat:
  run_code(Protocol.run_raw(3n, Examples.refs_bag(), Examples.ref_certificate(), Examples.raw_bag()))

# 18. protocol_set_violates: run (refs true) refCertificate rawBag = RCandidate VViolates (0)
def obs_18() -> Nat:
  run_code(Protocol.run_raw(3n, Examples.refs_set(), Examples.ref_certificate(), Examples.raw_bag()))

# 19. duplicate_identity: verify_raw (refs false) raw_dup_obj = VMalformed EDuplicateObject (2)
def obs_19() -> Nat:
  Protocol.verify_code(Protocol.verify_raw(3n, Examples.refs_bag(), Examples.raw_dup_obj()))

# 20. missing_root: verify_raw (refs false) raw_missing_root = VMalformed EMissingRoot (5)
def obs_20() -> Nat:
  Protocol.verify_code(Protocol.verify_raw(3n, Examples.refs_bag(), Examples.raw_missing_root()))

# 21. ill_typed_endpoint: verify_raw (refs false) raw_ill_typed = VMalformed EIllTyped (8)
def obs_21() -> Nat:
  Protocol.verify_code(Protocol.verify_raw(3n, Examples.refs_bag(), Examples.raw_ill_typed()))

# 22. Import repeated "bag" accepted, satisfies repeatedCandidate, and UID translation is exact
def obs_22() -> Nat:
  +inp: Import.ImportInput = Examples.import_repeated("bag")
  Logic.bool_to_nat(
    Bool.and(
      Import.import_accepted_bool(inp),
      Bool.and(
        verify_is_satisfies(
          Protocol.verify_raw(Import.input_len(inp), Import.normalize_input(inp),
            Examples.import_repeated_candidate())),
        maybe_raw_eq(
          Import.translate_uid_candidate(inp, Examples.import_uid_candidate()),
          Some{Examples.import_repeated_candidate()}))))

# 23. Import repeated "set" violates repeatedCandidate (0)
def obs_23() -> Nat:
  +inp: Import.ImportInput = Examples.import_repeated("set")
  Protocol.verify_code(
    Protocol.verify_raw(Import.input_len(inp), Import.normalize_input(inp),
      Examples.import_repeated_candidate()))

# 24. Import malformed rejections (duplicate_uid, dangling_target, illegal_sentinel, wrong_mode)
def obs_24() -> Nat:
  Logic.bool_to_nat(
    Bool.or(Import.binding_checks_bool(Examples.import_dup_uid_input()),
      Bool.or(Import.binding_checks_bool(Examples.import_dangling_target_input()),
        Bool.or(Import.binding_checks_bool(Examples.import_illegal_sentinel_input()),
          Import.binding_checks_bool(Examples.import_wrong_mode_input())))))

# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
# [itest->req~clafer-effective-core~1]
# [utest->req~clafer-resolved-import~1]
def main() -> List<&2, Nat>:
  [obs_00(), obs_01(), obs_02(), obs_03(), obs_04(),
   obs_05(), obs_06(), obs_07(), obs_08(), obs_09(),
   obs_10(), obs_11(), obs_12(), obs_13(), obs_14(),
   obs_15(), obs_16(), obs_17(), obs_18(), obs_19(),
   obs_20(), obs_21(), obs_22(), obs_23(), obs_24()]
