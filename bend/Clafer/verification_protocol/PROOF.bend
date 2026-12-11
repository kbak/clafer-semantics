import Base
import ./LAWS.bend as Laws
import ./Protocol.bend as Protocol
import ./Admission.bend as Admission
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../compile_structure/Lookup.bend as Lookup

def Laws.decode_root(n, m, r, hroot):
  Protocol.decode_root(n, m, r, hroot)

def Laws.decode_members_to(n, m, r, hroot, d, x, mem):
  Protocol.decode_members_to(n, m, r, hroot, d, x, mem)

def Laws.decode_members_of(n, m, r, hroot, d, x, hmem):
  Protocol.decode_members_of(n, m, r, hroot, d, x, hmem)

def Laws.decode_containment_to(n, m, r, hroot, d, p, x, mem):
  Protocol.decode_containment_to(n, m, r, hroot, d, p, x, mem)

def Laws.decode_containment_of(n, m, r, hroot, d, p, x, hmem):
  Protocol.decode_containment_of(n, m, r, hroot, d, p, x, hmem)

def Laws.decode_references_to(n, m, r, hroot, d, x, t, mem):
  Protocol.decode_references_to(n, m, r, hroot, d, x, t, mem)

def Laws.decode_references_of(n, m, r, hroot, d, x, t, hmem):
  Protocol.decode_references_of(n, m, r, hroot, d, x, t, hmem)

def Laws.object_labels_left(n, m, r, h, i):
  Protocol.object_labels_left(n, m, r, h, i)

def Laws.object_labels_right(n, m, r, h, x, hx):
  Protocol.object_labels_right(n, m, r, h, x, hx)

def Laws.member_row_preserved(n, m, r, h, row, hr):
  Protocol.member_row_preserved(n, m, r, h, row, hr)

def Laws.link_row_indices(n, m, r, h, row, hr):
  Protocol.link_row_indices(n, m, r, h, row, hr)

def Laws.tuple_identity(n, m, wf, r, h, d, e, p, x, q, y, he):
  Protocol.tuple_identity(n, m, wf, r, h, d, e, p, x, q, y, he)

def Laws.duplicate_objects_rejected(n, m, r, h):
  Protocol.duplicate_objects_rejected(n, m, r, h)

def Laws.missing_root_rejected(n, m, r, hn, hr):
  Protocol.missing_root_rejected(n, m, r, hn, hr)

def Laws.ill_typed_rejected(n, m, r, h, ntyped):
  Protocol.ill_typed_rejected(n, m, r, h, ntyped)

def Laws.verify_valid(n, m, r, h, typed):
  Protocol.verify_valid(n, m, r, h, typed)

def Laws.verify_sound(n, m, wf, sup, r, h, typed, hver):
  Protocol.verify_sound(n, m, wf, sup, r, h, typed, hver)

def Laws.verify_complete(n, m, wf, sup, r, h, typed, sat):
  Protocol.verify_complete(n, m, wf, sup, r, h, typed, sat)

def Laws.verify_violation_sound(n, m, wf, sup, r, h, typed, hver, sat):
  Protocol.verify_violation_sound(n, m, wf, sup, r, h, typed, hver, sat)

def Laws.verify_violation_complete(n, m, wf, sup, r, h, typed, nsat):
  Protocol.verify_violation_complete(n, m, wf, sup, r, h, typed, nsat)

def Laws.success_tables_valid(n, m, r, h):
  Protocol.success_tables_valid(n, m, r, h)

def Laws.malformed_tables_rejected(n, m, r, nh, hs):
  Protocol.malformed_tables_rejected(n, m, r, nh, hs)

def Laws.unused_propagates(n, m, k, h, d, s, path, hs):
  Admission.unused_propagates(n, m, k, h, d, s, path, hs)

def Laws.admitted_supported(n, m, k, h):
  Admission.admitted_supported(n, m, k, h)

def Laws.admitted_well_formed(n, m, k, hc, hs):
  Admission.admitted_well_formed(n, m, k, hc, hs)

def Laws.certificate_exists(n, m, wf, sup):
  Admission.certificate_exists(n, m, wf, sup)

def Laws.unsupported_rejected(n, m, k, r, hc, nsup):
  Admission.unsupported_rejected(n, m, k, r, hc, nsup)

def Laws.run_sound(n, m, k, r, hc, hs, h, typed, hrun):
  Admission.run_sound(n, m, k, r, hc, hs, h, typed, hrun)

def Laws.run_complete(n, m, k, r, hc, hs, h, typed, sat):
  Admission.run_complete(n, m, k, r, hc, hs, h, typed, sat)

def Laws.fixture_refs_admitted():
  Fixture.fixture_refs_admitted()

def Laws.fixture_unused_chain_admitted():
  Fixture.fixture_unused_chain_admitted()

def Laws.fixture_protocol_accepts():
  Fixture.fixture_protocol_accepts()

def Laws.fixture_protocol_set_violates():
  Fixture.fixture_protocol_set_violates()

def Laws.fixture_overlap_protocol_violates():
  Fixture.fixture_overlap_protocol_violates()

def Laws.fixture_separate_trees_overlap_violates():
  Fixture.fixture_separate_trees_overlap_violates()

def Laws.fixture_separate_trees_distinct_satisfy():
  Fixture.fixture_separate_trees_distinct_satisfy()

def Laws.fixture_malformed_and_core_rejections():
  Fixture.fixture_malformed_and_core_rejections()

def Laws.candidate_selected_exact():
  {==}

def cons_eq(-x1: Nat, -x2: Nat, -xs1: List<&2,Nat>, -xs2: List<&2,Nat>,
    hx: {x1 == x2 : Nat}, hxs: {xs1 == xs2 : List<&2,Nat>}) ->
    {x1 <> xs1 == x2 <> xs2 : List<&2,Nat>}:
  %hx : {x1 <> xs1 == _ <> xs2 : List<&2,Nat>}
  %hxs : {x1 <> xs1 == x1 <> _ : List<&2,Nat>}
  {==}

def obs_00_eq() -> {Comparison.obs_00() == 1n : Nat}:
  Equal.cong(Admission.RunResult,Nat,
    r => Comparison.b2n(Comparison.run_eq(r,Admission.CandidateResult{Protocol.Satisfies{}})),
    Admission.run(3n,Fixture.refs_bag(),Fixture.ref_certificate(),Fixture.raw_bag()),
    Admission.CandidateResult{Protocol.Satisfies{}},
    Fixture.fixture_protocol_accepts())

def obs_01_eq() -> {Comparison.obs_01() == 1n : Nat}:
  Equal.cong(Admission.RunResult,Nat,
    r => Comparison.b2n(Comparison.run_eq(r,Admission.CandidateResult{Protocol.Violates{}})),
    Admission.run(3n,Fixture.refs_set(),Fixture.ref_certificate(),Fixture.raw_bag()),
    Admission.CandidateResult{Protocol.Violates{}},
    Fixture.fixture_protocol_set_violates())

def obs_02_eq() -> {Comparison.obs_02() == 1n : Nat}:
  Equal.cong(Admission.RunResult,Nat,
    r => Comparison.b2n(Comparison.run_eq(r,Admission.CandidateResult{Protocol.Violates{}})),
    Admission.run(3n,Fixture.refs_bag(),Fixture.ref_certificate(),Fixture.raw_overlap()),
    Admission.CandidateResult{Protocol.Violates{}},
    Fixture.fixture_overlap_protocol_violates())

def obs_03_eq() -> {Comparison.obs_03() == 1n : Nat}:
  Equal.cong(Admission.RunResult,Nat,
    r => Comparison.b2n(Comparison.run_eq(r,Admission.CandidateResult{Protocol.Violates{}})),
    Admission.run(5n,Fixture.separate_trees(),Fixture.tree_certificate(),Fixture.tree_overlap()),
    Admission.CandidateResult{Protocol.Violates{}},
    Fixture.fixture_separate_trees_overlap_violates())

def obs_04_eq() -> {Comparison.obs_04() == 1n : Nat}:
  Equal.cong(Admission.RunResult,Nat,
    r => Comparison.b2n(Comparison.run_eq(r,Admission.CandidateResult{Protocol.Satisfies{}})),
    Admission.run(5n,Fixture.separate_trees(),Fixture.tree_certificate(),Fixture.distinct_trees()),
    Admission.CandidateResult{Protocol.Satisfies{}},
    Fixture.fixture_separate_trees_distinct_satisfy())

def obs_05_eq() -> {Comparison.obs_05() == 1n : Nat}:
  Equal.cong(Protocol.VerifyResult,Nat,
    r => Comparison.b2n(Comparison.verify_eq(r,Protocol.Malformed{Protocol.DuplicateObject{}})),
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.dup_object()),
    Protocol.Malformed{Protocol.DuplicateObject{}},
    Fixture.dup_object_rejected())

def obs_06_eq() -> {Comparison.obs_06() == 1n : Nat}:
  Equal.cong(Protocol.VerifyResult,Nat,
    r => Comparison.b2n(Comparison.verify_eq(r,Protocol.Malformed{Protocol.MissingRoot{}})),
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.missing_root()),
    Protocol.Malformed{Protocol.MissingRoot{}},
    Fixture.missing_root_rejected())

def obs_07_eq() -> {Comparison.obs_07() == 1n : Nat}:
  Equal.cong(Protocol.VerifyResult,Nat,
    r => Comparison.b2n(Comparison.verify_eq(r,Protocol.Malformed{Protocol.DuplicateMembership{}})),
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.dup_member()),
    Protocol.Malformed{Protocol.DuplicateMembership{}},
    Fixture.dup_member_rejected())

def obs_08_eq() -> {Comparison.obs_08() == 1n : Nat}:
  Equal.cong(Protocol.VerifyResult,Nat,
    r => Comparison.b2n(Comparison.verify_eq(r,Protocol.Malformed{Protocol.DuplicateLink{}})),
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.dup_link()),
    Protocol.Malformed{Protocol.DuplicateLink{}},
    Fixture.dup_link_rejected())

def obs_09_eq() -> {Comparison.obs_09() == 1n : Nat}:
  Equal.cong(Protocol.VerifyResult,Nat,
    r => Comparison.b2n(Comparison.verify_eq(r,Protocol.Malformed{Protocol.UnknownClass{}})),
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.unknown_class()),
    Protocol.Malformed{Protocol.UnknownClass{}},
    Fixture.unknown_class_rejected())

def obs_10_eq() -> {Comparison.obs_10() == 1n : Nat}:
  Equal.cong(Protocol.VerifyResult,Nat,
    r => Comparison.b2n(Comparison.verify_eq(r,Protocol.Malformed{Protocol.DanglingObject{}})),
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.dangling_obj()),
    Protocol.Malformed{Protocol.DanglingObject{}},
    Fixture.dangling_obj_rejected())

def obs_11_eq() -> {Comparison.obs_11() == 1n : Nat}:
  Equal.cong(Protocol.VerifyResult,Nat,
    r => Comparison.b2n(Comparison.verify_eq(r,Protocol.Malformed{Protocol.IllTyped{}})),
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.ill_typed_ref()),
    Protocol.Malformed{Protocol.IllTyped{}},
    Fixture.ill_typed_ref_rejected())

def obs_12_eq() -> {Comparison.obs_12() == 1n : Nat}:
  Equal.cong(Protocol.VerifyResult,Nat,
    r => Comparison.b2n(Comparison.verify_eq(r,Protocol.Violates{})),
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.empty_refs()),
    Protocol.Violates{},
    Fixture.empty_refs_violates())

def obs_13_eq() -> {Comparison.obs_13() == 1n : Nat}:
  Equal.cong(Admission.RunResult,Nat,
    r => Comparison.b2n(Comparison.run_eq(r,Admission.MalformedCore{})),
    Admission.run(3n,Fixture.refs_bag(),Fixture.bad_rank_cert(),Fixture.raw_bag()),
    Admission.MalformedCore{},
    Fixture.bad_rank_cert_rejected())

def obs_14_eq() -> {Comparison.obs_14() == 1n : Nat}:
  Equal.cong(Admission.RunResult,Nat,
    r => Comparison.b2n(Comparison.run_eq(r,Admission.UnsupportedOrInvalidCertificate{})),
    Admission.run(2n,Fixture.unsupported_core(),Fixture.dummy_cert(),Fixture.raw_bag()),
    Admission.UnsupportedOrInvalidCertificate{},
    Fixture.unsupported_core_rejected())

def obs_15_eq() -> {Comparison.obs_15() == 1n : Nat}:
  Equal.cong(Bool,Nat,b => Comparison.b2n(b),
    Bool.and(
      Admission.core_checks_bool(3n,Fixture.unused_chain(),Fixture.unused_certificate()),
      Admission.support_checks_bool(3n,Fixture.unused_chain(),Fixture.unused_certificate())),
    True{},
    Lookup.and_join(
      Admission.core_checks_bool(3n,Fixture.unused_chain(),Fixture.unused_certificate()),
      Admission.support_checks_bool(3n,Fixture.unused_chain(),Fixture.unused_certificate()),
      Fixture.unused_chain_core_ok(),
      Fixture.unused_chain_support_ok()))

def obs_16_eq() -> {Comparison.obs_16() == 0n : Nat}:
  Equal.cong(Protocol.VerifyResult,Nat,
    r => Comparison.b2n(Comparison.verify_eq(r,Protocol.Satisfies{})),
    Protocol.verify(3n,Fixture.refs_bag(),Fixture.dup_link()),
    Protocol.Malformed{Protocol.DuplicateLink{}},
    Fixture.dup_link_rejected())

def obs_17_eq() -> {Comparison.obs_17() == 1n : Nat}:
  {==}

def Laws.observations():
  cons_eq(Comparison.obs_00(),1n,
    [Comparison.obs_01(),Comparison.obs_02(),Comparison.obs_03(),Comparison.obs_04(),Comparison.obs_05(),
     Comparison.obs_06(),Comparison.obs_07(),Comparison.obs_08(),Comparison.obs_09(),Comparison.obs_10(),
     Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),
     Comparison.obs_16(),Comparison.obs_17()],
    [1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,0n,1n],
    obs_00_eq(),
  cons_eq(Comparison.obs_01(),1n,
    [Comparison.obs_02(),Comparison.obs_03(),Comparison.obs_04(),Comparison.obs_05(),Comparison.obs_06(),
     Comparison.obs_07(),Comparison.obs_08(),Comparison.obs_09(),Comparison.obs_10(),Comparison.obs_11(),
     Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),
     Comparison.obs_17()],
    [1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,0n,1n],
    obs_01_eq(),
  cons_eq(Comparison.obs_02(),1n,
    [Comparison.obs_03(),Comparison.obs_04(),Comparison.obs_05(),Comparison.obs_06(),Comparison.obs_07(),
     Comparison.obs_08(),Comparison.obs_09(),Comparison.obs_10(),Comparison.obs_11(),Comparison.obs_12(),
     Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17()],
    [1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,0n,1n],
    obs_02_eq(),
  cons_eq(Comparison.obs_03(),1n,
    [Comparison.obs_04(),Comparison.obs_05(),Comparison.obs_06(),Comparison.obs_07(),Comparison.obs_08(),
     Comparison.obs_09(),Comparison.obs_10(),Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),
     Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17()],
    [1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,0n,1n],
    obs_03_eq(),
  cons_eq(Comparison.obs_04(),1n,
    [Comparison.obs_05(),Comparison.obs_06(),Comparison.obs_07(),Comparison.obs_08(),Comparison.obs_09(),
     Comparison.obs_10(),Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),
     Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17()],
    [1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,0n,1n],
    obs_04_eq(),
  cons_eq(Comparison.obs_05(),1n,
    [Comparison.obs_06(),Comparison.obs_07(),Comparison.obs_08(),Comparison.obs_09(),Comparison.obs_10(),
     Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),
     Comparison.obs_16(),Comparison.obs_17()],
    [1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,0n,1n],
    obs_05_eq(),
  cons_eq(Comparison.obs_06(),1n,
    [Comparison.obs_07(),Comparison.obs_08(),Comparison.obs_09(),Comparison.obs_10(),Comparison.obs_11(),
     Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),
     Comparison.obs_17()],
    [1n,1n,1n,1n,1n,1n,1n,1n,1n,0n,1n],
    obs_06_eq(),
  cons_eq(Comparison.obs_07(),1n,
    [Comparison.obs_08(),Comparison.obs_09(),Comparison.obs_10(),Comparison.obs_11(),Comparison.obs_12(),
     Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17()],
    [1n,1n,1n,1n,1n,1n,1n,1n,0n,1n],
    obs_07_eq(),
  cons_eq(Comparison.obs_08(),1n,
    [Comparison.obs_09(),Comparison.obs_10(),Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),
     Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17()],
    [1n,1n,1n,1n,1n,1n,1n,0n,1n],
    obs_08_eq(),
  cons_eq(Comparison.obs_09(),1n,
    [Comparison.obs_10(),Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),
     Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17()],
    [1n,1n,1n,1n,1n,1n,0n,1n],
    obs_09_eq(),
  cons_eq(Comparison.obs_10(),1n,
    [Comparison.obs_11(),Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),
     Comparison.obs_16(),Comparison.obs_17()],
    [1n,1n,1n,1n,1n,0n,1n],
    obs_10_eq(),
  cons_eq(Comparison.obs_11(),1n,
    [Comparison.obs_12(),Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),
     Comparison.obs_17()],
    [1n,1n,1n,1n,0n,1n],
    obs_11_eq(),
  cons_eq(Comparison.obs_12(),1n,
    [Comparison.obs_13(),Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17()],
    [1n,1n,1n,0n,1n],
    obs_12_eq(),
  cons_eq(Comparison.obs_13(),1n,
    [Comparison.obs_14(),Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17()],
    [1n,1n,0n,1n],
    obs_13_eq(),
  cons_eq(Comparison.obs_14(),1n,
    [Comparison.obs_15(),Comparison.obs_16(),Comparison.obs_17()],
    [1n,0n,1n],
    obs_14_eq(),
  cons_eq(Comparison.obs_15(),1n,
    [Comparison.obs_16(),Comparison.obs_17()],
    [0n,1n],
    obs_15_eq(),
  cons_eq(Comparison.obs_16(),0n,
    [Comparison.obs_17()],
    [1n],
    obs_16_eq(),
  cons_eq(Comparison.obs_17(),1n,[],[],obs_17_eq(),{==}))))))))))))))))))
