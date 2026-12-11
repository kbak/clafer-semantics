import Base
import ./Protocol.bend as Protocol
import ./Admission.bend as Admission
import ./Candidate.bend as Selected
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../verification_finite/Candidate.bend as FinCandidate
import ../verification_finite/Checker.bend as Checker
import ../structural_semantics/Core.bend as Core
import ../structural_semantics/Structural.bend as Structural
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §6.1–6.2 (Clafer.Verification.{Protocol, Admission, ProtocolProofs},
# Clafer.BendVerificationProtocol):
# 39 kernel-checked laws covering raw-table decoding fidelity, object-label
# bijection, tuple identity, malformed-input rejection, protocol soundness and
# completeness, checked core/support admission, certificate existence,
# unsupported-core rejection, end-to-end `run` soundness and completeness,
# 8 concrete protocol/admission witnesses, the single-site duplicate-link
# candidate exactness law, and exact 18-element executable observation agreement.

# ============================================================================
# Section 1: Raw-Table Decoding, Bijection & Protocol Laws (Laws 1–22)
# ============================================================================

# [proof->req~clafer-finite-checker~1]
law decode_root:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +hroot: {Protocol.mem_nat(Protocol.raw_root(r),Protocol.raw_objects(r)) == True{} : Bool}
  ({Protocol.list_nth_idx(Protocol.raw_objects(r),
      FinCandidate.cand_root(n,List.length(&2,Nat,Protocol.raw_objects(r)),Protocol.decode(n,m,r,hroot))) ==
    Protocol.raw_root(r) : Nat})

# [proof->req~clafer-finite-checker~1]
law decode_members_to:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +hroot: {Protocol.mem_nat(Protocol.raw_root(r),Protocol.raw_objects(r)) == True{} : Bool}
  for +d: Index.At(n)
  for +x: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for mem: Structural.InHead(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),Protocol.decode(n,m,r,hroot)),d,x)
  ({Protocol.mem_member(Protocol.MemberRow{Protocol.decl_nat(n,m,d),
      Protocol.list_nth_idx(Protocol.raw_objects(r),x)},Protocol.raw_members(r)) == True{} : Bool})

# [proof->req~clafer-finite-checker~1]
law decode_members_of:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +hroot: {Protocol.mem_nat(Protocol.raw_root(r),Protocol.raw_objects(r)) == True{} : Bool}
  for +d: Index.At(n)
  for +x: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for +hmem: {Protocol.mem_member(Protocol.MemberRow{Protocol.decl_nat(n,m,d),
      Protocol.list_nth_idx(Protocol.raw_objects(r),x)},Protocol.raw_members(r)) == True{} : Bool}
  (Structural.InHead(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),Protocol.decode(n,m,r,hroot)),d,x))

# [proof->req~clafer-finite-checker~1]
law decode_containment_to:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +hroot: {Protocol.mem_nat(Protocol.raw_root(r),Protocol.raw_objects(r)) == True{} : Bool}
  for +d: Index.At(n)
  for +p: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for +x: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for mem: Structural.InContains(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),Protocol.decode(n,m,r,hroot)),d,p,x)
  ({Protocol.mem_link(Protocol.LinkRow{Protocol.decl_nat(n,m,d),
      Protocol.list_nth_idx(Protocol.raw_objects(r),p),
      Protocol.list_nth_idx(Protocol.raw_objects(r),x)},Protocol.raw_containment(r)) == True{} : Bool})

# [proof->req~clafer-finite-checker~1]
law decode_containment_of:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +hroot: {Protocol.mem_nat(Protocol.raw_root(r),Protocol.raw_objects(r)) == True{} : Bool}
  for +d: Index.At(n)
  for +p: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for +x: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for +hmem: {Protocol.mem_link(Protocol.LinkRow{Protocol.decl_nat(n,m,d),
      Protocol.list_nth_idx(Protocol.raw_objects(r),p),
      Protocol.list_nth_idx(Protocol.raw_objects(r),x)},Protocol.raw_containment(r)) == True{} : Bool}
  (Structural.InContains(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),Protocol.decode(n,m,r,hroot)),d,p,x))

# [proof->req~clafer-finite-checker~1]
law decode_references_to:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +hroot: {Protocol.mem_nat(Protocol.raw_root(r),Protocol.raw_objects(r)) == True{} : Bool}
  for +d: Index.At(n)
  for +x: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for +t: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for mem: Structural.InDeref(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),Protocol.decode(n,m,r,hroot)),d,x,t)
  ({Protocol.mem_link(Protocol.LinkRow{Protocol.decl_nat(n,m,d),
      Protocol.list_nth_idx(Protocol.raw_objects(r),x),
      Protocol.list_nth_idx(Protocol.raw_objects(r),t)},Protocol.raw_references(r)) == True{} : Bool})

# [proof->req~clafer-finite-checker~1]
law decode_references_of:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +hroot: {Protocol.mem_nat(Protocol.raw_root(r),Protocol.raw_objects(r)) == True{} : Bool}
  for +d: Index.At(n)
  for +x: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for +t: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for +hmem: {Protocol.mem_link(Protocol.LinkRow{Protocol.decl_nat(n,m,d),
      Protocol.list_nth_idx(Protocol.raw_objects(r),x),
      Protocol.list_nth_idx(Protocol.raw_objects(r),t)},Protocol.raw_references(r)) == True{} : Bool}
  (Structural.InDeref(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),Protocol.decode(n,m,r,hroot)),d,x,t))

# [proof->req~clafer-finite-checker~1]
law object_labels_left:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +h: Protocol.TablesValid<n,m,r>
  for +i: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  ({Protocol.idx_of_nat(Protocol.raw_objects(r),Protocol.list_nth_idx(Protocol.raw_objects(r),i),
      Protocol.mem_nat_at_idx(Protocol.raw_objects(r),i)) == i :
    Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))})

# [proof->req~clafer-finite-checker~1]
law object_labels_right:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +h: Protocol.TablesValid<n,m,r>
  for +x: Nat
  for +hx: {Protocol.mem_nat(x,Protocol.raw_objects(r)) == True{} : Bool}
  ({Protocol.list_nth_idx(Protocol.raw_objects(r),
      Protocol.idx_of_nat(Protocol.raw_objects(r),x,hx)) == x : Nat})

# [proof->req~clafer-finite-checker~1]
law member_row_preserved:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +h: Protocol.TablesValid<n,m,r>
  for +row: Protocol.MemberRow
  for +hr: {Protocol.mem_member(row,Protocol.raw_members(r)) == True{} : Bool}
  (&d: Index.At(n) ->
    &x: Index.At(List.length(&2,Nat,Protocol.raw_objects(r))) ->
      ({Protocol.decl_nat(n,m,d) == Protocol.member_cls(row) : Nat} &
       ({Protocol.list_nth_idx(Protocol.raw_objects(r),x) == Protocol.member_obj(row) : Nat} &
        Structural.InHead(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),
          FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
            Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h))),d,x))))

# [proof->req~clafer-finite-checker~1]
law link_row_indices:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +h: Protocol.TablesValid<n,m,r>
  for +row: Protocol.LinkRow
  for +hr: {Protocol.mem_link(row,List.append(&2,Protocol.LinkRow,
    Protocol.raw_containment(r),Protocol.raw_references(r))) == True{} : Bool}
  (&d: Index.At(n) ->
    &x: Index.At(List.length(&2,Nat,Protocol.raw_objects(r))) ->
    &y: Index.At(List.length(&2,Nat,Protocol.raw_objects(r))) ->
      ({Protocol.decl_nat(n,m,d) == Protocol.link_cls(row) : Nat} &
       ({Protocol.list_nth_idx(Protocol.raw_objects(r),x) == Protocol.link_src(row) : Nat} &
        {Protocol.list_nth_idx(Protocol.raw_objects(r),y) == Protocol.link_dst(row) : Nat})))

# [proof->req~clafer-finite-checker~1]
law tuple_identity:
  for +n: Nat
  for +m: Core.Core<n>
  for +wf: Core.WellFormed<n,m>
  for +r: Protocol.RawCandidate
  for +h: Protocol.TablesValid<n,m,r>
  for +d: Index.At(n)
  for +e: Index.At(n)
  for +p: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for +x: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for +q: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for +y: Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))
  for +he: {Protocol.LinkRow{Protocol.decl_nat(n,m,d),Protocol.list_nth_idx(Protocol.raw_objects(r),p),
      Protocol.list_nth_idx(Protocol.raw_objects(r),x)} ==
    Protocol.LinkRow{Protocol.decl_nat(n,m,e),Protocol.list_nth_idx(Protocol.raw_objects(r),q),
      Protocol.list_nth_idx(Protocol.raw_objects(r),y)} : Protocol.LinkRow}
  ({d == e : Index.At(n)} &
   ({p == q : Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))} &
    {x == y : Index.At(List.length(&2,Nat,Protocol.raw_objects(r)))}))

# [proof->req~clafer-finite-checker~1]
law duplicate_objects_rejected:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +h: {Protocol.nodup_nat(Protocol.raw_objects(r)) == False{} : Bool}
  ({Protocol.verify(n,m,r) == Protocol.Malformed{Protocol.DuplicateObject{}} : Protocol.VerifyResult})

# [proof->req~clafer-finite-checker~1]
law missing_root_rejected:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +hn: {Protocol.nodup_nat(Protocol.raw_objects(r)) == True{} : Bool}
  for +hr: {Protocol.mem_nat(Protocol.raw_root(r),Protocol.raw_objects(r)) == False{} : Bool}
  ({Protocol.verify(n,m,r) == Protocol.Malformed{Protocol.MissingRoot{}} : Protocol.VerifyResult})

# [proof->req~clafer-finite-checker~1]
law ill_typed_rejected:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +h: Protocol.TablesValid<n,m,r>
  for ntyped: Structural.Typed(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h)))) -> Empty
  ({Protocol.verify(n,m,r) == Protocol.Malformed{Protocol.IllTyped{}} : Protocol.VerifyResult})

# [proof->req~clafer-finite-checker~1]
law verify_valid:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +h: Protocol.TablesValid<n,m,r>
  for typed: Structural.Typed(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h))))
  ({Protocol.verify(n,m,r) ==
    Protocol.verify_occ_branch(Checker.check_occ(n,List.length(&2,Nat,Protocol.raw_objects(r)),m,
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h)))) : Protocol.VerifyResult})

# [proof->req~clafer-finite-checker~1]
law verify_sound:
  for +n: Nat
  for +m: Core.Core<n>
  for +wf: Core.WellFormed<n,m>
  for +sup: Core.Supported<n,m>
  for +r: Protocol.RawCandidate
  for +h: Protocol.TablesValid<n,m,r>
  for typed: Structural.Typed(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h))))
  for +hver: {Protocol.verify(n,m,r) == Protocol.Satisfies{} : Protocol.VerifyResult}
  (Structural.StructuralSatisfies<n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h)))>)

# [proof->req~clafer-finite-checker~1]
law verify_complete:
  for +n: Nat
  for +m: Core.Core<n>
  for +wf: Core.WellFormed<n,m>
  for +sup: Core.Supported<n,m>
  for +r: Protocol.RawCandidate
  for +h: Protocol.TablesValid<n,m,r>
  for typed: Structural.Typed(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h))))
  for sat: Structural.StructuralSatisfies<n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h)))>
  ({Protocol.verify(n,m,r) == Protocol.Satisfies{} : Protocol.VerifyResult})

# [proof->req~clafer-finite-checker~1]
law verify_violation_sound:
  for +n: Nat
  for +m: Core.Core<n>
  for +wf: Core.WellFormed<n,m>
  for +sup: Core.Supported<n,m>
  for +r: Protocol.RawCandidate
  for +h: Protocol.TablesValid<n,m,r>
  for typed: Structural.Typed(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h))))
  for +hver: {Protocol.verify(n,m,r) == Protocol.Violates{} : Protocol.VerifyResult}
  for sat: Structural.StructuralSatisfies<n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h)))>
  (Empty)

# [proof->req~clafer-finite-checker~1]
law verify_violation_complete:
  for +n: Nat
  for +m: Core.Core<n>
  for +wf: Core.WellFormed<n,m>
  for +sup: Core.Supported<n,m>
  for +r: Protocol.RawCandidate
  for +h: Protocol.TablesValid<n,m,r>
  for typed: Structural.Typed(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h))))
  for nsat: Structural.StructuralSatisfies<n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h)))> -> Empty
  ({Protocol.verify(n,m,r) == Protocol.Violates{} : Protocol.VerifyResult})

# [proof->req~clafer-finite-checker~1]
law success_tables_valid:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for +h: {Protocol.verify(n,m,r) == Protocol.Satisfies{} : Protocol.VerifyResult}
  (Protocol.TablesValid<n,m,r>)

# [proof->req~clafer-finite-checker~1]
law malformed_tables_rejected:
  for +n: Nat
  for +m: Core.Core<n>
  for +r: Protocol.RawCandidate
  for nh: Protocol.TablesValid<n,m,r> -> Empty
  for +hs: {Protocol.verify(n,m,r) == Protocol.Satisfies{} : Protocol.VerifyResult}
  (Empty)

# ============================================================================
# Section 2: Checked Core Admission & End-to-End `run` Laws (Laws 23–29)
# ============================================================================

# [proof->req~clafer-effective-core~1]
law unused_propagates:
  for +n: Nat
  for +m: Core.Core<n>
  for +k: Admission.CoreCertificate<n>
  for +h: {Admission.support_checks_bool(n,m,k) == True{} : Bool}
  for +d: Index.At(n)
  for +s: Index.At(n)
  for +path: Core.SuperPlus<n,m,d,s>
  for +hs: {Admission.unused_at(n,k,s) == True{} : Bool}
  ({Admission.unused_at(n,k,d) == True{} : Bool})

# [proof->req~clafer-effective-core~1]
law admitted_supported:
  for +n: Nat
  for +m: Core.Core<n>
  for +k: Admission.CoreCertificate<n>
  for +h: {Admission.support_checks_bool(n,m,k) == True{} : Bool}
  (Core.Supported<n,m>)

# [proof->req~clafer-effective-core~1]
law admitted_well_formed:
  for +n: Nat
  for +m: Core.Core<n>
  for +k: Admission.CoreCertificate<n>
  for +hc: {Admission.core_checks_bool(n,m,k) == True{} : Bool}
  for +hs: {Admission.support_checks_bool(n,m,k) == True{} : Bool}
  (Core.WellFormed<n,m>)

# [proof->req~clafer-effective-core~1]
law certificate_exists:
  for +n: Nat
  for +m: Core.Core<n>
  for +wf: Core.WellFormed<n,m>
  for +sup: Core.Supported<n,m>
  (&k: Admission.CoreCertificate<n> ->
    ({Admission.core_checks_bool(n,m,k) == True{} : Bool} &
     {Admission.support_checks_bool(n,m,k) == True{} : Bool}))

# [proof->req~clafer-finite-checker~1]
law unsupported_rejected:
  for +n: Nat
  for +m: Core.Core<n>
  for +k: Admission.CoreCertificate<n>
  for +r: Protocol.RawCandidate
  for +hc: {Admission.core_checks_bool(n,m,k) == True{} : Bool}
  for nsup: Core.Supported<n,m> -> Empty
  ({Admission.run(n,m,k,r) == Admission.UnsupportedOrInvalidCertificate{} : Admission.RunResult})

# [proof->req~clafer-finite-checker~1]
law run_sound:
  for +n: Nat
  for +m: Core.Core<n>
  for +k: Admission.CoreCertificate<n>
  for +r: Protocol.RawCandidate
  for +hc: {Admission.core_checks_bool(n,m,k) == True{} : Bool}
  for +hs: {Admission.support_checks_bool(n,m,k) == True{} : Bool}
  for +h: Protocol.TablesValid<n,m,r>
  for typed: Structural.Typed(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h))))
  for +hrun: {Admission.run(n,m,k,r) == Admission.CandidateResult{Protocol.Satisfies{}} : Admission.RunResult}
  (Structural.StructuralSatisfies<n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h)))>)

# [proof->req~clafer-finite-checker~1]
law run_complete:
  for +n: Nat
  for +m: Core.Core<n>
  for +k: Admission.CoreCertificate<n>
  for +r: Protocol.RawCandidate
  for +hc: {Admission.core_checks_bool(n,m,k) == True{} : Bool}
  for +hs: {Admission.support_checks_bool(n,m,k) == True{} : Bool}
  for +h: Protocol.TablesValid<n,m,r>
  for typed: Structural.Typed(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h))))
  for sat: Structural.StructuralSatisfies<n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
    FinCandidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
      Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h)))>
  ({Admission.run(n,m,k,r) == Admission.CandidateResult{Protocol.Satisfies{}} : Admission.RunResult})

# ============================================================================
# Section 3: Eight Concrete Witnesses, Candidate Exactness & Observations (Laws 30–39)
# ============================================================================

# [proof->req~clafer-checker-witnesses~1]
# [proof->req~clafer-effective-core~1]
law fixture_refs_admitted:
  (Core.WellFormed<3n,Fixture.refs_bag()> & Core.Supported<3n,Fixture.refs_bag()>)

# [proof->req~clafer-checker-witnesses~1]
# [proof->req~clafer-effective-core~1]
law fixture_unused_chain_admitted:
  (Core.WellFormed<3n,Fixture.unused_chain()> & Core.Supported<3n,Fixture.unused_chain()>)

# [proof->req~clafer-checker-witnesses~1]
# [utest->req~clafer-checker-witnesses~1]
law fixture_protocol_accepts:
  ({Admission.run(3n,Fixture.refs_bag(),Fixture.ref_certificate(),Fixture.raw_bag()) ==
    Admission.CandidateResult{Protocol.Satisfies{}} : Admission.RunResult})

# [proof->req~clafer-checker-witnesses~1]
# [utest->req~clafer-checker-witnesses~1]
law fixture_protocol_set_violates:
  ({Admission.run(3n,Fixture.refs_set(),Fixture.ref_certificate(),Fixture.raw_bag()) ==
    Admission.CandidateResult{Protocol.Violates{}} : Admission.RunResult})

# [proof->req~clafer-checker-witnesses~1]
# [utest->req~clafer-checker-witnesses~1]
law fixture_overlap_protocol_violates:
  ({Admission.run(3n,Fixture.refs_bag(),Fixture.ref_certificate(),Fixture.raw_overlap()) ==
    Admission.CandidateResult{Protocol.Violates{}} : Admission.RunResult})

# [proof->req~clafer-checker-witnesses~1]
# [utest->req~clafer-checker-witnesses~1]
law fixture_separate_trees_overlap_violates:
  ({Admission.run(5n,Fixture.separate_trees(),Fixture.tree_certificate(),Fixture.tree_overlap()) ==
    Admission.CandidateResult{Protocol.Violates{}} : Admission.RunResult})

# [proof->req~clafer-checker-witnesses~1]
# [utest->req~clafer-checker-witnesses~1]
law fixture_separate_trees_distinct_satisfy:
  ({Admission.run(5n,Fixture.separate_trees(),Fixture.tree_certificate(),Fixture.distinct_trees()) ==
    Admission.CandidateResult{Protocol.Satisfies{}} : Admission.RunResult})

# [proof->req~clafer-checker-witnesses~1]
# [utest->req~clafer-checker-witnesses~1]
law fixture_malformed_and_core_rejections:
  ({Protocol.verify(3n,Fixture.refs_bag(),Fixture.dup_object()) == Protocol.Malformed{Protocol.DuplicateObject{}} : Protocol.VerifyResult} &
   ({Protocol.verify(3n,Fixture.refs_bag(),Fixture.missing_root()) == Protocol.Malformed{Protocol.MissingRoot{}} : Protocol.VerifyResult} &
    ({Protocol.verify(3n,Fixture.refs_bag(),Fixture.dup_member()) == Protocol.Malformed{Protocol.DuplicateMembership{}} : Protocol.VerifyResult} &
     ({Protocol.verify(3n,Fixture.refs_bag(),Fixture.dup_link()) == Protocol.Malformed{Protocol.DuplicateLink{}} : Protocol.VerifyResult} &
      ({Protocol.verify(3n,Fixture.refs_bag(),Fixture.unknown_class()) == Protocol.Malformed{Protocol.UnknownClass{}} : Protocol.VerifyResult} &
       ({Protocol.verify(3n,Fixture.refs_bag(),Fixture.dangling_obj()) == Protocol.Malformed{Protocol.DanglingObject{}} : Protocol.VerifyResult} &
        ({Protocol.verify(3n,Fixture.refs_bag(),Fixture.ill_typed_ref()) == Protocol.Malformed{Protocol.IllTyped{}} : Protocol.VerifyResult} &
         ({Protocol.verify(3n,Fixture.refs_bag(),Fixture.empty_refs()) == Protocol.Violates{} : Protocol.VerifyResult} &
          ({Admission.run(3n,Fixture.refs_bag(),Fixture.bad_rank_cert(),Fixture.raw_bag()) == Admission.MalformedCore{} : Admission.RunResult} &
           {Admission.run(2n,Fixture.unsupported_core(),Fixture.dummy_cert(),Fixture.raw_bag()) == Admission.UnsupportedOrInvalidCertificate{} : Admission.RunResult})))))))))

# [utest->req~clafer-finite-checker~1]
# [utest->req~clafer-checker-witnesses~1]
law candidate_selected_exact:
  ({Selected.selected_verify(3n,Fixture.refs_bag(),Fixture.dup_link()) ==
    Protocol.Malformed{Protocol.DuplicateLink{}} : Protocol.VerifyResult})

# [utest->req~clafer-finite-checker~1]
# [utest->req~clafer-checker-witnesses~1]
law observations:
  ({Comparison.main() ==
    [1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,1n,0n,1n] :
    List<&2,Nat>})
