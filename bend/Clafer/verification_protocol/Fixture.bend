import Base
import ./Protocol.bend as Protocol
import ./Admission.bend as Admission
import ../structural_semantics/Core.bend as Core
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §6.1–6.2; Clafer.Verification.Examples &
# Clafer.BendVerificationProtocolExamples:
# Concrete effective cores, checked core certificates, raw-table candidate
# fixtures (positive, semantic-violation, all 7 malformed-input priorities,
# bad rank certificate, and unsupported core), and 8 kernel-checked witnesses.
# All proofs target Protocol.verify and Admission.run directly so mutating
# Candidate.reject_duplicate_links leaves this module kernel-verified.

# ============================================================================
# Section 1: Ranges, Indices, Vector Builders & Row Constructors
# ============================================================================

def unrestricted() -> Builtin.Range:
  Defaults.unrestricted()

def one() -> Builtin.Range:
  Defaults.one()

def range00() -> Builtin.Range:
  Builtin.Range{0n,Builtin.Finite{0n}}

def range23() -> Builtin.Range:
  Builtin.Range{2n,Builtin.Finite{3n}}

def gnum(+r: Builtin.Range) -> Syntax.GroupMultiplicity:
  Syntax.GroupMultiplicity{None{},Syntax.Numeric{r}}

def i2_0() -> Index.At(2n): Index.ZeroIndex{}

def i3_0() -> Index.At(3n): Index.ZeroIndex{}
def i3_1() -> Index.At(3n): Index.NextIndex{Index.ZeroIndex{}}

def i5_0() -> Index.At(5n): Index.ZeroIndex{}
def i5_1() -> Index.At(5n): Index.NextIndex{Index.ZeroIndex{}}
def i5_2() -> Index.At(5n): Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def vec2(-A: Data, +a: A, +b: A) -> Finite.Vec(A,2n):
  Finite.Cell{a,Finite.Cell{b,Unit{}}}

def vec3(-A: Data, +a: A, +b: A, +c: A) -> Finite.Vec(A,3n):
  Finite.Cell{a,Finite.Cell{b,Finite.Cell{c,Unit{}}}}

def vec5(-A: Data, +a: A, +b: A, +c: A, +d: A, +e: A) -> Finite.Vec(A,5n):
  Finite.Cell{a,Finite.Cell{b,Finite.Cell{c,Finite.Cell{d,Finite.Cell{e,Unit{}}}}}}

def ids2() -> Finite.Vec(Context.DeclId,2n):
  vec2(Context.DeclId,Context.DeclId{0n},Context.DeclId{1n})

def ids3() -> Finite.Vec(Context.DeclId,3n):
  vec3(Context.DeclId,Context.DeclId{0n},Context.DeclId{1n},Context.DeclId{2n})

def ids5() -> Finite.Vec(Context.DeclId,5n):
  vec5(Context.DeclId,Context.DeclId{0n},Context.DeclId{1n},Context.DeclId{2n},
    Context.DeclId{3n},Context.DeclId{4n})

def m_row(+c: Nat, +o: Nat) -> Protocol.MemberRow:
  Protocol.MemberRow{c,o}

def l_row(+c: Nat, +s: Nat, +d: Nat) -> Protocol.LinkRow:
  Protocol.LinkRow{c,s,d}

# ============================================================================
# Section 2: Concrete Effective Cores & Checked Certificates
# ============================================================================

def ref_for(+is_set: Bool) -> FamilyRef.Reference<Index.At(3n)>:
  match is_set:
    case True{}: FamilyRef.Set{i3_1()}
    case False{}: FamilyRef.Bag{i3_1()}

# [impl->req~clafer-checker-witnesses~1]
def refs(+is_set: Bool) -> Core.Core<3n>:
  Core.Core{
    i3_0(),
    vec3(Family.Row<Index.At(3n)>,
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.SyntheticRoot{},False{},
        Name.Name{"Sing",{==}},one(),gnum(unrestricted())},
      Family.Row{Some{i3_0()},FamilyRef.Basic{},None{},Syntax.User{},False{},
        Name.Name{"repeated-name",{==}},one(),gnum(unrestricted())},
      Family.Row{Some{i3_0()},ref_for(is_set),None{},Syntax.User{},False{},
        Name.Name{"repeated-name",{==}},range23(),gnum(unrestricted())}),
    ids3(),
    vec3(Builtin.Range,unrestricted(),unrestricted(),unrestricted())
  }

# [impl->req~clafer-checker-witnesses~1]
def refs_bag() -> Core.Core<3n>:
  refs(False{})

# [impl->req~clafer-checker-witnesses~1]
def refs_set() -> Core.Core<3n>:
  refs(True{})

# [impl->req~clafer-checker-witnesses~1]
def separate_trees() -> Core.Core<5n>:
  Core.Core{
    i5_0(),
    vec5(Family.Row<Index.At(5n)>,
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.SyntheticRoot{},False{},
        Name.Name{"Sing",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.User{},True{},
        Name.Name{"same-name",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.User{},True{},
        Name.Name{"same-name",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{Some{i5_0()},FamilyRef.Basic{},Some{i5_1()},Syntax.User{},False{},
        Name.Name{"same-name",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{Some{i5_0()},FamilyRef.Basic{},Some{i5_2()},Syntax.User{},False{},
        Name.Name{"same-name",{==}},unrestricted(),gnum(unrestricted())}),
    ids5(),
    vec5(Builtin.Range,unrestricted(),unrestricted(),unrestricted(),unrestricted(),unrestricted())
  }

# [impl->req~clafer-checker-witnesses~1]
def unused_chain() -> Core.Core<3n>:
  Core.Core{
    i3_0(),
    vec3(Family.Row<Index.At(3n)>,
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.SyntheticRoot{},False{},
        Name.Name{"Sing",{==}},range00(),gnum(unrestricted())},
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.User{},True{},
        Name.Name{"A",{==}},range00(),gnum(unrestricted())},
      Family.Row{None{},FamilyRef.Basic{},Some{i3_1()},Syntax.User{},True{},
        Name.Name{"A",{==}},range00(),gnum(unrestricted())}),
    ids3(),
    vec3(Builtin.Range,unrestricted(),unrestricted(),unrestricted())
  }

# [impl->req~clafer-checker-witnesses~1]
def unsupported_core() -> Core.Core<2n>:
  Core.Core{
    i2_0(),
    vec2(Family.Row<Index.At(2n)>,
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.SyntheticRoot{},False{},
        Name.Name{"Sing",{==}},one(),gnum(unrestricted())},
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.User{},True{},
        Name.Name{"A",{==}},one(),gnum(unrestricted())}),
    ids2(),
    vec2(Builtin.Range,unrestricted(),unrestricted())
  }

# [impl->req~clafer-checker-witnesses~1]
def ref_certificate() -> Admission.CoreCertificate<3n>:
  Admission.CoreCertificate{
    vec3(Nat,0n,1n,1n),
    vec3(Nat,0n,0n,0n),
    vec3(Bool,False{},False{},False{})
  }

# [impl->req~clafer-checker-witnesses~1]
def tree_certificate() -> Admission.CoreCertificate<5n>:
  Admission.CoreCertificate{
    vec5(Nat,0n,0n,0n,1n,1n),
    vec5(Nat,0n,0n,0n,1n,1n),
    vec5(Bool,False{},False{},False{},False{},False{})
  }

# [impl->req~clafer-checker-witnesses~1]
def unused_certificate() -> Admission.CoreCertificate<3n>:
  Admission.CoreCertificate{
    vec3(Nat,0n,0n,0n),
    vec3(Nat,0n,1n,2n),
    vec3(Bool,False{},True{},True{})
  }

# [impl->req~clafer-checker-witnesses~1]
def bad_rank_cert() -> Admission.CoreCertificate<3n>:
  Admission.CoreCertificate{
    vec3(Nat,0n,0n,0n),
    vec3(Nat,0n,0n,0n),
    vec3(Bool,False{},False{},False{})
  }

# [impl->req~clafer-checker-witnesses~1]
def dummy_cert() -> Admission.CoreCertificate<2n>:
  Admission.CoreCertificate{
    vec2(Nat,0n,1n),
    vec2(Nat,0n,1n),
    vec2(Bool,False{},False{})
  }

# ============================================================================
# Section 3: Concrete Raw-Table Candidate Fixtures
# ============================================================================

# [impl->req~clafer-checker-witnesses~1]
def raw_bag() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [10n,20n,30n,40n],
    10n,
    [m_row(0n,10n),m_row(1n,20n),m_row(2n,30n),m_row(2n,40n)],
    [l_row(1n,10n,20n),l_row(2n,10n,30n),l_row(2n,10n,40n)],
    [l_row(2n,30n,20n),l_row(2n,40n,20n)]
  }

# [impl->req~clafer-checker-witnesses~1]
def raw_overlap() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [0n,1n,2n],
    0n,
    [m_row(0n,0n),m_row(1n,1n),m_row(2n,1n),m_row(2n,2n)],
    [l_row(1n,0n,1n),l_row(2n,0n,1n),l_row(2n,0n,2n)],
    [l_row(2n,1n,1n),l_row(2n,2n,1n)]
  }

# [impl->req~clafer-checker-witnesses~1]
def tree_overlap() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [0n,1n],
    0n,
    [m_row(0n,0n),m_row(1n,1n),m_row(2n,1n),m_row(3n,1n),m_row(4n,1n)],
    [l_row(3n,0n,1n),l_row(4n,0n,1n)],
    []
  }

# [impl->req~clafer-checker-witnesses~1]
def distinct_trees() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [0n,1n,2n],
    0n,
    [m_row(0n,0n),m_row(1n,1n),m_row(2n,2n),m_row(3n,1n),m_row(4n,2n)],
    [l_row(3n,0n,1n),l_row(4n,0n,2n)],
    []
  }

# [impl->req~clafer-checker-witnesses~1]
def dup_object() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [10n,10n,20n,30n,40n],
    10n,
    [m_row(0n,10n),m_row(1n,20n),m_row(2n,30n),m_row(2n,40n)],
    [l_row(1n,10n,20n),l_row(2n,10n,30n),l_row(2n,10n,40n)],
    [l_row(2n,30n,20n),l_row(2n,40n,20n)]
  }

# [impl->req~clafer-checker-witnesses~1]
def missing_root() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [10n,20n,30n,40n],
    99n,
    [m_row(0n,10n),m_row(1n,20n),m_row(2n,30n),m_row(2n,40n)],
    [l_row(1n,10n,20n),l_row(2n,10n,30n),l_row(2n,10n,40n)],
    [l_row(2n,30n,20n),l_row(2n,40n,20n)]
  }

# [impl->req~clafer-checker-witnesses~1]
def dup_member() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [10n,20n,30n,40n],
    10n,
    [m_row(0n,10n),m_row(0n,10n),m_row(1n,20n),m_row(2n,30n),m_row(2n,40n)],
    [l_row(1n,10n,20n),l_row(2n,10n,30n),l_row(2n,10n,40n)],
    [l_row(2n,30n,20n),l_row(2n,40n,20n)]
  }

# [impl->req~clafer-checker-witnesses~1]
def dup_link() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [10n,20n,30n,40n],
    10n,
    [m_row(0n,10n),m_row(1n,20n),m_row(2n,30n),m_row(2n,40n)],
    [l_row(1n,10n,20n),l_row(2n,10n,30n),l_row(2n,10n,40n)],
    [l_row(2n,30n,20n),l_row(2n,30n,20n),l_row(2n,40n,20n)]
  }

# [impl->req~clafer-checker-witnesses~1]
def unknown_class() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [10n,20n,30n,40n],
    10n,
    [m_row(99n,10n),m_row(0n,10n),m_row(1n,20n),m_row(2n,30n),m_row(2n,40n)],
    [l_row(1n,10n,20n),l_row(2n,10n,30n),l_row(2n,10n,40n)],
    [l_row(2n,30n,20n),l_row(2n,40n,20n)]
  }

# [impl->req~clafer-checker-witnesses~1]
def dangling_obj() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [10n,20n,30n,40n],
    10n,
    [m_row(1n,99n),m_row(0n,10n),m_row(1n,20n),m_row(2n,30n),m_row(2n,40n)],
    [l_row(1n,10n,20n),l_row(2n,10n,30n),l_row(2n,10n,40n)],
    [l_row(2n,30n,20n),l_row(2n,40n,20n)]
  }

# [impl->req~clafer-checker-witnesses~1]
def ill_typed_ref() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [10n,20n,30n,40n],
    10n,
    [m_row(0n,10n),m_row(1n,20n),m_row(2n,30n),m_row(2n,40n)],
    [l_row(1n,10n,20n),l_row(2n,10n,30n),l_row(2n,10n,40n)],
    [l_row(2n,30n,10n)]
  }

# [impl->req~clafer-checker-witnesses~1]
def empty_refs() -> Protocol.RawCandidate:
  Protocol.RawCandidate{
    [10n,20n,30n,40n],
    10n,
    [m_row(0n,10n),m_row(1n,20n),m_row(2n,30n),m_row(2n,40n)],
    [l_row(1n,10n,20n),l_row(2n,10n,30n),l_row(2n,10n,40n)],
    []
  }

# ============================================================================
# Section 4: Per-Obligation Reduction Helpers
# ============================================================================

def refs_bag_core_ok() ->
    {Admission.core_checks_bool(3n,refs_bag(),ref_certificate()) == True{} : Bool}:
  {==}

def refs_bag_support_ok() ->
    {Admission.support_checks_bool(3n,refs_bag(),ref_certificate()) == True{} : Bool}:
  {==}

def refs_set_core_ok() ->
    {Admission.core_checks_bool(3n,refs_set(),ref_certificate()) == True{} : Bool}:
  {==}

def refs_set_support_ok() ->
    {Admission.support_checks_bool(3n,refs_set(),ref_certificate()) == True{} : Bool}:
  {==}

def separate_trees_core_ok() ->
    {Admission.core_checks_bool(5n,separate_trees(),tree_certificate()) == True{} : Bool}:
  {==}

def separate_trees_support_ok() ->
    {Admission.support_checks_bool(5n,separate_trees(),tree_certificate()) == True{} : Bool}:
  {==}

def unused_chain_core_ok() ->
    {Admission.core_checks_bool(3n,unused_chain(),unused_certificate()) == True{} : Bool}:
  {==}

def unused_chain_support_ok() ->
    {Admission.support_checks_bool(3n,unused_chain(),unused_certificate()) == True{} : Bool}:
  {==}

def raw_bag_verify_ok() ->
    {Protocol.verify(3n,refs_bag(),raw_bag()) == Protocol.Satisfies{} : Protocol.VerifyResult}:
  {==}

def raw_bag_set_verify_violates() ->
    {Protocol.verify(3n,refs_set(),raw_bag()) == Protocol.Violates{} : Protocol.VerifyResult}:
  {==}

def raw_overlap_verify_violates() ->
    {Protocol.verify(3n,refs_bag(),raw_overlap()) == Protocol.Violates{} : Protocol.VerifyResult}:
  {==}

def tree_overlap_verify_violates() ->
    {Protocol.verify(5n,separate_trees(),tree_overlap()) == Protocol.Violates{} : Protocol.VerifyResult}:
  {==}

def distinct_trees_verify_ok() ->
    {Protocol.verify(5n,separate_trees(),distinct_trees()) == Protocol.Satisfies{} : Protocol.VerifyResult}:
  {==}

def dup_object_rejected() ->
    {Protocol.verify(3n,refs_bag(),dup_object()) ==
     Protocol.Malformed{Protocol.DuplicateObject{}} : Protocol.VerifyResult}:
  {==}

def missing_root_rejected() ->
    {Protocol.verify(3n,refs_bag(),missing_root()) ==
     Protocol.Malformed{Protocol.MissingRoot{}} : Protocol.VerifyResult}:
  {==}

def dup_member_rejected() ->
    {Protocol.verify(3n,refs_bag(),dup_member()) ==
     Protocol.Malformed{Protocol.DuplicateMembership{}} : Protocol.VerifyResult}:
  {==}

def dup_link_rejected() ->
    {Protocol.verify(3n,refs_bag(),dup_link()) ==
     Protocol.Malformed{Protocol.DuplicateLink{}} : Protocol.VerifyResult}:
  {==}

def unknown_class_rejected() ->
    {Protocol.verify(3n,refs_bag(),unknown_class()) ==
     Protocol.Malformed{Protocol.UnknownClass{}} : Protocol.VerifyResult}:
  {==}

def dangling_obj_rejected() ->
    {Protocol.verify(3n,refs_bag(),dangling_obj()) ==
     Protocol.Malformed{Protocol.DanglingObject{}} : Protocol.VerifyResult}:
  {==}

def ill_typed_ref_rejected() ->
    {Protocol.verify(3n,refs_bag(),ill_typed_ref()) ==
     Protocol.Malformed{Protocol.IllTyped{}} : Protocol.VerifyResult}:
  {==}

def empty_refs_violates() ->
    {Protocol.verify(3n,refs_bag(),empty_refs()) == Protocol.Violates{} : Protocol.VerifyResult}:
  {==}

def bad_rank_cert_rejected() ->
    {Admission.run(3n,refs_bag(),bad_rank_cert(),raw_bag()) ==
     Admission.MalformedCore{} : Admission.RunResult}:
  {==}

def unsupported_core_checks_ok() ->
    {Admission.core_checks_bool(2n,unsupported_core(),dummy_cert()) == True{} : Bool}:
  {==}

def unsupported_core_not_supported(sup: Core.Supported<2n,unsupported_core()>) -> Empty:
  Logic.false_true(Core.sup_ok(2n,unsupported_core(),sup))

def unsupported_core_rejected() ->
    {Admission.run(2n,unsupported_core(),dummy_cert(),raw_bag()) ==
     Admission.UnsupportedOrInvalidCertificate{} : Admission.RunResult}:
  Admission.unsupported_rejected(2n,unsupported_core(),dummy_cert(),raw_bag(),
    unsupported_core_checks_ok(),unsupported_core_not_supported)

# ============================================================================
# Section 5: Eight Exported Kernel-Checked Witnesses For LAWS.bend
# ============================================================================

# [proof->req~clafer-checker-witnesses~1]
# [proof->req~clafer-effective-core~1]
def fixture_refs_admitted() ->
    Core.WellFormed<3n,refs_bag()> & Core.Supported<3n,refs_bag()>:
  (Admission.admitted_well_formed(3n,refs_bag(),ref_certificate(),
     refs_bag_core_ok(),refs_bag_support_ok()),
   Admission.admitted_supported(3n,refs_bag(),ref_certificate(),
     refs_bag_support_ok()))

# [proof->req~clafer-checker-witnesses~1]
# [proof->req~clafer-effective-core~1]
def fixture_unused_chain_admitted() ->
    Core.WellFormed<3n,unused_chain()> & Core.Supported<3n,unused_chain()>:
  (Admission.admitted_well_formed(3n,unused_chain(),unused_certificate(),
     unused_chain_core_ok(),unused_chain_support_ok()),
   Admission.admitted_supported(3n,unused_chain(),unused_certificate(),
     unused_chain_support_ok()))

# [proof->req~clafer-checker-witnesses~1]
def fixture_protocol_accepts() ->
    {Admission.run(3n,refs_bag(),ref_certificate(),raw_bag()) ==
     Admission.CandidateResult{Protocol.Satisfies{}} : Admission.RunResult}:
  Equal.trans(Admission.RunResult,
    Admission.run(3n,refs_bag(),ref_certificate(),raw_bag()),
    Admission.CandidateResult{Protocol.verify(3n,refs_bag(),raw_bag())},
    Admission.CandidateResult{Protocol.Satisfies{}},
    Admission.run_admitted_eq(3n,refs_bag(),ref_certificate(),raw_bag(),
      refs_bag_core_ok(),refs_bag_support_ok()),
    Equal.cong(Protocol.VerifyResult,Admission.RunResult,res => Admission.CandidateResult{res},
      Protocol.verify(3n,refs_bag(),raw_bag()),Protocol.Satisfies{},raw_bag_verify_ok()))

# [proof->req~clafer-checker-witnesses~1]
def fixture_protocol_set_violates() ->
    {Admission.run(3n,refs_set(),ref_certificate(),raw_bag()) ==
     Admission.CandidateResult{Protocol.Violates{}} : Admission.RunResult}:
  Equal.trans(Admission.RunResult,
    Admission.run(3n,refs_set(),ref_certificate(),raw_bag()),
    Admission.CandidateResult{Protocol.verify(3n,refs_set(),raw_bag())},
    Admission.CandidateResult{Protocol.Violates{}},
    Admission.run_admitted_eq(3n,refs_set(),ref_certificate(),raw_bag(),
      refs_set_core_ok(),refs_set_support_ok()),
    Equal.cong(Protocol.VerifyResult,Admission.RunResult,res => Admission.CandidateResult{res},
      Protocol.verify(3n,refs_set(),raw_bag()),Protocol.Violates{},raw_bag_set_verify_violates()))

# [proof->req~clafer-checker-witnesses~1]
def fixture_overlap_protocol_violates() ->
    {Admission.run(3n,refs_bag(),ref_certificate(),raw_overlap()) ==
     Admission.CandidateResult{Protocol.Violates{}} : Admission.RunResult}:
  Equal.trans(Admission.RunResult,
    Admission.run(3n,refs_bag(),ref_certificate(),raw_overlap()),
    Admission.CandidateResult{Protocol.verify(3n,refs_bag(),raw_overlap())},
    Admission.CandidateResult{Protocol.Violates{}},
    Admission.run_admitted_eq(3n,refs_bag(),ref_certificate(),raw_overlap(),
      refs_bag_core_ok(),refs_bag_support_ok()),
    Equal.cong(Protocol.VerifyResult,Admission.RunResult,res => Admission.CandidateResult{res},
      Protocol.verify(3n,refs_bag(),raw_overlap()),Protocol.Violates{},raw_overlap_verify_violates()))

# [proof->req~clafer-checker-witnesses~1]
def fixture_separate_trees_overlap_violates() ->
    {Admission.run(5n,separate_trees(),tree_certificate(),tree_overlap()) ==
     Admission.CandidateResult{Protocol.Violates{}} : Admission.RunResult}:
  Equal.trans(Admission.RunResult,
    Admission.run(5n,separate_trees(),tree_certificate(),tree_overlap()),
    Admission.CandidateResult{Protocol.verify(5n,separate_trees(),tree_overlap())},
    Admission.CandidateResult{Protocol.Violates{}},
    Admission.run_admitted_eq(5n,separate_trees(),tree_certificate(),tree_overlap(),
      separate_trees_core_ok(),separate_trees_support_ok()),
    Equal.cong(Protocol.VerifyResult,Admission.RunResult,res => Admission.CandidateResult{res},
      Protocol.verify(5n,separate_trees(),tree_overlap()),Protocol.Violates{},
      tree_overlap_verify_violates()))

# [proof->req~clafer-checker-witnesses~1]
def fixture_separate_trees_distinct_satisfy() ->
    {Admission.run(5n,separate_trees(),tree_certificate(),distinct_trees()) ==
     Admission.CandidateResult{Protocol.Satisfies{}} : Admission.RunResult}:
  Equal.trans(Admission.RunResult,
    Admission.run(5n,separate_trees(),tree_certificate(),distinct_trees()),
    Admission.CandidateResult{Protocol.verify(5n,separate_trees(),distinct_trees())},
    Admission.CandidateResult{Protocol.Satisfies{}},
    Admission.run_admitted_eq(5n,separate_trees(),tree_certificate(),distinct_trees(),
      separate_trees_core_ok(),separate_trees_support_ok()),
    Equal.cong(Protocol.VerifyResult,Admission.RunResult,res => Admission.CandidateResult{res},
      Protocol.verify(5n,separate_trees(),distinct_trees()),Protocol.Satisfies{},
      distinct_trees_verify_ok()))

# [proof->req~clafer-checker-witnesses~1]
def fixture_malformed_and_core_rejections() ->
    {Protocol.verify(3n,refs_bag(),dup_object()) == Protocol.Malformed{Protocol.DuplicateObject{}} : Protocol.VerifyResult} &
    ({Protocol.verify(3n,refs_bag(),missing_root()) == Protocol.Malformed{Protocol.MissingRoot{}} : Protocol.VerifyResult} &
     ({Protocol.verify(3n,refs_bag(),dup_member()) == Protocol.Malformed{Protocol.DuplicateMembership{}} : Protocol.VerifyResult} &
      ({Protocol.verify(3n,refs_bag(),dup_link()) == Protocol.Malformed{Protocol.DuplicateLink{}} : Protocol.VerifyResult} &
       ({Protocol.verify(3n,refs_bag(),unknown_class()) == Protocol.Malformed{Protocol.UnknownClass{}} : Protocol.VerifyResult} &
        ({Protocol.verify(3n,refs_bag(),dangling_obj()) == Protocol.Malformed{Protocol.DanglingObject{}} : Protocol.VerifyResult} &
         ({Protocol.verify(3n,refs_bag(),ill_typed_ref()) == Protocol.Malformed{Protocol.IllTyped{}} : Protocol.VerifyResult} &
          ({Protocol.verify(3n,refs_bag(),empty_refs()) == Protocol.Violates{} : Protocol.VerifyResult} &
           ({Admission.run(3n,refs_bag(),bad_rank_cert(),raw_bag()) == Admission.MalformedCore{} : Admission.RunResult} &
            {Admission.run(2n,unsupported_core(),dummy_cert(),raw_bag()) == Admission.UnsupportedOrInvalidCertificate{} : Admission.RunResult})))))))):
  (dup_object_rejected(),
   (missing_root_rejected(),
    (dup_member_rejected(),
     (dup_link_rejected(),
      (unknown_class_rejected(),
       (dangling_obj_rejected(),
        (ill_typed_ref_rejected(),
         (empty_refs_violates(),
          (bad_rank_cert_rejected(),
           unsupported_core_rejected())))))))))
