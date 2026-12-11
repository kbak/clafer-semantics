import Base
import ./Protocol.bend as Protocol
import ../verification_finite/Candidate.bend as Candidate
import ../verification_finite/Correctness.bend as Correctness
import ../structural_semantics/Core.bend as Core
import ../structural_semantics/Structural.bend as Structural
import ../compile_structure/DecideWF.bend as DecideWF
import ../compile_structure/Lookup.bend as Lookup
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Kinds.bend as Kinds
import ../mcs_family/Reference.bend as FamilyRef
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §6.1–6.2; Clafer.Verification.Admission & ProtocolProofs.run_correct:
# Checked structural certificates (parent/super ranks and subtype-closed unused
# abstract set), executable core/support admission predicates, certificate
# completeness, and the deterministic `run` entrypoint with soundness,
# completeness, and unsupported-core rejection.

# ============================================================================
# Section 1: CoreCertificate & Executable Admission Predicates
# ============================================================================

# [impl->req~clafer-effective-core~1]
type CoreCertificate<+n: Nat> is Data:
  CoreCertificate{
    +parent_rank: Finite.Vec(Nat,n),
    +super_rank: Finite.Vec(Nat,n),
    +unused: Finite.Vec(Bool,n)
  }

def cert_parent_rank(-n: Nat, k: CoreCertificate<n>) -> Finite.Vec(Nat,n):
  match k:
    case CoreCertificate{pr,sr,un}: pr

def cert_super_rank(-n: Nat, k: CoreCertificate<n>) -> Finite.Vec(Nat,n):
  match k:
    case CoreCertificate{pr,sr,un}: sr

def cert_unused(-n: Nat, k: CoreCertificate<n>) -> Finite.Vec(Bool,n):
  match k:
    case CoreCertificate{pr,sr,un}: un

def parent_rank_at(+n: Nat, +k: CoreCertificate<n>, +d: Index.At(n)) -> Nat:
  Finite.get(Nat,n,cert_parent_rank(n,k),d)

def super_rank_at(+n: Nat, +k: CoreCertificate<n>, +d: Index.At(n)) -> Nat:
  Finite.get(Nat,n,cert_super_rank(n,k),d)

def unused_at(+n: Nat, +k: CoreCertificate<n>, +d: Index.At(n)) -> Bool:
  Finite.get(Bool,n,cert_unused(n,k),d)

# All 7 clauses matching Lean Admission.coreChecks.
# [impl->req~clafer-effective-core~1]
def core_checks_bool(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>) -> Bool:
  +pr: Finite.Vec(Nat,n) = cert_parent_rank(n,k)
  +sr: Finite.Vec(Nat,n) = cert_super_rank(n,k)
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  Bool.and(Core.wf_pair_grid_bool(6n,n,m,pr,sr),
  Bool.and(Core.vec_all_true(n,Core.wf_root_origin_vec(n,n,m,ivs)),
  Bool.and(Core.wf_root_shape_bool(n,m),
  Bool.and(Core.wf_pair_grid_bool(4n,n,m,pr,sr),
  Bool.and(Core.wf_pair_grid_bool(5n,n,m,pr,sr),
  Bool.and(Bool.and(Core.vec_all_true(n,Core.wf_mult_bounds_vec(n,n,m,ivs)),
                    Core.vec_all_true(n,Core.wf_group_bounds_vec(n,n,m,ivs))),
           Core.vec_all_true(n,Core.wf_parentless_abs_vec(n,n,m,ivs))))))))

# Certificate-backed support clauses (clauses 2, 6, 7 of Admission.supportChecks).
def adm_abs_body_bool(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>, +d: Index.At(n)) -> Bool:
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  Bool.and(Core.is_none_idx(n,Core.row_parent(n,m,d)),
  Bool.and(Core.ref_is_basic(n,Core.row_ref(n,m,d)),
  Bool.and(Core.vec_all_true(n,Core.sup_no_child_vec(n,n,m,d,ivs)),
  Bool.and(DecideWF.range_eq(Core.group_at(n,m,d),Defaults.unrestricted()),
    Bool.or(DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()),
      Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
        unused_at(n,k,d)))))))

def adm_abs_at(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>, +d: Index.At(n)) -> Bool:
  DecideWF.imp_bool(Core.row_abstract(n,m,d),adm_abs_body_bool(n,m,k,d))

def adm_unused_abs_at(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>, +d: Index.At(n)) -> Bool:
  DecideWF.imp_bool(unused_at(n,k,d),Core.row_abstract(n,m,d))

def adm_unused_closed_opt(+n: Nat, +k: CoreCertificate<n>, +d: Index.At(n),
    sup: Maybe<&2,Index.At(n)>) -> Bool:
  match sup:
    case None{}: True{}
    case Some{s}: DecideWF.imp_bool(unused_at(n,k,s),unused_at(n,k,d))

def adm_unused_closed_at(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>, +d: Index.At(n)) -> Bool:
  adm_unused_closed_opt(n,k,d,Core.row_super(n,m,d))

def adm_clause_at(+tag: Nat, +n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +d: Index.At(n)) -> Bool:
  match tag:
    case 0n: adm_abs_at(n,m,k,d)
    case 1n: adm_unused_abs_at(n,m,k,d)
    case 2n+rest: adm_unused_closed_at(n,m,k,d)

def adm_clause_vec(+tag: Nat, +len: Nat, +n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +ds: Finite.Vec(Index.At(n),len)) -> Finite.Vec(Bool,len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ds:
        case Finite.Cell{d,rest}:
          Finite.Cell{adm_clause_at(tag,n,m,k,d),adm_clause_vec(tag,p,n,m,k,rest)}

def get_adm_clause_vec(+tag: Nat, +len: Nat, +n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +ds: Finite.Vec(Index.At(n),len), +i: Index.At(len)) ->
    {Finite.get(Bool,len,adm_clause_vec(tag,len,n,m,k,ds),i) ==
     adm_clause_at(tag,n,m,k,Finite.get(Index.At(n),len,ds,i)) : Bool}:
  match len:
    case 0n:
      Index.absurd(
        {Finite.get(Bool,0n,adm_clause_vec(tag,0n,n,m,k,ds),i) ==
         adm_clause_at(tag,n,m,k,Finite.get(Index.At(n),0n,ds,i)) : Bool},i)
    case 1n+p:
      match ds:
        case Finite.Cell{d,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_adm_clause_vec(tag,p,n,m,k,rest,j)

def adm_tag_all_bool(+tag: Nat, +n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>) -> Bool:
  Core.vec_all_true(n,adm_clause_vec(tag,n,n,m,k,Core.indices_vec(n)))

def adm_tag_at(+tag: Nat, +n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +hok: {adm_tag_all_bool(tag,n,m,k) == True{} : Bool}, +d: Index.At(n)) ->
    {adm_clause_at(tag,n,m,k,d) == True{} : Bool}:
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  +hget: {adm_clause_at(tag,n,m,k,Finite.get(Index.At(n),n,ivs,d)) == True{} : Bool} =
    Equal.trans(Bool,adm_clause_at(tag,n,m,k,Finite.get(Index.At(n),n,ivs,d)),
      Finite.get(Bool,n,adm_clause_vec(tag,n,n,m,k,ivs),d),True{},
      Equal.sym(Bool,Finite.get(Bool,n,adm_clause_vec(tag,n,n,m,k,ivs),d),
        adm_clause_at(tag,n,m,k,Finite.get(Index.At(n),n,ivs,d)),
        get_adm_clause_vec(tag,n,n,m,k,ivs,d)),
      Core.vec_all_at(n,adm_clause_vec(tag,n,n,m,k,ivs),hok,d))
  Equal.trans(Bool,adm_clause_at(tag,n,m,k,d),
    adm_clause_at(tag,n,m,k,Finite.get(Index.At(n),n,ivs,d)),True{},
    Equal.cong(Index.At(n),Bool,x => adm_clause_at(tag,n,m,k,x),d,
      Finite.get(Index.At(n),n,ivs,d),
      Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,d),d,Core.get_indices_vec(n,d))),
    hget)

def adm_tag_certify(+tag: Nat, +n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    prove: @+d: Index.At(n) -> {adm_clause_at(tag,n,m,k,d) == True{} : Bool}) ->
    {adm_tag_all_bool(tag,n,m,k) == True{} : Bool}:
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  Core.vec_certify_all(n,adm_clause_vec(tag,n,n,m,k,ivs),i => hbad => (
    +d: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
    Correctness.false_absurd(adm_clause_at(tag,n,m,k,d),
      Equal.trans(Bool,adm_clause_at(tag,n,m,k,d),
        Finite.get(Bool,n,adm_clause_vec(tag,n,n,m,k,ivs),i),False{},
        Equal.sym(Bool,Finite.get(Bool,n,adm_clause_vec(tag,n,n,m,k,ivs),i),
          adm_clause_at(tag,n,m,k,d),get_adm_clause_vec(tag,n,n,m,k,ivs,i)),
        hbad),
      prove(d))
  ))

# All 7 clauses matching Lean Admission.supportChecks.
# [impl->req~clafer-effective-core~1]
def support_checks_bool(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>) -> Bool:
  Bool.and(Core.sup_tag_all_bool(0n,n,m),
  Bool.and(adm_tag_all_bool(0n,n,m,k),
  Bool.and(Core.sup_tag_all_bool(2n,n,m),
  Bool.and(Core.sup_tag_all_bool(3n,n,m),
  Bool.and(Core.sup_tag_all_bool(4n,n,m),
  Bool.and(adm_tag_all_bool(1n,n,m,k),
           adm_tag_all_bool(2n,n,m,k)))))))

# ============================================================================
# Section 2: Admission Laws (unused_propagates, admitted_*, certificate_exists)
# ============================================================================

def support_unused_abs_clause(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +h: {support_checks_bool(n,m,k) == True{} : Bool}) ->
    {adm_tag_all_bool(1n,n,m,k) == True{} : Bool}:
  +c0: Bool = Core.sup_tag_all_bool(0n,n,m)
  +c1: Bool = adm_tag_all_bool(0n,n,m,k)
  +c2: Bool = Core.sup_tag_all_bool(2n,n,m)
  +c3: Bool = Core.sup_tag_all_bool(3n,n,m)
  +c4: Bool = Core.sup_tag_all_bool(4n,n,m)
  +c5: Bool = adm_tag_all_bool(1n,n,m,k)
  +c6: Bool = adm_tag_all_bool(2n,n,m,k)
  +r5: Bool = Bool.and(c5,c6)
  +r4: Bool = Bool.and(c4,r5)
  +r3: Bool = Bool.and(c3,r4)
  +r2: Bool = Bool.and(c2,r3)
  +r1: Bool = Bool.and(c1,r2)
  Lookup.and_left(c5,c6,
    Lookup.and_right(c4,r5,
      Lookup.and_right(c3,r4,
        Lookup.and_right(c2,r3,
          Lookup.and_right(c1,r2,
            Lookup.and_right(c0,r1,h))))))

def support_unused_closed_clause(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +h: {support_checks_bool(n,m,k) == True{} : Bool}) ->
    {adm_tag_all_bool(2n,n,m,k) == True{} : Bool}:
  +c0: Bool = Core.sup_tag_all_bool(0n,n,m)
  +c1: Bool = adm_tag_all_bool(0n,n,m,k)
  +c2: Bool = Core.sup_tag_all_bool(2n,n,m)
  +c3: Bool = Core.sup_tag_all_bool(3n,n,m)
  +c4: Bool = Core.sup_tag_all_bool(4n,n,m)
  +c5: Bool = adm_tag_all_bool(1n,n,m,k)
  +c6: Bool = adm_tag_all_bool(2n,n,m,k)
  +r5: Bool = Bool.and(c5,c6)
  +r4: Bool = Bool.and(c4,r5)
  +r3: Bool = Bool.and(c3,r4)
  +r2: Bool = Bool.and(c2,r3)
  +r1: Bool = Bool.and(c1,r2)
  Lookup.and_right(c5,c6,
    Lookup.and_right(c4,r5,
      Lookup.and_right(c3,r4,
        Lookup.and_right(c2,r3,
          Lookup.and_right(c1,r2,
            Lookup.and_right(c0,r1,h))))))

def unused_step_closed(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +hclosed: {adm_tag_all_bool(2n,n,m,k) == True{} : Bool},
    +d: Index.At(n), +s: Index.At(n),
    +hedge: {Core.row_super(n,m,d) == Some{s} : Maybe<&2,Index.At(n)>},
    +hs: {unused_at(n,k,s) == True{} : Bool}) ->
    {unused_at(n,k,d) == True{} : Bool}:
  +hat: {adm_unused_closed_at(n,m,k,d) == True{} : Bool} = adm_tag_at(2n,n,m,k,hclosed,d)
  +himp: {DecideWF.imp_bool(unused_at(n,k,s),unused_at(n,k,d)) == True{} : Bool} =
    Equal.trans(Bool,
      DecideWF.imp_bool(unused_at(n,k,s),unused_at(n,k,d)),
      adm_unused_closed_at(n,m,k,d),True{},
      Equal.cong(Maybe<&2,Index.At(n)>,Bool,o => adm_unused_closed_opt(n,k,d,o),
        Some{s},Core.row_super(n,m,d),
        Equal.sym(Maybe<&2,Index.At(n)>,Core.row_super(n,m,d),Some{s},hedge)),
      hat)
  DecideWF.imp_sound(unused_at(n,k,s),unused_at(n,k,d),himp,hs)

def unused_propagates_walk(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +hclosed: {adm_tag_all_bool(2n,n,m,k) == True{} : Bool},
    +w: Core.SuperWalk<n>,
    +hv: {Core.walk_valid_bool(n,m,w) == True{} : Bool},
    +hend: {unused_at(n,k,Core.walk_end(n,w)) == True{} : Bool}) ->
    {unused_at(n,k,Core.walk_start(n,w)) == True{} : Bool}:
  match w:
    case Core.WalkEnd{x}: hend
    case Core.WalkStep{x,rest}:
      +x: Index.At(n) = x
      +rest: Core.SuperWalk<n> = rest
      +hedge_b: {Core.opt_idx_eq(n,Core.row_super(n,m,x),Some{Core.walk_start(n,rest)}) == True{} : Bool} =
        Lookup.and_left(Core.opt_idx_eq(n,Core.row_super(n,m,x),Some{Core.walk_start(n,rest)}),
          Core.walk_valid_bool(n,m,rest),hv)
      +hvr: {Core.walk_valid_bool(n,m,rest) == True{} : Bool} =
        Lookup.and_right(Core.opt_idx_eq(n,Core.row_super(n,m,x),Some{Core.walk_start(n,rest)}),
          Core.walk_valid_bool(n,m,rest),hv)
      +hedge: {Core.row_super(n,m,x) == Some{Core.walk_start(n,rest)} : Maybe<&2,Index.At(n)>} =
        Core.opt_idx_eq_sound(n,Core.row_super(n,m,x),Some{Core.walk_start(n,rest)},hedge_b)
      +hrest_un: {unused_at(n,k,Core.walk_start(n,rest)) == True{} : Bool} =
        unused_propagates_walk(n,m,k,hclosed,rest,hvr,hend)
      unused_step_closed(n,m,k,hclosed,x,Core.walk_start(n,rest),hedge,hrest_un)

def unused_propagates_anc(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +hclosed: {adm_tag_all_bool(2n,n,m,k) == True{} : Bool},
    +d: Index.At(n), +s: Index.At(n),
    +anc: Core.Ancestor<n,m,d,s>,
    +hs: {unused_at(n,k,s) == True{} : Bool}) ->
    {unused_at(n,k,d) == True{} : Bool}:
  match anc:
    case Core.Ancestor{w,hstart,hend,hv}:
      +w: Core.SuperWalk<n> = w
      +hwend: {unused_at(n,k,Core.walk_end(n,w)) == True{} : Bool} =
        Equal.trans(Bool,unused_at(n,k,Core.walk_end(n,w)),unused_at(n,k,s),True{},
          Equal.cong(Index.At(n),Bool,z => unused_at(n,k,z),Core.walk_end(n,w),s,hend),hs)
      +hwstart: {unused_at(n,k,Core.walk_start(n,w)) == True{} : Bool} =
        unused_propagates_walk(n,m,k,hclosed,w,hv,hwend)
      Equal.trans(Bool,unused_at(n,k,d),unused_at(n,k,Core.walk_start(n,w)),True{},
        Equal.cong(Index.At(n),Bool,z => unused_at(n,k,z),d,Core.walk_start(n,w),
          Equal.sym(Index.At(n),Core.walk_start(n,w),d,hstart)),
        hwstart)

# Law 1: unused_propagates
# [proof->req~clafer-effective-core~1]
def unused_propagates(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +h: {support_checks_bool(n,m,k) == True{} : Bool},
    +d: Index.At(n), +s: Index.At(n),
    +path: Core.SuperPlus<n,m,d,s>,
    +hs: {unused_at(n,k,s) == True{} : Bool}) ->
    {unused_at(n,k,d) == True{} : Bool}:
  unused_propagates_anc(n,m,k,support_unused_closed_clause(n,m,k,h),d,s,
    Core.super_plus_to_ancestor(n,m,d,s,path),hs)

# Law 2: admitted_supported
def admitted_no_concrete_desc(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +h: {support_checks_bool(n,m,k) == True{} : Bool},
    +d: Index.At(n), +hud: {unused_at(n,k,d) == True{} : Bool}) ->
    {Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,Core.indices_vec(n))) == True{} : Bool}:
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  +habs_all: {adm_tag_all_bool(1n,n,m,k) == True{} : Bool} = support_unused_abs_clause(n,m,k,h)
  Core.vec_certify_all(n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs),i => hbad => (
    +c: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
    +hfalse: {DecideWF.imp_bool(Bool.not(Core.row_abstract(n,m,c)),
        Bool.not(Core.decide_super_plus(n,m,c,d))) == False{} : Bool} =
      Equal.trans(Bool,
        DecideWF.imp_bool(Bool.not(Core.row_abstract(n,m,c)),
          Bool.not(Core.decide_super_plus(n,m,c,d))),
        Finite.get(Bool,n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs),i),False{},
        Equal.sym(Bool,Finite.get(Bool,n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs),i),
          DecideWF.imp_bool(Bool.not(Core.row_abstract(n,m,c)),
            Bool.not(Core.decide_super_plus(n,m,c,d))),
          Core.get_sup_no_concrete_desc_vec(n,n,m,d,ivs,i)),
        hbad)
    Core.imp_refute(Bool.not(Core.row_abstract(n,m,c)),
      Bool.not(Core.decide_super_plus(n,m,c,d)),hfalse,
      hnot_abs => Core.ne_true_not_bool_sp(n,m,c,d,Core.decide_super_plus(n,m,c,d),{==},
        hsp => (
          +huc: {unused_at(n,k,c) == True{} : Bool} = unused_propagates(n,m,k,h,c,d,hsp,hud)
          +habs_c: {Core.row_abstract(n,m,c) == True{} : Bool} =
            DecideWF.imp_sound(unused_at(n,k,c),Core.row_abstract(n,m,c),
              adm_tag_at(1n,n,m,k,habs_all,c),huc)
          Correctness.not_sound(Core.row_abstract(n,m,c),hnot_abs,habs_c)
        )))
  ))

def admitted_abs_mult_step(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +h: {support_checks_bool(n,m,k) == True{} : Bool}, +d: Index.At(n),
    sp: Either<&2,&2,{DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()) == True{} : Bool},
      {Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
        unused_at(n,k,d)) == True{} : Bool}>) ->
    {Bool.or(DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()),
       Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
         Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,Core.indices_vec(n))))) == True{} : Bool}:
  match sp:
    case Inl{hunr}:
      Core.or_left_true(DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()),
        Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
          Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,Core.indices_vec(n)))),
        hunr)
    case Inr{hzu}:
      +hzu: {Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
        unused_at(n,k,d)) == True{} : Bool} = hzu
      +hz: {DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()) == True{} : Bool} =
        Lookup.and_left(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
          unused_at(n,k,d),hzu)
      +hud: {unused_at(n,k,d) == True{} : Bool} =
        Lookup.and_right(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
          unused_at(n,k,d),hzu)
      Core.or_right_true(DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()),
        Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
          Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,Core.indices_vec(n)))),
        Lookup.and_join(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
          Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,Core.indices_vec(n))),
          hz,admitted_no_concrete_desc(n,m,k,h,d,hud)))

# [proof->req~clafer-effective-core~1]
def admitted_supported(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +h: {support_checks_bool(n,m,k) == True{} : Bool}) ->
    Core.Supported<n,m>:
  +c0: Bool = Core.sup_tag_all_bool(0n,n,m)
  +c1: Bool = adm_tag_all_bool(0n,n,m,k)
  +c2: Bool = Core.sup_tag_all_bool(2n,n,m)
  +c3: Bool = Core.sup_tag_all_bool(3n,n,m)
  +c4: Bool = Core.sup_tag_all_bool(4n,n,m)
  +c5: Bool = adm_tag_all_bool(1n,n,m,k)
  +c6: Bool = adm_tag_all_bool(2n,n,m,k)
  +r5: Bool = Bool.and(c5,c6)
  +r4: Bool = Bool.and(c4,r5)
  +r3: Bool = Bool.and(c3,r4)
  +r2: Bool = Bool.and(c2,r3)
  +r1: Bool = Bool.and(c1,r2)
  +ok0: {c0 == True{} : Bool} = Lookup.and_left(c0,r1,h)
  +hr1: {r1 == True{} : Bool} = Lookup.and_right(c0,r1,h)
  +hc1: {c1 == True{} : Bool} = Lookup.and_left(c1,r2,hr1)
  +hr2: {r2 == True{} : Bool} = Lookup.and_right(c1,r2,hr1)
  +ok2: {c2 == True{} : Bool} = Lookup.and_left(c2,r3,hr2)
  +hr3: {r3 == True{} : Bool} = Lookup.and_right(c2,r3,hr2)
  +ok3: {c3 == True{} : Bool} = Lookup.and_left(c3,r4,hr3)
  +hr4: {r4 == True{} : Bool} = Lookup.and_right(c3,r4,hr3)
  +ok4: {c4 == True{} : Bool} = Lookup.and_left(c4,r5,hr4)
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  +ok1: {Core.sup_tag_all_bool(1n,n,m) == True{} : Bool} =
    Core.vec_certify_all(n,Core.sup_clause_vec(1n,n,n,m,ivs),i => hbad => (
      +d: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
      +hfalse: {Core.sup_abs_at(n,m,d) == False{} : Bool} =
        Equal.trans(Bool,Core.sup_abs_at(n,m,d),
          Finite.get(Bool,n,Core.sup_clause_vec(1n,n,n,m,ivs),i),False{},
          Equal.sym(Bool,Finite.get(Bool,n,Core.sup_clause_vec(1n,n,n,m,ivs),i),
            Core.sup_abs_at(n,m,d),Core.get_sup_clause_vec(1n,n,n,m,ivs,i)),
          hbad)
      Core.imp_refute(Core.row_abstract(n,m,d),Core.sup_abs_body_bool(n,m,d),hfalse,
        habs => (
          +hbody: {adm_abs_body_bool(n,m,k,d) == True{} : Bool} =
            DecideWF.imp_sound(Core.row_abstract(n,m,d),adm_abs_body_bool(n,m,k,d),
              adm_tag_at(0n,n,m,k,hc1,d),habs)
          +p1: Bool = Core.is_none_idx(n,Core.row_parent(n,m,d))
          +p2: Bool = Core.ref_is_basic(n,Core.row_ref(n,m,d))
          +p3: Bool = Core.vec_all_true(n,Core.sup_no_child_vec(n,n,m,d,ivs))
          +p4: Bool = DecideWF.range_eq(Core.group_at(n,m,d),Defaults.unrestricted())
          +p5a: Bool = Bool.or(DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()),
            Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
              unused_at(n,k,d)))
          +p5b: Bool = Bool.or(DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()),
            Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
              Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs))))
          +a4: Bool = Bool.and(p4,p5a)
          +a3: Bool = Bool.and(p3,a4)
          +a2: Bool = Bool.and(p2,a3)
          +hp1: {p1 == True{} : Bool} = Lookup.and_left(p1,a2,hbody)
          +ha2: {a2 == True{} : Bool} = Lookup.and_right(p1,a2,hbody)
          +hp2: {p2 == True{} : Bool} = Lookup.and_left(p2,a3,ha2)
          +ha3: {a3 == True{} : Bool} = Lookup.and_right(p2,a3,ha2)
          +hp3: {p3 == True{} : Bool} = Lookup.and_left(p3,a4,ha3)
          +ha4: {a4 == True{} : Bool} = Lookup.and_right(p3,a4,ha3)
          +hp4: {p4 == True{} : Bool} = Lookup.and_left(p4,p5a,ha4)
          +hp5a: {p5a == True{} : Bool} = Lookup.and_right(p4,p5a,ha4)
          +hp5b: {p5b == True{} : Bool} =
            admitted_abs_mult_step(n,m,k,h,d,
              Correctness.or_split(DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()),
                Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
                  unused_at(n,k,d)),hp5a))
          Lookup.and_join(p1,Bool.and(p2,Bool.and(p3,Bool.and(p4,p5b))),hp1,
            Lookup.and_join(p2,Bool.and(p3,Bool.and(p4,p5b)),hp2,
              Lookup.and_join(p3,Bool.and(p4,p5b),hp3,
                Lookup.and_join(p4,p5b,hp4,hp5b))))
        ))
    ))
  Core.Supported{
    Lookup.and_join(c0,
      Bool.and(Core.sup_tag_all_bool(1n,n,m),Bool.and(c2,Bool.and(c3,c4))),ok0,
      Lookup.and_join(Core.sup_tag_all_bool(1n,n,m),Bool.and(c2,Bool.and(c3,c4)),ok1,
        Lookup.and_join(c2,Bool.and(c3,c4),ok2,
          Lookup.and_join(c3,c4,ok3,ok4))))
  }

# Law 3: admitted_well_formed
def wf_prim_shape_of_nonprim(+n: Nat, +m: Core.Core<n>, +c: Index.At(n),
    sp: Either<&2,&2,{Core.row_origin(n,m,c) == Syntax.SyntheticRoot{} : Syntax.Origin},
      {Core.row_origin(n,m,c) == Syntax.User{} : Syntax.Origin}>) ->
    {Core.wf_prim_shape_at(n,m,c) == True{} : Bool}:
  match sp:
    case Inl{hr}:
      Equal.cong(Syntax.Origin,Bool,o => Core.wf_prim_origin_check(n,m,c,o),
        Core.row_origin(n,m,c),Syntax.SyntheticRoot{},hr)
    case Inr{hu}:
      Equal.cong(Syntax.Origin,Bool,o => Core.wf_prim_origin_check(n,m,c,o),
        Core.row_origin(n,m,c),Syntax.User{},hu)

def same_prim_false_of_nonprim(+a: Syntax.Origin, +b: Syntax.Origin,
    sp: Either<&2,&2,{a == Syntax.SyntheticRoot{} : Syntax.Origin},
      {a == Syntax.User{} : Syntax.Origin}>) ->
    {DecideWF.same_prim_origin(a,b) == False{} : Bool}:
  match sp:
    case Inl{hr}:
      Equal.cong(Syntax.Origin,Bool,x => DecideWF.same_prim_origin(x,b),
        a,Syntax.SyntheticRoot{},hr)
    case Inr{hu}:
      Equal.cong(Syntax.Origin,Bool,x => DecideWF.same_prim_origin(x,b),
        a,Syntax.User{},hu)

def wf_inh_kind_of_sup(+n: Nat, +m: Core.Core<n>, +sup: Core.Supported<n,m>,
    +c: Index.At(n), +o: Index.At(n),
    pair: {Core.row_abstract(n,m,o) == True{} : Bool} &
      {Core.row_ref(n,m,c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>}) ->
    {Kinds.check(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,c)),
       FamilyRef.kind(Index.At(n),Core.row_ref(n,m,o))) == True{} : Bool}:
  match pair:
    case (habs_o,href_c):
      +href_o: {Core.row_ref(n,m,o) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>} =
        Core.supported_abstract_ref_basic(n,m,sup,o,habs_o)
      +hkc: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,c)) == Syntax.Basic{} : Syntax.DeclKind} =
        Equal.cong(FamilyRef.Reference<Index.At(n)>,Syntax.DeclKind,
          FamilyRef.kind(Index.At(n)),Core.row_ref(n,m,c),FamilyRef.Basic{},href_c)
      +hko: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,o)) == Syntax.Basic{} : Syntax.DeclKind} =
        Equal.cong(FamilyRef.Reference<Index.At(n)>,Syntax.DeclKind,
          FamilyRef.kind(Index.At(n)),Core.row_ref(n,m,o),FamilyRef.Basic{},href_o)
      Equal.trans(Bool,
        Kinds.check(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,c)),
          FamilyRef.kind(Index.At(n),Core.row_ref(n,m,o))),
        Kinds.check(Syntax.Basic{},FamilyRef.kind(Index.At(n),Core.row_ref(n,m,o))),
        True{},
        Equal.cong(Syntax.DeclKind,Bool,
          kc => Kinds.check(kc,FamilyRef.kind(Index.At(n),Core.row_ref(n,m,o))),
          FamilyRef.kind(Index.At(n),Core.row_ref(n,m,c)),Syntax.Basic{},hkc),
        Equal.cong(Syntax.DeclKind,Bool,ko => Kinds.check(Syntax.Basic{},ko),
          FamilyRef.kind(Index.At(n),Core.row_ref(n,m,o)),Syntax.Basic{},hko))

def wf_inh_parent_absurd(+n: Nat, +m: Core.Core<n>, +sup: Core.Supported<n,m>,
    +c: Index.At(n), +o: Index.At(n),
    pair: {Core.row_abstract(n,m,o) == True{} : Bool} &
      {Core.row_ref(n,m,c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(n)>},
    +hnot_none: {Bool.not(Core.is_none_idx(n,Core.row_parent(n,m,o))) == True{} : Bool}) -> Empty:
  match pair:
    case (habs_o,href_c):
      Correctness.not_sound(Core.is_none_idx(n,Core.row_parent(n,m,o)),hnot_none,
        Core.is_none_idx_complete(n,Core.row_parent(n,m,o),
          Core.supported_abstract_parent_none(n,m,sup,o,habs_o)))

# [proof->req~clafer-effective-core~1]
def admitted_well_formed(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +hc: {core_checks_bool(n,m,k) == True{} : Bool},
    +hs: {support_checks_bool(n,m,k) == True{} : Bool}) ->
    Core.WellFormed<n,m>:
  +sup: Core.Supported<n,m> = admitted_supported(n,m,k,hs)
  +pr: Finite.Vec(Nat,n) = cert_parent_rank(n,k)
  +sr: Finite.Vec(Nat,n) = cert_super_rank(n,k)
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  +b0: Bool = Core.vec_all_true(n,Core.wf_root_origin_vec(n,n,m,ivs))
  +b1: Bool = Core.wf_root_shape_bool(n,m)
  +b2: Bool = Core.vec_all_true(n,Core.wf_prim_shape_vec(n,n,m,ivs))
  +b3: Bool = Core.wf_pair_grid_bool(0n,n,m,pr,sr)
  +b4: Bool = Core.vec_all_true(n,Core.wf_parentless_abs_vec(n,n,m,ivs))
  +b5: Bool = Core.wf_pair_grid_bool(1n,n,m,pr,sr)
  +b6: Bool = Core.wf_pair_grid_bool(2n,n,m,pr,sr)
  +b7: Bool = Core.wf_pair_grid_bool(3n,n,m,pr,sr)
  +b8: Bool = Core.wf_pair_grid_bool(4n,n,m,pr,sr)
  +b9: Bool = Core.wf_pair_grid_bool(5n,n,m,pr,sr)
  +b10: Bool = Core.vec_all_true(n,Core.wf_mult_bounds_vec(n,n,m,ivs))
  +b11: Bool = Core.wf_pair_grid_bool(6n,n,m,pr,sr)
  +b12: Bool = Core.vec_all_true(n,Core.wf_group_bounds_vec(n,n,m,ivs))
  # Extract the 8 core clauses directly from hc.
  +cb6: Bool = Bool.and(b10,b12)
  +cr5: Bool = Bool.and(cb6,b4)
  +cr4: Bool = Bool.and(b9,cr5)
  +cr3: Bool = Bool.and(b8,cr4)
  +cr2: Bool = Bool.and(b1,cr3)
  +cr1: Bool = Bool.and(b0,cr2)
  +ok11: {b11 == True{} : Bool} = Lookup.and_left(b11,cr1,hc)
  +hcr1: {cr1 == True{} : Bool} = Lookup.and_right(b11,cr1,hc)
  +ok0: {b0 == True{} : Bool} = Lookup.and_left(b0,cr2,hcr1)
  +hcr2: {cr2 == True{} : Bool} = Lookup.and_right(b0,cr2,hcr1)
  +ok1: {b1 == True{} : Bool} = Lookup.and_left(b1,cr3,hcr2)
  +hcr3: {cr3 == True{} : Bool} = Lookup.and_right(b1,cr3,hcr2)
  +ok8: {b8 == True{} : Bool} = Lookup.and_left(b8,cr4,hcr3)
  +hcr4: {cr4 == True{} : Bool} = Lookup.and_right(b8,cr4,hcr3)
  +ok9: {b9 == True{} : Bool} = Lookup.and_left(b9,cr5,hcr4)
  +hcr5: {cr5 == True{} : Bool} = Lookup.and_right(b9,cr5,hcr4)
  +hcb6: {cb6 == True{} : Bool} = Lookup.and_left(cb6,b4,hcr5)
  +ok4: {b4 == True{} : Bool} = Lookup.and_right(cb6,b4,hcr5)
  +ok10: {b10 == True{} : Bool} = Lookup.and_left(b10,b12,hcb6)
  +ok12: {b12 == True{} : Bool} = Lookup.and_right(b10,b12,hcb6)
  # Discharge the 5 remaining well-formedness clauses from sup.
  +ok2: {b2 == True{} : Bool} =
    Core.vec_certify_all(n,Core.wf_prim_shape_vec(n,n,m,ivs),i => hbad => (
      +c: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
      +hfalse: {Core.wf_prim_shape_at(n,m,c) == False{} : Bool} =
        Equal.trans(Bool,Core.wf_prim_shape_at(n,m,c),
          Finite.get(Bool,n,Core.wf_prim_shape_vec(n,n,m,ivs),i),False{},
          Equal.sym(Bool,Finite.get(Bool,n,Core.wf_prim_shape_vec(n,n,m,ivs),i),
            Core.wf_prim_shape_at(n,m,c),Core.get_wf_prim_shape_vec(n,n,m,ivs,i)),
          hbad)
      Correctness.false_absurd(Core.wf_prim_shape_at(n,m,c),hfalse,
        wf_prim_shape_of_nonprim(n,m,c,Core.supported_origin(n,m,sup,c)))
    ))
  +ok3: {b3 == True{} : Bool} =
    Core.certify_pair_grid(0n,n,m,pr,sr,c => o => hbad =>
      Correctness.false_absurd(Core.wf_pair_clause(0n,n,m,pr,sr,c,o),hbad,
        Core.imp_complete_false(
          DecideWF.same_prim_origin(Core.row_origin(n,m,c),Core.row_origin(n,m,o)),
          Core.idx_eq(n,c,o),
          same_prim_false_of_nonprim(Core.row_origin(n,m,c),Core.row_origin(n,m,o),
            Core.supported_origin(n,m,sup,c)))))
  +ok5: {b5 == True{} : Bool} =
    Core.certify_pair_grid(1n,n,m,pr,sr,c => o => hbad =>
      Core.imp_refute(
        Bool.and(Core.opt_idx_eq(n,Core.row_parent(n,m,c),Some{o}),Core.row_abstract(n,m,c)),
        Core.row_abstract(n,m,o),hbad,
        hand => (
          +hpar: {Core.row_parent(n,m,c) == Some{o} : Maybe<&2,Index.At(n)>} =
            Core.opt_idx_eq_sound(n,Core.row_parent(n,m,c),Some{o},
              Lookup.and_left(Core.opt_idx_eq(n,Core.row_parent(n,m,c),Some{o}),
                Core.row_abstract(n,m,c),hand))
          +habs: {Core.row_abstract(n,m,c) == True{} : Bool} =
            Lookup.and_right(Core.opt_idx_eq(n,Core.row_parent(n,m,c),Some{o}),
              Core.row_abstract(n,m,c),hand)
          +hnone: {Core.row_parent(n,m,c) == None{} : Maybe<&2,Index.At(n)>} =
            Core.supported_abstract_parent_none(n,m,sup,c,habs)
          Lookup.none_some_absurd(Index.At(n),{Core.row_abstract(n,m,o) == True{} : Bool},o,
            Equal.trans(Maybe<&2,Index.At(n)>,None{},Core.row_parent(n,m,c),Some{o},
              Equal.sym(Maybe<&2,Index.At(n)>,Core.row_parent(n,m,c),None{},hnone),hpar))
        )))
  +ok6: {b6 == True{} : Bool} =
    Core.certify_pair_grid(2n,n,m,pr,sr,c => o => hbad =>
      Core.imp_refute(Core.opt_idx_eq(n,Core.row_super(n,m,c),Some{o}),
        Kinds.check(FamilyRef.kind(Index.At(n),Core.row_ref(n,m,c)),
          FamilyRef.kind(Index.At(n),Core.row_ref(n,m,o))),hbad,
        hsup => wf_inh_kind_of_sup(n,m,sup,c,o,
          Core.supported_super(n,m,sup,c,o,
            Core.opt_idx_eq_sound(n,Core.row_super(n,m,c),Some{o},hsup)))))
  +ok7: {b7 == True{} : Bool} =
    Core.certify_pair_grid(3n,n,m,pr,sr,c => o => hbad =>
      Core.imp_refute(
        Bool.and(Core.opt_idx_eq(n,Core.row_super(n,m,c),Some{o}),
          Bool.not(Core.is_none_idx(n,Core.row_parent(n,m,o)))),
        Core.opt_idx_eq(n,Core.row_parent(n,m,c),Core.row_parent(n,m,o)),hbad,
        hand => (
          +hsup: {Core.row_super(n,m,c) == Some{o} : Maybe<&2,Index.At(n)>} =
            Core.opt_idx_eq_sound(n,Core.row_super(n,m,c),Some{o},
              Lookup.and_left(Core.opt_idx_eq(n,Core.row_super(n,m,c),Some{o}),
                Bool.not(Core.is_none_idx(n,Core.row_parent(n,m,o))),hand))
          +hnot_none: {Bool.not(Core.is_none_idx(n,Core.row_parent(n,m,o))) == True{} : Bool} =
            Lookup.and_right(Core.opt_idx_eq(n,Core.row_super(n,m,c),Some{o}),
              Bool.not(Core.is_none_idx(n,Core.row_parent(n,m,o))),hand)
          Index.absurd({Core.opt_idx_eq(n,Core.row_parent(n,m,c),Core.row_parent(n,m,o)) == True{} : Bool},
            wf_inh_parent_absurd(n,m,sup,c,o,Core.supported_super(n,m,sup,c,o,hsup),hnot_none))
        )))
  +j11: {Bool.and(b11,b12) == True{} : Bool} = Lookup.and_join(b11,b12,ok11,ok12)
  +j10: {Bool.and(b10,Bool.and(b11,b12)) == True{} : Bool} = Lookup.and_join(b10,Bool.and(b11,b12),ok10,j11)
  +j9: {Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))) == True{} : Bool} =
    Lookup.and_join(b9,Bool.and(b10,Bool.and(b11,b12)),ok9,j10)
  +j8: {Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))) == True{} : Bool} =
    Lookup.and_join(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))),ok8,j9)
  +j7: {Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))) == True{} : Bool} =
    Lookup.and_join(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))),ok7,j8)
  +j6: {Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))) == True{} : Bool} =
    Lookup.and_join(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))),ok6,j7)
  +j5: {Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))) == True{} : Bool} =
    Lookup.and_join(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))),ok5,j6)
  +j4: {Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))))) == True{} : Bool} =
    Lookup.and_join(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))),ok4,j5)
  +j3: {Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))))) == True{} : Bool} =
    Lookup.and_join(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))))),ok3,j4)
  +j2: {Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))))))) == True{} : Bool} =
    Lookup.and_join(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))))),ok2,j3)
  +j1: {Bool.and(b1,Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))))))) == True{} : Bool} =
    Lookup.and_join(b1,Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12)))))))))),ok1,j2)
  Core.WellFormed{pr,sr,
    Lookup.and_join(b0,Bool.and(b1,Bool.and(b2,Bool.and(b3,Bool.and(b4,Bool.and(b5,Bool.and(b6,Bool.and(b7,Bool.and(b8,Bool.and(b9,Bool.and(b10,Bool.and(b11,b12))))))))))),ok0,j1)}

# Law 4: certificate_exists
def canonical_unused_at(+n: Nat, +m: Core.Core<n>, +d: Index.At(n)) -> Bool:
  Bool.and(Core.row_abstract(n,m,d),
    Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,Core.indices_vec(n))))

def canonical_unused_vec(+len: Nat, +n: Nat, +m: Core.Core<n>,
    +ds: Finite.Vec(Index.At(n),len)) -> Finite.Vec(Bool,len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ds:
        case Finite.Cell{d,rest}:
          Finite.Cell{canonical_unused_at(n,m,d),canonical_unused_vec(p,n,m,rest)}

def get_canonical_unused_vec(+len: Nat, +n: Nat, +m: Core.Core<n>,
    +ds: Finite.Vec(Index.At(n),len), +i: Index.At(len)) ->
    {Finite.get(Bool,len,canonical_unused_vec(len,n,m,ds),i) ==
     canonical_unused_at(n,m,Finite.get(Index.At(n),len,ds,i)) : Bool}:
  match len:
    case 0n:
      Index.absurd(
        {Finite.get(Bool,0n,canonical_unused_vec(0n,n,m,ds),i) ==
         canonical_unused_at(n,m,Finite.get(Index.At(n),0n,ds,i)) : Bool},i)
    case 1n+p:
      match ds:
        case Finite.Cell{d,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_canonical_unused_vec(p,n,m,rest,j)

def canonical_cert(+n: Nat, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>) -> CoreCertificate<n>:
  CoreCertificate{
    Core.wf_parent_ranks(n,m,wf),
    Core.wf_super_ranks(n,m,wf),
    canonical_unused_vec(n,n,m,Core.indices_vec(n))
  }

def canonical_unused_at_eq(+n: Nat, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +d: Index.At(n)) ->
    {unused_at(n,canonical_cert(n,m,wf),d) == canonical_unused_at(n,m,d) : Bool}:
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  Equal.trans(Bool,
    Finite.get(Bool,n,canonical_unused_vec(n,n,m,ivs),d),
    canonical_unused_at(n,m,Finite.get(Index.At(n),n,ivs,d)),
    canonical_unused_at(n,m,d),
    get_canonical_unused_vec(n,n,m,ivs,d),
    Equal.cong(Index.At(n),Bool,z => canonical_unused_at(n,m,z),
      Finite.get(Index.At(n),n,ivs,d),d,Core.get_indices_vec(n,d)))

def super_plus_tail(+n: Nat, +m: Core.Core<n>, +c: Index.At(n), +d: Index.At(n), +s: Index.At(n),
    +sp: Core.SuperPlus<n,m,c,d>,
    +hedge: {Core.row_super(n,m,d) == Some{s} : Maybe<&2,Index.At(n)>}) ->
    Core.SuperPlus<n,m,c,s>:
  match sp:
    case Core.SuperPlus{mid,edge_c,rest}:
      Core.SuperPlus{
        mid,
        edge_c,
        Core.ancestor_trans(n,m,mid,d,s,rest,
          Core.ancestor_step(n,m,d,s,s,hedge,Core.ancestor_refl(n,m,s)))
      }

def no_concrete_desc_elim(+n: Nat, +m: Core.Core<n>, +s: Index.At(n),
    +hno: {Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,s,Core.indices_vec(n))) == True{} : Bool},
    +c: Index.At(n), +hconc: {Core.row_abstract(n,m,c) == False{} : Bool},
    +hsp: Core.SuperPlus<n,m,c,s>) -> Empty:
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  +hget: {DecideWF.imp_bool(Bool.not(Core.row_abstract(n,m,Finite.get(Index.At(n),n,ivs,c))),
      Bool.not(Core.decide_super_plus(n,m,Finite.get(Index.At(n),n,ivs,c),s))) == True{} : Bool} =
    Equal.trans(Bool,
      DecideWF.imp_bool(Bool.not(Core.row_abstract(n,m,Finite.get(Index.At(n),n,ivs,c))),
        Bool.not(Core.decide_super_plus(n,m,Finite.get(Index.At(n),n,ivs,c),s))),
      Finite.get(Bool,n,Core.sup_no_concrete_desc_vec(n,n,m,s,ivs),c),True{},
      Equal.sym(Bool,Finite.get(Bool,n,Core.sup_no_concrete_desc_vec(n,n,m,s,ivs),c),
        DecideWF.imp_bool(Bool.not(Core.row_abstract(n,m,Finite.get(Index.At(n),n,ivs,c))),
          Bool.not(Core.decide_super_plus(n,m,Finite.get(Index.At(n),n,ivs,c),s))),
        Core.get_sup_no_concrete_desc_vec(n,n,m,s,ivs,c)),
      Core.vec_all_at(n,Core.sup_no_concrete_desc_vec(n,n,m,s,ivs),hno,c))
  +hc: {DecideWF.imp_bool(Bool.not(Core.row_abstract(n,m,c)),
      Bool.not(Core.decide_super_plus(n,m,c,s))) == True{} : Bool} =
    Equal.trans(Bool,
      DecideWF.imp_bool(Bool.not(Core.row_abstract(n,m,c)),Bool.not(Core.decide_super_plus(n,m,c,s))),
      DecideWF.imp_bool(Bool.not(Core.row_abstract(n,m,Finite.get(Index.At(n),n,ivs,c))),
        Bool.not(Core.decide_super_plus(n,m,Finite.get(Index.At(n),n,ivs,c),s))),True{},
      Equal.cong(Index.At(n),Bool,
        x => DecideWF.imp_bool(Bool.not(Core.row_abstract(n,m,x)),Bool.not(Core.decide_super_plus(n,m,x,s))),
        c,Finite.get(Index.At(n),n,ivs,c),
        Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,c),c,Core.get_indices_vec(n,c))),
      hget)
  +hnot_sp: {Bool.not(Core.decide_super_plus(n,m,c,s)) == True{} : Bool} =
    DecideWF.imp_sound(Bool.not(Core.row_abstract(n,m,c)),
      Bool.not(Core.decide_super_plus(n,m,c,s)),hc,
      Equal.cong(Bool,Bool,Bool.not,Core.row_abstract(n,m,c),False{},hconc))
  Correctness.not_sound(Core.decide_super_plus(n,m,c,s),hnot_sp,
    Core.super_plus_decide_complete(n,m,c,s,hsp))

def bool_true_of_not_false(+b: Bool, +val: Bool, hval: {b == val : Bool},
    nf: {b == False{} : Bool} -> Empty) -> {b == True{} : Bool}:
  match val:
    case True{}: hval
    case False{}: Index.absurd({b == True{} : Bool},nf(hval))

def cert_abs_mult_step(+n: Nat, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +d: Index.At(n), +habs: {Core.row_abstract(n,m,d) == True{} : Bool},
    sp: Either<&2,&2,{DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()) == True{} : Bool},
      {Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
        Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,Core.indices_vec(n)))) == True{} : Bool}>) ->
    {Bool.or(DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()),
       Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
         unused_at(n,canonical_cert(n,m,wf),d))) == True{} : Bool}:
  match sp:
    case Inl{hunr}:
      +k: CoreCertificate<n> = canonical_cert(n,m,wf)
      Core.or_left_true(DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()),
        Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),unused_at(n,k,d)),
        hunr)
    case Inr{hzn}:
      +k: CoreCertificate<n> = canonical_cert(n,m,wf)
      +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
      +hzn: {Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
        Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs))) == True{} : Bool} = hzn
      +hz: {DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()) == True{} : Bool} =
        Lookup.and_left(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
          Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs)),hzn)
      +hno: {Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs)) == True{} : Bool} =
        Lookup.and_right(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
          Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs)),hzn)
      +hud: {unused_at(n,k,d) == True{} : Bool} =
        Equal.trans(Bool,unused_at(n,k,d),canonical_unused_at(n,m,d),True{},
          canonical_unused_at_eq(n,m,wf,d),
          Lookup.and_join(Core.row_abstract(n,m,d),
            Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs)),habs,hno))
      Core.or_right_true(DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()),
        Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),unused_at(n,k,d)),
        Lookup.and_join(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
          unused_at(n,k,d),hz,hud))

def cert_unused_closed_step(+n: Nat, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +d: Index.At(n), +sup_opt: Maybe<&2,Index.At(n)>,
    +hsup: {Core.row_super(n,m,d) == sup_opt : Maybe<&2,Index.At(n)>}) ->
    {adm_unused_closed_opt(n,canonical_cert(n,m,wf),d,sup_opt) == True{} : Bool}:
  match sup_opt:
    case None{}: {==}
    case Some{s}:
      +k: CoreCertificate<n> = canonical_cert(n,m,wf)
      +s: Index.At(n) = s
      +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
      Correctness.imp_complete(unused_at(n,k,s),unused_at(n,k,d),
        hus => (
          +hcs: {canonical_unused_at(n,m,s) == True{} : Bool} =
            Equal.trans(Bool,canonical_unused_at(n,m,s),unused_at(n,k,s),True{},
              Equal.sym(Bool,unused_at(n,k,s),canonical_unused_at(n,m,s),
                canonical_unused_at_eq(n,m,wf,s)),hus)
          +hno_s: {Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,s,ivs)) == True{} : Bool} =
            Lookup.and_right(Core.row_abstract(n,m,s),
              Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,s,ivs)),hcs)
          +habs_d: {Core.row_abstract(n,m,d) == True{} : Bool} =
            bool_true_of_not_false(Core.row_abstract(n,m,d),Core.row_abstract(n,m,d),{==},
              hconc_d => no_concrete_desc_elim(n,m,s,hno_s,d,hconc_d,Core.super_plus_one(n,m,d,s,hsup)))
          +hno_d: {Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs)) == True{} : Bool} =
            Core.vec_certify_all(n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs),i => hbad => (
              +c: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
              +hfalse: {DecideWF.imp_bool(Bool.not(Core.row_abstract(n,m,c)),
                  Bool.not(Core.decide_super_plus(n,m,c,d))) == False{} : Bool} =
                Equal.trans(Bool,
                  DecideWF.imp_bool(Bool.not(Core.row_abstract(n,m,c)),
                    Bool.not(Core.decide_super_plus(n,m,c,d))),
                  Finite.get(Bool,n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs),i),False{},
                  Equal.sym(Bool,Finite.get(Bool,n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs),i),
                    DecideWF.imp_bool(Bool.not(Core.row_abstract(n,m,c)),
                      Bool.not(Core.decide_super_plus(n,m,c,d))),
                    Core.get_sup_no_concrete_desc_vec(n,n,m,d,ivs,i)),
                  hbad)
              Core.imp_refute(Bool.not(Core.row_abstract(n,m,c)),
                Bool.not(Core.decide_super_plus(n,m,c,d)),hfalse,
                hnot_abs => Core.ne_true_not_bool_sp(n,m,c,d,Core.decide_super_plus(n,m,c,d),{==},
                  hsp_cd => no_concrete_desc_elim(n,m,s,hno_s,c,
                    Core.not_true_to_false(Core.row_abstract(n,m,c),hnot_abs),
                    super_plus_tail(n,m,c,d,s,hsp_cd,hsup))))
            ))
          Equal.trans(Bool,unused_at(n,k,d),canonical_unused_at(n,m,d),True{},
            canonical_unused_at_eq(n,m,wf,d),
            Lookup.and_join(Core.row_abstract(n,m,d),
              Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs)),habs_d,hno_d))
        ))

# [proof->req~clafer-effective-core~1]
def certificate_exists(+n: Nat, +m: Core.Core<n>,
    +wf: Core.WellFormed<n,m>, +sup: Core.Supported<n,m>) ->
    (&k: CoreCertificate<n> ->
      ({core_checks_bool(n,m,k) == True{} : Bool} &
       {support_checks_bool(n,m,k) == True{} : Bool})):
  +k: CoreCertificate<n> = canonical_cert(n,m,wf)
  +pr: Finite.Vec(Nat,n) = Core.wf_parent_ranks(n,m,wf)
  +sr: Finite.Vec(Nat,n) = Core.wf_super_ranks(n,m,wf)
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  # Extract the 8 core clauses from Core.wf_ok.
  +b0: Bool = Core.vec_all_true(n,Core.wf_root_origin_vec(n,n,m,ivs))
  +b1: Bool = Core.wf_root_shape_bool(n,m)
  +b2: Bool = Core.vec_all_true(n,Core.wf_prim_shape_vec(n,n,m,ivs))
  +b3: Bool = Core.wf_pair_grid_bool(0n,n,m,pr,sr)
  +b4: Bool = Core.vec_all_true(n,Core.wf_parentless_abs_vec(n,n,m,ivs))
  +b5: Bool = Core.wf_pair_grid_bool(1n,n,m,pr,sr)
  +b6: Bool = Core.wf_pair_grid_bool(2n,n,m,pr,sr)
  +b7: Bool = Core.wf_pair_grid_bool(3n,n,m,pr,sr)
  +b8: Bool = Core.wf_pair_grid_bool(4n,n,m,pr,sr)
  +b9: Bool = Core.wf_pair_grid_bool(5n,n,m,pr,sr)
  +b10: Bool = Core.vec_all_true(n,Core.wf_mult_bounds_vec(n,n,m,ivs))
  +b11: Bool = Core.wf_pair_grid_bool(6n,n,m,pr,sr)
  +b12: Bool = Core.vec_all_true(n,Core.wf_group_bounds_vec(n,n,m,ivs))
  +t11: Bool = Bool.and(b11,b12)
  +t10: Bool = Bool.and(b10,t11)
  +t9: Bool = Bool.and(b9,t10)
  +t8: Bool = Bool.and(b8,t9)
  +t7: Bool = Bool.and(b7,t8)
  +t6: Bool = Bool.and(b6,t7)
  +t5: Bool = Bool.and(b5,t6)
  +t4: Bool = Bool.and(b4,t5)
  +t3: Bool = Bool.and(b3,t4)
  +t2: Bool = Bool.and(b2,t3)
  +t1: Bool = Bool.and(b1,t2)
  +wf_ok: {Core.check_core_wf(n,m,pr,sr) == True{} : Bool} = Core.wf_ok(n,m,wf)
  +hb0: {b0 == True{} : Bool} = Lookup.and_left(b0,t1,wf_ok)
  +ht1: {t1 == True{} : Bool} = Lookup.and_right(b0,t1,wf_ok)
  +hb1: {b1 == True{} : Bool} = Lookup.and_left(b1,t2,ht1)
  +ht2: {t2 == True{} : Bool} = Lookup.and_right(b1,t2,ht1)
  +ht3: {t3 == True{} : Bool} = Lookup.and_right(b2,t3,ht2)
  +ht4: {t4 == True{} : Bool} = Lookup.and_right(b3,t4,ht3)
  +hb4: {b4 == True{} : Bool} = Lookup.and_left(b4,t5,ht4)
  +ht5: {t5 == True{} : Bool} = Lookup.and_right(b4,t5,ht4)
  +ht6: {t6 == True{} : Bool} = Lookup.and_right(b5,t6,ht5)
  +ht7: {t7 == True{} : Bool} = Lookup.and_right(b6,t7,ht6)
  +ht8: {t8 == True{} : Bool} = Lookup.and_right(b7,t8,ht7)
  +hb8: {b8 == True{} : Bool} = Lookup.and_left(b8,t9,ht8)
  +ht9: {t9 == True{} : Bool} = Lookup.and_right(b8,t9,ht8)
  +hb9: {b9 == True{} : Bool} = Lookup.and_left(b9,t10,ht9)
  +ht10: {t10 == True{} : Bool} = Lookup.and_right(b9,t10,ht9)
  +hb10: {b10 == True{} : Bool} = Lookup.and_left(b10,t11,ht10)
  +ht11: {t11 == True{} : Bool} = Lookup.and_right(b10,t11,ht10)
  +hb11: {b11 == True{} : Bool} = Lookup.and_left(b11,b12,ht11)
  +hb12: {b12 == True{} : Bool} = Lookup.and_right(b11,b12,ht11)
  +hcore: {core_checks_bool(n,m,k) == True{} : Bool} =
    Lookup.and_join(b11,Bool.and(b0,Bool.and(b1,Bool.and(b8,Bool.and(b9,Bool.and(Bool.and(b10,b12),b4))))),hb11,
      Lookup.and_join(b0,Bool.and(b1,Bool.and(b8,Bool.and(b9,Bool.and(Bool.and(b10,b12),b4)))),hb0,
        Lookup.and_join(b1,Bool.and(b8,Bool.and(b9,Bool.and(Bool.and(b10,b12),b4))),hb1,
          Lookup.and_join(b8,Bool.and(b9,Bool.and(Bool.and(b10,b12),b4)),hb8,
            Lookup.and_join(b9,Bool.and(Bool.and(b10,b12),b4),hb9,
              Lookup.and_join(Bool.and(b10,b12),b4,Lookup.and_join(b10,b12,hb10,hb12),hb4))))))
  # Extract clauses 0, 1, 2, 3, 4 from Core.sup_ok.
  +s0: Bool = Core.sup_tag_all_bool(0n,n,m)
  +s1: Bool = Core.sup_tag_all_bool(1n,n,m)
  +s2: Bool = Core.sup_tag_all_bool(2n,n,m)
  +s3: Bool = Core.sup_tag_all_bool(3n,n,m)
  +s4: Bool = Core.sup_tag_all_bool(4n,n,m)
  +sr3: Bool = Bool.and(s3,s4)
  +sr2: Bool = Bool.and(s2,sr3)
  +sr1: Bool = Bool.and(s1,sr2)
  +sok: {Core.check_core_supported(n,m) == True{} : Bool} = Core.sup_ok(n,m,sup)
  +hs0: {s0 == True{} : Bool} = Lookup.and_left(s0,sr1,sok)
  +hsr1: {sr1 == True{} : Bool} = Lookup.and_right(s0,sr1,sok)
  +hs1: {s1 == True{} : Bool} = Lookup.and_left(s1,sr2,hsr1)
  +hsr2: {sr2 == True{} : Bool} = Lookup.and_right(s1,sr2,hsr1)
  +hs2: {s2 == True{} : Bool} = Lookup.and_left(s2,sr3,hsr2)
  +hsr3: {sr3 == True{} : Bool} = Lookup.and_right(s2,sr3,hsr2)
  +hs3: {s3 == True{} : Bool} = Lookup.and_left(s3,s4,hsr3)
  +hs4: {s4 == True{} : Bool} = Lookup.and_right(s3,s4,hsr3)
  # Certify certificate-backed support clauses 0 (abs), 1 (unused->abs), 2 (unused closed).
  +ha0: {adm_tag_all_bool(0n,n,m,k) == True{} : Bool} =
    adm_tag_certify(0n,n,m,k,d =>
      Correctness.imp_complete(Core.row_abstract(n,m,d),adm_abs_body_bool(n,m,k,d),
        habs => (
          +hbody: {Core.sup_abs_body_bool(n,m,d) == True{} : Bool} =
            DecideWF.imp_sound(Core.row_abstract(n,m,d),Core.sup_abs_body_bool(n,m,d),
              Core.sup_tag_at(1n,n,m,hs1,d),habs)
          +p1: Bool = Core.is_none_idx(n,Core.row_parent(n,m,d))
          +p2: Bool = Core.ref_is_basic(n,Core.row_ref(n,m,d))
          +p3: Bool = Core.vec_all_true(n,Core.sup_no_child_vec(n,n,m,d,ivs))
          +p4: Bool = DecideWF.range_eq(Core.group_at(n,m,d),Defaults.unrestricted())
          +p5b: Bool = Bool.or(DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()),
            Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
              Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs))))
          +p5a: Bool = Bool.or(DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()),
            Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
              unused_at(n,k,d)))
          +a4: Bool = Bool.and(p4,p5b)
          +a3: Bool = Bool.and(p3,a4)
          +a2: Bool = Bool.and(p2,a3)
          +hp1: {p1 == True{} : Bool} = Lookup.and_left(p1,a2,hbody)
          +ha2: {a2 == True{} : Bool} = Lookup.and_right(p1,a2,hbody)
          +hp2: {p2 == True{} : Bool} = Lookup.and_left(p2,a3,ha2)
          +ha3: {a3 == True{} : Bool} = Lookup.and_right(p2,a3,ha2)
          +hp3: {p3 == True{} : Bool} = Lookup.and_left(p3,a4,ha3)
          +ha4: {a4 == True{} : Bool} = Lookup.and_right(p3,a4,ha3)
          +hp4: {p4 == True{} : Bool} = Lookup.and_left(p4,p5b,ha4)
          +hp5b: {p5b == True{} : Bool} = Lookup.and_right(p4,p5b,ha4)
          +hp5a: {p5a == True{} : Bool} =
            cert_abs_mult_step(n,m,wf,d,habs,
              Correctness.or_split(DecideWF.range_eq(Core.row_mult(n,m,d),Defaults.unrestricted()),
                Bool.and(DecideWF.range_eq(Core.row_mult(n,m,d),Core.zero_zero_range()),
                  Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs))),hp5b))
          Lookup.and_join(p1,Bool.and(p2,Bool.and(p3,Bool.and(p4,p5a))),hp1,
            Lookup.and_join(p2,Bool.and(p3,Bool.and(p4,p5a)),hp2,
              Lookup.and_join(p3,Bool.and(p4,p5a),hp3,
                Lookup.and_join(p4,p5a,hp4,hp5a))))
        )))
  +ha1: {adm_tag_all_bool(1n,n,m,k) == True{} : Bool} =
    adm_tag_certify(1n,n,m,k,d =>
      Correctness.imp_complete(unused_at(n,k,d),Core.row_abstract(n,m,d),
        hud => Lookup.and_left(Core.row_abstract(n,m,d),
          Core.vec_all_true(n,Core.sup_no_concrete_desc_vec(n,n,m,d,ivs)),
          Equal.trans(Bool,canonical_unused_at(n,m,d),unused_at(n,k,d),True{},
            Equal.sym(Bool,unused_at(n,k,d),canonical_unused_at(n,m,d),
              canonical_unused_at_eq(n,m,wf,d)),hud))))
  +ha2: {adm_tag_all_bool(2n,n,m,k) == True{} : Bool} =
    adm_tag_certify(2n,n,m,k,d =>
      cert_unused_closed_step(n,m,wf,d,Core.row_super(n,m,d),{==}))
  +hsup_all: {support_checks_bool(n,m,k) == True{} : Bool} =
    Lookup.and_join(s0,
      Bool.and(adm_tag_all_bool(0n,n,m,k),
      Bool.and(s2,Bool.and(s3,Bool.and(s4,Bool.and(adm_tag_all_bool(1n,n,m,k),adm_tag_all_bool(2n,n,m,k)))))),hs0,
      Lookup.and_join(adm_tag_all_bool(0n,n,m,k),
        Bool.and(s2,Bool.and(s3,Bool.and(s4,Bool.and(adm_tag_all_bool(1n,n,m,k),adm_tag_all_bool(2n,n,m,k))))),ha0,
        Lookup.and_join(s2,
          Bool.and(s3,Bool.and(s4,Bool.and(adm_tag_all_bool(1n,n,m,k),adm_tag_all_bool(2n,n,m,k)))),hs2,
          Lookup.and_join(s3,
            Bool.and(s4,Bool.and(adm_tag_all_bool(1n,n,m,k),adm_tag_all_bool(2n,n,m,k))),hs3,
            Lookup.and_join(s4,Bool.and(adm_tag_all_bool(1n,n,m,k),adm_tag_all_bool(2n,n,m,k)),hs4,
              Lookup.and_join(adm_tag_all_bool(1n,n,m,k),adm_tag_all_bool(2n,n,m,k),ha1,ha2))))))
  (k,(hcore,hsup_all))

# ============================================================================
# Section 3: Deterministic `run` Entrypoint & End-to-End Laws
# ============================================================================

# [impl->req~clafer-finite-checker~1]
type RunResult is Data:
  MalformedCore{}
  UnsupportedOrInvalidCertificate{}
  CandidateResult{+res: Protocol.VerifyResult}

def run_support_branch(+n: Nat, +m: Core.Core<n>, +r: Protocol.RawCandidate,
    sup_ok: Bool) -> RunResult:
  match sup_ok:
    case False{}: UnsupportedOrInvalidCertificate{}
    case True{}: CandidateResult{Protocol.verify(n,m,r)}

def run_core_branch(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +r: Protocol.RawCandidate, core_ok: Bool) -> RunResult:
  match core_ok:
    case False{}: MalformedCore{}
    case True{}: run_support_branch(n,m,r,support_checks_bool(n,m,k))

# [impl->req~clafer-finite-checker~1]
def run(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>, +r: Protocol.RawCandidate) -> RunResult:
  run_core_branch(n,m,k,r,core_checks_bool(n,m,k))

def unwrap_candidate_result(rr: RunResult, fallback: Protocol.VerifyResult) -> Protocol.VerifyResult:
  match rr:
    case MalformedCore{}: fallback
    case UnsupportedOrInvalidCertificate{}: fallback
    case CandidateResult{res}: res

def candidate_result_inj(+a: Protocol.VerifyResult, +b: Protocol.VerifyResult,
    eq: {CandidateResult{a} == CandidateResult{b} : RunResult}) ->
    {a == b : Protocol.VerifyResult}:
  Equal.cong(RunResult,Protocol.VerifyResult,rr => unwrap_candidate_result(rr,a),
    CandidateResult{a},CandidateResult{b},eq)

def run_admitted_eq(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>, +r: Protocol.RawCandidate,
    +hc: {core_checks_bool(n,m,k) == True{} : Bool},
    +hs: {support_checks_bool(n,m,k) == True{} : Bool}) ->
    {run(n,m,k,r) == CandidateResult{Protocol.verify(n,m,r)} : RunResult}:
  Equal.trans(RunResult,
    run(n,m,k,r),
    run_support_branch(n,m,r,support_checks_bool(n,m,k)),
    CandidateResult{Protocol.verify(n,m,r)},
    Equal.cong(Bool,RunResult,b => run_core_branch(n,m,k,r,b),
      core_checks_bool(n,m,k),True{},hc),
    Equal.cong(Bool,RunResult,b => run_support_branch(n,m,r,b),
      support_checks_bool(n,m,k),True{},hs))

# Law 5: unsupported_rejected
# [proof->req~clafer-finite-checker~1]
def unsupported_rejected(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>,
    +r: Protocol.RawCandidate,
    +hc: {core_checks_bool(n,m,k) == True{} : Bool},
    nsup: Core.Supported<n,m> -> Empty) ->
    {run(n,m,k,r) == UnsupportedOrInvalidCertificate{} : RunResult}:
  +hs_false: {support_checks_bool(n,m,k) == False{} : Bool} =
    Correctness.bool_eq_false_of_not_true(support_checks_bool(n,m,k),
      support_checks_bool(n,m,k),{==},
      hok => nsup(admitted_supported(n,m,k,hok)))
  Equal.trans(RunResult,
    run(n,m,k,r),
    run_support_branch(n,m,r,support_checks_bool(n,m,k)),
    UnsupportedOrInvalidCertificate{},
    Equal.cong(Bool,RunResult,b => run_core_branch(n,m,k,r,b),
      core_checks_bool(n,m,k),True{},hc),
    Equal.cong(Bool,RunResult,b => run_support_branch(n,m,r,b),
      support_checks_bool(n,m,k),False{},hs_false))

# Law 6: run_sound
# [proof->req~clafer-finite-checker~1]
def run_sound(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>, +r: Protocol.RawCandidate,
    +hc: {core_checks_bool(n,m,k) == True{} : Bool},
    +hs: {support_checks_bool(n,m,k) == True{} : Bool},
    +h: Protocol.TablesValid<n,m,r>,
    typed: Structural.Typed(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
        Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h)))),
    +hrun: {run(n,m,k,r) == CandidateResult{Protocol.Satisfies{}} : RunResult}) ->
    Structural.StructuralSatisfies<n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
        Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h)))>:
  +hver: {Protocol.verify(n,m,r) == Protocol.Satisfies{} : Protocol.VerifyResult} =
    candidate_result_inj(Protocol.verify(n,m,r),Protocol.Satisfies{},
      Equal.trans(RunResult,CandidateResult{Protocol.verify(n,m,r)},run(n,m,k,r),
        CandidateResult{Protocol.Satisfies{}},
        Equal.sym(RunResult,run(n,m,k,r),CandidateResult{Protocol.verify(n,m,r)},
          run_admitted_eq(n,m,k,r,hc,hs)),
        hrun))
  Protocol.verify_sound(n,m,admitted_well_formed(n,m,k,hc,hs),admitted_supported(n,m,k,hs),
    r,h,typed,hver)

# Law 7: run_complete
# [proof->req~clafer-finite-checker~1]
def run_complete(+n: Nat, +m: Core.Core<n>, +k: CoreCertificate<n>, +r: Protocol.RawCandidate,
    +hc: {core_checks_bool(n,m,k) == True{} : Bool},
    +hs: {support_checks_bool(n,m,k) == True{} : Bool},
    +h: Protocol.TablesValid<n,m,r>,
    typed: Structural.Typed(n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
        Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h)))),
    sat: Structural.StructuralSatisfies<n,Index.At(List.length(&2,Nat,Protocol.raw_objects(r))),m,
      Candidate.realize(n,List.length(&2,Nat,Protocol.raw_objects(r)),
        Protocol.decode(n,m,r,Protocol.tables_root(n,m,r,h)))>) ->
    {run(n,m,k,r) == CandidateResult{Protocol.Satisfies{}} : RunResult}:
  Equal.trans(RunResult,run(n,m,k,r),CandidateResult{Protocol.verify(n,m,r)},
    CandidateResult{Protocol.Satisfies{}},
    run_admitted_eq(n,m,k,r,hc,hs),
    Equal.cong(Protocol.VerifyResult,RunResult,res => CandidateResult{res},
      Protocol.verify(n,m,r),Protocol.Satisfies{},
      Protocol.verify_complete(n,m,admitted_well_formed(n,m,k,hc,hs),
        admitted_supported(n,m,k,hs),r,h,typed,sat)))
