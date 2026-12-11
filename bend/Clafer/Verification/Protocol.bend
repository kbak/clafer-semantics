import Base
import ../../Common/Logic.bend as Logic
import ../../Common/Nat.bend as NatLib
import ../../Common/Fin.bend as FinLib
import ../../Common/List.bend as ListLib
import ../../DPGraph/Span.bend as Span
import ../../DPGraph/Predicates.bend as Predicates
import ../Core/Syntax.bend as Syntax
import ../Core/MCS.bend as MCS
import ../Core/Groups.bend as Groups
import ./Semantics.bend as Semantics
import ./Finite.bend as Finite

# Deterministic finite table protocol and checked core admission certificates
# (SoSyM §§5.3–5.5, B.1/B.5, #49/#50 contract).
# Canonical Lean reference: Clafer/Verification/{Protocol,Admission,ProtocolProofs}.lean.

# ---------------------------------------------------------------------------
# Public protocol, error, certificate, and run-result Data types
# ---------------------------------------------------------------------------

# [impl->req~clafer-finite-checker~1]
type MemberRow is Data:
  MemberRow{+cls_id: Nat, +obj: Nat}

def member_cls_id(r: MemberRow) -> Nat:
  match r:
    case MemberRow{c, _}: c

def member_obj(r: MemberRow) -> Nat:
  match r:
    case MemberRow{_, o}: o

def member_row_eq(+a: MemberRow, +b: MemberRow) -> Bool:
  match a b:
    case MemberRow{c1, o1} MemberRow{c2, o2}:
      Bool.and(NatLib.nat_eq(c1, c2), NatLib.nat_eq(o1, o2))

# [impl->req~clafer-finite-checker~1]
type LinkRow is Data:
  LinkRow{+cls_id: Nat, +src: Nat, +tgt: Nat}

def link_cls_id(r: LinkRow) -> Nat:
  match r:
    case LinkRow{c, _, _}: c

def link_src(r: LinkRow) -> Nat:
  match r:
    case LinkRow{_, s, _}: s

def link_tgt(r: LinkRow) -> Nat:
  match r:
    case LinkRow{_, _, t}: t

def link_row_eq(+a: LinkRow, +b: LinkRow) -> Bool:
  match a b:
    case LinkRow{c1, s1, t1} LinkRow{c2, s2, t2}:
      Bool.and(NatLib.nat_eq(c1, c2),
        Bool.and(NatLib.nat_eq(s1, s2), NatLib.nat_eq(t1, t2)))

# [impl->req~clafer-finite-checker~1]
type RawCandidate is Data:
  RawCandidate{
    +objects: List<&2, Nat>,
    +root: Nat,
    +members: List<&2, MemberRow>,
    +containment: List<&2, LinkRow>,
    +references: List<&2, LinkRow>
  }

def raw_objects(r: RawCandidate) -> List<&2, Nat>:
  match r:
    case RawCandidate{objs, _, _, _, _}: objs

def raw_root(r: RawCandidate) -> Nat:
  match r:
    case RawCandidate{_, rt, _, _, _}: rt

def raw_members(r: RawCandidate) -> List<&2, MemberRow>:
  match r:
    case RawCandidate{_, _, ms, _, _}: ms

def raw_containment(r: RawCandidate) -> List<&2, LinkRow>:
  match r:
    case RawCandidate{_, _, _, cs, _}: cs

def raw_references(r: RawCandidate) -> List<&2, LinkRow>:
  match r:
    case RawCandidate{_, _, _, _, rs}: rs

# [impl->req~clafer-finite-checker~1]
type InputError is Data:
  EDuplicateObject{}
  EDuplicateMembership{}
  EDuplicateLink{}
  EMissingRoot{}
  EDanglingObject{}
  EUnknownClass{}
  EIllTyped{}

# [impl->req~clafer-finite-checker~1]
type VerifyResult is Data:
  VSatisfies{}
  VViolates{}
  VMalformed{+err: InputError}

# Stable numeric verdict codes aligned with tests/bend_clafer_verification_comparison.lean.
# [impl->req~clafer-finite-checker~1]
def verify_code(+r: VerifyResult) -> Nat:
  match r:
    case VSatisfies{}: 1n
    case VViolates{}: 0n
    case VMalformed{EDuplicateObject{}}: 2n
    case VMalformed{EDuplicateMembership{}}: 3n
    case VMalformed{EDuplicateLink{}}: 4n
    case VMalformed{EMissingRoot{}}: 5n
    case VMalformed{EDanglingObject{}}: 6n
    case VMalformed{EUnknownClass{}}: 7n
    case VMalformed{EIllTyped{}}: 8n

# [impl->req~clafer-effective-core~1]
type CoreCertificate<-n: Nat> is Data:
  CoreCertificate{
    +parent_rank: FinLib.Vec(Nat, n),
    +super_rank: FinLib.Vec(Nat, n),
    +unused: FinLib.Vec(Bool, n)
  }

def cert_parent_rank(-n: Nat, cert: CoreCertificate<n>) -> FinLib.Vec(Nat, n):
  match cert:
    case CoreCertificate{pr, _, _}: pr

def cert_super_rank(-n: Nat, cert: CoreCertificate<n>) -> FinLib.Vec(Nat, n):
  match cert:
    case CoreCertificate{_, sr, _}: sr

def cert_unused(-n: Nat, cert: CoreCertificate<n>) -> FinLib.Vec(Bool, n):
  match cert:
    case CoreCertificate{_, _, un}: un

def parent_rank_of(+n: Nat, +cert: CoreCertificate<n>, +d: FinLib.At(n)) -> Nat:
  FinLib.get(Nat, n, cert_parent_rank(n, cert), d)

def super_rank_of(+n: Nat, +cert: CoreCertificate<n>, +d: FinLib.At(n)) -> Nat:
  FinLib.get(Nat, n, cert_super_rank(n, cert), d)

def unused_of(+n: Nat, +cert: CoreCertificate<n>, +d: FinLib.At(n)) -> Bool:
  FinLib.get(Bool, n, cert_unused(n, cert), d)

# [impl->req~clafer-finite-checker~1]
type RunResult is Data:
  RUnsupportedCore{}
  RCandidate{+res: VerifyResult}

# ---------------------------------------------------------------------------
# Raw table validation, decoding, and deterministic protocol verify_raw
# ---------------------------------------------------------------------------

def mem_member(+x: MemberRow, +xs: List<&2, MemberRow>) -> Bool:
  match xs:
    case Nil{}: False{}
    case h <> t: Bool.or(member_row_eq(x, h), mem_member(x, t))

def nodup_members(+xs: List<&2, MemberRow>) -> Bool:
  match xs:
    case Nil{}: True{}
    case h <> t: Bool.and(Bool.not(mem_member(h, t)), nodup_members(t))

def mem_link(+x: LinkRow, +xs: List<&2, LinkRow>) -> Bool:
  match xs:
    case Nil{}: False{}
    case h <> t: Bool.or(link_row_eq(x, h), mem_link(x, t))

def nodup_links(+xs: List<&2, LinkRow>) -> Bool:
  match xs:
    case Nil{}: True{}
    case h <> t: Bool.and(Bool.not(mem_link(h, t)), nodup_links(t))

def members_classes_known(+n: Nat, +ids: FinLib.Vec(Nat, n), +ms: List<&2, MemberRow>) -> Bool:
  match ms:
    case Nil{}: True{}
    case h <> t:
      Bool.and(MCS.vec_mem_nat(n, member_cls_id(h), ids), members_classes_known(n, ids, t))

def links_classes_known(+n: Nat, +ids: FinLib.Vec(Nat, n), +ls: List<&2, LinkRow>) -> Bool:
  match ls:
    case Nil{}: True{}
    case h <> t:
      Bool.and(MCS.vec_mem_nat(n, link_cls_id(h), ids), links_classes_known(n, ids, t))

def all_classes_known(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate) -> Bool:
  +ids: FinLib.Vec(Nat, n) = MCS.core_ids(n, core)
  Bool.and(members_classes_known(n, ids, raw_members(raw)),
    Bool.and(links_classes_known(n, ids, raw_containment(raw)),
      links_classes_known(n, ids, raw_references(raw))))

def members_objects_known(+objs: List<&2, Nat>, +ms: List<&2, MemberRow>) -> Bool:
  match ms:
    case Nil{}: True{}
    case h <> t:
      Bool.and(ListLib.mem_nat(member_obj(h), objs), members_objects_known(objs, t))

def links_objects_known(+objs: List<&2, Nat>, +ls: List<&2, LinkRow>) -> Bool:
  match ls:
    case Nil{}: True{}
    case h <> t:
      Bool.and(
        Bool.and(ListLib.mem_nat(link_src(h), objs), ListLib.mem_nat(link_tgt(h), objs)),
        links_objects_known(objs, t))

def all_objects_known(+raw: RawCandidate) -> Bool:
  +objs: List<&2, Nat> = raw_objects(raw)
  Bool.and(members_objects_known(objs, raw_members(raw)),
    Bool.and(links_objects_known(objs, raw_containment(raw)),
      links_objects_known(objs, raw_references(raw))))

# [impl->req~clafer-finite-checker~1]
def tables_valid_bool(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate) -> Bool:
  Bool.and(ListLib.nodup_nat(raw_objects(raw)),
    Bool.and(ListLib.mem_nat(raw_root(raw), raw_objects(raw)),
      Bool.and(nodup_members(raw_members(raw)),
        Bool.and(Bool.and(nodup_links(raw_containment(raw)), nodup_links(raw_references(raw))),
          Bool.and(all_classes_known(n, core, raw),
            all_objects_known(raw))))))

def lift_maybe_next(+k: Nat, +m: Maybe<&2, FinLib.At(k)>) -> Maybe<&2, FinLib.At(1n+k)>:
  match m:
    case None{}: None{}
    case Some{j}: Some{FinLib.NextIndex{j}}

def find_nat_step(+k: Nat, +hit: Bool, +rest: Maybe<&2, FinLib.At(k)>) ->
    Maybe<&2, FinLib.At(1n+k)>:
  match hit:
    case True{}: Some{FinLib.ZeroIndex{}}
    case False{}: lift_maybe_next(k, rest)

def find_nat_at(+x: Nat, +xs: List<&2, Nat>) ->
    Maybe<&2, FinLib.At(List.length(&2, Nat, xs))>:
  match xs:
    case Nil{}: None{}
    case h <> t:
      find_nat_step(List.length(&2, Nat, t), NatLib.nat_eq(x, h), find_nat_at(x, t))

def build_head_row(+cid: Nat, +m: Nat, +objs: FinLib.Vec(Nat, m),
    +ms: List<&2, MemberRow>) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match objs:
        case FinLib.Cell{ox, tl}:
          FinLib.Cell{mem_member(MemberRow{cid, ox}, ms), build_head_row(cid, k, tl, ms)}

def build_head_rows(+m: Nat, +nu: Nat, +ids: FinLib.Vec(Nat, m),
    +objs: FinLib.Vec(Nat, nu), +ms: List<&2, MemberRow>) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match ids:
        case FinLib.Cell{cid, tl}:
          FinLib.Cell{build_head_row(cid, nu, objs, ms), build_head_rows(k, nu, tl, objs, ms)}

def build_link_row(+cid: Nat, +op: Nat, +m: Nat, +objs: FinLib.Vec(Nat, m),
    +ls: List<&2, LinkRow>) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match objs:
        case FinLib.Cell{ox, tl}:
          FinLib.Cell{mem_link(LinkRow{cid, op, ox}, ls), build_link_row(cid, op, k, tl, ls)}

def build_link_mat(+cid: Nat, +nu: Nat, +all_objs: FinLib.Vec(Nat, nu),
    +m: Nat, +ps: FinLib.Vec(Nat, m), +ls: List<&2, LinkRow>) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match ps:
        case FinLib.Cell{op, tl}:
          FinLib.Cell{build_link_row(cid, op, nu, all_objs, ls),
            build_link_mat(cid, nu, all_objs, k, tl, ls)}

def build_link_mats(+m: Nat, +nu: Nat, +ids: FinLib.Vec(Nat, m),
    +objs: FinLib.Vec(Nat, nu), +ls: List<&2, LinkRow>) ->
    FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match ids:
        case FinLib.Cell{cid, tl}:
          FinLib.Cell{build_link_mat(cid, nu, objs, nu, objs, ls),
            build_link_mats(k, nu, tl, objs, ls)}

def build_rel_from_raw(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate) ->
    Groups.RelConfig<n, List.length(&2, Nat, raw_objects(raw))>:
  +nu: Nat = List.length(&2, Nat, raw_objects(raw))
  +ov: FinLib.Vec(Nat, nu) = MCS.list_to_vec(Nat, raw_objects(raw))
  +ids: FinLib.Vec(Nat, n) = MCS.core_ids(n, core)
  Groups.RelConfig{
    build_head_rows(n, nu, ids, ov, raw_members(raw)),
    build_link_mats(n, nu, ids, ov, raw_containment(raw)),
    build_link_mats(n, nu, ids, ov, raw_references(raw))
  }

def decode_with_root(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate,
    +mroot: Maybe<&2, FinLib.At(List.length(&2, Nat, raw_objects(raw)))>) ->
    Maybe<&2, Semantics.FinCandidate<n, List.length(&2, Nat, raw_objects(raw))>>:
  match mroot:
    case None{}: None{}
    case Some{r}: Some{Semantics.FinCandidate{r, build_rel_from_raw(n, core, raw)}}

# [impl->req~clafer-finite-checker~1]
def decode_raw(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate) ->
    Maybe<&2, Semantics.FinCandidate<n, List.length(&2, Nat, raw_objects(raw))>>:
  decode_with_root(n, core, raw, find_nat_at(raw_root(raw), raw_objects(raw)))

def verify_step(+ok: Bool, +err: InputError, +next: VerifyResult) -> VerifyResult:
  match ok:
    case False{}: VMalformed{err}
    case True{}: next

def check_typed_and_valid(+typed_ok: Bool, +valid_ok: Bool) -> VerifyResult:
  match typed_ok:
    case False{}: VMalformed{EIllTyped{}}
    case True{}:
      match valid_ok:
        case True{}: VSatisfies{}
        case False{}: VViolates{}

def check_decoded(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +mcand: Maybe<&2, Semantics.FinCandidate<n, nu>>) -> VerifyResult:
  match mcand:
    case None{}: VMalformed{EMissingRoot{}}
    case Some{cand}:
      check_typed_and_valid(
        Semantics.typed_bool(n, nu, core, cand),
        Finite.check_candidate_bool(n, nu, core, cand))

# Fixed validation order matching Clafer/Verification/Protocol.lean:
# 1. objects nodup, 2. root in objects, 3. members nodup,
# 4. containment & references nodup, 5. all class IDs in core.ids,
# 6. all object IDs in objects, 7. decode & typed_bool, 8. check_candidate_bool.
# [impl->req~clafer-finite-checker~1]
def verify_raw(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate) -> VerifyResult:
  verify_step(ListLib.nodup_nat(raw_objects(raw)), EDuplicateObject{},
    verify_step(ListLib.mem_nat(raw_root(raw), raw_objects(raw)), EMissingRoot{},
      verify_step(nodup_members(raw_members(raw)), EDuplicateMembership{},
        verify_step(Bool.and(nodup_links(raw_containment(raw)), nodup_links(raw_references(raw))),
          EDuplicateLink{},
          verify_step(all_classes_known(n, core, raw), EUnknownClass{},
            verify_step(all_objects_known(raw), EDanglingObject{},
              check_decoded(n, List.length(&2, Nat, raw_objects(raw)), core,
                decode_raw(n, core, raw))))))))

# ---------------------------------------------------------------------------
# Protocol rejection and soundness/completeness proofs
# ---------------------------------------------------------------------------

def VerifyIsSat(r: VerifyResult) -> Data:
  match r:
    case VSatisfies{}: Unit
    case VViolates{}: Empty
    case VMalformed{_}: Empty

def verify_not_sat_empty(+r: VerifyResult, h: {r == VSatisfies{} : VerifyResult}) ->
    VerifyIsSat(r):
  %Equal.sym(VerifyResult, r, VSatisfies{}, h) : VerifyIsSat(_)
  Unit{}

def verify_violates_sat_absurd(h: {VViolates{} == VSatisfies{} : VerifyResult}, -R: Type) -> R:
  Empty.absurd(R, verify_not_sat_empty(VViolates{}, h))

def verify_malformed_sat_absurd(+e: InputError,
    h: {VMalformed{e} == VSatisfies{} : VerifyResult}, -R: Type) -> R:
  Empty.absurd(R, verify_not_sat_empty(VMalformed{e}, h))

def verify_step_satisfies(+ok: Bool, +err: InputError, +next: VerifyResult,
    h: {verify_step(ok, err, next) == VSatisfies{} : VerifyResult}) ->
    Logic.And({ok == True{} : Bool}, {next == VSatisfies{} : VerifyResult}):
  match ok:
    case False{}:
      verify_malformed_sat_absurd(err, h,
        Logic.And({False{} == True{} : Bool}, {next == VSatisfies{} : VerifyResult}))
    case True{}: ({==}, h)

def verify_step_true(+ok: Bool, +err: InputError, +next: VerifyResult,
    h: {ok == True{} : Bool}) -> {verify_step(ok, err, next) == next : VerifyResult}:
  %Equal.sym(Bool, ok, True{}, h) : {verify_step(_, err, next) == next : VerifyResult}
  {==}

def verify_step_chain(+ok: Bool, +err: InputError, +next: VerifyResult, +res: VerifyResult,
    hok: {ok == True{} : Bool}, hnext: {next == res : VerifyResult}) ->
    {verify_step(ok, err, next) == res : VerifyResult}:
  Equal.trans(VerifyResult, verify_step(ok, err, next), next, res,
    verify_step_true(ok, err, next, hok), hnext)

def verify_raw_when_tables_valid(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate,
    +htab: {tables_valid_bool(n, core, raw) == True{} : Bool}) ->
    {verify_raw(n, core, raw) ==
     check_decoded(n, List.length(&2, Nat, raw_objects(raw)), core, decode_raw(n, core, raw)) :
     VerifyResult}:
  +b1: Bool = ListLib.nodup_nat(raw_objects(raw))
  +b2: Bool = ListLib.mem_nat(raw_root(raw), raw_objects(raw))
  +b3: Bool = nodup_members(raw_members(raw))
  +b4: Bool = Bool.and(nodup_links(raw_containment(raw)), nodup_links(raw_references(raw)))
  +b5: Bool = all_classes_known(n, core, raw)
  +b6: Bool = all_objects_known(raw)
  +r5: Bool = Bool.and(b5, b6)
  +r4: Bool = Bool.and(b4, r5)
  +r3: Bool = Bool.and(b3, r4)
  +r2: Bool = Bool.and(b2, r3)
  +h2: {r2 == True{} : Bool} = Logic.and_right(b1, r2, htab)
  +h3: {r3 == True{} : Bool} = Logic.and_right(b2, r3, h2)
  +h4: {r4 == True{} : Bool} = Logic.and_right(b3, r4, h3)
  +h5: {r5 == True{} : Bool} = Logic.and_right(b4, r5, h4)
  +tail: VerifyResult =
    check_decoded(n, List.length(&2, Nat, raw_objects(raw)), core, decode_raw(n, core, raw))
  +s6: VerifyResult = verify_step(b6, EDanglingObject{}, tail)
  +s5: VerifyResult = verify_step(b5, EUnknownClass{}, s6)
  +s4: VerifyResult = verify_step(b4, EDuplicateLink{}, s5)
  +s3: VerifyResult = verify_step(b3, EDuplicateMembership{}, s4)
  +s2: VerifyResult = verify_step(b2, EMissingRoot{}, s3)
  verify_step_chain(b1, EDuplicateObject{}, s2, tail, Logic.and_left(b1, r2, htab),
    verify_step_chain(b2, EMissingRoot{}, s3, tail, Logic.and_left(b2, r3, h2),
      verify_step_chain(b3, EDuplicateMembership{}, s4, tail, Logic.and_left(b3, r4, h3),
        verify_step_chain(b4, EDuplicateLink{}, s5, tail, Logic.and_left(b4, r5, h4),
          verify_step_chain(b5, EUnknownClass{}, s6, tail, Logic.and_left(b5, b6, h5),
            verify_step_true(b6, EDanglingObject{}, tail, Logic.and_right(b5, b6, h5)))))))

# [proof->req~clafer-finite-checker~1]
def duplicate_objects_rejected(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate,
    h: {ListLib.nodup_nat(raw_objects(raw)) == False{} : Bool}) ->
    {verify_raw(n, core, raw) == VMalformed{EDuplicateObject{}} : VerifyResult}:
  %Equal.sym(Bool, ListLib.nodup_nat(raw_objects(raw)), False{}, h) :
    {verify_step(_, EDuplicateObject{},
      verify_step(ListLib.mem_nat(raw_root(raw), raw_objects(raw)), EMissingRoot{},
        verify_step(nodup_members(raw_members(raw)), EDuplicateMembership{},
          verify_step(Bool.and(nodup_links(raw_containment(raw)), nodup_links(raw_references(raw))),
            EDuplicateLink{},
            verify_step(all_classes_known(n, core, raw), EUnknownClass{},
              verify_step(all_objects_known(raw), EDanglingObject{},
                check_decoded(n, List.length(&2, Nat, raw_objects(raw)), core,
                  decode_raw(n, core, raw)))))))) == VMalformed{EDuplicateObject{}} : VerifyResult}
  {==}

# [proof->req~clafer-finite-checker~1]
def missing_root_rejected(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate,
    hnodup: {ListLib.nodup_nat(raw_objects(raw)) == True{} : Bool},
    hroot: {ListLib.mem_nat(raw_root(raw), raw_objects(raw)) == False{} : Bool}) ->
    {verify_raw(n, core, raw) == VMalformed{EMissingRoot{}} : VerifyResult}:
  %Equal.sym(Bool, ListLib.nodup_nat(raw_objects(raw)), True{}, hnodup) :
    {verify_step(_, EDuplicateObject{},
      verify_step(ListLib.mem_nat(raw_root(raw), raw_objects(raw)), EMissingRoot{},
        verify_step(nodup_members(raw_members(raw)), EDuplicateMembership{},
          verify_step(Bool.and(nodup_links(raw_containment(raw)), nodup_links(raw_references(raw))),
            EDuplicateLink{},
            verify_step(all_classes_known(n, core, raw), EUnknownClass{},
              verify_step(all_objects_known(raw), EDanglingObject{},
                check_decoded(n, List.length(&2, Nat, raw_objects(raw)), core,
                  decode_raw(n, core, raw)))))))) == VMalformed{EMissingRoot{}} : VerifyResult}
  %Equal.sym(Bool, ListLib.mem_nat(raw_root(raw), raw_objects(raw)), False{}, hroot) :
    {verify_step(_, EMissingRoot{},
      verify_step(nodup_members(raw_members(raw)), EDuplicateMembership{},
        verify_step(Bool.and(nodup_links(raw_containment(raw)), nodup_links(raw_references(raw))),
          EDuplicateLink{},
          verify_step(all_classes_known(n, core, raw), EUnknownClass{},
            verify_step(all_objects_known(raw), EDanglingObject{},
              check_decoded(n, List.length(&2, Nat, raw_objects(raw)), core,
                decode_raw(n, core, raw))))))) == VMalformed{EMissingRoot{}} : VerifyResult}
  {==}

# [proof->req~clafer-finite-checker~1]
def ill_typed_rejected(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate,
    +cand: Semantics.FinCandidate<n, List.length(&2, Nat, raw_objects(raw))>,
    +htab: {tables_valid_bool(n, core, raw) == True{} : Bool},
    +hdec: {decode_raw(n, core, raw) == Some{cand} :
      Maybe<&2, Semantics.FinCandidate<n, List.length(&2, Nat, raw_objects(raw))>>},
    +htyp: {Semantics.typed_bool(n, List.length(&2, Nat, raw_objects(raw)), core, cand) == False{} : Bool}) ->
    {verify_raw(n, core, raw) == VMalformed{EIllTyped{}} : VerifyResult}:
  +nu: Nat = List.length(&2, Nat, raw_objects(raw))
  Equal.trans(VerifyResult,
    verify_raw(n, core, raw),
    check_decoded(n, nu, core, decode_raw(n, core, raw)),
    VMalformed{EIllTyped{}},
    verify_raw_when_tables_valid(n, core, raw, htab),
    Equal.trans(VerifyResult,
      check_decoded(n, nu, core, decode_raw(n, core, raw)),
      check_decoded(n, nu, core, Some{cand}),
      VMalformed{EIllTyped{}},
      Equal.cong(Maybe<&2, Semantics.FinCandidate<n, nu>>, VerifyResult,
        mc => check_decoded(n, nu, core, mc), decode_raw(n, core, raw), Some{cand}, hdec),
      Equal.cong(Bool, VerifyResult,
        tb => check_typed_and_valid(tb, Finite.check_candidate_bool(n, nu, core, cand)),
        Semantics.typed_bool(n, nu, core, cand), False{}, htyp)))

def verify_satisfies_split(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate,
    h: {verify_raw(n, core, raw) == VSatisfies{} : VerifyResult}) ->
    Logic.And(
      {tables_valid_bool(n, core, raw) == True{} : Bool},
      {check_decoded(n, List.length(&2, Nat, raw_objects(raw)), core, decode_raw(n, core, raw)) ==
       VSatisfies{} : VerifyResult}):
  +b1: Bool = ListLib.nodup_nat(raw_objects(raw))
  +b2: Bool = ListLib.mem_nat(raw_root(raw), raw_objects(raw))
  +b3: Bool = nodup_members(raw_members(raw))
  +b4: Bool = Bool.and(nodup_links(raw_containment(raw)), nodup_links(raw_references(raw)))
  +b5: Bool = all_classes_known(n, core, raw)
  +b6: Bool = all_objects_known(raw)
  +tail: VerifyResult =
    check_decoded(n, List.length(&2, Nat, raw_objects(raw)), core, decode_raw(n, core, raw))
  +s6: VerifyResult = verify_step(b6, EDanglingObject{}, tail)
  +s5: VerifyResult = verify_step(b5, EUnknownClass{}, s6)
  +s4: VerifyResult = verify_step(b4, EDuplicateLink{}, s5)
  +s3: VerifyResult = verify_step(b3, EDuplicateMembership{}, s4)
  +s2: VerifyResult = verify_step(b2, EMissingRoot{}, s3)
  Span.and_elim({b1 == True{} : Bool}, {s2 == VSatisfies{} : VerifyResult},
    Logic.And({tables_valid_bool(n, core, raw) == True{} : Bool}, {tail == VSatisfies{} : VerifyResult}),
    verify_step_satisfies(b1, EDuplicateObject{}, s2, h),
    h1 => hs2 =>
      Span.and_elim({b2 == True{} : Bool}, {s3 == VSatisfies{} : VerifyResult},
        Logic.And({tables_valid_bool(n, core, raw) == True{} : Bool}, {tail == VSatisfies{} : VerifyResult}),
        verify_step_satisfies(b2, EMissingRoot{}, s3, hs2),
        h2 => hs3 =>
          Span.and_elim({b3 == True{} : Bool}, {s4 == VSatisfies{} : VerifyResult},
            Logic.And({tables_valid_bool(n, core, raw) == True{} : Bool}, {tail == VSatisfies{} : VerifyResult}),
            verify_step_satisfies(b3, EDuplicateMembership{}, s4, hs3),
            h3 => hs4 =>
              Span.and_elim({b4 == True{} : Bool}, {s5 == VSatisfies{} : VerifyResult},
                Logic.And({tables_valid_bool(n, core, raw) == True{} : Bool}, {tail == VSatisfies{} : VerifyResult}),
                verify_step_satisfies(b4, EDuplicateLink{}, s5, hs4),
                h4 => hs5 =>
                  Span.and_elim({b5 == True{} : Bool}, {s6 == VSatisfies{} : VerifyResult},
                    Logic.And({tables_valid_bool(n, core, raw) == True{} : Bool}, {tail == VSatisfies{} : VerifyResult}),
                    verify_step_satisfies(b5, EUnknownClass{}, s6, hs5),
                    h5 => hs6 =>
                      Span.and_elim({b6 == True{} : Bool}, {tail == VSatisfies{} : VerifyResult},
                        Logic.And({tables_valid_bool(n, core, raw) == True{} : Bool}, {tail == VSatisfies{} : VerifyResult}),
                        verify_step_satisfies(b6, EDanglingObject{}, tail, hs6),
                        h6 => htail =>
                          (Logic.and_join(b1, Bool.and(b2, Bool.and(b3, Bool.and(b4, Bool.and(b5, b6)))), h1,
                             Logic.and_join(b2, Bool.and(b3, Bool.and(b4, Bool.and(b5, b6))), h2,
                               Logic.and_join(b3, Bool.and(b4, Bool.and(b5, b6)), h3,
                                 Logic.and_join(b4, Bool.and(b5, b6), h4,
                                   Logic.and_join(b5, b6, h5, h6))))),
                           htail)))))))

# [proof->req~clafer-finite-checker~1]
def success_tables_valid(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate,
    h: {verify_raw(n, core, raw) == VSatisfies{} : VerifyResult}) ->
    {tables_valid_bool(n, core, raw) == True{} : Bool}:
  Span.and_elim(
    {tables_valid_bool(n, core, raw) == True{} : Bool},
    {check_decoded(n, List.length(&2, Nat, raw_objects(raw)), core, decode_raw(n, core, raw)) ==
     VSatisfies{} : VerifyResult},
    {tables_valid_bool(n, core, raw) == True{} : Bool},
    verify_satisfies_split(n, core, raw, h),
    htab => _ => htab)

def check_typed_and_valid_sat(+tb: Bool, +vb: Bool,
    h: {check_typed_and_valid(tb, vb) == VSatisfies{} : VerifyResult}) ->
    {vb == True{} : Bool}:
  match tb:
    case False{}: verify_malformed_sat_absurd(EIllTyped{}, h, {vb == True{} : Bool})
    case True{}:
      match vb:
        case True{}: {==}
        case False{}: verify_violates_sat_absurd(h, {False{} == True{} : Bool})

# [proof->req~clafer-finite-checker~1]
def verify_correct_sound(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate,
    +cand: Semantics.FinCandidate<n, List.length(&2, Nat, raw_objects(raw))>,
    +hdec: {decode_raw(n, core, raw) == Some{cand} :
      Maybe<&2, Semantics.FinCandidate<n, List.length(&2, Nat, raw_objects(raw))>>},
    +h: {verify_raw(n, core, raw) == VSatisfies{} : VerifyResult}) ->
    Semantics.StructuralValid<n, List.length(&2, Nat, raw_objects(raw)), core, cand>:
  +nu: Nat = List.length(&2, Nat, raw_objects(raw))
  Span.and_elim(
    {tables_valid_bool(n, core, raw) == True{} : Bool},
    {check_decoded(n, nu, core, decode_raw(n, core, raw)) == VSatisfies{} : VerifyResult},
    Semantics.StructuralValid<n, nu, core, cand>,
    verify_satisfies_split(n, core, raw, h),
    _ => htail =>
      +hsome: {check_decoded(n, nu, core, Some{cand}) == VSatisfies{} : VerifyResult} =
        Equal.trans(VerifyResult,
          check_decoded(n, nu, core, Some{cand}),
          check_decoded(n, nu, core, decode_raw(n, core, raw)),
          VSatisfies{},
          Equal.sym(VerifyResult,
            check_decoded(n, nu, core, decode_raw(n, core, raw)),
            check_decoded(n, nu, core, Some{cand}),
            Equal.cong(Maybe<&2, Semantics.FinCandidate<n, nu>>, VerifyResult,
              mc => check_decoded(n, nu, core, mc), decode_raw(n, core, raw), Some{cand}, hdec)),
          htail)
      Finite.check_sound(n, nu, core, cand,
        check_typed_and_valid_sat(
          Semantics.typed_bool(n, nu, core, cand),
          Finite.check_candidate_bool(n, nu, core, cand),
          hsome)))

def check_typed_and_valid_complete(+tb: Bool, +vb: Bool,
    htb: {tb == True{} : Bool}, hvb: {vb == True{} : Bool}) ->
    {check_typed_and_valid(tb, vb) == VSatisfies{} : VerifyResult}:
  %Equal.sym(Bool, tb, True{}, htb) : {check_typed_and_valid(_, vb) == VSatisfies{} : VerifyResult}
  %Equal.sym(Bool, vb, True{}, hvb) : {check_typed_and_valid(True{}, _) == VSatisfies{} : VerifyResult}
  {==}

def structural_bool_to_typed(+n: Nat, +nu: Nat, +core: MCS.EffectiveCore<n>,
    +cand: Semantics.FinCandidate<n, nu>,
    h: {Finite.check_candidate_bool(n, nu, core, cand) == True{} : Bool}) ->
    {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool}:
  Logic.and_left(
    Semantics.typed_bool(n, nu, core, cand),
    Bool.and(Semantics.rooted_bool(n, nu, core, cand),
      Bool.and(Semantics.inherits_bool(n, nu, core, cand),
        Bool.and(Semantics.abstracts_bool(n, nu, core, cand),
          Bool.and(Semantics.parents_bool(n, nu, core, cand),
            Bool.and(Semantics.references_bool(n, nu, core, cand),
              Bool.and(Semantics.keys_bool(n, nu, core, cand),
                Bool.and(Semantics.multiplicity_bool(n, nu, core, cand),
                  Bool.and(Semantics.groups_bool(n, nu, core, cand),
                    Semantics.disjoint_bool(n, nu, core, cand))))))))),
    h)

# [proof->req~clafer-finite-checker~1]
def verify_correct_complete(+n: Nat, +core: MCS.EffectiveCore<n>, +raw: RawCandidate,
    +cand: Semantics.FinCandidate<n, List.length(&2, Nat, raw_objects(raw))>,
    +htab: {tables_valid_bool(n, core, raw) == True{} : Bool},
    +hdec: {decode_raw(n, core, raw) == Some{cand} :
      Maybe<&2, Semantics.FinCandidate<n, List.length(&2, Nat, raw_objects(raw))>>},
    v: Semantics.StructuralValid<n, List.length(&2, Nat, raw_objects(raw)), core, cand>) ->
    {verify_raw(n, core, raw) == VSatisfies{} : VerifyResult}:
  +nu: Nat = List.length(&2, Nat, raw_objects(raw))
  +hvb: {Finite.check_candidate_bool(n, nu, core, cand) == True{} : Bool} =
    Finite.check_complete(n, nu, core, cand, v)
  +htb: {Semantics.typed_bool(n, nu, core, cand) == True{} : Bool} =
    structural_bool_to_typed(n, nu, core, cand, hvb)
  Equal.trans(VerifyResult,
    verify_raw(n, core, raw),
    check_decoded(n, nu, core, decode_raw(n, core, raw)),
    VSatisfies{},
    verify_raw_when_tables_valid(n, core, raw, htab),
    Equal.trans(VerifyResult,
      check_decoded(n, nu, core, decode_raw(n, core, raw)),
      check_decoded(n, nu, core, Some{cand}),
      VSatisfies{},
      Equal.cong(Maybe<&2, Semantics.FinCandidate<n, nu>>, VerifyResult,
        mc => check_decoded(n, nu, core, mc), decode_raw(n, core, raw), Some{cand}, hdec),
      check_typed_and_valid_complete(
        Semantics.typed_bool(n, nu, core, cand),
        Finite.check_candidate_bool(n, nu, core, cand), htb, hvb)))

# ---------------------------------------------------------------------------
# Checked Core Admission (Admission.lean) & Rank-Acyclicity Proofs
# ---------------------------------------------------------------------------

def rank_edge_ok(+n: Nat, +ranks: FinLib.Vec(Nat, n), +d: FinLib.At(n),
    +mp: Maybe<&2, FinLib.At(n)>) -> Bool:
  match mp:
    case None{}: True{}
    case Some{p}: NatLib.is_lt(FinLib.get(Nat, n, ranks, p), FinLib.get(Nat, n, ranks, d))

def rank_dec_over(+n: Nat, +next: FinLib.Vec(Maybe<&2, FinLib.At(n)>, n),
    +ranks: FinLib.Vec(Nat, n), +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(rank_edge_ok(n, ranks, d, FinLib.get(Maybe<&2, FinLib.At(n)>, n, next, d)),
            rank_dec_over(n, next, ranks, k, tl))

def wf_decl_ok(+n: Nat, +core: MCS.EffectiveCore<n>, +d: FinLib.At(n)) -> Bool:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  Bool.and(
    Logic.bool_eq(Syntax.origin_is_root(MCS.origin_of(n, fam, d)),
      FinLib.fin_eq(n, d, MCS.fam_root(n, fam))),
    Bool.and(
      NatLib.valid_range_bool(MCS.multiplicity_of(n, fam, d)),
      Bool.and(
        NatLib.valid_range_bool(MCS.group_of(n, core, d)),
        Logic.imp_bool(
          Bool.and(Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d)),
            Bool.not(FinLib.fin_eq(n, d, MCS.fam_root(n, fam)))),
          MCS.is_abstract_of(n, fam, d)))))

def wf_decls_over(+n: Nat, +core: MCS.EffectiveCore<n>,
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(wf_decl_ok(n, core, d), wf_decls_over(n, core, k, tl))

def wf_checks_bool(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>) -> Bool:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  Bool.and(MCS.vec_nodup_nat(n, MCS.core_ids(n, core)),
    Bool.and(MCS.fam_root_shape_ok(n, fam),
      Bool.and(rank_dec_over(n, MCS.fam_parent(n, fam), cert_parent_rank(n, cert), n, FinLib.indices(n)),
        Bool.and(rank_dec_over(n, MCS.fam_super(n, fam), cert_super_rank(n, cert), n, FinLib.indices(n)),
          wf_decls_over(n, core, n, FinLib.indices(n))))))

def unused_super_ok(+n: Nat, +cert: CoreCertificate<n>, +d: FinLib.At(n),
    +ms: Maybe<&2, FinLib.At(n)>) -> Bool:
  match ms:
    case None{}: True{}
    case Some{s}: Logic.imp_bool(unused_of(n, cert, s), unused_of(n, cert, d))

def supp_origin_ok(+n: Nat, +fam: MCS.Family<n>, +d: FinLib.At(n)) -> Bool:
  Bool.or(Syntax.origin_is_root(MCS.origin_of(n, fam, d)),
    Syntax.origin_is_user(MCS.origin_of(n, fam, d)))

def supp_abs_cert_ok(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +d: FinLib.At(n)) -> Bool:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  Logic.imp_bool(
    MCS.is_abstract_of(n, fam, d),
    Bool.and(Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d)),
      Bool.and(MCS.ref_to_is_basic(n, MCS.reference_of(n, fam, d)),
        Bool.and(MCS.no_child_of_over(n, fam, d, n, FinLib.indices(n)),
          Bool.and(NatLib.range_eq(MCS.group_of(n, core, d), NatLib.unrestricted()),
            Bool.or(NatLib.range_eq(MCS.multiplicity_of(n, fam, d), NatLib.unrestricted()),
              Bool.and(NatLib.range_eq(MCS.multiplicity_of(n, fam, d), NatLib.exact_range(0n)),
                unused_of(n, cert, d))))))))

def supp_group_child_ok(+n: Nat, +core: MCS.EffectiveCore<n>, +d: FinLib.At(n)) -> Bool:
  Logic.imp_bool(
    NatLib.is_lt(0n, NatLib.range_lo(MCS.group_of(n, core, d))),
    MCS.has_child_of_over(n, MCS.core_family(n, core), d, n, FinLib.indices(n)))

def supp_unused_ok(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +d: FinLib.At(n)) -> Bool:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  Bool.and(
    Logic.imp_bool(unused_of(n, cert, d), MCS.is_abstract_of(n, fam, d)),
    unused_super_ok(n, cert, d, MCS.super_of(n, fam, d)))

def supp_decl_ok(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +d: FinLib.At(n)) -> Bool:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  Bool.and(supp_origin_ok(n, fam, d),
    Bool.and(supp_abs_cert_ok(n, core, cert, d),
      Bool.and(MCS.supp_super_ok(n, fam, d, MCS.super_of(n, fam, d)),
        Bool.and(MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
          Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d))))))

def supp_decls_over(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(supp_decl_ok(n, core, cert, d), supp_decls_over(n, core, cert, k, tl))

def support_checks_bool(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>) -> Bool:
  supp_decls_over(n, core, cert, n, FinLib.indices(n))

# Combined executable core + support + certificate admission check (Admission.lean).
# [impl->req~clafer-effective-core~1]
def core_checks_bool(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>) -> Bool:
  Bool.and(wf_checks_bool(n, core, cert), support_checks_bool(n, core, cert))

def run_step(+cb: Bool, +vr: VerifyResult) -> RunResult:
  match cb:
    case False{}: RUnsupportedCore{}
    case True{}: RCandidate{vr}

# [impl->req~clafer-finite-checker~1]
def run_raw(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +raw: RawCandidate) -> RunResult:
  run_step(core_checks_bool(n, core, cert), verify_raw(n, core, raw))

# --- Membership extractors over FinLib.indices(n) ---

def rank_dec_at_over(+n: Nat, +next: FinLib.Vec(Maybe<&2, FinLib.At(n)>, n),
    +ranks: FinLib.Vec(Nat, n), +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m),
    +h: {rank_dec_over(n, next, ranks, m, ds) == True{} : Bool},
    +d: FinLib.At(n), +hmem: {Span.vec_mem_fin(n, m, d, ds) == True{} : Bool}) ->
    {rank_edge_ok(n, ranks, d, FinLib.get(Maybe<&2, FinLib.At(n)>, n, next, d)) == True{} : Bool}:
  match m:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {rank_edge_ok(n, ranks, d, FinLib.get(Maybe<&2, FinLib.At(n)>, n, next, d)) == True{} : Bool})
    case 1n+k:
      match ds:
        case FinLib.Cell{x, tl}:
          +bx: Bool = rank_edge_ok(n, ranks, x, FinLib.get(Maybe<&2, FinLib.At(n)>, n, next, x))
          Span.or_split_use(FinLib.fin_eq(n, d, x), Span.vec_mem_fin(n, k, d, tl),
            {rank_edge_ok(n, ranks, d, FinLib.get(Maybe<&2, FinLib.At(n)>, n, next, d)) == True{} : Bool},
            hmem,
            heq =>
              +edx: {d == x : FinLib.At(n)} = FinLib.fin_eq_sound(n, d, x, heq)
              %Equal.sym(FinLib.At(n), d, x, edx) :
                {rank_edge_ok(n, ranks, _, FinLib.get(Maybe<&2, FinLib.At(n)>, n, next, _)) == True{} : Bool}
              Logic.and_left(bx, rank_dec_over(n, next, ranks, k, tl), h),
            hrest =>
              rank_dec_at_over(n, next, ranks, k, tl,
                Logic.and_right(bx, rank_dec_over(n, next, ranks, k, tl), h), d, hrest))

def supp_decl_at_over(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m),
    +h: {supp_decls_over(n, core, cert, m, ds) == True{} : Bool},
    +d: FinLib.At(n), +hmem: {Span.vec_mem_fin(n, m, d, ds) == True{} : Bool}) ->
    {supp_decl_ok(n, core, cert, d) == True{} : Bool}:
  match m:
    case 0n: Logic.false_eq_true_absurd(hmem, {supp_decl_ok(n, core, cert, d) == True{} : Bool})
    case 1n+k:
      match ds:
        case FinLib.Cell{x, tl}:
          +bx: Bool = supp_decl_ok(n, core, cert, x)
          Span.or_split_use(FinLib.fin_eq(n, d, x), Span.vec_mem_fin(n, k, d, tl),
            {supp_decl_ok(n, core, cert, d) == True{} : Bool},
            hmem,
            heq =>
              +edx: {d == x : FinLib.At(n)} = FinLib.fin_eq_sound(n, d, x, heq)
              %Equal.sym(FinLib.At(n), d, x, edx) : {supp_decl_ok(n, core, cert, _) == True{} : Bool}
              Logic.and_left(bx, supp_decls_over(n, core, cert, k, tl), h),
            hrest =>
              supp_decl_at_over(n, core, cert, k, tl,
                Logic.and_right(bx, supp_decls_over(n, core, cert, k, tl), h), d, hrest))

def supp_decl_at(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool}, +d: FinLib.At(n)) ->
    {supp_decl_ok(n, core, cert, d) == True{} : Bool}:
  supp_decl_at_over(n, core, cert, n, FinLib.indices(n), hsupp, d, Span.vec_mem_indices(n, d))

# --- Generic Rank-Decreasing -> Acyclicity (via DPGraph.Predicates Pigeonhole) ---

def acyclic_from(+n: Nat, +next: FinLib.Vec(Maybe<&2, FinLib.At(n)>, n),
    +fuel: Nat, +mc: Maybe<&2, FinLib.At(n)>) -> Bool:
  match fuel:
    case 0n: Syntax.maybe_is_none(FinLib.At(n), mc)
    case 1n+p:
      match mc:
        case None{}: True{}
        case Some{c}: acyclic_from(n, next, p, FinLib.get(Maybe<&2, FinLib.At(n)>, n, next, c))

def parent_acyclic_eq(+n: Nat, +fam: MCS.Family<n>, +fuel: Nat,
    +mc: Maybe<&2, FinLib.At(n)>) ->
    {MCS.parent_acyclic_from(n, fam, fuel, mc) ==
     acyclic_from(n, MCS.fam_parent(n, fam), fuel, mc) : Bool}:
  match fuel:
    case 0n: {==}
    case 1n+p:
      match mc:
        case None{}: {==}
        case Some{c}: parent_acyclic_eq(n, fam, p, MCS.parent_of(n, fam, c))

def super_acyclic_eq(+n: Nat, +fam: MCS.Family<n>, +fuel: Nat,
    +mc: Maybe<&2, FinLib.At(n)>) ->
    {MCS.super_acyclic_from(n, fam, fuel, mc) ==
     acyclic_from(n, MCS.fam_super(n, fam), fuel, mc) : Bool}:
  match fuel:
    case 0n: {==}
    case 1n+p:
      match mc:
        case None{}: {==}
        case Some{c}: super_acyclic_eq(n, fam, p, MCS.super_of(n, fam, c))

def succ_le_self_absurd(+k: Nat, h: NatLib.Le(1n+k, k), -R: Type) -> R:
  match k:
    case 0n: Logic.false_eq_true_absurd(h, R)
    case 1n+p: succ_le_self_absurd(p, h, R)

def vec_all_le_rank(+n: Nat, +ranks: FinLib.Vec(Nat, n), +bound: Nat,
    +m: Nat, +xs: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Bool.and(NatLib.is_le(FinLib.get(Nat, n, ranks, x), bound),
            vec_all_le_rank(n, ranks, bound, k, tl))

type RankChain<-n: Nat, -ranks: FinLib.Vec(Nat, n), -bound: Nat, -len: Nat> is Data:
  RankChain{
    +vals: FinLib.Vec(FinLib.At(n), len),
    +bounded: {vec_all_le_rank(n, ranks, bound, len, vals) == True{} : Bool},
    +nodup: {Predicates.vec_nodup_fin(n, len, vals) == True{} : Bool}
  }

def all_le_rank_widen(+n: Nat, +ranks: FinLib.Vec(Nat, n), +b1: Nat, +b2: Nat,
    +hle: NatLib.Le(b1, b2), +m: Nat, +xs: FinLib.Vec(FinLib.At(n), m),
    +h: {vec_all_le_rank(n, ranks, b1, m, xs) == True{} : Bool}) ->
    {vec_all_le_rank(n, ranks, b2, m, xs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          +rx: Nat = FinLib.get(Nat, n, ranks, x)
          Logic.and_join(NatLib.is_le(rx, b2), vec_all_le_rank(n, ranks, b2, k, tl),
            NatLib.le_trans(rx, b1, b2,
              Logic.and_left(NatLib.is_le(rx, b1), vec_all_le_rank(n, ranks, b1, k, tl), h), hle),
            all_le_rank_widen(n, ranks, b1, b2, hle, k, tl,
              Logic.and_right(NatLib.is_le(rx, b1), vec_all_le_rank(n, ranks, b1, k, tl), h)))

def fin_eq_false_of_lt_rank_go(+n: Nat, +ranks: FinLib.Vec(Nat, n), +c: FinLib.At(n),
    +x: FinLib.At(n), +bound: Nat,
    +hlt: NatLib.Lt(bound, FinLib.get(Nat, n, ranks, c)),
    +hle: NatLib.Le(FinLib.get(Nat, n, ranks, x), bound),
    +eqb: Bool, +heqb: {FinLib.fin_eq(n, c, x) == eqb : Bool}) ->
    {eqb == False{} : Bool}:
  match eqb:
    case False{}: {==}
    case True{}:
      +ecx: {c == x : FinLib.At(n)} = FinLib.fin_eq_sound(n, c, x, heqb)
      +hrc: NatLib.Le(FinLib.get(Nat, n, ranks, c), bound) =
        %Equal.sym(FinLib.At(n), c, x, ecx) : NatLib.Le(FinLib.get(Nat, n, ranks, _), bound)
        hle
      succ_le_self_absurd(bound,
        NatLib.le_trans(1n+bound, FinLib.get(Nat, n, ranks, c), bound, hlt, hrc),
        {True{} == False{} : Bool})

def not_mem_of_lt_bound(+n: Nat, +ranks: FinLib.Vec(Nat, n), +c: FinLib.At(n), +bound: Nat,
    +hlt: NatLib.Lt(bound, FinLib.get(Nat, n, ranks, c)),
    +m: Nat, +xs: FinLib.Vec(FinLib.At(n), m),
    +hb: {vec_all_le_rank(n, ranks, bound, m, xs) == True{} : Bool}) ->
    {Span.vec_mem_fin(n, m, c, xs) == False{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          +rx: Nat = FinLib.get(Nat, n, ranks, x)
          +hneq: {FinLib.fin_eq(n, c, x) == False{} : Bool} =
            fin_eq_false_of_lt_rank_go(n, ranks, c, x, bound, hlt,
              Logic.and_left(NatLib.is_le(rx, bound), vec_all_le_rank(n, ranks, bound, k, tl), hb),
              FinLib.fin_eq(n, c, x), {==})
          +htl: {Span.vec_mem_fin(n, k, c, tl) == False{} : Bool} =
            not_mem_of_lt_bound(n, ranks, c, bound, hlt, k, tl,
              Logic.and_right(NatLib.is_le(rx, bound), vec_all_le_rank(n, ranks, bound, k, tl), hb))
          Equal.trans(Bool,
            Bool.or(FinLib.fin_eq(n, c, x), Span.vec_mem_fin(n, k, c, tl)),
            Bool.or(False{}, Span.vec_mem_fin(n, k, c, tl)), False{},
            Equal.cong(Bool, Bool, b => Bool.or(b, Span.vec_mem_fin(n, k, c, tl)),
              FinLib.fin_eq(n, c, x), False{}, hneq),
            htl)

def rank_chain_cons(+n: Nat, +ranks: FinLib.Vec(Nat, n), +k: Nat,
    +c: FinLib.At(n), +p: FinLib.At(n),
    +hlt: NatLib.Lt(FinLib.get(Nat, n, ranks, p), FinLib.get(Nat, n, ranks, c)),
    ch: RankChain<n, ranks, FinLib.get(Nat, n, ranks, p), 1n+k>) ->
    RankChain<n, ranks, FinLib.get(Nat, n, ranks, c), 1n+(1n+k)>:
  match ch:
    case RankChain{tl, htb, hnd}:
      +rp: Nat = FinLib.get(Nat, n, ranks, p)
      +rc: Nat = FinLib.get(Nat, n, ranks, c)
      +hle: NatLib.Le(rp, rc) =
        NatLib.le_trans(rp, 1n+rp, rc, Span.le_step_r(rp, rp, NatLib.le_refl(rp)), hlt)
      RankChain{
        FinLib.Cell{c, tl},
        Logic.and_join(NatLib.is_le(rc, rc), vec_all_le_rank(n, ranks, rc, 1n+k, tl),
          NatLib.le_refl(rc), all_le_rank_widen(n, ranks, rp, rc, hle, 1n+k, tl, htb)),
        Logic.and_join(Bool.not(Span.vec_mem_fin(n, 1n+k, c, tl)),
          Predicates.vec_nodup_fin(n, 1n+k, tl),
          Equal.cong(Bool, Bool, Bool.not, Span.vec_mem_fin(n, 1n+k, c, tl), False{},
            not_mem_of_lt_bound(n, ranks, c, rp, hlt, 1n+k, tl, htb)),
          hnd)}

def RankChainOpt(+n: Nat, +ranks: FinLib.Vec(Nat, n), +fuel: Nat,
    +mc: Maybe<&2, FinLib.At(n)>) -> Data:
  match mc:
    case None{}: Empty
    case Some{c}: RankChain<n, ranks, FinLib.get(Nat, n, ranks, c), 1n+fuel>

def rank_chain_extend(+n: Nat, +next: FinLib.Vec(Maybe<&2, FinLib.At(n)>, n),
    +ranks: FinLib.Vec(Nat, n),
    +hdec: {rank_dec_over(n, next, ranks, n, FinLib.indices(n)) == True{} : Bool},
    +k: Nat, +c: FinLib.At(n), +mp: Maybe<&2, FinLib.At(n)>,
    +hmp: {FinLib.get(Maybe<&2, FinLib.At(n)>, n, next, c) == mp : Maybe<&2, FinLib.At(n)>},
    ch: RankChainOpt(n, ranks, k, mp)) ->
    RankChain<n, ranks, FinLib.get(Nat, n, ranks, c), 1n+(1n+k)>:
  match mp:
    case None{}: Empty.absurd(RankChain<n, ranks, FinLib.get(Nat, n, ranks, c), 1n+(1n+k)>, ch)
    case Some{p}:
      +he: {rank_edge_ok(n, ranks, c, FinLib.get(Maybe<&2, FinLib.At(n)>, n, next, c)) == True{} : Bool} =
        rank_dec_at_over(n, next, ranks, n, FinLib.indices(n), hdec, c, Span.vec_mem_indices(n, c))
      +hlt: NatLib.Lt(FinLib.get(Nat, n, ranks, p), FinLib.get(Nat, n, ranks, c)) =
        %hmp : {rank_edge_ok(n, ranks, c, _) == True{} : Bool}
        he
      rank_chain_cons(n, ranks, k, c, p, hlt, ch)

def build_rank_chain(+n: Nat, +next: FinLib.Vec(Maybe<&2, FinLib.At(n)>, n),
    +ranks: FinLib.Vec(Nat, n),
    +hdec: {rank_dec_over(n, next, ranks, n, FinLib.indices(n)) == True{} : Bool},
    +fuel: Nat, +mc: Maybe<&2, FinLib.At(n)>,
    +hfail: {acyclic_from(n, next, fuel, mc) == False{} : Bool}) ->
    RankChainOpt(n, ranks, fuel, mc):
  match fuel mc:
    case 0n None{}: Logic.bool_absurd(hfail, Empty)
    case 0n Some{c}:
      +rc: Nat = FinLib.get(Nat, n, ranks, c)
      RankChain{
        FinLib.Cell{c, FinLib.VNil{}},
        Logic.and_join(NatLib.is_le(rc, rc), True{}, NatLib.le_refl(rc), {==}),
        {==}}
    case 1n+k None{}: Logic.bool_absurd(hfail, Empty)
    case 1n+k Some{c}:
      rank_chain_extend(n, next, ranks, hdec, k, c,
        FinLib.get(Maybe<&2, FinLib.At(n)>, n, next, c), {==},
        build_rank_chain(n, next, ranks, hdec, k,
          FinLib.get(Maybe<&2, FinLib.At(n)>, n, next, c), hfail))

def get_vec_true(+n: Nat, +i: FinLib.At(n)) ->
    {FinLib.get(Bool, n, Predicates.vec_replicate(Bool, n, True{}), i) == True{} : Bool}:
  match n:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, Predicates.vec_replicate(Bool, 0n, True{}), i) == True{} : Bool}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}: get_vec_true(p, j)

def all_in_vec_true(+m: Nat, +n: Nat, +xs: FinLib.Vec(FinLib.At(n), m)) ->
    {Predicates.vec_all_in_mask(m, n, Predicates.vec_replicate(Bool, n, True{}), xs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match xs:
        case FinLib.Cell{x, tl}:
          Logic.and_join(
            FinLib.get(Bool, n, Predicates.vec_replicate(Bool, n, True{}), x),
            Predicates.vec_all_in_mask(k, n, Predicates.vec_replicate(Bool, n, True{}), tl),
            get_vec_true(n, x),
            all_in_vec_true(k, n, tl))

def count_true_vec_true(+n: Nat) ->
    {FinLib.count_true(n, Predicates.vec_replicate(Bool, n, True{})) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+p:
      Equal.cong(Nat, Nat, k => 1n+k,
        FinLib.count_true(p, Predicates.vec_replicate(Bool, p, True{})), p, count_true_vec_true(p))

def rank_chain_absurd(+n: Nat, +ranks: FinLib.Vec(Nat, n), +bound: Nat,
    ch: RankChain<n, ranks, bound, 1n+n>, -R: Type) -> R:
  match ch:
    case RankChain{vals, _, hnd}:
      +all_t: FinLib.Vec(Bool, n) = Predicates.vec_replicate(Bool, n, True{})
      +hle: NatLib.Le(1n+n, FinLib.count_true(n, all_t)) =
        Predicates.lower_embed_to_le(1n+n, n, all_t,
          Predicates.LowerEmbed{vals, all_in_vec_true(1n+n, n, vals), hnd})
      +hle_n: NatLib.Le(1n+n, n) =
        %count_true_vec_true(n) : NatLib.Le(1n+n, _)
        hle
      succ_le_self_absurd(n, hle_n, R)

def rank_dec_acyclic_split(+n: Nat, +next: FinLib.Vec(Maybe<&2, FinLib.At(n)>, n),
    +ranks: FinLib.Vec(Nat, n),
    +hdec: {rank_dec_over(n, next, ranks, n, FinLib.indices(n)) == True{} : Bool},
    +c: FinLib.At(n), +b: Bool, +hb: {acyclic_from(n, next, n, Some{c}) == b : Bool}) ->
    {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}:
      rank_chain_absurd(n, ranks, FinLib.get(Nat, n, ranks, c),
        build_rank_chain(n, next, ranks, hdec, n, Some{c}, hb), {False{} == True{} : Bool})

def rank_dec_implies_acyclic(+n: Nat, +next: FinLib.Vec(Maybe<&2, FinLib.At(n)>, n),
    +ranks: FinLib.Vec(Nat, n),
    +hdec: {rank_dec_over(n, next, ranks, n, FinLib.indices(n)) == True{} : Bool},
    +c: FinLib.At(n)) ->
    {acyclic_from(n, next, n, Some{c}) == True{} : Bool}:
  rank_dec_acyclic_split(n, next, ranks, hdec, c, acyclic_from(n, next, n, Some{c}), {==})

# ---------------------------------------------------------------------------
# Admission Theorems: unused_propagates, admitted_well_formed, admitted_supported
# ---------------------------------------------------------------------------

def supp_decl_origin(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +d: FinLib.At(n), +hd: {supp_decl_ok(n, core, cert, d) == True{} : Bool}) ->
    {supp_origin_ok(n, MCS.core_family(n, core), d) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  Logic.and_left(supp_origin_ok(n, fam, d),
    Bool.and(supp_abs_cert_ok(n, core, cert, d),
      Bool.and(MCS.supp_super_ok(n, fam, d, MCS.super_of(n, fam, d)),
        Bool.and(MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
          Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d))))), hd)

def supp_decl_tail1(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +d: FinLib.At(n), +hd: {supp_decl_ok(n, core, cert, d) == True{} : Bool}) ->
    {Bool.and(supp_abs_cert_ok(n, core, cert, d),
       Bool.and(MCS.supp_super_ok(n, MCS.core_family(n, core), d, MCS.super_of(n, MCS.core_family(n, core), d)),
         Bool.and(MCS.supp_target_ok(n, MCS.core_family(n, core), MCS.ref_to_target(n, MCS.reference_of(n, MCS.core_family(n, core), d))),
           Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d))))) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  Logic.and_right(supp_origin_ok(n, fam, d),
    Bool.and(supp_abs_cert_ok(n, core, cert, d),
      Bool.and(MCS.supp_super_ok(n, fam, d, MCS.super_of(n, fam, d)),
        Bool.and(MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
          Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d))))), hd)

def supp_decl_abs_part(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +d: FinLib.At(n), +hd: {supp_decl_ok(n, core, cert, d) == True{} : Bool}) ->
    {supp_abs_cert_ok(n, core, cert, d) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  Logic.and_left(supp_abs_cert_ok(n, core, cert, d),
    Bool.and(MCS.supp_super_ok(n, fam, d, MCS.super_of(n, fam, d)),
      Bool.and(MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
        Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d)))),
    supp_decl_tail1(n, core, cert, d, hd))

def supp_decl_tail2(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +d: FinLib.At(n), +hd: {supp_decl_ok(n, core, cert, d) == True{} : Bool}) ->
    {Bool.and(MCS.supp_super_ok(n, MCS.core_family(n, core), d, MCS.super_of(n, MCS.core_family(n, core), d)),
       Bool.and(MCS.supp_target_ok(n, MCS.core_family(n, core), MCS.ref_to_target(n, MCS.reference_of(n, MCS.core_family(n, core), d))),
         Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d)))) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  Logic.and_right(supp_abs_cert_ok(n, core, cert, d),
    Bool.and(MCS.supp_super_ok(n, fam, d, MCS.super_of(n, fam, d)),
      Bool.and(MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
        Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d)))),
    supp_decl_tail1(n, core, cert, d, hd))

def supp_decl_super(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +d: FinLib.At(n), +hd: {supp_decl_ok(n, core, cert, d) == True{} : Bool}) ->
    {MCS.supp_super_ok(n, MCS.core_family(n, core), d, MCS.super_of(n, MCS.core_family(n, core), d)) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  Logic.and_left(MCS.supp_super_ok(n, fam, d, MCS.super_of(n, fam, d)),
    Bool.and(MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
      Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d))),
    supp_decl_tail2(n, core, cert, d, hd))

def supp_decl_tail3(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +d: FinLib.At(n), +hd: {supp_decl_ok(n, core, cert, d) == True{} : Bool}) ->
    {Bool.and(MCS.supp_target_ok(n, MCS.core_family(n, core), MCS.ref_to_target(n, MCS.reference_of(n, MCS.core_family(n, core), d))),
       Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d))) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  Logic.and_right(MCS.supp_super_ok(n, fam, d, MCS.super_of(n, fam, d)),
    Bool.and(MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
      Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d))),
    supp_decl_tail2(n, core, cert, d, hd))

def supp_decl_unused_parts(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +d: FinLib.At(n), +hd: {supp_decl_ok(n, core, cert, d) == True{} : Bool}) ->
    {supp_unused_ok(n, core, cert, d) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  Logic.and_right(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d),
    Logic.and_right(
      MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
      Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d)),
      supp_decl_tail3(n, core, cert, d, hd)))

def unused_implies_abstract(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool},
    +d: FinLib.At(n), +hu: {unused_of(n, cert, d) == True{} : Bool}) ->
    {MCS.is_abstract_of(n, MCS.core_family(n, core), d) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +hup: {Bool.and(Logic.imp_bool(unused_of(n, cert, d), MCS.is_abstract_of(n, fam, d)),
           unused_super_ok(n, cert, d, MCS.super_of(n, fam, d))) == True{} : Bool} =
    supp_decl_unused_parts(n, core, cert, d, supp_decl_at(n, core, cert, hsupp, d))
  Logic.imp_sound(unused_of(n, cert, d), MCS.is_abstract_of(n, fam, d),
    Logic.and_left(
      Logic.imp_bool(unused_of(n, cert, d), MCS.is_abstract_of(n, fam, d)),
      unused_super_ok(n, cert, d, MCS.super_of(n, fam, d)), hup),
    hu)

def unused_propagates_supp(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool},
    +d: FinLib.At(n), +s: FinLib.At(n),
    +hsup: {MCS.super_of(n, MCS.core_family(n, core), d) == Some{s} : Maybe<&2, FinLib.At(n)>},
    +hu: {unused_of(n, cert, s) == True{} : Bool}) ->
    {unused_of(n, cert, d) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +hup: {Bool.and(Logic.imp_bool(unused_of(n, cert, d), MCS.is_abstract_of(n, fam, d)),
           unused_super_ok(n, cert, d, MCS.super_of(n, fam, d))) == True{} : Bool} =
    supp_decl_unused_parts(n, core, cert, d, supp_decl_at(n, core, cert, hsupp, d))
  +hstep: {unused_super_ok(n, cert, d, MCS.super_of(n, fam, d)) == True{} : Bool} =
    Logic.and_right(
      Logic.imp_bool(unused_of(n, cert, d), MCS.is_abstract_of(n, fam, d)),
      unused_super_ok(n, cert, d, MCS.super_of(n, fam, d)), hup)
  +himp: {Logic.imp_bool(unused_of(n, cert, s), unused_of(n, cert, d)) == True{} : Bool} =
    %hsup : {unused_super_ok(n, cert, d, _) == True{} : Bool}
    hstep
  Logic.imp_sound(unused_of(n, cert, s), unused_of(n, cert, d), himp, hu)

# [proof->req~clafer-effective-core~1]
def unused_propagates(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +d: FinLib.At(n), +s: FinLib.At(n),
    +hc: {core_checks_bool(n, core, cert) == True{} : Bool},
    +hsup: {MCS.super_of(n, MCS.core_family(n, core), d) == Some{s} : Maybe<&2, FinLib.At(n)>},
    +hu: {unused_of(n, cert, s) == True{} : Bool}) ->
    {unused_of(n, cert, d) == True{} : Bool}:
  unused_propagates_supp(n, core, cert,
    Logic.and_right(wf_checks_bool(n, core, cert), support_checks_bool(n, core, cert), hc),
    d, s, hsup, hu)

def UnusedOpt(+n: Nat, +cert: CoreCertificate<n>, +mp: Maybe<&2, FinLib.At(n)>) -> Data:
  match mp:
    case None{}: Empty
    case Some{p}: {unused_of(n, cert, p) == True{} : Bool}

def unused_step_back(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool},
    +p: FinLib.At(n), +mq: Maybe<&2, FinLib.At(n)>,
    +hmq: {MCS.super_of(n, MCS.core_family(n, core), p) == mq : Maybe<&2, FinLib.At(n)>},
    hq: UnusedOpt(n, cert, mq)) ->
    {unused_of(n, cert, p) == True{} : Bool}:
  match mq:
    case None{}: Empty.absurd({unused_of(n, cert, p) == True{} : Bool}, hq)
    case Some{q}: unused_propagates_supp(n, core, cert, hsupp, p, q, hmq, hq)

def unused_propagates_steps(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool},
    +steps: Nat, +mp: Maybe<&2, FinLib.At(n)>, +target: FinLib.At(n),
    +hr: {MCS.super_reaches_steps(n, MCS.core_family(n, core), steps, mp, target) == True{} : Bool},
    +hu: {unused_of(n, cert, target) == True{} : Bool}) ->
    UnusedOpt(n, cert, mp):
  match steps mp:
    case 0n None{}: Logic.false_eq_true_absurd(hr, Empty)
    case 0n Some{p}:
      +eqpt: {p == target : FinLib.At(n)} = FinLib.fin_eq_sound(n, p, target, hr)
      %Equal.sym(FinLib.At(n), p, target, eqpt) : {unused_of(n, cert, _) == True{} : Bool}
      hu
    case 1n+k None{}: Logic.false_eq_true_absurd(hr, Empty)
    case 1n+k Some{p}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      Span.or_split_use(FinLib.fin_eq(n, p, target),
        MCS.super_reaches_steps(n, fam, k, MCS.super_of(n, fam, p), target),
        {unused_of(n, cert, p) == True{} : Bool},
        hr,
        heq =>
          +eqpt: {p == target : FinLib.At(n)} = FinLib.fin_eq_sound(n, p, target, heq)
          %Equal.sym(FinLib.At(n), p, target, eqpt) : {unused_of(n, cert, _) == True{} : Bool}
          hu,
        hrest =>
          unused_step_back(n, core, cert, hsupp, p, MCS.super_of(n, fam, p), {==},
            unused_propagates_steps(n, core, cert, hsupp, k, MCS.super_of(n, fam, p), target, hrest, hu)))

def unused_blocks_concrete_reach_go(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool},
    +c: FinLib.At(n), +d: FinLib.At(n),
    +hu: {unused_of(n, cert, d) == True{} : Bool},
    +hcon: {MCS.is_abstract_of(n, MCS.core_family(n, core), c) == False{} : Bool},
    +rb: Bool, +hrb: {MCS.strict_super_reaches_bool(n, MCS.core_family(n, core), c, d) == rb : Bool}) ->
    {Bool.not(rb) == True{} : Bool}:
  match rb:
    case False{}: {==}
    case True{}:
      +huc: {unused_of(n, cert, c) == True{} : Bool} =
        unused_step_back(n, core, cert, hsupp, c, MCS.super_of(n, MCS.core_family(n, core), c), {==},
          unused_propagates_steps(n, core, cert, hsupp, n,
            MCS.super_of(n, MCS.core_family(n, core), c), d, hrb, hu))
      +habs: {MCS.is_abstract_of(n, MCS.core_family(n, core), c) == True{} : Bool} =
        unused_implies_abstract(n, core, cert, hsupp, c, huc)
      Logic.bool_absurd(
        Equal.trans(Bool, True{}, MCS.is_abstract_of(n, MCS.core_family(n, core), c), False{},
          Equal.sym(Bool, MCS.is_abstract_of(n, MCS.core_family(n, core), c), True{}, habs), hcon),
        {False{} == True{} : Bool})

def unused_no_concrete_desc(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool},
    +d: FinLib.At(n), +hu: {unused_of(n, cert, d) == True{} : Bool},
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m)) ->
    {MCS.no_concrete_desc_over(n, MCS.core_family(n, core), d, m, cs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          Logic.and_join(
            Logic.imp_bool(Bool.not(MCS.is_abstract_of(n, fam, c)),
              Bool.not(MCS.strict_super_reaches_bool(n, fam, c, d))),
            MCS.no_concrete_desc_over(n, fam, d, k, tl),
            Logic.imp_complete(Bool.not(MCS.is_abstract_of(n, fam, c)),
              Bool.not(MCS.strict_super_reaches_bool(n, fam, c, d)),
              hnot =>
                unused_blocks_concrete_reach_go(n, core, cert, hsupp, c, d, hu,
                  Logic.not_true_to_false(MCS.is_abstract_of(n, fam, c), hnot),
                  MCS.strict_super_reaches_bool(n, fam, c, d), {==})),
            unused_no_concrete_desc(n, core, cert, hsupp, d, hu, k, tl))

def supp_decl_to_core_supported(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool},
    +d: FinLib.At(n), +hd: {supp_decl_ok(n, core, cert, d) == True{} : Bool}) ->
    {MCS.core_decl_supported_ok(n, core, d) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +h1: {supp_origin_ok(n, fam, d) == True{} : Bool} = supp_decl_origin(n, core, cert, d, hd)
  +h2_src: {supp_abs_cert_ok(n, core, cert, d) == True{} : Bool} = supp_decl_abs_part(n, core, cert, d, hd)
  +h3: {MCS.supp_super_ok(n, fam, d, MCS.super_of(n, fam, d)) == True{} : Bool} =
    supp_decl_super(n, core, cert, d, hd)
  +ht3: {Bool.and(MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
           Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d))) == True{} : Bool} =
    supp_decl_tail3(n, core, cert, d, hd)
  +h4: {MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))) == True{} : Bool} =
    Logic.and_left(
      MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
      Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d)), ht3)
  +h5: {supp_group_child_ok(n, core, d) == True{} : Bool} =
    Logic.and_left(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d),
      Logic.and_right(
        MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
        Bool.and(supp_group_child_ok(n, core, d), supp_unused_ok(n, core, cert, d)), ht3))
  +p_par: Bool = Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d))
  +p_ref: Bool = MCS.ref_to_is_basic(n, MCS.reference_of(n, fam, d))
  +p_ch: Bool = MCS.no_child_of_over(n, fam, d, n, FinLib.indices(n))
  +p_grp: Bool = NatLib.range_eq(MCS.group_of(n, core, d), NatLib.unrestricted())
  +m_unr: Bool = NatLib.range_eq(MCS.multiplicity_of(n, fam, d), NatLib.unrestricted())
  +m_zero: Bool = NatLib.range_eq(MCS.multiplicity_of(n, fam, d), NatLib.exact_range(0n))
  +m_desc: Bool = MCS.no_concrete_desc_over(n, fam, d, n, FinLib.indices(n))
  +abs_out: Bool = Logic.imp_bool(MCS.is_abstract_of(n, fam, d),
    Bool.and(p_par, Bool.and(p_ref, Bool.and(p_ch, Bool.and(p_grp,
      Bool.or(m_unr, Bool.and(m_zero, m_desc)))))))
  +h2: {abs_out == True{} : Bool} =
    Logic.imp_complete(MCS.is_abstract_of(n, fam, d),
      Bool.and(p_par, Bool.and(p_ref, Bool.and(p_ch, Bool.and(p_grp,
        Bool.or(m_unr, Bool.and(m_zero, m_desc)))))),
      habs =>
        +ha: {Bool.and(p_par, Bool.and(p_ref, Bool.and(p_ch, Bool.and(p_grp,
                Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d))))))) == True{} : Bool} =
          Logic.imp_sound(MCS.is_abstract_of(n, fam, d),
            Bool.and(p_par, Bool.and(p_ref, Bool.and(p_ch, Bool.and(p_grp,
              Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d))))))),
            h2_src, habs)
        +hr1: {Bool.and(p_ref, Bool.and(p_ch, Bool.and(p_grp,
                 Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d)))))) == True{} : Bool} =
          Logic.and_right(p_par, Bool.and(p_ref, Bool.and(p_ch, Bool.and(p_grp,
            Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d)))))), ha)
        +hr2: {Bool.and(p_ch, Bool.and(p_grp,
                 Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d))))) == True{} : Bool} =
          Logic.and_right(p_ref, Bool.and(p_ch, Bool.and(p_grp,
            Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d))))), hr1)
        +hr3: {Bool.and(p_grp,
                 Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d)))) == True{} : Bool} =
          Logic.and_right(p_ch, Bool.and(p_grp,
            Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d)))), hr2)
        +hm: {Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d))) == True{} : Bool} =
          Logic.and_right(p_grp, Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d))), hr3)
        +hm_out: {Bool.or(m_unr, Bool.and(m_zero, m_desc)) == True{} : Bool} =
          Span.or_split_use(m_unr, Bool.and(m_zero, unused_of(n, cert, d)),
            {Bool.or(m_unr, Bool.and(m_zero, m_desc)) == True{} : Bool}, hm,
            hu1 => Logic.or_left_true(m_unr, Bool.and(m_zero, m_desc), hu1),
            hu2 =>
              +hu2d: {Bool.and(m_zero, unused_of(n, cert, d)) == True{} : Bool} = hu2
              Logic.or_right_true(m_unr, Bool.and(m_zero, m_desc),
                Logic.and_join(m_zero, m_desc,
                  Logic.and_left(m_zero, unused_of(n, cert, d), hu2d),
                  unused_no_concrete_desc(n, core, cert, hsupp, d,
                    Logic.and_right(m_zero, unused_of(n, cert, d), hu2d), n, FinLib.indices(n)))))
        Logic.and_join(p_par, Bool.and(p_ref, Bool.and(p_ch, Bool.and(p_grp, Bool.or(m_unr, Bool.and(m_zero, m_desc))))),
          Logic.and_left(p_par, Bool.and(p_ref, Bool.and(p_ch, Bool.and(p_grp, Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d)))))), ha),
          Logic.and_join(p_ref, Bool.and(p_ch, Bool.and(p_grp, Bool.or(m_unr, Bool.and(m_zero, m_desc)))),
            Logic.and_left(p_ref, Bool.and(p_ch, Bool.and(p_grp, Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d))))), hr1),
            Logic.and_join(p_ch, Bool.and(p_grp, Bool.or(m_unr, Bool.and(m_zero, m_desc))),
              Logic.and_left(p_ch, Bool.and(p_grp, Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d)))), hr2),
              Logic.and_join(p_grp, Bool.or(m_unr, Bool.and(m_zero, m_desc)),
                Logic.and_left(p_grp, Bool.or(m_unr, Bool.and(m_zero, unused_of(n, cert, d))), hr3),
                hm_out)))))
  Logic.and_join(supp_origin_ok(n, fam, d),
    Bool.and(abs_out,
      Bool.and(MCS.supp_super_ok(n, fam, d, MCS.super_of(n, fam, d)),
        Bool.and(MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
          supp_group_child_ok(n, core, d)))),
    h1,
    Logic.and_join(abs_out,
      Bool.and(MCS.supp_super_ok(n, fam, d, MCS.super_of(n, fam, d)),
        Bool.and(MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
          supp_group_child_ok(n, core, d))),
      h2,
      Logic.and_join(MCS.supp_super_ok(n, fam, d, MCS.super_of(n, fam, d)),
        Bool.and(MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
          supp_group_child_ok(n, core, d)),
        h3,
        Logic.and_join(
          MCS.supp_target_ok(n, fam, MCS.ref_to_target(n, MCS.reference_of(n, fam, d))),
          supp_group_child_ok(n, core, d), h4, h5))))

def admitted_supported_over(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool},
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m),
    +hds: {supp_decls_over(n, core, cert, m, ds) == True{} : Bool}) ->
    {MCS.core_supported_over(n, core, m, ds) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Logic.and_join(
            MCS.core_decl_supported_ok(n, core, d),
            MCS.core_supported_over(n, core, k, tl),
            supp_decl_to_core_supported(n, core, cert, hsupp, d,
              Logic.and_left(supp_decl_ok(n, core, cert, d), supp_decls_over(n, core, cert, k, tl), hds)),
            admitted_supported_over(n, core, cert, hsupp, k, tl,
              Logic.and_right(supp_decl_ok(n, core, cert, d), supp_decls_over(n, core, cert, k, tl), hds)))

# [proof->req~clafer-effective-core~1]
def admitted_supported(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hc: {core_checks_bool(n, core, cert) == True{} : Bool}) ->
    {MCS.core_supported_bool(n, core) == True{} : Bool}:
  +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool} =
    Logic.and_right(wf_checks_bool(n, core, cert), support_checks_bool(n, core, cert), hc)
  admitted_supported_over(n, core, cert, hsupp, n, FinLib.indices(n), hsupp)

# --- Admitted Well-Formedness Proof ---

def origin_non_prim_shape(+n: Nat, +fam: MCS.Family<n>, +c: FinLib.At(n), +o: Syntax.Origin,
    +ho: {Bool.or(Syntax.origin_is_root(o), Syntax.origin_is_user(o)) == True{} : Bool}) ->
    Logic.And(
      {MCS.fam_prim_shape_ok(n, fam, c, o) == True{} : Bool},
      {MCS.fam_unique_prim_at(n, fam, c, o) == True{} : Bool}):
  match o:
    case Syntax.SyntheticRoot{}: ({==}, {==})
    case Syntax.User{}: ({==}, {==})
    case Syntax.Primitive{dom}:
      Logic.false_eq_true_absurd(ho,
        Logic.And(
          {MCS.fam_prim_shape_ok(n, fam, c, Syntax.Primitive{dom}) == True{} : Bool},
          {MCS.fam_unique_prim_at(n, fam, c, Syntax.Primitive{dom}) == True{} : Bool}))

def maybe_is_none_sound(-A: Data, +m: Maybe<&2, A>,
    h: {Syntax.maybe_is_none(A, m) == True{} : Bool}) -> {m == None{} : Maybe<&2, A>}:
  match m:
    case None{}: {==}
    case Some{x}: Logic.false_eq_true_absurd(h, {Some{x} == None{} : Maybe<&2, A>})

def ref_is_basic_kind(+n: Nat, +r: MCS.ReferenceTo<n>,
    h: {MCS.ref_to_is_basic(n, r) == True{} : Bool}) ->
    {MCS.ref_to_kind(n, r) == Syntax.Basic{} : Syntax.ClaferKind}:
  match r:
    case MCS.RefBasic{}: {==}
    case MCS.RefSetTo{_}: Logic.false_eq_true_absurd(h, {Syntax.RefSet{} == Syntax.Basic{} : Syntax.ClaferKind})
    case MCS.RefBagTo{_}: Logic.false_eq_true_absurd(h, {Syntax.RefBag{} == Syntax.Basic{} : Syntax.ClaferKind})

def supp_abs_parent_and_basic(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool},
    +d: FinLib.At(n), +habs: {MCS.is_abstract_of(n, MCS.core_family(n, core), d) == True{} : Bool}) ->
    Logic.And(
      {MCS.parent_of(n, MCS.core_family(n, core), d) == None{} : Maybe<&2, FinLib.At(n)>},
      {MCS.ref_to_is_basic(n, MCS.reference_of(n, MCS.core_family(n, core), d)) == True{} : Bool}):
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +p_par: Bool = Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, d))
  +p_ref: Bool = MCS.ref_to_is_basic(n, MCS.reference_of(n, fam, d))
  +p_rest: Bool = Bool.and(MCS.no_child_of_over(n, fam, d, n, FinLib.indices(n)),
    Bool.and(NatLib.range_eq(MCS.group_of(n, core, d), NatLib.unrestricted()),
      Bool.or(NatLib.range_eq(MCS.multiplicity_of(n, fam, d), NatLib.unrestricted()),
        Bool.and(NatLib.range_eq(MCS.multiplicity_of(n, fam, d), NatLib.exact_range(0n)),
          unused_of(n, cert, d)))))
  +ha: {Bool.and(p_par, Bool.and(p_ref, p_rest)) == True{} : Bool} =
    Logic.imp_sound(MCS.is_abstract_of(n, fam, d), Bool.and(p_par, Bool.and(p_ref, p_rest)),
      supp_decl_abs_part(n, core, cert, d, supp_decl_at(n, core, cert, hsupp, d)), habs)
  (maybe_is_none_sound(FinLib.At(n), MCS.parent_of(n, fam, d),
     Logic.and_left(p_par, Bool.and(p_ref, p_rest), ha)),
   Logic.and_left(p_ref, p_rest, Logic.and_right(p_par, Bool.and(p_ref, p_rest), ha)))

def supp_nested_abs_ok_go(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool},
    +c: FinLib.At(n), +mp: Maybe<&2, FinLib.At(n)>,
    +hmp: {MCS.parent_of(n, MCS.core_family(n, core), c) == mp : Maybe<&2, FinLib.At(n)>}) ->
    {MCS.fam_nested_abs_ok(n, MCS.core_family(n, core), c, mp) == True{} : Bool}:
  match mp:
    case None{}: {==}
    case Some{p}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      Logic.imp_complete(MCS.is_abstract_of(n, fam, c), MCS.is_abstract_of(n, fam, p),
        habs =>
          Span.and_elim(
            {MCS.parent_of(n, fam, c) == None{} : Maybe<&2, FinLib.At(n)>},
            {MCS.ref_to_is_basic(n, MCS.reference_of(n, fam, c)) == True{} : Bool},
            {MCS.is_abstract_of(n, fam, p) == True{} : Bool},
            supp_abs_parent_and_basic(n, core, cert, hsupp, c, habs),
            hpnone => _ =>
              MCS.maybe_none_some_absurd(FinLib.At(n), p,
                Equal.trans(Maybe<&2, FinLib.At(n)>, None{}, MCS.parent_of(n, fam, c), Some{p},
                  Equal.sym(Maybe<&2, FinLib.At(n)>, MCS.parent_of(n, fam, c), None{}, hpnone), hmp),
                {MCS.is_abstract_of(n, fam, p) == True{} : Bool})))

def supp_inh_ok_go(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool},
    +c: FinLib.At(n), +ms: Maybe<&2, FinLib.At(n)>,
    +hms: {MCS.super_of(n, MCS.core_family(n, core), c) == ms : Maybe<&2, FinLib.At(n)>}) ->
    {MCS.fam_inh_ok(n, MCS.core_family(n, core), c, ms) == True{} : Bool}:
  match ms:
    case None{}: {==}
    case Some{s}:
      +fam: MCS.Family<n> = MCS.core_family(n, core)
      +hsup_ok: {MCS.supp_super_ok(n, fam, c, Some{s}) == True{} : Bool} =
        %hms : {MCS.supp_super_ok(n, fam, c, _) == True{} : Bool}
        supp_decl_super(n, core, cert, c, supp_decl_at(n, core, cert, hsupp, c))
      +hs_abs: {MCS.is_abstract_of(n, fam, s) == True{} : Bool} =
        Logic.and_left(MCS.is_abstract_of(n, fam, s), MCS.ref_to_is_basic(n, MCS.reference_of(n, fam, c)), hsup_ok)
      +hc_bas: {MCS.ref_to_is_basic(n, MCS.reference_of(n, fam, c)) == True{} : Bool} =
        Logic.and_right(MCS.is_abstract_of(n, fam, s), MCS.ref_to_is_basic(n, MCS.reference_of(n, fam, c)), hsup_ok)
      Span.and_elim(
        {MCS.parent_of(n, fam, s) == None{} : Maybe<&2, FinLib.At(n)>},
        {MCS.ref_to_is_basic(n, MCS.reference_of(n, fam, s)) == True{} : Bool},
        {MCS.fam_inh_ok(n, fam, c, Some{s}) == True{} : Bool},
        supp_abs_parent_and_basic(n, core, cert, hsupp, s, hs_abs),
        hs_par => hs_bas =>
          +hkc: {MCS.ref_to_kind(n, MCS.reference_of(n, fam, c)) == Syntax.Basic{} : Syntax.ClaferKind} =
            ref_is_basic_kind(n, MCS.reference_of(n, fam, c), hc_bas)
          +hks: {MCS.ref_to_kind(n, MCS.reference_of(n, fam, s)) == Syntax.Basic{} : Syntax.ClaferKind} =
            ref_is_basic_kind(n, MCS.reference_of(n, fam, s), hs_bas)
          +hcan: {Syntax.can_extend_bool(
                    MCS.ref_to_kind(n, MCS.reference_of(n, fam, c)),
                    MCS.ref_to_kind(n, MCS.reference_of(n, fam, s))) == True{} : Bool} =
            Equal.trans(Bool,
              Syntax.can_extend_bool(MCS.ref_to_kind(n, MCS.reference_of(n, fam, c)),
                MCS.ref_to_kind(n, MCS.reference_of(n, fam, s))),
              Syntax.can_extend_bool(Syntax.Basic{}, MCS.ref_to_kind(n, MCS.reference_of(n, fam, s))),
              True{},
              Equal.cong(Syntax.ClaferKind, Bool,
                k => Syntax.can_extend_bool(k, MCS.ref_to_kind(n, MCS.reference_of(n, fam, s))),
                MCS.ref_to_kind(n, MCS.reference_of(n, fam, c)), Syntax.Basic{}, hkc),
              Equal.cong(Syntax.ClaferKind, Bool, k => Syntax.can_extend_bool(Syntax.Basic{}, k),
                MCS.ref_to_kind(n, MCS.reference_of(n, fam, s)), Syntax.Basic{}, hks))
          +hip: {MCS.fam_inh_parent_ok(n, MCS.parent_of(n, fam, c), MCS.parent_of(n, fam, s)) == True{} : Bool} =
            Equal.cong(Maybe<&2, FinLib.At(n)>, Bool,
              mp => MCS.fam_inh_parent_ok(n, MCS.parent_of(n, fam, c), mp),
              MCS.parent_of(n, fam, s), None{}, hs_par)
          Logic.and_join(
            Syntax.can_extend_bool(MCS.ref_to_kind(n, MCS.reference_of(n, fam, c)),
              MCS.ref_to_kind(n, MCS.reference_of(n, fam, s))),
            MCS.fam_inh_parent_ok(n, MCS.parent_of(n, fam, c), MCS.parent_of(n, fam, s)),
            hcan, hip))

def wf_decl_to_fam_decl(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hpr: {rank_dec_over(n, MCS.fam_parent(n, MCS.core_family(n, core)), cert_parent_rank(n, cert), n, FinLib.indices(n)) == True{} : Bool},
    +hsr: {rank_dec_over(n, MCS.fam_super(n, MCS.core_family(n, core)), cert_super_rank(n, cert), n, FinLib.indices(n)) == True{} : Bool},
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool},
    +c: FinLib.At(n), +hwfd: {wf_decl_ok(n, core, c) == True{} : Bool}) ->
    Logic.And(
      {MCS.fam_decl_wf_ok(n, MCS.core_family(n, core), c) == True{} : Bool},
      {NatLib.valid_range_bool(MCS.group_of(n, core, c)) == True{} : Bool}):
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +w1: Bool = Logic.bool_eq(Syntax.origin_is_root(MCS.origin_of(n, fam, c)), FinLib.fin_eq(n, c, MCS.fam_root(n, fam)))
  +w2: Bool = NatLib.valid_range_bool(MCS.multiplicity_of(n, fam, c))
  +w3: Bool = NatLib.valid_range_bool(MCS.group_of(n, core, c))
  +w4: Bool = Logic.imp_bool(
    Bool.and(Syntax.maybe_is_none(FinLib.At(n), MCS.parent_of(n, fam, c)),
      Bool.not(FinLib.fin_eq(n, c, MCS.fam_root(n, fam)))),
    MCS.is_abstract_of(n, fam, c))
  +hw1: {w1 == True{} : Bool} = Logic.and_left(w1, Bool.and(w2, Bool.and(w3, w4)), hwfd)
  +ht1: {Bool.and(w2, Bool.and(w3, w4)) == True{} : Bool} = Logic.and_right(w1, Bool.and(w2, Bool.and(w3, w4)), hwfd)
  +hw2: {w2 == True{} : Bool} = Logic.and_left(w2, Bool.and(w3, w4), ht1)
  +ht2: {Bool.and(w3, w4) == True{} : Bool} = Logic.and_right(w2, Bool.and(w3, w4), ht1)
  +hw3: {w3 == True{} : Bool} = Logic.and_left(w3, w4, ht2)
  +hw4: {w4 == True{} : Bool} = Logic.and_right(w3, w4, ht2)
  +hpa: {MCS.parent_acyclic_from(n, fam, n, Some{c}) == True{} : Bool} =
    Equal.trans(Bool,
      MCS.parent_acyclic_from(n, fam, n, Some{c}),
      acyclic_from(n, MCS.fam_parent(n, fam), n, Some{c}), True{},
      parent_acyclic_eq(n, fam, n, Some{c}),
      rank_dec_implies_acyclic(n, MCS.fam_parent(n, fam), cert_parent_rank(n, cert), hpr, c))
  +hsa: {MCS.super_acyclic_from(n, fam, n, Some{c}) == True{} : Bool} =
    Equal.trans(Bool,
      MCS.super_acyclic_from(n, fam, n, Some{c}),
      acyclic_from(n, MCS.fam_super(n, fam), n, Some{c}), True{},
      super_acyclic_eq(n, fam, n, Some{c}),
      rank_dec_implies_acyclic(n, MCS.fam_super(n, fam), cert_super_rank(n, cert), hsr, c))
  +b2: Bool = MCS.fam_prim_shape_ok(n, fam, c, MCS.origin_of(n, fam, c))
  +b3: Bool = MCS.fam_unique_prim_at(n, fam, c, MCS.origin_of(n, fam, c))
  +b5: Bool = MCS.fam_nested_abs_ok(n, fam, c, MCS.parent_of(n, fam, c))
  +b6: Bool = MCS.fam_inh_ok(n, fam, c, MCS.super_of(n, fam, c))
  +b7: Bool = MCS.parent_acyclic_from(n, fam, n, Some{c})
  +b8: Bool = MCS.super_acyclic_from(n, fam, n, Some{c})
  Span.and_elim({b2 == True{} : Bool}, {b3 == True{} : Bool},
    Logic.And({MCS.fam_decl_wf_ok(n, fam, c) == True{} : Bool}, {w3 == True{} : Bool}),
    origin_non_prim_shape(n, fam, c, MCS.origin_of(n, fam, c),
      supp_decl_origin(n, core, cert, c, supp_decl_at(n, core, cert, hsupp, c))),
    hp1 => hp2 =>
      (Logic.and_join(w1, Bool.and(b2, Bool.and(b3, Bool.and(w4, Bool.and(b5, Bool.and(b6, Bool.and(b7, Bool.and(b8, w2))))))), hw1,
         Logic.and_join(b2, Bool.and(b3, Bool.and(w4, Bool.and(b5, Bool.and(b6, Bool.and(b7, Bool.and(b8, w2)))))), hp1,
           Logic.and_join(b3, Bool.and(w4, Bool.and(b5, Bool.and(b6, Bool.and(b7, Bool.and(b8, w2))))), hp2,
             Logic.and_join(w4, Bool.and(b5, Bool.and(b6, Bool.and(b7, Bool.and(b8, w2)))), hw4,
               Logic.and_join(b5, Bool.and(b6, Bool.and(b7, Bool.and(b8, w2))),
                 supp_nested_abs_ok_go(n, core, cert, hsupp, c, MCS.parent_of(n, fam, c), {==}),
                 Logic.and_join(b6, Bool.and(b7, Bool.and(b8, w2)),
                   supp_inh_ok_go(n, core, cert, hsupp, c, MCS.super_of(n, fam, c), {==}),
                   Logic.and_join(b7, Bool.and(b8, w2), hpa,
                     Logic.and_join(b8, w2, hsa, hw2)))))))),
       hw3))

def admitted_wf_over(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hpr: {rank_dec_over(n, MCS.fam_parent(n, MCS.core_family(n, core)), cert_parent_rank(n, cert), n, FinLib.indices(n)) == True{} : Bool},
    +hsr: {rank_dec_over(n, MCS.fam_super(n, MCS.core_family(n, core)), cert_super_rank(n, cert), n, FinLib.indices(n)) == True{} : Bool},
    +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool},
    +m: Nat, +ds: FinLib.Vec(FinLib.At(n), m),
    +hwf: {wf_decls_over(n, core, m, ds) == True{} : Bool}) ->
    Logic.And(
      {MCS.fam_all_decls_wf(n, MCS.core_family(n, core), m, ds) == True{} : Bool},
      {MCS.valid_groups_over(n, core, m, ds) == True{} : Bool}):
  match m:
    case 0n: ({==}, {==})
    case 1n+k:
      match ds:
        case FinLib.Cell{c, tl}:
          +fam: MCS.Family<n> = MCS.core_family(n, core)
          Span.and_elim(
            {MCS.fam_decl_wf_ok(n, fam, c) == True{} : Bool},
            {NatLib.valid_range_bool(MCS.group_of(n, core, c)) == True{} : Bool},
            Logic.And(
              {MCS.fam_all_decls_wf(n, fam, 1n+k, FinLib.Cell{c, tl}) == True{} : Bool},
              {MCS.valid_groups_over(n, core, 1n+k, FinLib.Cell{c, tl}) == True{} : Bool}),
            wf_decl_to_fam_decl(n, core, cert, hpr, hsr, hsupp, c,
              Logic.and_left(wf_decl_ok(n, core, c), wf_decls_over(n, core, k, tl), hwf)),
            hfc => hgc =>
              Span.and_elim(
                {MCS.fam_all_decls_wf(n, fam, k, tl) == True{} : Bool},
                {MCS.valid_groups_over(n, core, k, tl) == True{} : Bool},
                Logic.And(
                  {MCS.fam_all_decls_wf(n, fam, 1n+k, FinLib.Cell{c, tl}) == True{} : Bool},
                  {MCS.valid_groups_over(n, core, 1n+k, FinLib.Cell{c, tl}) == True{} : Bool}),
                admitted_wf_over(n, core, cert, hpr, hsr, hsupp, k, tl,
                  Logic.and_right(wf_decl_ok(n, core, c), wf_decls_over(n, core, k, tl), hwf)),
                hft => hgt =>
                  (Logic.and_join(MCS.fam_decl_wf_ok(n, fam, c), MCS.fam_all_decls_wf(n, fam, k, tl), hfc, hft),
                   Logic.and_join(NatLib.valid_range_bool(MCS.group_of(n, core, c)),
                     MCS.valid_groups_over(n, core, k, tl), hgc, hgt))))

# [proof->req~clafer-effective-core~1]
def admitted_well_formed(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +hc: {core_checks_bool(n, core, cert) == True{} : Bool}) ->
    {MCS.core_well_formed_bool(n, core) == True{} : Bool}:
  +fam: MCS.Family<n> = MCS.core_family(n, core)
  +hwfc: {wf_checks_bool(n, core, cert) == True{} : Bool} =
    Logic.and_left(wf_checks_bool(n, core, cert), support_checks_bool(n, core, cert), hc)
  +hsupp: {support_checks_bool(n, core, cert) == True{} : Bool} =
    Logic.and_right(wf_checks_bool(n, core, cert), support_checks_bool(n, core, cert), hc)
  +b1: Bool = MCS.vec_nodup_nat(n, MCS.core_ids(n, core))
  +b2: Bool = MCS.fam_root_shape_ok(n, fam)
  +b3: Bool = rank_dec_over(n, MCS.fam_parent(n, fam), cert_parent_rank(n, cert), n, FinLib.indices(n))
  +b4: Bool = rank_dec_over(n, MCS.fam_super(n, fam), cert_super_rank(n, cert), n, FinLib.indices(n))
  +b5: Bool = wf_decls_over(n, core, n, FinLib.indices(n))
  +h1: {b1 == True{} : Bool} = Logic.and_left(b1, Bool.and(b2, Bool.and(b3, Bool.and(b4, b5))), hwfc)
  +hr1: {Bool.and(b2, Bool.and(b3, Bool.and(b4, b5))) == True{} : Bool} =
    Logic.and_right(b1, Bool.and(b2, Bool.and(b3, Bool.and(b4, b5))), hwfc)
  +h2: {b2 == True{} : Bool} = Logic.and_left(b2, Bool.and(b3, Bool.and(b4, b5)), hr1)
  +hr2: {Bool.and(b3, Bool.and(b4, b5)) == True{} : Bool} =
    Logic.and_right(b2, Bool.and(b3, Bool.and(b4, b5)), hr1)
  +h3: {b3 == True{} : Bool} = Logic.and_left(b3, Bool.and(b4, b5), hr2)
  +hr3: {Bool.and(b4, b5) == True{} : Bool} = Logic.and_right(b3, Bool.and(b4, b5), hr2)
  +h4: {b4 == True{} : Bool} = Logic.and_left(b4, b5, hr3)
  +h5: {b5 == True{} : Bool} = Logic.and_right(b4, b5, hr3)
  Span.and_elim(
    {MCS.fam_all_decls_wf(n, fam, n, FinLib.indices(n)) == True{} : Bool},
    {MCS.valid_groups_over(n, core, n, FinLib.indices(n)) == True{} : Bool},
    {MCS.core_well_formed_bool(n, core) == True{} : Bool},
    admitted_wf_over(n, core, cert, h3, h4, hsupp, n, FinLib.indices(n), h5),
    hfam_all => hgrps =>
      Logic.and_join(
        MCS.family_well_formed_bool(n, fam),
        Bool.and(b1, MCS.valid_groups_over(n, core, n, FinLib.indices(n))),
        Logic.and_join(b2, MCS.fam_all_decls_wf(n, fam, n, FinLib.indices(n)), h2, hfam_all),
        Logic.and_join(b1, MCS.valid_groups_over(n, core, n, FinLib.indices(n)), h1, hgrps)))

# ---------------------------------------------------------------------------
# Combined entrypoint correctness: run_correct_sound & run_correct_complete
# ---------------------------------------------------------------------------

def RunIsCand(r: RunResult) -> Data:
  match r:
    case RUnsupportedCore{}: Empty
    case RCandidate{_}: Unit

def run_unsup_cand_absurd(+res: VerifyResult,
    h: {RUnsupportedCore{} == RCandidate{res} : RunResult}, -R: Type) -> R:
  +e: Empty =
    %Equal.sym(RunResult, RUnsupportedCore{}, RCandidate{res}, h) : RunIsCand(_)
    Unit{}
  Empty.absurd(R, e)

def run_get_or(+d: VerifyResult, r: RunResult) -> VerifyResult:
  match r:
    case RUnsupportedCore{}: d
    case RCandidate{v}: v

def rcandidate_inj(+a: VerifyResult, +b: VerifyResult,
    h: {RCandidate{a} == RCandidate{b} : RunResult}) -> {a == b : VerifyResult}:
  Equal.cong(RunResult, VerifyResult, r => run_get_or(a, r), RCandidate{a}, RCandidate{b}, h)

def run_step_rcand_inv(+cb: Bool, +vr: VerifyResult, +res: VerifyResult,
    h: {run_step(cb, vr) == RCandidate{res} : RunResult}) ->
    Logic.And({cb == True{} : Bool}, {vr == res : VerifyResult}):
  match cb:
    case False{}:
      run_unsup_cand_absurd(res, h, Logic.And({False{} == True{} : Bool}, {vr == res : VerifyResult}))
    case True{}: ({==}, rcandidate_inj(vr, res, h))

# [proof->req~clafer-finite-checker~1]
def run_correct_sound(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +raw: RawCandidate,
    +cand: Semantics.FinCandidate<n, List.length(&2, Nat, raw_objects(raw))>,
    +hdec: {decode_raw(n, core, raw) == Some{cand} :
      Maybe<&2, Semantics.FinCandidate<n, List.length(&2, Nat, raw_objects(raw))>>},
    +h: {run_raw(n, core, cert, raw) == RCandidate{VSatisfies{}} : RunResult}) ->
    Logic.And(
      {MCS.core_well_formed_bool(n, core) == True{} : Bool},
      Logic.And(
        {MCS.core_supported_bool(n, core) == True{} : Bool},
        Semantics.StructuralValid<n, List.length(&2, Nat, raw_objects(raw)), core, cand>)):
  Span.and_elim(
    {core_checks_bool(n, core, cert) == True{} : Bool},
    {verify_raw(n, core, raw) == VSatisfies{} : VerifyResult},
    Logic.And(
      {MCS.core_well_formed_bool(n, core) == True{} : Bool},
      Logic.And(
        {MCS.core_supported_bool(n, core) == True{} : Bool},
        Semantics.StructuralValid<n, List.length(&2, Nat, raw_objects(raw)), core, cand>)),
    run_step_rcand_inv(core_checks_bool(n, core, cert), verify_raw(n, core, raw), VSatisfies{}, h),
    hc => hv =>
      +hcd: {core_checks_bool(n, core, cert) == True{} : Bool} = hc
      (admitted_well_formed(n, core, cert, hcd),
       (admitted_supported(n, core, cert, hcd),
        verify_correct_sound(n, core, raw, cand, hdec, hv))))

def run_step_true(+cb: Bool, +vr: VerifyResult, h: {cb == True{} : Bool}) ->
    {run_step(cb, vr) == RCandidate{vr} : RunResult}:
  %Equal.sym(Bool, cb, True{}, h) : {run_step(_, vr) == RCandidate{vr} : RunResult}
  {==}

# [proof->req~clafer-finite-checker~1]
def run_correct_complete(+n: Nat, +core: MCS.EffectiveCore<n>, +cert: CoreCertificate<n>,
    +raw: RawCandidate,
    +cand: Semantics.FinCandidate<n, List.length(&2, Nat, raw_objects(raw))>,
    +hc: {core_checks_bool(n, core, cert) == True{} : Bool},
    +htab: {tables_valid_bool(n, core, raw) == True{} : Bool},
    +hdec: {decode_raw(n, core, raw) == Some{cand} :
      Maybe<&2, Semantics.FinCandidate<n, List.length(&2, Nat, raw_objects(raw))>>},
    v: Semantics.StructuralValid<n, List.length(&2, Nat, raw_objects(raw)), core, cand>) ->
    {run_raw(n, core, cert, raw) == RCandidate{VSatisfies{}} : RunResult}:
  Equal.trans(RunResult,
    run_raw(n, core, cert, raw),
    RCandidate{verify_raw(n, core, raw)},
    RCandidate{VSatisfies{}},
    run_step_true(core_checks_bool(n, core, cert), verify_raw(n, core, raw), hc),
    Equal.cong(VerifyResult, RunResult, r => RCandidate{r},
      verify_raw(n, core, raw), VSatisfies{},
      verify_correct_complete(n, core, raw, cand, htab, hdec, v)))
