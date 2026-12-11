import Base
import ../../Common/Logic.bend as Logic
import ../../Common/Nat.bend as NatLib
import ../../Common/Int.bend as IntLib
import ../../Common/Fin.bend as FinLib
import ../../Common/List.bend as ListLib
import ../Core/Syntax.bend as Syntax
import ../Core/MCS.bend as MCS
import ./Protocol.bend as Protocol

# Checked effective-IR import boundary over compiler UIDs, signed-integer
# bound sentinels, and UID candidate translation (SoSyM §§5.3–5.5, §6.2.2/Fig. 22,
# guarded #49/#50 contract).
# Canonical Lean reference: Clafer/Verification/{Import,ImportProofs}.lean.

# ---------------------------------------------------------------------------
# Public import data types (100% Data-first)
# ---------------------------------------------------------------------------

# Lower Nat bound paired with signed-integer upper sentinel (-1 = Unbounded, >= 0 = Finite).
# [impl->req~clafer-resolved-import~1]
type BoundPair is Data:
  BoundPair{+low: Nat, +high: IntLib.Integer}

def bp_low(bp: BoundPair) -> Nat:
  match bp:
    case BoundPair{lo, _}: lo

def bp_high(bp: BoundPair) -> IntLib.Integer:
  match bp:
    case BoundPair{_, hi}: hi

def bound_pair_eq(+a: BoundPair, +b: BoundPair) -> Bool:
  match a b:
    case BoundPair{la, ha} BoundPair{lb, hb}:
      Bool.and(NatLib.nat_eq(la, lb), IntLib.int_eq(ha, hb))

# [impl->req~clafer-resolved-import~1]
type ImportRow is Data:
  ImportRow{
    +uid: String,
    +name: String,
    +parent_uid: String,
    +is_abstract: Bool,
    +super_uid: Maybe<&2, String>,
    +ref_mode: String,
    +target_uid: Maybe<&2, String>,
    +card: BoundPair,
    +group_card: BoundPair,
    +parent_rank: Nat,
    +super_rank: Nat,
    +unused: Bool
  }

def row_uid(r: ImportRow) -> String:
  match r:
    case ImportRow{u, _, _, _, _, _, _, _, _, _, _, _}: u

def row_name(r: ImportRow) -> String:
  match r:
    case ImportRow{_, nm, _, _, _, _, _, _, _, _, _, _}: nm

def row_parent_uid(r: ImportRow) -> String:
  match r:
    case ImportRow{_, _, p, _, _, _, _, _, _, _, _, _}: p

def row_is_abstract(r: ImportRow) -> Bool:
  match r:
    case ImportRow{_, _, _, a, _, _, _, _, _, _, _, _}: a

def row_super_uid(r: ImportRow) -> Maybe<&2, String>:
  match r:
    case ImportRow{_, _, _, _, s, _, _, _, _, _, _, _}: s

def row_ref_mode(r: ImportRow) -> String:
  match r:
    case ImportRow{_, _, _, _, _, m, _, _, _, _, _, _}: m

def row_target_uid(r: ImportRow) -> Maybe<&2, String>:
  match r:
    case ImportRow{_, _, _, _, _, _, t, _, _, _, _, _}: t

def row_card(r: ImportRow) -> BoundPair:
  match r:
    case ImportRow{_, _, _, _, _, _, _, c, _, _, _, _}: c

def row_group_card(r: ImportRow) -> BoundPair:
  match r:
    case ImportRow{_, _, _, _, _, _, _, _, g, _, _, _}: g

def row_parent_rank(r: ImportRow) -> Nat:
  match r:
    case ImportRow{_, _, _, _, _, _, _, _, _, pr, _, _}: pr

def row_super_rank(r: ImportRow) -> Nat:
  match r:
    case ImportRow{_, _, _, _, _, _, _, _, _, _, sr, _}: sr

def row_unused(r: ImportRow) -> Bool:
  match r:
    case ImportRow{_, _, _, _, _, _, _, _, _, _, _, un}: un

# [impl->req~clafer-resolved-import~1]
type ImportInput is Data:
  ImportInput{+rows: List<&2, ImportRow>}

def input_rows(inp: ImportInput) -> List<&2, ImportRow>:
  match inp:
    case ImportInput{rs}: rs

# [impl->req~clafer-resolved-import~1]
type UidMemberRow is Data:
  UidMemberRow{+uid: String, +obj: Nat}

def uid_member_uid(r: UidMemberRow) -> String:
  match r:
    case UidMemberRow{u, _}: u

def uid_member_obj(r: UidMemberRow) -> Nat:
  match r:
    case UidMemberRow{_, o}: o

# [impl->req~clafer-resolved-import~1]
type UidLinkRow is Data:
  UidLinkRow{+uid: String, +src: Nat, +tgt: Nat}

def uid_link_uid(r: UidLinkRow) -> String:
  match r:
    case UidLinkRow{u, _, _}: u

def uid_link_src(r: UidLinkRow) -> Nat:
  match r:
    case UidLinkRow{_, s, _}: s

def uid_link_tgt(r: UidLinkRow) -> Nat:
  match r:
    case UidLinkRow{_, _, t}: t

# [impl->req~clafer-resolved-import~1]
type UidCandidate is Data:
  UidCandidate{
    +objects: List<&2, Nat>,
    +root: Nat,
    +members: List<&2, UidMemberRow>,
    +containment: List<&2, UidLinkRow>,
    +references: List<&2, UidLinkRow>
  }

def uc_objects(c: UidCandidate) -> List<&2, Nat>:
  match c:
    case UidCandidate{objs, _, _, _, _}: objs

def uc_root(c: UidCandidate) -> Nat:
  match c:
    case UidCandidate{_, rt, _, _, _}: rt

def uc_members(c: UidCandidate) -> List<&2, UidMemberRow>:
  match c:
    case UidCandidate{_, _, ms, _, _}: ms

def uc_containment(c: UidCandidate) -> List<&2, UidLinkRow>:
  match c:
    case UidCandidate{_, _, _, cs, _}: cs

def uc_references(c: UidCandidate) -> List<&2, UidLinkRow>:
  match c:
    case UidCandidate{_, _, _, _, rs}: rs

# ---------------------------------------------------------------------------
# Bound sentinel encoding / decoding and injectivity proof
# ---------------------------------------------------------------------------

# [impl->req~clafer-resolved-import~1]
def range_data(+r: NatLib.Range) -> BoundPair:
  match r:
    case NatLib.Range{lo, NatLib.Unbounded{}}: BoundPair{lo, IntLib.Negative{0n}}
    case NatLib.Range{lo, NatLib.Finite{hi}}: BoundPair{lo, IntLib.Nonnegative{hi}}

# [impl->req~clafer-resolved-import~1]
def parse_bound(+bp: BoundPair) -> Maybe<&2, NatLib.Range>:
  match bp:
    case BoundPair{lo, IntLib.Nonnegative{hi}}: Some{NatLib.Range{lo, NatLib.Finite{hi}}}
    case BoundPair{lo, IntLib.Negative{0n}}: Some{NatLib.Range{lo, NatLib.Unbounded{}}}
    case BoundPair{_, IntLib.Negative{1n+_}}: None{}

def range_of_parsed(+lo: Nat, +mr: Maybe<&2, NatLib.Range>) -> NatLib.Range:
  match mr:
    case Some{r}: r
    case None{}: NatLib.Range{lo, NatLib.Finite{0n}}

def range_of_bound(+bp: BoundPair) -> NatLib.Range:
  range_of_parsed(bp_low(bp), parse_bound(bp))

# [proof->req~clafer-resolved-import~1]
def parse_bound_range_data(+r: NatLib.Range) ->
    {parse_bound(range_data(r)) == Some{r} : Maybe<&2, NatLib.Range>}:
  match r:
    case NatLib.Range{_, NatLib.Unbounded{}}: {==}
    case NatLib.Range{_, NatLib.Finite{_}}: {==}

# [proof->req~clafer-resolved-import~1]
def range_data_injective(+a: NatLib.Range, +b: NatLib.Range,
    h: {range_data(a) == range_data(b) : BoundPair}) ->
    {a == b : NatLib.Range}:
  MCS.maybe_some_inj(NatLib.Range, a, b,
    Equal.trans(Maybe<&2, NatLib.Range>,
      Some{a}, parse_bound(range_data(a)), Some{b},
      Equal.sym(Maybe<&2, NatLib.Range>, parse_bound(range_data(a)), Some{a},
        parse_bound_range_data(a)),
      Equal.trans(Maybe<&2, NatLib.Range>,
        parse_bound(range_data(a)), parse_bound(range_data(b)), Some{b},
        Equal.cong(BoundPair, Maybe<&2, NatLib.Range>, bp => parse_bound(bp),
          range_data(a), range_data(b), h),
        parse_bound_range_data(b))))

# ---------------------------------------------------------------------------
# Synthetic root, UID lookup, binding checks, normalization, and translation
# ---------------------------------------------------------------------------

def root_row() -> ImportRow:
  ImportRow{
    "root", "Sing", "", False{}, None{}, "basic", None{},
    BoundPair{1n, IntLib.Nonnegative{1n}},
    BoundPair{0n, IntLib.Negative{0n}},
    0n, 0n, False{}
  }

def reserved_uids() -> List<&2, String>:
  ["root", "clafer", "integer", "int", "string", "double", "real", "boolean"]

# [impl->req~clafer-resolved-import~1]
def input_len(+inp: ImportInput) -> Nat:
  1n+List.length(&2, ImportRow, input_rows(inp))

def all_rows_vec(+inp: ImportInput) -> FinLib.Vec(ImportRow, input_len(inp)):
  FinLib.Cell{root_row(), MCS.list_to_vec(ImportRow, input_rows(inp))}

def row_at(+inp: ImportInput, +i: FinLib.At(input_len(inp))) -> ImportRow:
  FinLib.get(ImportRow, input_len(inp), all_rows_vec(inp), i)

def uid_at(+inp: ImportInput, +i: FinLib.At(input_len(inp))) -> String:
  row_uid(row_at(inp, i))

def lookup_uid_step(+p: Nat, +hit: Bool, +rest: Maybe<&2, FinLib.At(p)>) ->
    Maybe<&2, FinLib.At(1n+p)>:
  match hit:
    case True{}: Some{FinLib.ZeroIndex{}}
    case False{}: Protocol.lift_maybe_next(p, rest)

def lookup_uid_in(+k: Nat, +rows: FinLib.Vec(ImportRow, k), +uid: String) ->
    Maybe<&2, FinLib.At(k)>:
  match k:
    case 0n: None{}
    case 1n+p:
      match rows:
        case FinLib.Cell{r, tl}:
          lookup_uid_step(p, ListLib.str_eq(row_uid(r), uid), lookup_uid_in(p, tl, uid))

# [impl->req~clafer-resolved-import~1]
def lookup_uid(+inp: ImportInput, +uid: String) -> Maybe<&2, FinLib.At(input_len(inp))>:
  lookup_uid_in(input_len(inp), all_rows_vec(inp), uid)

def select_parent_uid(+drop: Bool, +p: String) -> Maybe<&2, String>:
  match drop:
    case True{}: None{}
    case False{}: Some{p}

def effective_parent_uid(+r: ImportRow) -> Maybe<&2, String>:
  select_parent_uid(
    Bool.and(ListLib.str_eq(row_parent_uid(r), "clafer"), row_is_abstract(r)),
    row_parent_uid(r))

def lookup_opt_uid(+n: Nat, +all_rows: FinLib.Vec(ImportRow, n),
    +muid: Maybe<&2, String>) -> Maybe<&2, FinLib.At(n)>:
  match muid:
    case None{}: None{}
    case Some{u}: lookup_uid_in(n, all_rows, u)

def opt_uid_resolves(+n: Nat, +all_rows: FinLib.Vec(ImportRow, n),
    +muid: Maybe<&2, String>) -> Bool:
  match muid:
    case None{}: True{}
    case Some{u}: Syntax.maybe_is_some(FinLib.At(n), lookup_uid_in(n, all_rows, u))

def target_mode_ok(+n: Nat, +all_rows: FinLib.Vec(ImportRow, n),
    +mode: String, +mt: Maybe<&2, String>) -> Bool:
  match mt:
    case None{}: ListLib.str_eq(mode, "basic")
    case Some{t}:
      Bool.and(
        Syntax.maybe_is_some(FinLib.At(n), lookup_uid_in(n, all_rows, t)),
        Bool.or(ListLib.str_eq(mode, "set"), ListLib.str_eq(mode, "bag")))

def row_uids(+rs: List<&2, ImportRow>) -> List<&2, String>:
  match rs:
    case Nil{}: Nil{}
    case r <> tl: row_uid(r) <> row_uids(tl)

def row_bindings_ok(+n: Nat, +all_rows: FinLib.Vec(ImportRow, n), +r: ImportRow) -> Bool:
  Bool.and(Bool.not(ListLib.str_eq(row_uid(r), "")),
    Bool.and(Bool.not(ListLib.mem_str(row_uid(r), reserved_uids())),
      Bool.and(opt_uid_resolves(n, all_rows, effective_parent_uid(r)),
        Bool.and(opt_uid_resolves(n, all_rows, row_super_uid(r)),
          Bool.and(target_mode_ok(n, all_rows, row_ref_mode(r), row_target_uid(r)),
            Bool.and(Syntax.maybe_is_some(NatLib.Range, parse_bound(row_card(r))),
              Syntax.maybe_is_some(NatLib.Range, parse_bound(row_group_card(r)))))))))

def all_rows_bindings_ok(+n: Nat, +all_rows: FinLib.Vec(ImportRow, n),
    +rs: List<&2, ImportRow>) -> Bool:
  match rs:
    case Nil{}: True{}
    case r <> tl:
      Bool.and(row_bindings_ok(n, all_rows, r), all_rows_bindings_ok(n, all_rows, tl))

# [impl->req~clafer-resolved-import~1]
def binding_checks_bool(+inp: ImportInput) -> Bool:
  +rs: List<&2, ImportRow> = input_rows(inp)
  Bool.and(
    ListLib.nodup_str("root" <> row_uids(rs)),
    all_rows_bindings_ok(input_len(inp), all_rows_vec(inp), rs))

# --- Normalization to MCS.EffectiveCore<input_len(inp)> ---

def select_ref_mode(+n: Nat, +is_set: Bool, +t: FinLib.At(n)) -> MCS.ReferenceTo<n>:
  match is_set:
    case True{}: MCS.RefSetTo{t}
    case False{}: MCS.RefBagTo{t}

def make_ref_from_lookup(+n: Nat, +mode: String, +mt: Maybe<&2, FinLib.At(n)>) ->
    MCS.ReferenceTo<n>:
  match mt:
    case None{}: MCS.RefBasic{}
    case Some{t}: select_ref_mode(n, ListLib.str_eq(mode, "set"), t)

def build_user_parents(+n: Nat, +all_rows: FinLib.Vec(ImportRow, n),
    +m: Nat, +rs: FinLib.Vec(ImportRow, m)) -> FinLib.Vec(Maybe<&2, FinLib.At(n)>, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match rs:
        case FinLib.Cell{r, tl}:
          FinLib.Cell{lookup_opt_uid(n, all_rows, effective_parent_uid(r)),
            build_user_parents(n, all_rows, k, tl)}

def build_user_refs(+n: Nat, +all_rows: FinLib.Vec(ImportRow, n),
    +m: Nat, +rs: FinLib.Vec(ImportRow, m)) -> FinLib.Vec(MCS.ReferenceTo<n>, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match rs:
        case FinLib.Cell{r, tl}:
          FinLib.Cell{
            make_ref_from_lookup(n, row_ref_mode(r), lookup_opt_uid(n, all_rows, row_target_uid(r))),
            build_user_refs(n, all_rows, k, tl)}

def build_user_supers(+n: Nat, +all_rows: FinLib.Vec(ImportRow, n),
    +m: Nat, +rs: FinLib.Vec(ImportRow, m)) -> FinLib.Vec(Maybe<&2, FinLib.At(n)>, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match rs:
        case FinLib.Cell{r, tl}:
          FinLib.Cell{lookup_opt_uid(n, all_rows, row_super_uid(r)),
            build_user_supers(n, all_rows, k, tl)}

def build_user_origins(+m: Nat) -> FinLib.Vec(Syntax.Origin, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k: FinLib.Cell{Syntax.User{}, build_user_origins(k)}

def build_user_abstracts(+m: Nat, +rs: FinLib.Vec(ImportRow, m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match rs:
        case FinLib.Cell{r, tl}: FinLib.Cell{row_is_abstract(r), build_user_abstracts(k, tl)}

def build_user_names(+m: Nat, +rs: FinLib.Vec(ImportRow, m)) -> FinLib.Vec(String, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match rs:
        case FinLib.Cell{r, tl}: FinLib.Cell{row_name(r), build_user_names(k, tl)}

def build_user_mults(+m: Nat, +rs: FinLib.Vec(ImportRow, m)) -> FinLib.Vec(NatLib.Range, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match rs:
        case FinLib.Cell{r, tl}: FinLib.Cell{range_of_bound(row_card(r)), build_user_mults(k, tl)}

def build_user_groups(+m: Nat, +rs: FinLib.Vec(ImportRow, m)) -> FinLib.Vec(NatLib.Range, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match rs:
        case FinLib.Cell{r, tl}:
          FinLib.Cell{range_of_bound(row_group_card(r)), build_user_groups(k, tl)}

def build_seq_ids(+m: Nat, +start: Nat) -> FinLib.Vec(Nat, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k: FinLib.Cell{start, build_seq_ids(k, 1n+start)}

def build_user_parent_ranks(+m: Nat, +rs: FinLib.Vec(ImportRow, m)) -> FinLib.Vec(Nat, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match rs:
        case FinLib.Cell{r, tl}: FinLib.Cell{row_parent_rank(r), build_user_parent_ranks(k, tl)}

def build_user_super_ranks(+m: Nat, +rs: FinLib.Vec(ImportRow, m)) -> FinLib.Vec(Nat, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match rs:
        case FinLib.Cell{r, tl}: FinLib.Cell{row_super_rank(r), build_user_super_ranks(k, tl)}

def build_user_unused(+m: Nat, +rs: FinLib.Vec(ImportRow, m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match rs:
        case FinLib.Cell{r, tl}: FinLib.Cell{row_unused(r), build_user_unused(k, tl)}

# [impl->req~clafer-resolved-import~1]
def normalize_input(+inp: ImportInput) -> MCS.EffectiveCore<input_len(inp)>:
  +k: Nat = List.length(&2, ImportRow, input_rows(inp))
  +n: Nat = 1n+k
  +uv: FinLib.Vec(ImportRow, k) = MCS.list_to_vec(ImportRow, input_rows(inp))
  +all_rows: FinLib.Vec(ImportRow, n) = FinLib.Cell{root_row(), uv}
  +fam: MCS.Family<n> = MCS.Family{
    FinLib.ZeroIndex{},
    FinLib.Cell{None{}, build_user_parents(n, all_rows, k, uv)},
    FinLib.Cell{MCS.RefBasic{}, build_user_refs(n, all_rows, k, uv)},
    FinLib.Cell{None{}, build_user_supers(n, all_rows, k, uv)},
    FinLib.Cell{Syntax.SyntheticRoot{}, build_user_origins(k)},
    FinLib.Cell{False{}, build_user_abstracts(k, uv)},
    FinLib.Cell{"Sing", build_user_names(k, uv)},
    FinLib.Cell{NatLib.mandatory(), build_user_mults(k, uv)}
  }
  MCS.EffectiveCore{
    fam,
    build_seq_ids(n, 0n),
    FinLib.Cell{NatLib.unrestricted(), build_user_groups(k, uv)}
  }

# [impl->req~clafer-resolved-import~1]
def certificate_of_input(+inp: ImportInput) -> Protocol.CoreCertificate<input_len(inp)>:
  +k: Nat = List.length(&2, ImportRow, input_rows(inp))
  +uv: FinLib.Vec(ImportRow, k) = MCS.list_to_vec(ImportRow, input_rows(inp))
  Protocol.CoreCertificate{
    FinLib.Cell{0n, build_user_parent_ranks(k, uv)},
    FinLib.Cell{0n, build_user_super_ranks(k, uv)},
    FinLib.Cell{False{}, build_user_unused(k, uv)}
  }

# --- UID Candidate Translation ---

def maybe_fin_to_nat(+n: Nat, +m: Maybe<&2, FinLib.At(n)>) -> Maybe<&2, Nat>:
  match m:
    case None{}: None{}
    case Some{idx}: Some{FinLib.fin_to_nat(n, idx)}

def translate_uid(+inp: ImportInput, +uid: String) -> Maybe<&2, Nat>:
  maybe_fin_to_nat(input_len(inp), lookup_uid(inp, uid))

def cons_maybe_member(+cid: Maybe<&2, Nat>, +o: Nat,
    +rest: Maybe<&2, List<&2, Protocol.MemberRow>>) -> Maybe<&2, List<&2, Protocol.MemberRow>>:
  match cid rest:
    case Some{c} Some{ms}: Some{Protocol.MemberRow{c, o} <> ms}
    case _ _: None{}

def translate_members(+inp: ImportInput, +ms: List<&2, UidMemberRow>) ->
    Maybe<&2, List<&2, Protocol.MemberRow>>:
  match ms:
    case Nil{}: Some{Nil{}}
    case UidMemberRow{u, o} <> tl:
      cons_maybe_member(translate_uid(inp, u), o, translate_members(inp, tl))

def cons_maybe_link(+cid: Maybe<&2, Nat>, +s: Nat, +t: Nat,
    +rest: Maybe<&2, List<&2, Protocol.LinkRow>>) -> Maybe<&2, List<&2, Protocol.LinkRow>>:
  match cid rest:
    case Some{c} Some{ls}: Some{Protocol.LinkRow{c, s, t} <> ls}
    case _ _: None{}

def translate_links(+inp: ImportInput, +ls: List<&2, UidLinkRow>) ->
    Maybe<&2, List<&2, Protocol.LinkRow>>:
  match ls:
    case Nil{}: Some{Nil{}}
    case UidLinkRow{u, s, t} <> tl:
      cons_maybe_link(translate_uid(inp, u), s, t, translate_links(inp, tl))

def combine_raw_candidate(+objs: List<&2, Nat>, +rt: Nat,
    +ms: Maybe<&2, List<&2, Protocol.MemberRow>>,
    +cs: Maybe<&2, List<&2, Protocol.LinkRow>>,
    +rs: Maybe<&2, List<&2, Protocol.LinkRow>>) -> Maybe<&2, Protocol.RawCandidate>:
  match ms cs rs:
    case Some{m} Some{c} Some{r}: Some{Protocol.RawCandidate{objs, rt, m, c, r}}
    case _ _ _: None{}

# [impl->req~clafer-resolved-import~1]
def translate_uid_candidate(+inp: ImportInput, +uc: UidCandidate) ->
    Maybe<&2, Protocol.RawCandidate>:
  match uc:
    case UidCandidate{objs, rt, ms, cs, rs}:
      combine_raw_candidate(objs, rt,
        translate_members(inp, ms),
        translate_links(inp, cs),
        translate_links(inp, rs))

# [impl->req~clafer-resolved-import~1]
def import_accepted_bool(+inp: ImportInput) -> Bool:
  Bool.and(binding_checks_bool(inp),
    Protocol.core_checks_bool(input_len(inp), normalize_input(inp), certificate_of_input(inp)))

# ---------------------------------------------------------------------------
# Import Lookup & Admission Preservation Theorems
# ---------------------------------------------------------------------------

# [proof->req~clafer-resolved-import~1]
def lookup_uid_root(+inp: ImportInput) ->
    {lookup_uid(inp, "root") == Some{FinLib.ZeroIndex{}} :
     Maybe<&2, FinLib.At(input_len(inp))>}:
  +k: Nat = List.length(&2, ImportRow, input_rows(inp))
  +tl: FinLib.Vec(ImportRow, k) = MCS.list_to_vec(ImportRow, input_rows(inp))
  Equal.cong(Bool, Maybe<&2, FinLib.At(1n+k)>,
    b => lookup_uid_step(k, b, lookup_uid_in(k, tl, "root")),
    ListLib.str_eq("root", "root"), True{},
    ListLib.str_eq_refl("root"))

def lift_maybe_next_some_inv(+p: Nat, +m: Maybe<&2, FinLib.At(p)>, +i: FinLib.At(1n+p),
    h: {Protocol.lift_maybe_next(p, m) == Some{i} : Maybe<&2, FinLib.At(1n+p)>}) ->
    Sigma<&2, &2, FinLib.At(p), j =>
      Logic.And({m == Some{j} : Maybe<&2, FinLib.At(p)>},
        {FinLib.NextIndex{j} == i : FinLib.At(1n+p)})>:
  match m:
    case None{}:
      MCS.maybe_none_some_absurd(FinLib.At(1n+p), i, h,
        Sigma<&2, &2, FinLib.At(p), j =>
          Logic.And({None{} == Some{j} : Maybe<&2, FinLib.At(p)>},
            {FinLib.NextIndex{j} == i : FinLib.At(1n+p)})>)
    case Some{j}:
      (j, ({==}, MCS.maybe_some_inj(FinLib.At(1n+p), FinLib.NextIndex{j}, i, h)))

def lookup_uid_in_sound_next(+p: Nat, +r: ImportRow, +tl: FinLib.Vec(ImportRow, p),
    +uid: String, +i: FinLib.At(1n+p),
    wit: Sigma<&2, &2, FinLib.At(p), j =>
      Logic.And({lookup_uid_in(p, tl, uid) == Some{j} : Maybe<&2, FinLib.At(p)>},
        {FinLib.NextIndex{j} == i : FinLib.At(1n+p)})>,
    ih: @+j: FinLib.At(p) ->
      {lookup_uid_in(p, tl, uid) == Some{j} : Maybe<&2, FinLib.At(p)>} ->
      {row_uid(FinLib.get(ImportRow, p, tl, j)) == uid : String}) ->
    {row_uid(FinLib.get(ImportRow, 1n+p, FinLib.Cell{r, tl}, i)) == uid : String}:
  match wit:
    case (j, pair):
      match pair:
        case (hl, ei):
          %ei : {row_uid(FinLib.get(ImportRow, 1n+p, FinLib.Cell{r, tl}, _)) == uid : String}
          ih(j)(hl)

def lookup_uid_in_sound_step(+p: Nat, +r: ImportRow, +tl: FinLib.Vec(ImportRow, p),
    +uid: String, +i: FinLib.At(1n+p), +hit: Bool,
    +hhit: {ListLib.str_eq(row_uid(r), uid) == hit : Bool},
    +h: {lookup_uid_step(p, hit, lookup_uid_in(p, tl, uid)) == Some{i} :
         Maybe<&2, FinLib.At(1n+p)>},
    ih: @+j: FinLib.At(p) ->
      {lookup_uid_in(p, tl, uid) == Some{j} : Maybe<&2, FinLib.At(p)>} ->
      {row_uid(FinLib.get(ImportRow, p, tl, j)) == uid : String}) ->
    {row_uid(FinLib.get(ImportRow, 1n+p, FinLib.Cell{r, tl}, i)) == uid : String}:
  match hit:
    case True{}:
      +ez: {FinLib.ZeroIndex{} == i : FinLib.At(1n+p)} =
        MCS.maybe_some_inj(FinLib.At(1n+p), FinLib.ZeroIndex{}, i, h)
      %ez : {row_uid(FinLib.get(ImportRow, 1n+p, FinLib.Cell{r, tl}, _)) == uid : String}
      ListLib.str_eq_sound(row_uid(r), uid, hhit)
    case False{}:
      lookup_uid_in_sound_next(p, r, tl, uid, i,
        lift_maybe_next_some_inv(p, lookup_uid_in(p, tl, uid), i, h), ih)

def lookup_uid_in_sound(+k: Nat, +rows: FinLib.Vec(ImportRow, k), +uid: String,
    +i: FinLib.At(k), +h: {lookup_uid_in(k, rows, uid) == Some{i} : Maybe<&2, FinLib.At(k)>}) ->
    {row_uid(FinLib.get(ImportRow, k, rows, i)) == uid : String}:
  match k:
    case 0n:
      Empty.absurd({row_uid(FinLib.get(ImportRow, 0n, rows, i)) == uid : String}, i)
    case 1n+p:
      match rows:
        case FinLib.Cell{r, tl}:
          lookup_uid_in_sound_step(p, r, tl, uid, i,
            ListLib.str_eq(row_uid(r), uid), {==}, h,
            +j => hj => lookup_uid_in_sound(p, tl, uid, j, hj))

# [proof->req~clafer-resolved-import~1]
def lookup_uid_sound(+inp: ImportInput, +uid: String, +i: FinLib.At(input_len(inp)),
    +h: {lookup_uid(inp, uid) == Some{i} : Maybe<&2, FinLib.At(input_len(inp))>}) ->
    {uid_at(inp, i) == uid : String}:
  lookup_uid_in_sound(input_len(inp), all_rows_vec(inp), uid, i, h)

# [proof->req~clafer-resolved-import~1]
def import_accepted_well_formed(+inp: ImportInput,
    +h: {import_accepted_bool(inp) == True{} : Bool}) ->
    {MCS.core_well_formed_bool(input_len(inp), normalize_input(inp)) == True{} : Bool}:
  Protocol.admitted_well_formed(input_len(inp), normalize_input(inp), certificate_of_input(inp),
    Logic.and_right(binding_checks_bool(inp),
      Protocol.core_checks_bool(input_len(inp), normalize_input(inp), certificate_of_input(inp)), h))

# [proof->req~clafer-resolved-import~1]
def import_accepted_supported(+inp: ImportInput,
    +h: {import_accepted_bool(inp) == True{} : Bool}) ->
    {MCS.core_supported_bool(input_len(inp), normalize_input(inp)) == True{} : Bool}:
  Protocol.admitted_supported(input_len(inp), normalize_input(inp), certificate_of_input(inp),
    Logic.and_right(binding_checks_bool(inp),
      Protocol.core_checks_bool(input_len(inp), normalize_input(inp), certificate_of_input(inp)), h))
