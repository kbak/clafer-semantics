import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../../DPGraph/Span.bend as Span
import ../../Core/Syntax.bend as Syntax
import ../../Core/MCS.bend as MCS
import ../../Core/Groups.bend as Groups
import ../../Verification/Semantics.bend as Semantics
import ../../Verification/Finite.bend as Finite
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Snapshot.bend as Snapshot
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../Observation/Structural.bend as Structural

# Aggregate abstract multiplicity profile over complete inherited head views
# and per-parent nested abstract fibers
# (SoSyM §§5.2, 5.3.4, 5.5; behavioral §5 Definitions 1, 3, 5; accepted #193).
# Canonical Lean references:
#   Clafer/Semantics/AbstractMultiplicity.lean
#   Clafer/Behavioral/AbstractMultiplicity.lean.

# ---------------------------------------------------------------------------
# 1. AbsCore, authored/default effective ranges, and source-bound projection
# ---------------------------------------------------------------------------

# Authored abstract multiplicity core retaining source-authored intervals
# separately from optimizer-produced effective bounds (including unused-abstract
# zeroing) (Clafer.Behavioral.AbstractMultiplicity.Core).
# [impl->req~abstract-multiplicity~1]
type AbsCore<-nc: Nat> is Data:
  AbsCore{
    +sc: Structural.StructCore<nc>,
    +authored_mult: FinLib.Vec(Maybe<&2, NatLib.Range>, nc)
  }

def abs_sc(-nc: Nat, ac: AbsCore<nc>) -> Structural.StructCore<nc>:
  match ac:
    case AbsCore{sc, _}: sc

def abs_authored_mult(-nc: Nat, ac: AbsCore<nc>) -> FinLib.Vec(Maybe<&2, NatLib.Range>, nc):
  match ac:
    case AbsCore{_, am}: am

def abs_core(+nc: Nat, +ac: AbsCore<nc>) -> MCS.EffectiveCore<nc>:
  Structural.struct_core(nc, abs_sc(nc, ac))

def abs_family(+nc: Nat, +ac: AbsCore<nc>) -> MCS.Family<nc>:
  Structural.struct_family(nc, abs_sc(nc, ac))

def authored_mult_of(+nc: Nat, +ac: AbsCore<nc>, +d: FinLib.At(nc)) -> Maybe<&2, NatLib.Range>:
  FinLib.get(Maybe<&2, NatLib.Range>, nc, abs_authored_mult(nc, ac), d)

def all_none_mult(+nc: Nat) -> FinLib.Vec(Maybe<&2, NatLib.Range>, nc):
  match nc:
    case 0n: FinLib.VNil{}
    case 1n+k: FinLib.Cell{None{}, all_none_mult(k)}

def of_struct(+nc: Nat, +sc: Structural.StructCore<nc>) -> AbsCore<nc>:
  AbsCore{sc, all_none_mult(nc)}

def maybe_range_eq(+a: Maybe<&2, NatLib.Range>, +b: Maybe<&2, NatLib.Range>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case None{} Some{_}: False{}
    case Some{_} None{}: False{}
    case Some{x} Some{y}: NatLib.range_eq(x, y)

# Omitted authored abstract multiplicity defaults to unrestricted (0..*),
# ignoring any optimizer-zeroed effective multiplicity
# (Clafer.Semantics.AbstractMultiplicity.range).
# [impl->req~abstract-multiplicity~1]
def authored_range(mr: Maybe<&2, NatLib.Range>) -> NatLib.Range:
  match mr:
    case None{}: NatLib.unrestricted()
    case Some{r}: r

def select_range(+is_abs: Bool, +authored: Maybe<&2, NatLib.Range>,
    +ordinary: NatLib.Range) -> NatLib.Range:
  match is_abs:
    case True{}: authored_range(authored)
    case False{}: ordinary

# Effective source range for declaration d:
# authored/defaulted range when authored_abstract[d], else core.family.multiplicity[d]
# (Clafer.Behavioral.AbstractMultiplicity.Core.source).
# [impl->req~abstract-multiplicity~1]
def eff_range(+nc: Nat, +ac: AbsCore<nc>, +d: FinLib.At(nc)) -> NatLib.Range:
  select_range(
    Structural.authored_abstract_of(nc, abs_sc(nc, ac), d),
    authored_mult_of(nc, ac, d),
    MCS.multiplicity_of(nc, abs_family(nc, ac), d))

def build_eff_mult_vec(+nc: Nat, +ac: AbsCore<nc>,
    +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m)) -> FinLib.Vec(NatLib.Range, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          FinLib.Cell{eff_range(nc, ac, d), build_eff_mult_vec(nc, ac, k, tl)}

# Source-bound structural projection replacing family.multiplicity by eff_range
# while preserving ordinary bounds, groups, references, ids, and hierarchy
# (Clafer.Behavioral.AbstractMultiplicity.Core.source).
# [impl->req~abstract-multiplicity~1]
def source_core(+nc: Nat, +ac: AbsCore<nc>) -> Structural.StructCore<nc>:
  +sc: Structural.StructCore<nc> = abs_sc(nc, ac)
  +core: MCS.EffectiveCore<nc> = Structural.struct_core(nc, sc)
  +fam: MCS.Family<nc> = MCS.core_family(nc, core)
  Structural.StructCore{
    MCS.EffectiveCore{
      MCS.Family{
        MCS.fam_root(nc, fam), MCS.fam_parent(nc, fam), MCS.fam_reference(nc, fam),
        MCS.fam_super(nc, fam), MCS.fam_origin(nc, fam), MCS.fam_is_abstract(nc, fam),
        MCS.fam_name(nc, fam), build_eff_mult_vec(nc, ac, nc, FinLib.indices(nc))
      },
      MCS.core_ids(nc, core), MCS.core_group(nc, core)
    },
    Structural.struct_authored_abstract(nc, sc)
  }

# Projects an AbsCore to its source-bound counterpart.
# [impl->req~abstract-multiplicity~1]
def source_abs_core(+nc: Nat, +ac: AbsCore<nc>) -> AbsCore<nc>:
  AbsCore{source_core(nc, ac), abs_authored_mult(nc, ac)}

# ---------------------------------------------------------------------------
# 2. Global parentless and per-parent nested abstract multiplicity checks
# ---------------------------------------------------------------------------

def global_mult_opt_h(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), nc), +d: FinLib.At(nc),
    +mp: Maybe<&2, FinLib.At(nc)>) -> Bool:
  match mp:
    case None{}:
      NatLib.in_range_bool(eff_range(nc, ac, d),
        FinLib.count_true(nu, FinLib.get(FinLib.Vec(Bool, nu), nc, heads, d)))
    case Some{_}: True{}

def global_mult_holds_branch_h(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), nc), +d: FinLib.At(nc), +is_abs: Bool) -> Bool:
  match is_abs:
    case False{}: True{}
    case True{}:
      global_mult_opt_h(nc, nu, ac, heads, d, MCS.parent_of(nc, abs_family(nc, ac), d))

# Parentless authored abstract counts its full inherited head extent
# (Clafer.Semantics.AbstractMultiplicity.Global).
# [impl->req~abstract-multiplicity~1]
def global_mult_holds_bool(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>, +d: FinLib.At(nc)) -> Bool:
  global_mult_holds_branch_h(nc, nu, ac,
    Groups.cfg_head(nc, nu, Semantics.cand_rel(nc, nu, cand)), d,
    Structural.authored_abstract_of(nc, abs_sc(nc, ac), d))

def nested_abs_mult_opt_hc(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), nc),
    +contains: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc),
    +d: FinLib.At(nc), +mp: Maybe<&2, FinLib.At(nc)>) -> Bool:
  match mp:
    case None{}: True{}
    case Some{p}:
      Semantics.rows_in_range_bool(nu, nu, eff_range(nc, ac, d),
        FinLib.get(FinLib.Vec(Bool, nu), nc, heads, p),
        FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc, contains, d))

def nested_abs_mult_holds_branch_hc(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), nc),
    +contains: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc),
    +d: FinLib.At(nc), +is_abs: Bool) -> Bool:
  match is_abs:
    case False{}: True{}
    case True{}:
      nested_abs_mult_opt_hc(nc, nu, ac, heads, contains, d, MCS.parent_of(nc, abs_family(nc, ac), d))

# Parented authored abstract checks per-parent containment fiber counts
# (Clafer.Semantics.AbstractMultiplicity.PerParent).
# [impl->req~abstract-multiplicity~1]
def nested_abs_mult_holds_bool(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>, +d: FinLib.At(nc)) -> Bool:
  +rel: Groups.RelConfig<nc, nu> = Semantics.cand_rel(nc, nu, cand)
  nested_abs_mult_holds_branch_hc(nc, nu, ac,
    Groups.cfg_head(nc, nu, rel), Groups.cfg_contains(nc, nu, rel), d,
    Structural.authored_abstract_of(nc, abs_sc(nc, ac), d))

def all_global_mult_over(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), nc),
    +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(
            global_mult_holds_branch_h(nc, nu, ac, heads, d,
              Structural.authored_abstract_of(nc, abs_sc(nc, ac), d)),
            all_global_mult_over(nc, nu, ac, heads, k, tl))

# [impl->req~abstract-multiplicity~1]
def all_global_mult_holds(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>) -> Bool:
  all_global_mult_over(nc, nu, ac,
    Groups.cfg_head(nc, nu, Semantics.cand_rel(nc, nu, cand)), nc, FinLib.indices(nc))

def all_nested_abs_mult_over(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), nc),
    +contains: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc),
    +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(
            nested_abs_mult_holds_branch_hc(nc, nu, ac, heads, contains, d,
              Structural.authored_abstract_of(nc, abs_sc(nc, ac), d)),
            all_nested_abs_mult_over(nc, nu, ac, heads, contains, k, tl))

# [impl->req~abstract-multiplicity~1]
def all_nested_abs_mult_holds(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>) -> Bool:
  +rel: Groups.RelConfig<nc, nu> = Semantics.cand_rel(nc, nu, cand)
  all_nested_abs_mult_over(nc, nu, ac,
    Groups.cfg_head(nc, nu, rel), Groups.cfg_contains(nc, nu, rel), nc, FinLib.indices(nc))

# Combined single-state structural + aggregate abstract multiplicity validity.
# Checks cheap aggregate abstract counts before full structural validity via
# short-circuiting Bool.and.
# [impl->req~abstract-multiplicity~1]
# [impl->req~behavioral-structural-compatibility~1]
def abs_mult_valid_bool(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>) -> Bool:
  Bool.and(all_global_mult_holds(nc, nu, ac, cand),
    Bool.and(all_nested_abs_mult_holds(nc, nu, ac, cand),
      Structural.struct_state_valid_bool(nc, nu, abs_sc(nc, ac), cand)))

def abs_trace_slots_valid(+nc: Nat, +nu: Nat, +last: Nat,
    +ac: AbsCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +m: Nat, +ss: FinLib.Vec(FinLib.At(1n+last), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ss:
        case FinLib.Cell{s, tl}:
          Bool.and(
            abs_mult_valid_bool(nc, nu, ac,
              Snapshot.slot_cand_raw(nc, nu, last, abs_core(nc, ac), tr, s)),
            abs_trace_slots_valid(nc, nu, last, ac, tr, k, tl))

# Every finite-lasso slot satisfies abs_mult_valid_bool on its live candidate
# (Clafer.Behavioral.AbstractMultiplicity.{Always,Valid}).
# [impl->req~abstract-multiplicity~1]
# [impl->req~behavioral-snapshot-bridge~1]
def abs_trace_valid_bool(+nc: Nat, +nu: Nat, +last: Nat,
    +ac: AbsCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>) -> Bool:
  abs_trace_slots_valid(nc, nu, last, ac, tr, 1n+last, FinLib.indices(1n+last))

def is_nested_abstract(+nc: Nat, +ac: AbsCore<nc>, +d: FinLib.At(nc)) -> Bool:
  Bool.and(Structural.authored_abstract_of(nc, abs_sc(nc, ac), d),
    Syntax.maybe_is_some(FinLib.At(nc), MCS.parent_of(nc, abs_family(nc, ac), d)))

def nested_abs_range_aligned_decl(+nc: Nat, +ac: AbsCore<nc>, +d: FinLib.At(nc)) -> Bool:
  Logic.imp_bool(is_nested_abstract(nc, ac, d),
    NatLib.range_eq(eff_range(nc, ac, d), MCS.multiplicity_of(nc, abs_family(nc, ac), d)))

def nested_abs_ranges_aligned_over(+nc: Nat, +ac: AbsCore<nc>,
    +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          Bool.and(nested_abs_range_aligned_decl(nc, ac, d),
            nested_abs_ranges_aligned_over(nc, ac, k, tl))

# Checks that every nested authored abstract declaration's effective range
# agrees with core.family.multiplicity (automatically true after source_abs_core).
# [impl->req~abstract-multiplicity~1]
def nested_abs_ranges_aligned_bool(+nc: Nat, +ac: AbsCore<nc>) -> Bool:
  nested_abs_ranges_aligned_over(nc, ac, nc, FinLib.indices(nc))

# ---------------------------------------------------------------------------
# 3. Law 18: abstract_mult_source_and_omitted (+ direct equality companions)
# ---------------------------------------------------------------------------

def and_split_use(+a: Bool, +b: Bool, -R: Type,
    h: {Bool.and(a, b) == True{} : Bool},
    f: {a == True{} : Bool} -> {b == True{} : Bool} -> R) -> R:
  match a:
    case False{}: Logic.false_eq_true_absurd(h, R)
    case True{}: f({==})(h)

def in_range_unrestricted(+k: Nat) ->
    {NatLib.in_range_bool(NatLib.unrestricted(), k) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+_: {==}

def maybe_range_eq_some_sound(+m: Maybe<&2, NatLib.Range>, +r: NatLib.Range,
    +h: {maybe_range_eq(m, Some{r}) == True{} : Bool}) -> {m == Some{r} : Maybe<&2, NatLib.Range>}:
  match m:
    case None{}: Logic.false_eq_true_absurd(h, {None{} == Some{r} : Maybe<&2, NatLib.Range>})
    case Some{x}:
      Equal.cong(NatLib.Range, Maybe<&2, NatLib.Range>, y => Some{y}, x, r,
        NatLib.range_eq_sound(x, r, h))

def maybe_range_eq_none_sound(+m: Maybe<&2, NatLib.Range>,
    +h: {maybe_range_eq(m, None{}) == True{} : Bool}) -> {m == None{} : Maybe<&2, NatLib.Range>}:
  match m:
    case None{}: {==}
    case Some{x}: Logic.false_eq_true_absurd(h, {Some{x} == None{} : Maybe<&2, NatLib.Range>})

def eff_range_when_true(+nc: Nat, +ac: AbsCore<nc>, +d: FinLib.At(nc),
    +habs: {Structural.authored_abstract_of(nc, abs_sc(nc, ac), d) == True{} : Bool}) ->
    {eff_range(nc, ac, d) == authored_range(authored_mult_of(nc, ac, d)) : NatLib.Range}:
  %Equal.sym(Bool, Structural.authored_abstract_of(nc, abs_sc(nc, ac), d), True{}, habs) :
    {select_range(_, authored_mult_of(nc, ac, d), MCS.multiplicity_of(nc, abs_family(nc, ac), d)) ==
     authored_range(authored_mult_of(nc, ac, d)) : NatLib.Range}
  {==}

# [proof->req~abstract-multiplicity~1]
def eff_range_abstract_some(+nc: Nat, +ac: AbsCore<nc>, +d: FinLib.At(nc), +r: NatLib.Range,
    +habs: {Structural.authored_abstract_of(nc, abs_sc(nc, ac), d) == True{} : Bool},
    +hm: {authored_mult_of(nc, ac, d) == Some{r} : Maybe<&2, NatLib.Range>}) ->
    {eff_range(nc, ac, d) == r : NatLib.Range}:
  Equal.trans(NatLib.Range, eff_range(nc, ac, d), authored_range(authored_mult_of(nc, ac, d)), r,
    eff_range_when_true(nc, ac, d, habs),
    Equal.cong(Maybe<&2, NatLib.Range>, NatLib.Range, authored_range,
      authored_mult_of(nc, ac, d), Some{r}, hm))

def global_mult_opt_unrestricted(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), nc), +d: FinLib.At(nc), +mp: Maybe<&2, FinLib.At(nc)>,
    +heff: {eff_range(nc, ac, d) == NatLib.unrestricted() : NatLib.Range}) ->
    {global_mult_opt_h(nc, nu, ac, heads, d, mp) == True{} : Bool}:
  match mp:
    case Some{_}: {==}
    case None{}:
      %Equal.sym(NatLib.Range, eff_range(nc, ac, d), NatLib.unrestricted(), heff) :
        {NatLib.in_range_bool(_,
           FinLib.count_true(nu, FinLib.get(FinLib.Vec(Bool, nu), nc, heads, d))) ==
         True{} : Bool}
      in_range_unrestricted(
        FinLib.count_true(nu, FinLib.get(FinLib.Vec(Bool, nu), nc, heads, d)))

def rows_in_range_unrestricted(+m: Nat, +nu: Nat,
    +mask: FinLib.Vec(Bool, m), +rows: FinLib.Vec(FinLib.Vec(Bool, nu), m)) ->
    {Semantics.rows_in_range_bool(m, nu, NatLib.unrestricted(), mask, rows) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match mask rows:
        case FinLib.Cell{b, tm} FinLib.Cell{r, tr}:
          Logic.and_join(
            Logic.imp_bool(b, NatLib.in_range_bool(NatLib.unrestricted(), FinLib.count_true(nu, r))),
            Semantics.rows_in_range_bool(k, nu, NatLib.unrestricted(), tm, tr),
            Logic.imp_complete(b, NatLib.in_range_bool(NatLib.unrestricted(), FinLib.count_true(nu, r)),
              _ => in_range_unrestricted(FinLib.count_true(nu, r))),
            rows_in_range_unrestricted(k, nu, tm, tr))

def nested_abs_mult_opt_unrestricted(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), nc),
    +contains: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc),
    +d: FinLib.At(nc), +mp: Maybe<&2, FinLib.At(nc)>,
    +heff: {eff_range(nc, ac, d) == NatLib.unrestricted() : NatLib.Range}) ->
    {nested_abs_mult_opt_hc(nc, nu, ac, heads, contains, d, mp) == True{} : Bool}:
  match mp:
    case None{}: {==}
    case Some{p}:
      %Equal.sym(NatLib.Range, eff_range(nc, ac, d), NatLib.unrestricted(), heff) :
        {Semantics.rows_in_range_bool(nu, nu, _,
           FinLib.get(FinLib.Vec(Bool, nu), nc, heads, p),
           FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc, contains, d)) == True{} : Bool}
      rows_in_range_unrestricted(nu, nu,
        FinLib.get(FinLib.Vec(Bool, nu), nc, heads, p),
        FinLib.get(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc, contains, d))

def global_mult_holds_branch_intro(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), nc), +d: FinLib.At(nc), +is_abs: Bool,
    f: {is_abs == True{} : Bool} ->
       {global_mult_opt_h(nc, nu, ac, heads, d, MCS.parent_of(nc, abs_family(nc, ac), d)) == True{} : Bool}) ->
    {global_mult_holds_branch_h(nc, nu, ac, heads, d, is_abs) == True{} : Bool}:
  match is_abs:
    case False{}: {==}
    case True{}: f({==})

def nested_abs_mult_holds_branch_intro(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), nc),
    +contains: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc),
    +d: FinLib.At(nc), +is_abs: Bool,
    f: {is_abs == True{} : Bool} ->
       {nested_abs_mult_opt_hc(nc, nu, ac, heads, contains, d, MCS.parent_of(nc, abs_family(nc, ac), d)) == True{} : Bool}) ->
    {nested_abs_mult_holds_branch_hc(nc, nu, ac, heads, contains, d, is_abs) == True{} : Bool}:
  match is_abs:
    case False{}: {==}
    case True{}: f({==})

# [proof->req~abstract-multiplicity~1]
def eff_range_abstract_none(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>, +d: FinLib.At(nc),
    +habs: {Structural.authored_abstract_of(nc, abs_sc(nc, ac), d) == True{} : Bool},
    +hm: {authored_mult_of(nc, ac, d) == None{} : Maybe<&2, NatLib.Range>}) ->
    Logic.And(
      {eff_range(nc, ac, d) == NatLib.unrestricted() : NatLib.Range},
      {global_mult_holds_bool(nc, nu, ac, cand, d) == True{} : Bool}):
  +heads: FinLib.Vec(FinLib.Vec(Bool, nu), nc) = Groups.cfg_head(nc, nu, Semantics.cand_rel(nc, nu, cand))
  +heff: {eff_range(nc, ac, d) == NatLib.unrestricted() : NatLib.Range} =
    Equal.trans(NatLib.Range, eff_range(nc, ac, d), authored_range(authored_mult_of(nc, ac, d)),
      NatLib.unrestricted(), eff_range_when_true(nc, ac, d, habs),
      Equal.cong(Maybe<&2, NatLib.Range>, NatLib.Range, authored_range,
        authored_mult_of(nc, ac, d), None{}, hm))
  (heff, global_mult_holds_branch_intro(nc, nu, ac, heads, d,
           Structural.authored_abstract_of(nc, abs_sc(nc, ac), d),
           _ => global_mult_opt_unrestricted(nc, nu, ac, heads, d,
                  MCS.parent_of(nc, abs_family(nc, ac), d), heff)))

# [proof->req~abstract-multiplicity~1]
def eff_range_ordinary(+nc: Nat, +ac: AbsCore<nc>, +d: FinLib.At(nc),
    +hord: {Structural.authored_abstract_of(nc, abs_sc(nc, ac), d) == False{} : Bool}) ->
    {eff_range(nc, ac, d) == MCS.multiplicity_of(nc, abs_family(nc, ac), d) : NatLib.Range}:
  %Equal.sym(Bool, Structural.authored_abstract_of(nc, abs_sc(nc, ac), d), False{}, hord) :
    {select_range(_, authored_mult_of(nc, ac, d), MCS.multiplicity_of(nc, abs_family(nc, ac), d)) ==
     MCS.multiplicity_of(nc, abs_family(nc, ac), d) : NatLib.Range}
  {==}

def get_all_none_mult(+nc: Nat, +d: FinLib.At(nc)) ->
    {FinLib.get(Maybe<&2, NatLib.Range>, nc, all_none_mult(nc), d) == None{} :
     Maybe<&2, NatLib.Range>}:
  match nc:
    case 0n:
      Empty.absurd({FinLib.get(Maybe<&2, NatLib.Range>, 0n, all_none_mult(0n), d) == None{} :
                    Maybe<&2, NatLib.Range>}, d)
    case 1n+k:
      match d:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}: get_all_none_mult(k, j)

def eff_range_of_struct_unrestricted(+nc: Nat, +sc: Structural.StructCore<nc>, +d: FinLib.At(nc),
    +habs: {Structural.authored_abstract_of(nc, sc, d) == True{} : Bool}) ->
    {eff_range(nc, of_struct(nc, sc), d) == NatLib.unrestricted() : NatLib.Range}:
  Equal.trans(NatLib.Range, eff_range(nc, of_struct(nc, sc), d),
    authored_range(authored_mult_of(nc, of_struct(nc, sc), d)), NatLib.unrestricted(),
    eff_range_when_true(nc, of_struct(nc, sc), d, habs),
    Equal.cong(Maybe<&2, NatLib.Range>, NatLib.Range, authored_range,
      authored_mult_of(nc, of_struct(nc, sc), d), None{}, get_all_none_mult(nc, d)))

def omitted_global_over(+nc: Nat, +nu: Nat, +sc: Structural.StructCore<nc>,
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), nc), +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m)) ->
    {all_global_mult_over(nc, nu, of_struct(nc, sc), heads, m, ds) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +ac: AbsCore<nc> = of_struct(nc, sc)
          Logic.and_join(
            global_mult_holds_branch_h(nc, nu, ac, heads, d, Structural.authored_abstract_of(nc, sc, d)),
            all_global_mult_over(nc, nu, ac, heads, k, tl),
            global_mult_holds_branch_intro(nc, nu, ac, heads, d,
              Structural.authored_abstract_of(nc, sc, d),
              habs => global_mult_opt_unrestricted(nc, nu, ac, heads, d,
                        MCS.parent_of(nc, abs_family(nc, ac), d),
                        eff_range_of_struct_unrestricted(nc, sc, d, habs))),
            omitted_global_over(nc, nu, sc, heads, k, tl))

def omitted_nested_over(+nc: Nat, +nu: Nat, +sc: Structural.StructCore<nc>,
    +heads: FinLib.Vec(FinLib.Vec(Bool, nu), nc),
    +contains: FinLib.Vec(FinLib.Vec(FinLib.Vec(Bool, nu), nu), nc),
    +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m)) ->
    {all_nested_abs_mult_over(nc, nu, of_struct(nc, sc), heads, contains, m, ds) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +ac: AbsCore<nc> = of_struct(nc, sc)
          Logic.and_join(
            nested_abs_mult_holds_branch_hc(nc, nu, ac, heads, contains, d,
              Structural.authored_abstract_of(nc, sc, d)),
            all_nested_abs_mult_over(nc, nu, ac, heads, contains, k, tl),
            nested_abs_mult_holds_branch_intro(nc, nu, ac, heads, contains, d,
              Structural.authored_abstract_of(nc, sc, d),
              habs => nested_abs_mult_opt_unrestricted(nc, nu, ac, heads, contains, d,
                        MCS.parent_of(nc, abs_family(nc, ac), d),
                        eff_range_of_struct_unrestricted(nc, sc, d, habs))),
            omitted_nested_over(nc, nu, sc, heads, contains, k, tl))

# Omitting all authored abstract multiplicities satisfies both global and nested
# clauses unconditionally (Semantics.AbstractMultiplicity.omitted).
# [proof->req~abstract-multiplicity~1]
def omitted_all_holds(+nc: Nat, +nu: Nat, +sc: Structural.StructCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>) ->
    Logic.And(
      {all_global_mult_holds(nc, nu, of_struct(nc, sc), cand) == True{} : Bool},
      {all_nested_abs_mult_holds(nc, nu, of_struct(nc, sc), cand) == True{} : Bool}):
  +rel: Groups.RelConfig<nc, nu> = Semantics.cand_rel(nc, nu, cand)
  (omitted_global_over(nc, nu, sc, Groups.cfg_head(nc, nu, rel), nc, FinLib.indices(nc)),
   omitted_nested_over(nc, nu, sc, Groups.cfg_head(nc, nu, rel), Groups.cfg_contains(nc, nu, rel),
     nc, FinLib.indices(nc)))

# Law 18: Source effective range obeys authored abstract intervals, defaults
# omitted abstract bounds to unrestricted (making global_mult_holds_bool True{}),
# and preserves ordinary effective multiplicity verbatim
# (AbstractMultiplicity.Core.{abstract_range,ordinary_range} & Semantics.omitted).
# [proof->req~abstract-multiplicity~1]
def abstract_mult_source_and_omitted(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>, +d: FinLib.At(nc), +r: NatLib.Range) ->
    Logic.And(
      {Logic.imp_bool(
         Bool.and(Structural.authored_abstract_of(nc, abs_sc(nc, ac), d),
           maybe_range_eq(authored_mult_of(nc, ac, d), Some{r})),
         NatLib.range_eq(eff_range(nc, ac, d), r)) == True{} : Bool},
      Logic.And(
        {Logic.imp_bool(
           Bool.and(Structural.authored_abstract_of(nc, abs_sc(nc, ac), d),
             maybe_range_eq(authored_mult_of(nc, ac, d), None{})),
           Bool.and(NatLib.range_eq(eff_range(nc, ac, d), NatLib.unrestricted()),
             global_mult_holds_bool(nc, nu, ac, cand, d))) == True{} : Bool},
        {Logic.imp_bool(Bool.not(Structural.authored_abstract_of(nc, abs_sc(nc, ac), d)),
           NatLib.range_eq(eff_range(nc, ac, d),
             MCS.multiplicity_of(nc, abs_family(nc, ac), d))) == True{} : Bool})):
  +aa: Bool = Structural.authored_abstract_of(nc, abs_sc(nc, ac), d)
  +er: NatLib.Range = eff_range(nc, ac, d)
  +ms: Bool = maybe_range_eq(authored_mult_of(nc, ac, d), Some{r})
  +mn: Bool = maybe_range_eq(authored_mult_of(nc, ac, d), None{})
  +gm: Bool = global_mult_holds_bool(nc, nu, ac, cand, d)
  (Logic.imp_complete(Bool.and(aa, ms), NatLib.range_eq(er, r),
     h => and_split_use(aa, ms, {NatLib.range_eq(er, r) == True{} : Bool}, h,
       habs => hmr => NatLib.range_eq_complete(er, r,
         eff_range_abstract_some(nc, ac, d, r, habs,
           maybe_range_eq_some_sound(authored_mult_of(nc, ac, d), r, hmr))))),
   (Logic.imp_complete(Bool.and(aa, mn), Bool.and(NatLib.range_eq(er, NatLib.unrestricted()), gm),
      h => and_split_use(aa, mn,
        {Bool.and(NatLib.range_eq(er, NatLib.unrestricted()), gm) == True{} : Bool}, h,
        habs => hmn =>
          Span.and_elim({er == NatLib.unrestricted() : NatLib.Range}, {gm == True{} : Bool},
            {Bool.and(NatLib.range_eq(er, NatLib.unrestricted()), gm) == True{} : Bool},
            eff_range_abstract_none(nc, nu, ac, cand, d, habs,
              maybe_range_eq_none_sound(authored_mult_of(nc, ac, d), hmn)),
            heff => hg => Logic.and_join(NatLib.range_eq(er, NatLib.unrestricted()), gm,
              NatLib.range_eq_complete(er, NatLib.unrestricted(), heff), hg)))),
    Logic.imp_complete(Bool.not(aa),
      NatLib.range_eq(er, MCS.multiplicity_of(nc, abs_family(nc, ac), d)),
      hna => NatLib.range_eq_complete(er, MCS.multiplicity_of(nc, abs_family(nc, ac), d),
        eff_range_ordinary(nc, ac, d, Logic.not_true_to_false(aa, hna))))))

# ---------------------------------------------------------------------------
# 4. Law 19: abstract_mult_valid_iff_global_and_snapshot (+ source alignment)
# ---------------------------------------------------------------------------

def get_build_eff_mult_vec(+nc: Nat, +ac: AbsCore<nc>,
    +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m), +i: FinLib.At(m)) ->
    {FinLib.get(NatLib.Range, m, build_eff_mult_vec(nc, ac, m, ds), i) ==
     eff_range(nc, ac, FinLib.get(FinLib.At(nc), m, ds, i)) : NatLib.Range}:
  match m:
    case 0n:
      Empty.absurd({FinLib.get(NatLib.Range, 0n, build_eff_mult_vec(nc, ac, 0n, ds), i) ==
                    eff_range(nc, ac, FinLib.get(FinLib.At(nc), 0n, ds, i)) : NatLib.Range}, i)
    case 1n+k:
      match ds:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_build_eff_mult_vec(nc, ac, k, tl, j)

def source_mult_eq_eff(+nc: Nat, +ac: AbsCore<nc>, +d: FinLib.At(nc)) ->
    {MCS.multiplicity_of(nc, abs_family(nc, source_abs_core(nc, ac)), d) ==
     eff_range(nc, ac, d) : NatLib.Range}:
  Equal.trans(NatLib.Range,
    FinLib.get(NatLib.Range, nc, build_eff_mult_vec(nc, ac, nc, FinLib.indices(nc)), d),
    eff_range(nc, ac, FinLib.get(FinLib.At(nc), nc, FinLib.indices(nc), d)), eff_range(nc, ac, d),
    get_build_eff_mult_vec(nc, ac, nc, FinLib.indices(nc), d),
    Equal.cong(FinLib.At(nc), NatLib.Range, z => eff_range(nc, ac, z),
      FinLib.get(FinLib.At(nc), nc, FinLib.indices(nc), d), d, Semantics.get_indices(nc, d)))

def source_eff_eq_mult_of_abs(+nc: Nat, +ac: AbsCore<nc>, +d: FinLib.At(nc),
    +habs: {Structural.authored_abstract_of(nc, abs_sc(nc, ac), d) == True{} : Bool}) ->
    {NatLib.range_eq(eff_range(nc, source_abs_core(nc, ac), d),
       MCS.multiplicity_of(nc, abs_family(nc, source_abs_core(nc, ac)), d)) == True{} : Bool}:
  +sac: AbsCore<nc> = source_abs_core(nc, ac)
  NatLib.range_eq_complete(eff_range(nc, sac, d), MCS.multiplicity_of(nc, abs_family(nc, sac), d),
    Equal.trans(NatLib.Range, eff_range(nc, sac, d), authored_range(authored_mult_of(nc, ac, d)),
      MCS.multiplicity_of(nc, abs_family(nc, sac), d), eff_range_when_true(nc, sac, d, habs),
      Equal.sym(NatLib.Range, MCS.multiplicity_of(nc, abs_family(nc, sac), d),
        authored_range(authored_mult_of(nc, ac, d)),
        Equal.trans(NatLib.Range, MCS.multiplicity_of(nc, abs_family(nc, sac), d),
          eff_range(nc, ac, d), authored_range(authored_mult_of(nc, ac, d)),
          source_mult_eq_eff(nc, ac, d), eff_range_when_true(nc, ac, d, habs)))))

def source_abs_core_aligned_over(+nc: Nat, +ac: AbsCore<nc>,
    +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m)) ->
    {nested_abs_ranges_aligned_over(nc, source_abs_core(nc, ac), m, ds) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +sac: AbsCore<nc> = source_abs_core(nc, ac)
          Logic.and_join(nested_abs_range_aligned_decl(nc, sac, d),
            nested_abs_ranges_aligned_over(nc, sac, k, tl),
            Logic.imp_complete(is_nested_abstract(nc, sac, d),
              NatLib.range_eq(eff_range(nc, sac, d), MCS.multiplicity_of(nc, abs_family(nc, sac), d)),
              h => and_split_use(Structural.authored_abstract_of(nc, abs_sc(nc, sac), d),
                Syntax.maybe_is_some(FinLib.At(nc), MCS.parent_of(nc, abs_family(nc, sac), d)),
                {NatLib.range_eq(eff_range(nc, sac, d),
                   MCS.multiplicity_of(nc, abs_family(nc, sac), d)) == True{} : Bool}, h,
                habs => _ => source_eff_eq_mult_of_abs(nc, ac, d, habs))),
            source_abs_core_aligned_over(nc, ac, k, tl))

# Projecting any AbsCore via source_abs_core yields nested_abs_ranges_aligned_bool == True{}.
# [proof->req~abstract-multiplicity~1]
def source_abs_core_aligned(+nc: Nat, +ac: AbsCore<nc>) ->
    {nested_abs_ranges_aligned_bool(nc, source_abs_core(nc, ac)) == True{} : Bool}:
  source_abs_core_aligned_over(nc, ac, nc, FinLib.indices(nc))

def nested_abs_opt_of_mult(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +rel: Groups.RelConfig<nc, nu>, +d: FinLib.At(nc), +mp: Maybe<&2, FinLib.At(nc)>,
    +hmp: {MCS.parent_of(nc, abs_family(nc, ac), d) == mp : Maybe<&2, FinLib.At(nc)>},
    +habs: {Structural.authored_abstract_of(nc, abs_sc(nc, ac), d) == True{} : Bool},
    +halign_d: {nested_abs_range_aligned_decl(nc, ac, d) == True{} : Bool},
    +hmul_d: {Semantics.mult_opt_bool(nc, nu,
                MCS.core_family(nc, Structural.authored_core(nc, abs_sc(nc, ac))),
                rel, d, mp) == True{} : Bool}) ->
    {nested_abs_mult_opt_hc(nc, nu, ac,
       Groups.cfg_head(nc, nu, rel), Groups.cfg_contains(nc, nu, rel), d, mp) == True{} : Bool}:
  match mp:
    case None{}: {==}
    case Some{p}:
      +hpre: {is_nested_abstract(nc, ac, d) == True{} : Bool} =
        Logic.and_join(Structural.authored_abstract_of(nc, abs_sc(nc, ac), d),
          Syntax.maybe_is_some(FinLib.At(nc), MCS.parent_of(nc, abs_family(nc, ac), d)), habs,
          Equal.cong(Maybe<&2, FinLib.At(nc)>, Bool, m => Syntax.maybe_is_some(FinLib.At(nc), m),
            MCS.parent_of(nc, abs_family(nc, ac), d), Some{p}, hmp))
      +eeq: {eff_range(nc, ac, d) == MCS.multiplicity_of(nc, abs_family(nc, ac), d) : NatLib.Range} =
        NatLib.range_eq_sound(eff_range(nc, ac, d), MCS.multiplicity_of(nc, abs_family(nc, ac), d),
          Logic.imp_sound(is_nested_abstract(nc, ac, d),
            NatLib.range_eq(eff_range(nc, ac, d), MCS.multiplicity_of(nc, abs_family(nc, ac), d)),
            halign_d, hpre))
      %Equal.sym(NatLib.Range, eff_range(nc, ac, d),
         MCS.multiplicity_of(nc, abs_family(nc, ac), d), eeq) :
        {Semantics.rows_in_range_bool(nu, nu, _,
           Groups.head_mask(nc, nu, rel, p),
           Semantics.contains_mat(nc, nu, rel, d)) == True{} : Bool}
      hmul_d

def all_nested_of_mult_over(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +rel: Groups.RelConfig<nc, nu>, +m: Nat, +ds: FinLib.Vec(FinLib.At(nc), m),
    +halign: {nested_abs_ranges_aligned_over(nc, ac, m, ds) == True{} : Bool},
    +hmul: {Semantics.all_decls_bool(Semantics.CMultiplicity{}, nc, nu,
              Structural.authored_core(nc, abs_sc(nc, ac)),
              rel, m, ds) == True{} : Bool}) ->
    {all_nested_abs_mult_over(nc, nu, ac,
       Groups.cfg_head(nc, nu, rel), Groups.cfg_contains(nc, nu, rel), m, ds) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+k:
      match ds:
        case FinLib.Cell{d, tl}:
          +acore: MCS.EffectiveCore<nc> = Structural.authored_core(nc, abs_sc(nc, ac))
          +halign_d: {nested_abs_range_aligned_decl(nc, ac, d) == True{} : Bool} =
            Logic.and_left(nested_abs_range_aligned_decl(nc, ac, d),
              nested_abs_ranges_aligned_over(nc, ac, k, tl), halign)
          +hmul_d: {Semantics.mult_opt_bool(nc, nu, MCS.core_family(nc, acore), rel, d,
                      MCS.parent_of(nc, abs_family(nc, ac), d)) == True{} : Bool} =
            Logic.and_left(
              Semantics.decl_clause_bool(Semantics.CMultiplicity{}, nc, nu, acore, rel, d),
              Semantics.all_decls_bool(Semantics.CMultiplicity{}, nc, nu, acore, rel, k, tl), hmul)
          Logic.and_join(
            nested_abs_mult_holds_branch_hc(nc, nu, ac,
              Groups.cfg_head(nc, nu, rel), Groups.cfg_contains(nc, nu, rel), d,
              Structural.authored_abstract_of(nc, abs_sc(nc, ac), d)),
            all_nested_abs_mult_over(nc, nu, ac,
              Groups.cfg_head(nc, nu, rel), Groups.cfg_contains(nc, nu, rel), k, tl),
            nested_abs_mult_holds_branch_intro(nc, nu, ac,
              Groups.cfg_head(nc, nu, rel), Groups.cfg_contains(nc, nu, rel), d,
              Structural.authored_abstract_of(nc, abs_sc(nc, ac), d),
              habs => nested_abs_opt_of_mult(nc, nu, ac, rel, d,
                        MCS.parent_of(nc, abs_family(nc, ac), d), {==}, habs, halign_d, hmul_d)),
            all_nested_of_mult_over(nc, nu, ac, rel, k, tl,
              Logic.and_right(nested_abs_range_aligned_decl(nc, ac, d),
                nested_abs_ranges_aligned_over(nc, ac, k, tl), halign),
              Logic.and_right(
                Semantics.decl_clause_bool(Semantics.CMultiplicity{}, nc, nu, acore, rel, d),
                Semantics.all_decls_bool(Semantics.CMultiplicity{}, nc, nu, acore, rel, k, tl), hmul)))

def check_clauses_mult(-nc: Nat, -nu: Nat, -core: MCS.EffectiveCore<nc>,
    -cand: Semantics.FinCandidate<nc, nu>, cls: Snapshot.CheckClauses<nc, nu, core, cand>) ->
    {Semantics.multiplicity_bool(nc, nu, core, cand) == True{} : Bool}:
  match cls:
    case Snapshot.CheckClauses{_, _, _, _, _, _, _, hmul, _, _}: hmul

def mult_of_struct_valid(+nc: Nat, +nu: Nat, +sc: Structural.StructCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>,
    +hsv: {Structural.struct_state_valid_bool(nc, nu, sc, cand) == True{} : Bool}) ->
    {Semantics.multiplicity_bool(nc, nu, Structural.authored_core(nc, sc), cand) == True{} : Bool}:
  +acore: MCS.EffectiveCore<nc> = Structural.authored_core(nc, sc)
  check_clauses_mult(nc, nu, acore, cand,
    Snapshot.split_check_clauses(nc, nu, acore, cand,
      Logic.and_left(Semantics.structural_valid_bool(nc, nu, acore, cand),
        Bool.and(Structural.ref_coherent_bool(nc, nu, sc, cand),
          Structural.inherited_keys_bool(nc, nu, sc, cand)), hsv)))

def abs_mult_valid_iff_global_branch(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>,
    +halign: {nested_abs_ranges_aligned_bool(nc, ac) == True{} : Bool},
    +sv: Bool, +g: Bool, +n_ok: Bool,
    +hsv: {Structural.struct_state_valid_bool(nc, nu, abs_sc(nc, ac), cand) == sv : Bool},
    +hn: {all_nested_abs_mult_holds(nc, nu, ac, cand) == n_ok : Bool}) ->
    {Bool.and(g, Bool.and(n_ok, sv)) == Bool.and(sv, g) : Bool}:
  match sv g n_ok:
    case False{} False{} _: {==}
    case True{} False{} _: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} True{} False{}:
      Logic.false_eq_true_absurd(
        Equal.trans(Bool, False{}, all_nested_abs_mult_holds(nc, nu, ac, cand), True{},
          Equal.sym(Bool, all_nested_abs_mult_holds(nc, nu, ac, cand), False{}, hn),
          all_nested_of_mult_over(nc, nu, ac, Semantics.cand_rel(nc, nu, cand), nc, FinLib.indices(nc), halign,
            mult_of_struct_valid(nc, nu, abs_sc(nc, ac), cand, hsv))),
        {False{} == True{} : Bool})
    case True{} True{} True{}: {==}

# When nested abstract multiplicities match the family bounds, only parentless
# global counts add an independent obligation beyond structural validity
# (Clafer.Behavioral.AbstractMultiplicity.valid_iff_global).
# [proof->req~abstract-multiplicity~1]
# [proof->req~behavioral-structural-compatibility~1]
def abs_mult_valid_iff_global(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>,
    +halign: {nested_abs_ranges_aligned_bool(nc, ac) == True{} : Bool}) ->
    {abs_mult_valid_bool(nc, nu, ac, cand) ==
     Bool.and(Structural.struct_state_valid_bool(nc, nu, abs_sc(nc, ac), cand),
       all_global_mult_holds(nc, nu, ac, cand)) : Bool}:
  abs_mult_valid_iff_global_branch(nc, nu, ac, cand, halign,
    Structural.struct_state_valid_bool(nc, nu, abs_sc(nc, ac), cand),
    all_global_mult_holds(nc, nu, ac, cand),
    all_nested_abs_mult_holds(nc, nu, ac, cand), {==}, {==})

def constant_slot_cand_of_clauses(+nc: Nat, +nu: Nat, +core: MCS.EffectiveCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>,
    +hwf: {MCS.core_well_formed_bool(nc, core) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(nc, core) == True{} : Bool},
    cls: Snapshot.CheckClauses<nc, nu, core, cand>) ->
    {Snapshot.slot_cand_raw(nc, nu, 0n, core,
       Snapshot.constant_trace(nc, nu, core, cand), FinLib.ZeroIndex{}) ==
     cand : Semantics.FinCandidate<nc, nu>}:
  match cls:
    case Snapshot.CheckClauses{htyp, hroot, _, habs, hpar, _, _, _, _, hdisj}:
      Snapshot.constant_slot_cand_eq(nc, nu, core, cand, hwf, hsupp, htyp, hroot, habs, hpar, hdisj)

# On a constant trace of a valid guarded structural candidate, trace-level
# aggregate abstract multiplicity validity equals single-state validity
# (Clafer.Behavioral.AbstractMultiplicity.{snapshot_iff,constant_iff}).
# [proof->req~abstract-multiplicity~1]
# [proof->req~behavioral-snapshot-bridge~1]
def abs_trace_constant_iff(+nc: Nat, +nu: Nat, +ac: AbsCore<nc>,
    +cand: Semantics.FinCandidate<nc, nu>,
    +hwf: {MCS.core_well_formed_bool(nc, abs_core(nc, ac)) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(nc, abs_core(nc, ac)) == True{} : Bool},
    +hchk: {Finite.check_candidate_bool(nc, nu, abs_core(nc, ac), cand) == True{} : Bool}) ->
    {abs_trace_valid_bool(nc, nu, 0n, ac,
       Snapshot.constant_trace(nc, nu, abs_core(nc, ac), cand)) ==
     abs_mult_valid_bool(nc, nu, ac, cand) : Bool}:
  +core: MCS.EffectiveCore<nc> = abs_core(nc, ac)
  +tr: Trace.LassoTrace<nc, nu, 0n> = Snapshot.constant_trace(nc, nu, core, cand)
  +sc0: Semantics.FinCandidate<nc, nu> = Snapshot.slot_cand_raw(nc, nu, 0n, core, tr, FinLib.ZeroIndex{})
  Equal.trans(Bool,
    Bool.and(abs_mult_valid_bool(nc, nu, ac, sc0), True{}),
    abs_mult_valid_bool(nc, nu, ac, sc0), abs_mult_valid_bool(nc, nu, ac, cand),
    Lifetime.bool_and_true_r(abs_mult_valid_bool(nc, nu, ac, sc0)),
    Equal.cong(Semantics.FinCandidate<nc, nu>, Bool, c => abs_mult_valid_bool(nc, nu, ac, c),
      sc0, cand,
      constant_slot_cand_of_clauses(nc, nu, core, cand, hwf, hsupp,
        Snapshot.split_check_clauses(nc, nu, core, cand, hchk))))

# Law 19: Aligned nested abstract bounds reduce abs_mult_valid_bool to
# structural validity conjoined with global parentless counts, and constant
# traces preserve abs_mult_valid_bool exactly across the snapshot bridge
# (AbstractMultiplicity.{valid_iff_global,snapshot_iff,constant_iff}).
# [proof->req~abstract-multiplicity~1]
# [proof->req~behavioral-snapshot-bridge~1]
# [proof->req~behavioral-structural-compatibility~1]
def abstract_mult_valid_iff_global_and_snapshot(+nc: Nat, +nu: Nat,
    +ac: AbsCore<nc>, +cand: Semantics.FinCandidate<nc, nu>,
    +halign: {nested_abs_ranges_aligned_bool(nc, ac) == True{} : Bool},
    +hwf: {MCS.core_well_formed_bool(nc, abs_core(nc, ac)) == True{} : Bool},
    +hsupp: {MCS.core_supported_bool(nc, abs_core(nc, ac)) == True{} : Bool},
    +hchk: {Finite.check_candidate_bool(nc, nu, abs_core(nc, ac), cand) == True{} : Bool}) ->
    Logic.And(
      {abs_mult_valid_bool(nc, nu, ac, cand) ==
       Bool.and(Structural.struct_state_valid_bool(nc, nu, abs_sc(nc, ac), cand),
         all_global_mult_holds(nc, nu, ac, cand)) : Bool},
      {abs_trace_valid_bool(nc, nu, 0n, ac,
         Snapshot.constant_trace(nc, nu, abs_core(nc, ac), cand)) ==
       abs_mult_valid_bool(nc, nu, ac, cand) : Bool}):
  (abs_mult_valid_iff_global(nc, nu, ac, cand, halign),
   abs_trace_constant_iff(nc, nu, ac, cand, hwf, hsupp, hchk))
