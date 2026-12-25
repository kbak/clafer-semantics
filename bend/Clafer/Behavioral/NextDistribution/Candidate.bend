import Base
import ./NextDistribution.bend as ND

# Pure executable `extract_common_next` and `extract_next_depth` candidate pass
# (zero proofs) for the #448 slice.
#
# Single-site mutation gate: mutating the `ND.FLetDom{body}` branch from `None{}`
# to `map_let_dom(extract_common_next(body))` unsoundly pulls `X` across a
# mutable `let` binding, flipping the mutable-let observation in Comparison.bend
# and failing `Laws.extract_common_next_def_sound` (first failing obligation
# reported by BendTT) alongside `Laws.extract_common_next_sound`!

def map_not(+m: Maybe<&2, ND.Form>) -> Maybe<&2, ND.Form>:
  match m:
    case None{}: None{}
    case Some{a}: Some{ND.FNot{a}}

def map_bin(+op: ND.BinOp, +ma: Maybe<&2, ND.Form>, +mb: Maybe<&2, ND.Form>) -> Maybe<&2, ND.Form>:
  match ma mb:
    case Some{a} Some{b}: Some{ND.FBin{op, a, b}}
    case _ _: None{}

def map_ite(+mc: Maybe<&2, ND.Form>, +ma: Maybe<&2, ND.Form>,
    +mb: Maybe<&2, ND.Form>) -> Maybe<&2, ND.Form>:
  match mc ma mb:
    case Some{c} Some{a} Some{b}: Some{ND.FIte{c, a, b}}
    case _ _ _: None{}

def map_let_dom(+m: Maybe<&2, ND.Form>) -> Maybe<&2, ND.Form>:
  match m:
    case None{}: None{}
    case Some{a}: Some{ND.FLetDom{a}}

# [impl->req~behavioral-formula-denotation~1]
def extract_common_next(+f: ND.Form) -> Maybe<&2, ND.Form>:
  match f:
    case ND.FNext{a}: Some{a}
    case ND.FNot{a}: map_not(extract_common_next(a))
    case ND.FBin{op, a, b}: map_bin(op, extract_common_next(a), extract_common_next(b))
    case ND.FIte{c, a, b}:
      map_ite(extract_common_next(c), extract_common_next(a), extract_common_next(b))
    case ND.FLetDom{body}: None{}
    case ND.FTruth{}: None{}
    case ND.FAtomP{}: None{}
    case ND.FAtomQ{}: None{}
    case ND.FVarEq{_}: None{}
    case ND.FAlways{_}: None{}
    case ND.FEvent{_}: None{}
    case ND.FPrev{_}: None{}
    case ND.FInitially{_}: None{}
    case ND.FAllDom{_}: None{}
    case ND.FSomeDom{_}: None{}

# [impl->req~behavioral-formula-denotation~1]
type DepthResult is Data:
  DepthRes{+depth: Nat, +core: ND.Form}

def depth_of(+r: DepthResult) -> Nat:
  match r:
    case DepthRes{d, _}: d

def core_of(+r: DepthResult) -> ND.Form:
  match r:
    case DepthRes{_, c}: c

def inc_depth(+r: DepthResult) -> DepthResult:
  match r:
    case DepthRes{d, c}: DepthRes{1n+d, c}

def extract_next_depth_go(+fuel: Nat, +m: Maybe<&2, ND.Form>, +f: ND.Form) -> DepthResult:
  match fuel:
    case 0n: DepthRes{0n, f}
    case 1n+fp:
      match m:
        case None{}: DepthRes{0n, f}
        case Some{inner}: inc_depth(extract_next_depth_go(fp, extract_common_next(inner), inner))

def extract_next_depth_aux(+fuel: Nat, +f: ND.Form) -> DepthResult:
  extract_next_depth_go(fuel, extract_common_next(f), f)

def extract_next_depth(+f: ND.Form) -> DepthResult:
  extract_next_depth_aux(ND.form_size(f), f)

def rebuild_res(+r: DepthResult) -> ND.Form:
  match r:
    case DepthRes{d, c}: ND.iter_next(d, c)

def rebuild_extracted(+fuel: Nat, +f: ND.Form) -> ND.Form:
  rebuild_res(extract_next_depth_aux(fuel, f))
