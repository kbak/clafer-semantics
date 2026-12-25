import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib

# Data-first executable companion slice for general `X`-distribution
# equivalences (`extractCommonNext`), iterated `X` extraction, past-disjunct
# factoring, and signed polarity coverage under T2 parent-lifetime cancellation
# and D3 strict partial definedness (#448).
#
# Canonical Lean 4 modules:
#   Clafer/Behavioral/NextDistribution.lean
#   Clafer/Behavioral/NextDistributionExamples.lean

# ---------------------------------------------------------------------------
# 1. Finite-horizon trace and formula AST (arbitrary temporal subformulas)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-environments~1]
type QuantDom is Data:
  Dom0{}
  Dom1{+x0: Nat}
  Dom2{+x0: Nat, +x1: Nat}

def qdom_x0(+qd: QuantDom) -> Nat:
  match qd:
    case Dom0{}: 0n
    case Dom1{x0}: x0
    case Dom2{x0, _}: x0

def qdom_x1(+qd: QuantDom) -> Nat:
  match qd:
    case Dom0{}: 0n
    case Dom1{_}: 0n
    case Dom2{_, x1}: x1

def qdom_def(+qd: QuantDom, +d0: Bool, +d1: Bool) -> Bool:
  match qd:
    case Dom0{}: True{}
    case Dom1{_}: d0
    case Dom2{_, _}: Bool.and(d0, d1)

def qdom_all(+qd: QuantDom, +s: Bool, +t0: Bool, +f0: Bool, +t1: Bool, +f1: Bool) -> Bool:
  match qd s:
    case Dom0{} True{}: True{}
    case Dom0{} False{}: False{}
    case Dom1{_} True{}: t0
    case Dom1{_} False{}: f0
    case Dom2{_, _} True{}: Bool.and(t0, t1)
    case Dom2{_, _} False{}: Bool.or(f0, f1)

def qdom_some(+qd: QuantDom, +s: Bool, +t0: Bool, +f0: Bool, +t1: Bool, +f1: Bool) -> Bool:
  match qd s:
    case Dom0{} True{}: False{}
    case Dom0{} False{}: True{}
    case Dom1{_} True{}: t0
    case Dom1{_} False{}: f0
    case Dom2{_, _} True{}: Bool.or(t0, t1)
    case Dom2{_, _} False{}: Bool.and(f0, f1)

# [impl->req~behavioral-formula-denotation~1]
# [impl->req~behavioral-reference-atoms~1]
type Step is Data:
  Step{
    +parent: Bool,
    +starts: Bool,
    +p_atom: Maybe<&2, Bool>,
    +q_atom: Maybe<&2, Bool>,
    +let_val: Maybe<&2, Nat>,
    +quant_dom: QuantDom
  }

def dead_step() -> Step:
  Step{False{}, False{}, None{}, None{}, None{}, Dom0{}}

def step_parent(+st: Step) -> Bool:
  match st:
    case Step{par, _, _, _, _, _}: par

def step_starts(+st: Step) -> Bool:
  match st:
    case Step{_, stt, _, _, _, _}: stt

def step_p(+st: Step) -> Maybe<&2, Bool>:
  match st:
    case Step{_, _, pa, _, _, _}: pa

def step_q(+st: Step) -> Maybe<&2, Bool>:
  match st:
    case Step{_, _, _, qa, _, _}: qa

def step_let_val(+st: Step) -> Maybe<&2, Nat>:
  match st:
    case Step{_, _, _, _, lv, _}: lv

def step_quant_dom(+st: Step) -> QuantDom:
  match st:
    case Step{_, _, _, _, _, qd}: qd

# 4-step suffix-constant trace: for t >= 3, repeats `s3` when `tail_alive = True{}`
# (permanent surviving parent) or yields `dead_step()` when `tail_alive = False{}`
# (parent terminated after s3).
# [impl->req~behavioral-formula-denotation~1]
type Trace is Data:
  Trace{
    +tail_alive: Bool,
    +s0: Step,
    +s1: Step,
    +s2: Step,
    +s3: Step
  }

def trace_tail_alive(+tr: Trace) -> Bool:
  match tr:
    case Trace{ta, _, _, _, _}: ta

def tail_step(+ta: Bool, +s3: Step) -> Step:
  match ta:
    case True{}: s3
    case False{}: dead_step()

def step_at(+tr: Trace, +t: Nat) -> Step:
  match tr:
    case Trace{ta, s0, s1, s2, s3}:
      match t:
        case 0n: s0
        case 1n: s1
        case 2n: s2
        case 3n: s3
        case 4n+_: tail_step(ta, s3)

def parent_at(+tr: Trace, +t: Nat) -> Bool:
  step_parent(step_at(tr, t))

def starts_at(+tr: Trace, +t: Nat) -> Bool:
  step_starts(step_at(tr, t))

# [impl->req~behavioral-formula-denotation~1]
# [impl->req~behavioral-signed-normalization~1]
type BinOp is Data:
  BAnd{}
  BOr{}
  BImp{}
  BIff{}
  BXor{}

# Resolved formula AST with all Boolean connectives, conditional, X, G, F, Y,
# initially, mutable letSet, and mutable universal/existential quantifiers.
# [impl->req~behavioral-formula-denotation~1]
# [impl->req~behavioral-past-formulas~1]
type Form is Data:
  FTruth{}
  FAtomP{}
  FAtomQ{}
  FVarEq{+target: Nat}
  FNot{+a: Form}
  FBin{+op: BinOp, +a: Form, +b: Form}
  FIte{+c: Form, +a: Form, +b: Form}
  FNext{+a: Form}
  FAlways{+a: Form}
  FEvent{+a: Form}
  FPrev{+a: Form}
  FInitially{+a: Form}
  FLetDom{+body: Form}
  FAllDom{+body: Form}
  FSomeDom{+body: Form}

def f_and(+a: Form, +b: Form) -> Form:
  FBin{BAnd{}, a, b}

def f_or(+a: Form, +b: Form) -> Form:
  FBin{BOr{}, a, b}

def f_imp(+a: Form, +b: Form) -> Form:
  FBin{BImp{}, a, b}

def f_iff(+a: Form, +b: Form) -> Form:
  FBin{BIff{}, a, b}

def f_xor(+a: Form, +b: Form) -> Form:
  FBin{BXor{}, a, b}

def iter_next(+d: Nat, +a: Form) -> Form:
  match d:
    case 0n: a
    case 1n+dp: FNext{iter_next(dp, a)}

def form_size(+f: Form) -> Nat:
  match f:
    case FTruth{}: 1n
    case FAtomP{}: 1n
    case FAtomQ{}: 1n
    case FVarEq{_}: 1n
    case FNot{a}: 1n+form_size(a)
    case FBin{_, a, b}: 1n+Nat.add(form_size(a), form_size(b))
    case FIte{c, a, b}: 1n+Nat.add(form_size(c), Nat.add(form_size(a), form_size(b)))
    case FNext{a}: 1n+form_size(a)
    case FAlways{a}: 1n+form_size(a)
    case FEvent{a}: 1n+form_size(a)
    case FPrev{a}: 1n+form_size(a)
    case FInitially{a}: 1n+form_size(a)
    case FLetDom{body}: 1n+form_size(body)
    case FAllDom{body}: 1n+form_size(body)
    case FSomeDom{body}: 1n+form_size(body)

# ---------------------------------------------------------------------------
# 2. Strict D3 `Defined` and signed T2 `denote` evaluators
# ---------------------------------------------------------------------------

def polarity(+s: Bool, +b: Bool) -> Bool:
  match s:
    case True{}: b
    case False{}: Bool.not(b)

def maybe_bool_def(+m: Maybe<&2, Bool>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

def maybe_bool_val(+m: Maybe<&2, Bool>) -> Bool:
  match m:
    case None{}: False{}
    case Some{b}: b

def maybe_nat_def(+m: Maybe<&2, Nat>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

def maybe_nat_val(+m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}: 0n
    case Some{v}: v

def env_head(+env: List<&2, Nat>) -> Nat:
  match env:
    case Nil{}: 0n
    case h <> _: h

def check_always_from(+p0: Bool, +a0: Bool, +p1: Bool, +a1: Bool,
    +p2: Bool, +a2: Bool, +p3: Bool, +a3: Bool) -> Bool:
  Logic.imp_bool(p0,
    Bool.and(a0,
      Logic.imp_bool(p1,
        Bool.and(a1,
          Logic.imp_bool(p2,
            Bool.and(a2,
              Logic.imp_bool(p3, a3)))))))

def check_event_from(+ta: Bool, +p0: Bool, +a0: Bool, +p1: Bool, +a1: Bool,
    +p2: Bool, +a2: Bool, +p3: Bool, +a3: Bool) -> Bool:
  Logic.imp_bool(p0,
    Bool.or(a0,
      Logic.imp_bool(p1,
        Bool.or(a1,
          Logic.imp_bool(p2,
            Bool.or(a2,
              Logic.imp_bool(p3,
                Bool.or(a3, Bool.not(ta)))))))))

def signed_bin(+op: BinOp, +s: Bool, +at: Bool, +af: Bool, +bt: Bool, +bf: Bool) -> Bool:
  match op s:
    case BAnd{} True{}: Bool.and(at, bt)
    case BAnd{} False{}: Bool.or(af, bf)
    case BOr{} True{}: Bool.or(at, bt)
    case BOr{} False{}: Bool.and(af, bf)
    case BImp{} True{}: Bool.or(af, bt)
    case BImp{} False{}: Bool.and(at, bf)
    case BIff{} True{}: Bool.and(Bool.or(af, bt), Bool.or(bf, at))
    case BIff{} False{}: Bool.or(Bool.and(at, bf), Bool.and(bt, af))
    case BXor{} True{}: Bool.or(Bool.and(at, bf), Bool.and(af, bt))
    case BXor{} False{}: Bool.and(Bool.or(af, bt), Bool.or(at, bf))

def signed_ite(+s: Bool, +ct: Bool, +cf: Bool, +at: Bool, +af: Bool, +bt: Bool, +bf: Bool) -> Bool:
  match s:
    case True{}: Bool.and(Bool.or(cf, at), Bool.or(ct, bt))
    case False{}: Bool.or(Bool.and(ct, af), Bool.and(cf, bf))

# [impl->req~behavioral-reference-atoms~1]
def eval_def(+f: Form, +tr: Trace, +env: List<&2, Nat>, +t: Nat) -> Bool:
  match f:
    case FTruth{}: True{}
    case FAtomP{}: maybe_bool_def(step_p(step_at(tr, t)))
    case FAtomQ{}: maybe_bool_def(step_q(step_at(tr, t)))
    case FVarEq{_}: True{}
    case FNot{a}: eval_def(a, tr, env, t)
    case FBin{_, a, b}: Bool.and(eval_def(a, tr, env, t), eval_def(b, tr, env, t))
    case FIte{c, a, b}:
      Bool.and(eval_def(c, tr, env, t),
        Bool.and(eval_def(a, tr, env, t), eval_def(b, tr, env, t)))
    case FNext{a}:
      Logic.imp_bool(parent_at(tr, 1n+t), eval_def(a, tr, env, 1n+t))
    case FAlways{a}:
      check_always_from(
        parent_at(tr, t), eval_def(a, tr, env, t),
        parent_at(tr, 1n+t), eval_def(a, tr, env, 1n+t),
        parent_at(tr, 2n+t), eval_def(a, tr, env, 2n+t),
        parent_at(tr, 3n+t), eval_def(a, tr, env, 3n+t))
    case FEvent{a}:
      check_always_from(
        parent_at(tr, t), eval_def(a, tr, env, t),
        parent_at(tr, 1n+t), eval_def(a, tr, env, 1n+t),
        parent_at(tr, 2n+t), eval_def(a, tr, env, 2n+t),
        parent_at(tr, 3n+t), eval_def(a, tr, env, 3n+t))
    case FPrev{a}:
      match t:
        case 0n: True{}
        case 1n+tp: Logic.imp_bool(parent_at(tr, tp), eval_def(a, tr, env, tp))
    case FInitially{a}:
      Logic.imp_bool(starts_at(tr, t), eval_def(a, tr, env, t))
    case FLetDom{body}:
      +lv: Maybe<&2, Nat> = step_let_val(step_at(tr, t))
      Bool.and(maybe_nat_def(lv), eval_def(body, tr, maybe_nat_val(lv) <> env, t))
    case FAllDom{body}:
      +qd: QuantDom = step_quant_dom(step_at(tr, t))
      qdom_def(qd,
        eval_def(body, tr, qdom_x0(qd) <> env, t),
        eval_def(body, tr, qdom_x1(qd) <> env, t))
    case FSomeDom{body}:
      +qd: QuantDom = step_quant_dom(step_at(tr, t))
      qdom_def(qd,
        eval_def(body, tr, qdom_x0(qd) <> env, t),
        eval_def(body, tr, qdom_x1(qd) <> env, t))

# [impl->req~behavioral-formula-denotation~1]
# [impl->req~behavioral-signed-normalization~1]
def eval_denote(+f: Form, +tr: Trace, +env: List<&2, Nat>, +t: Nat, +s: Bool) -> Bool:
  match f:
    case FTruth{}: polarity(s, True{})
    case FAtomP{}: polarity(s, maybe_bool_val(step_p(step_at(tr, t))))
    case FAtomQ{}: polarity(s, maybe_bool_val(step_q(step_at(tr, t))))
    case FVarEq{target}: polarity(s, NatLib.nat_eq(env_head(env), target))
    case FNot{a}: eval_denote(a, tr, env, t, Bool.not(s))
    case FBin{op, a, b}:
      signed_bin(op, s,
        eval_denote(a, tr, env, t, True{}), eval_denote(a, tr, env, t, False{}),
        eval_denote(b, tr, env, t, True{}), eval_denote(b, tr, env, t, False{}))
    case FIte{c, a, b}:
      signed_ite(s,
        eval_denote(c, tr, env, t, True{}), eval_denote(c, tr, env, t, False{}),
        eval_denote(a, tr, env, t, True{}), eval_denote(a, tr, env, t, False{}),
        eval_denote(b, tr, env, t, True{}), eval_denote(b, tr, env, t, False{}))
    case FNext{a}:
      Logic.imp_bool(parent_at(tr, 1n+t), eval_denote(a, tr, env, 1n+t, s))
    case FAlways{a}:
      match s:
        case True{}:
          check_always_from(
            parent_at(tr, t), eval_denote(a, tr, env, t, True{}),
            parent_at(tr, 1n+t), eval_denote(a, tr, env, 1n+t, True{}),
            parent_at(tr, 2n+t), eval_denote(a, tr, env, 2n+t, True{}),
            parent_at(tr, 3n+t), eval_denote(a, tr, env, 3n+t, True{}))
        case False{}:
          check_event_from(trace_tail_alive(tr),
            parent_at(tr, t), eval_denote(a, tr, env, t, False{}),
            parent_at(tr, 1n+t), eval_denote(a, tr, env, 1n+t, False{}),
            parent_at(tr, 2n+t), eval_denote(a, tr, env, 2n+t, False{}),
            parent_at(tr, 3n+t), eval_denote(a, tr, env, 3n+t, False{}))
    case FEvent{a}:
      match s:
        case True{}:
          check_event_from(trace_tail_alive(tr),
            parent_at(tr, t), eval_denote(a, tr, env, t, True{}),
            parent_at(tr, 1n+t), eval_denote(a, tr, env, 1n+t, True{}),
            parent_at(tr, 2n+t), eval_denote(a, tr, env, 2n+t, True{}),
            parent_at(tr, 3n+t), eval_denote(a, tr, env, 3n+t, True{}))
        case False{}:
          check_always_from(
            parent_at(tr, t), eval_denote(a, tr, env, t, False{}),
            parent_at(tr, 1n+t), eval_denote(a, tr, env, 1n+t, False{}),
            parent_at(tr, 2n+t), eval_denote(a, tr, env, 2n+t, False{}),
            parent_at(tr, 3n+t), eval_denote(a, tr, env, 3n+t, False{}))
    case FPrev{a}:
      match t:
        case 0n: polarity(s, False{})
        case 1n+tp:
          match s:
            case True{}: Bool.and(parent_at(tr, tp), eval_denote(a, tr, env, tp, True{}))
            case False{}: Logic.imp_bool(parent_at(tr, tp), eval_denote(a, tr, env, tp, False{}))
    case FInitially{a}:
      Logic.imp_bool(starts_at(tr, t), eval_denote(a, tr, env, t, s))
    case FLetDom{body}:
      eval_denote(body, tr, maybe_nat_val(step_let_val(step_at(tr, t))) <> env, t, s)
    case FAllDom{body}:
      +qd: QuantDom = step_quant_dom(step_at(tr, t))
      qdom_all(qd, s,
        eval_denote(body, tr, qdom_x0(qd) <> env, t, True{}),
        eval_denote(body, tr, qdom_x0(qd) <> env, t, False{}),
        eval_denote(body, tr, qdom_x1(qd) <> env, t, True{}),
        eval_denote(body, tr, qdom_x1(qd) <> env, t, False{}))
    case FSomeDom{body}:
      +qd: QuantDom = step_quant_dom(step_at(tr, t))
      qdom_some(qd, s,
        eval_denote(body, tr, qdom_x0(qd) <> env, t, True{}),
        eval_denote(body, tr, qdom_x0(qd) <> env, t, False{}),
        eval_denote(body, tr, qdom_x1(qd) <> env, t, True{}),
        eval_denote(body, tr, qdom_x1(qd) <> env, t, False{}))

# [impl->req~behavioral-formula-denotation~1]
# [impl->req~behavioral-reference-atoms~1]
def eval_sat(+f: Form, +tr: Trace, +env: List<&2, Nat>, +t: Nat, +s: Bool) -> Bool:
  Bool.and(eval_def(f, tr, env, t), eval_denote(f, tr, env, t, s))

# ---------------------------------------------------------------------------
# 3. Pure algebraic X-distribution and polarity-cover lemmas (independent of Candidate)
# ---------------------------------------------------------------------------

def imp_and_dist(+p: Bool, +a: Bool, +b: Bool) ->
    {Bool.and(Logic.imp_bool(p, a), Logic.imp_bool(p, b)) ==
     Logic.imp_bool(p, Bool.and(a, b)) : Bool}:
  match p:
    case False{}: {==}
    case True{}: {==}

def imp_and3_dist(+p: Bool, +c: Bool, +a: Bool, +b: Bool) ->
    {Bool.and(Logic.imp_bool(p, c), Bool.and(Logic.imp_bool(p, a), Logic.imp_bool(p, b))) ==
     Logic.imp_bool(p, Bool.and(c, Bool.and(a, b))) : Bool}:
  match p:
    case False{}: {==}
    case True{}: {==}

def signed_bin_next_bool(+p: Bool, +op: BinOp, +s: Bool,
    +at: Bool, +af: Bool, +bt: Bool, +bf: Bool) ->
    {signed_bin(op, s,
       Logic.imp_bool(p, at), Logic.imp_bool(p, af),
       Logic.imp_bool(p, bt), Logic.imp_bool(p, bf)) ==
     Logic.imp_bool(p, signed_bin(op, s, at, af, bt, bf)) : Bool}:
  match p:
    case True{}: {==}
    case False{}:
      match op s:
        case BAnd{} True{}: {==}
        case BAnd{} False{}: {==}
        case BOr{} True{}: {==}
        case BOr{} False{}: {==}
        case BImp{} True{}: {==}
        case BImp{} False{}: {==}
        case BIff{} True{}: {==}
        case BIff{} False{}: {==}
        case BXor{} True{}: {==}
        case BXor{} False{}: {==}

def signed_ite_next_bool(+p: Bool, +s: Bool,
    +ct: Bool, +cf: Bool, +at: Bool, +af: Bool, +bt: Bool, +bf: Bool) ->
    {signed_ite(s,
       Logic.imp_bool(p, ct), Logic.imp_bool(p, cf),
       Logic.imp_bool(p, at), Logic.imp_bool(p, af),
       Logic.imp_bool(p, bt), Logic.imp_bool(p, bf)) ==
     Logic.imp_bool(p, signed_ite(s, ct, cf, at, af, bt, bf)) : Bool}:
  match p s:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def bool_and_cong(+a1: Bool, +a2: Bool, +b1: Bool, +b2: Bool,
    ha: {a1 == a2 : Bool}, hb: {b1 == b2 : Bool}) ->
    {Bool.and(a1, b1) == Bool.and(a2, b2) : Bool}:
  %ha : {Bool.and(a1, b1) == Bool.and(_, b2) : Bool}
  %hb : {Bool.and(a1, b1) == Bool.and(a1, _) : Bool}
  {==}

def bool_or_comm(+a: Bool, +b: Bool) -> {Bool.or(a, b) == Bool.or(b, a) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def polarity_cover_bool(+b: Bool) -> {Bool.or(b, Bool.not(b)) == True{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def bin_cover_bool(+at: Bool, +af: Bool, +bt: Bool, +bf: Bool, +op: BinOp,
    ha: {Bool.or(at, af) == True{} : Bool}, hb: {Bool.or(bt, bf) == True{} : Bool}) ->
    {Bool.or(signed_bin(op, True{}, at, af, bt, bf),
       signed_bin(op, False{}, at, af, bt, bf)) == True{} : Bool}:
  match at af bt bf:
    case False{} False{} _ _:
      Logic.false_eq_true_absurd(ha,
        {Bool.or(signed_bin(op, True{}, False{}, False{}, bt, bf),
           signed_bin(op, False{}, False{}, False{}, bt, bf)) == True{} : Bool})
    case _ _ False{} False{}:
      Logic.false_eq_true_absurd(hb,
        {Bool.or(signed_bin(op, True{}, at, af, False{}, False{}),
           signed_bin(op, False{}, at, af, False{}, False{})) == True{} : Bool})
    case False{} True{} False{} True{}:
      match op:
        case BAnd{}: {==}
        case BOr{}: {==}
        case BImp{}: {==}
        case BIff{}: {==}
        case BXor{}: {==}
    case False{} True{} True{} False{}:
      match op:
        case BAnd{}: {==}
        case BOr{}: {==}
        case BImp{}: {==}
        case BIff{}: {==}
        case BXor{}: {==}
    case False{} True{} True{} True{}:
      match op:
        case BAnd{}: {==}
        case BOr{}: {==}
        case BImp{}: {==}
        case BIff{}: {==}
        case BXor{}: {==}
    case True{} False{} False{} True{}:
      match op:
        case BAnd{}: {==}
        case BOr{}: {==}
        case BImp{}: {==}
        case BIff{}: {==}
        case BXor{}: {==}
    case True{} False{} True{} False{}:
      match op:
        case BAnd{}: {==}
        case BOr{}: {==}
        case BImp{}: {==}
        case BIff{}: {==}
        case BXor{}: {==}
    case True{} False{} True{} True{}:
      match op:
        case BAnd{}: {==}
        case BOr{}: {==}
        case BImp{}: {==}
        case BIff{}: {==}
        case BXor{}: {==}
    case True{} True{} False{} True{}:
      match op:
        case BAnd{}: {==}
        case BOr{}: {==}
        case BImp{}: {==}
        case BIff{}: {==}
        case BXor{}: {==}
    case True{} True{} True{} False{}:
      match op:
        case BAnd{}: {==}
        case BOr{}: {==}
        case BImp{}: {==}
        case BIff{}: {==}
        case BXor{}: {==}
    case True{} True{} True{} True{}:
      match op:
        case BAnd{}: {==}
        case BOr{}: {==}
        case BImp{}: {==}
        case BIff{}: {==}
        case BXor{}: {==}

def ite_cover_bool(+ct: Bool, +cf: Bool, +at: Bool, +af: Bool, +bt: Bool, +bf: Bool,
    hc: {Bool.or(ct, cf) == True{} : Bool},
    ha: {Bool.or(at, af) == True{} : Bool},
    hb: {Bool.or(bt, bf) == True{} : Bool}) ->
    {Bool.or(signed_ite(True{}, ct, cf, at, af, bt, bf),
       signed_ite(False{}, ct, cf, at, af, bt, bf)) == True{} : Bool}:
  match ct cf:
    case False{} False{}:
      Logic.false_eq_true_absurd(hc,
        {Bool.or(signed_ite(True{}, False{}, False{}, at, af, bt, bf),
           signed_ite(False{}, False{}, False{}, at, af, bt, bf)) == True{} : Bool})
    case True{} True{}: {==}
    case True{} False{}:
      match at af:
        case False{} False{}:
          Logic.false_eq_true_absurd(ha,
            {Bool.or(signed_ite(True{}, True{}, False{}, False{}, False{}, bt, bf),
               signed_ite(False{}, True{}, False{}, False{}, False{}, bt, bf)) == True{} : Bool})
        case True{} _: {==}
        case False{} True{}: {==}
    case False{} True{}:
      match bt bf:
        case False{} False{}:
          Logic.false_eq_true_absurd(hb,
            {Bool.or(signed_ite(True{}, False{}, True{}, at, af, False{}, False{}),
               signed_ite(False{}, False{}, True{}, at, af, False{}, False{})) == True{} : Bool})
        case True{} _: {==}
        case False{} True{}: {==}

def qdom_all_cover(+qd: QuantDom, +t0: Bool, +f0: Bool, +t1: Bool, +f1: Bool,
    h0: {Bool.or(t0, f0) == True{} : Bool}, h1: {Bool.or(t1, f1) == True{} : Bool}) ->
    {Bool.or(qdom_all(qd, True{}, t0, f0, t1, f1),
       qdom_all(qd, False{}, t0, f0, t1, f1)) == True{} : Bool}:
  match qd:
    case Dom0{}: {==}
    case Dom1{_}: h0
    case Dom2{_, _}: bin_cover_bool(t0, f0, t1, f1, BAnd{}, h0, h1)

def qdom_some_cover(+qd: QuantDom, +t0: Bool, +f0: Bool, +t1: Bool, +f1: Bool,
    h0: {Bool.or(t0, f0) == True{} : Bool}, h1: {Bool.or(t1, f1) == True{} : Bool}) ->
    {Bool.or(qdom_some(qd, True{}, t0, f0, t1, f1),
       qdom_some(qd, False{}, t0, f0, t1, f1)) == True{} : Bool}:
  match qd:
    case Dom0{}: {==}
    case Dom1{_}: h0
    case Dom2{_, _}: bin_cover_bool(t0, f0, t1, f1, BOr{}, h0, h1)

def imp_cover_bool(+p: Bool, +at: Bool, +af: Bool, ha: {Bool.or(at, af) == True{} : Bool}) ->
    {Bool.or(Logic.imp_bool(p, at), Logic.imp_bool(p, af)) == True{} : Bool}:
  match p:
    case False{}: {==}
    case True{}: ha

def prev_cover_bool(+p: Bool, +at: Bool, +af: Bool, ha: {Bool.or(at, af) == True{} : Bool}) ->
    {Bool.or(Bool.and(p, at), Logic.imp_bool(p, af)) == True{} : Bool}:
  match p:
    case False{}: {==}
    case True{}: ha

def always_last_cover(+p3: Bool, +at3: Bool, +af3: Bool, +ta: Bool,
    h3: {Bool.or(at3, af3) == True{} : Bool}) ->
    {Bool.or(Logic.imp_bool(p3, at3),
       Logic.imp_bool(p3, Bool.or(af3, Bool.not(ta)))) == True{} : Bool}:
  match p3:
    case False{}: {==}
    case True{}:
      match at3 af3:
        case False{} False{}:
          Logic.false_eq_true_absurd(h3,
            {Bool.or(False{}, Bool.or(False{}, Bool.not(ta))) == True{} : Bool})
        case False{} True{}: {==}
        case True{} _: {==}

def always_step_cover(+p: Bool, +at: Bool, +af: Bool, +gt: Bool, +ef: Bool,
    ha: {Bool.or(at, af) == True{} : Bool},
    hr: {Bool.or(gt, ef) == True{} : Bool}) ->
    {Bool.or(Logic.imp_bool(p, Bool.and(at, gt)), Logic.imp_bool(p, Bool.or(af, ef))) == True{} : Bool}:
  match p:
    case False{}: {==}
    case True{}:
      match at af:
        case False{} False{}:
          Logic.false_eq_true_absurd(ha,
            {Bool.or(Bool.and(False{}, gt), Bool.or(False{}, ef)) == True{} : Bool})
        case False{} True{}: {==}
        case True{} True{}: Logic.or_right_true(gt, True{}, {==})
        case True{} False{}: hr

def always_from_cover(+ta: Bool,
    +p0: Bool, +at0: Bool, +af0: Bool,
    +p1: Bool, +at1: Bool, +af1: Bool,
    +p2: Bool, +at2: Bool, +af2: Bool,
    +p3: Bool, +at3: Bool, +af3: Bool,
    h0: {Bool.or(at0, af0) == True{} : Bool},
    h1: {Bool.or(at1, af1) == True{} : Bool},
    h2: {Bool.or(at2, af2) == True{} : Bool},
    h3: {Bool.or(at3, af3) == True{} : Bool}) ->
    {Bool.or(check_always_from(p0, at0, p1, at1, p2, at2, p3, at3),
       check_event_from(ta, p0, af0, p1, af1, p2, af2, p3, af3)) == True{} : Bool}:
  +hr3: {Bool.or(Logic.imp_bool(p3, at3),
           Logic.imp_bool(p3, Bool.or(af3, Bool.not(ta)))) == True{} : Bool} =
    always_last_cover(p3, at3, af3, ta, h3)
  +hr2: {Bool.or(
           Logic.imp_bool(p2, Bool.and(at2, Logic.imp_bool(p3, at3))),
           Logic.imp_bool(p2, Bool.or(af2, Logic.imp_bool(p3, Bool.or(af3, Bool.not(ta)))))) == True{} : Bool} =
    always_step_cover(p2, at2, af2,
      Logic.imp_bool(p3, at3),
      Logic.imp_bool(p3, Bool.or(af3, Bool.not(ta))),
      h2, hr3)
  +hr1: {Bool.or(
           Logic.imp_bool(p1, Bool.and(at1, Logic.imp_bool(p2, Bool.and(at2, Logic.imp_bool(p3, at3))))),
           Logic.imp_bool(p1, Bool.or(af1, Logic.imp_bool(p2, Bool.or(af2, Logic.imp_bool(p3, Bool.or(af3, Bool.not(ta)))))))) == True{} : Bool} =
    always_step_cover(p1, at1, af1,
      Logic.imp_bool(p2, Bool.and(at2, Logic.imp_bool(p3, at3))),
      Logic.imp_bool(p2, Bool.or(af2, Logic.imp_bool(p3, Bool.or(af3, Bool.not(ta))))),
      h1, hr2)
  always_step_cover(p0, at0, af0,
    Logic.imp_bool(p1, Bool.and(at1, Logic.imp_bool(p2, Bool.and(at2, Logic.imp_bool(p3, at3))))),
    Logic.imp_bool(p1, Bool.or(af1, Logic.imp_bool(p2, Bool.or(af2, Logic.imp_bool(p3, Bool.or(af3, Bool.not(ta))))))),
    h0, hr1)

# ---------------------------------------------------------------------------
# 4. Universal distribution & polarity theorems on `eval_def` / `eval_denote` / `eval_sat`
# ---------------------------------------------------------------------------

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-reference-atoms~1]
def bin_next_def_eq(+op: BinOp, +tr: Trace, +env: List<&2, Nat>, +t: Nat, +a: Form, +b: Form) ->
    {eval_def(FBin{op, FNext{a}, FNext{b}}, tr, env, t) ==
     eval_def(FNext{FBin{op, a, b}}, tr, env, t) : Bool}:
  imp_and_dist(parent_at(tr, 1n+t), eval_def(a, tr, env, 1n+t), eval_def(b, tr, env, 1n+t))

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
def bin_next_denote_eq(+op: BinOp, +tr: Trace, +env: List<&2, Nat>,
    +t: Nat, +s: Bool, +a: Form, +b: Form) ->
    {eval_denote(FBin{op, FNext{a}, FNext{b}}, tr, env, t, s) ==
     eval_denote(FNext{FBin{op, a, b}}, tr, env, t, s) : Bool}:
  signed_bin_next_bool(parent_at(tr, 1n+t), op, s,
    eval_denote(a, tr, env, 1n+t, True{}), eval_denote(a, tr, env, 1n+t, False{}),
    eval_denote(b, tr, env, 1n+t, True{}), eval_denote(b, tr, env, 1n+t, False{}))

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-reference-atoms~1]
def bin_next_sat_eq(+op: BinOp, +tr: Trace, +env: List<&2, Nat>,
    +t: Nat, +s: Bool, +a: Form, +b: Form) ->
    {eval_sat(FBin{op, FNext{a}, FNext{b}}, tr, env, t, s) ==
     eval_sat(FNext{FBin{op, a, b}}, tr, env, t, s) : Bool}:
  bool_and_cong(
    eval_def(FBin{op, FNext{a}, FNext{b}}, tr, env, t),
    eval_def(FNext{FBin{op, a, b}}, tr, env, t),
    eval_denote(FBin{op, FNext{a}, FNext{b}}, tr, env, t, s),
    eval_denote(FNext{FBin{op, a, b}}, tr, env, t, s),
    bin_next_def_eq(op, tr, env, t, a, b),
    bin_next_denote_eq(op, tr, env, t, s, a, b))

# [proof->req~behavioral-reference-atoms~1]
def ite_next_def_eq(+tr: Trace, +env: List<&2, Nat>, +t: Nat, +c: Form, +a: Form, +b: Form) ->
    {eval_def(FIte{FNext{c}, FNext{a}, FNext{b}}, tr, env, t) ==
     eval_def(FNext{FIte{c, a, b}}, tr, env, t) : Bool}:
  imp_and3_dist(parent_at(tr, 1n+t),
    eval_def(c, tr, env, 1n+t), eval_def(a, tr, env, 1n+t), eval_def(b, tr, env, 1n+t))

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
def ite_next_denote_eq(+tr: Trace, +env: List<&2, Nat>,
    +t: Nat, +s: Bool, +c: Form, +a: Form, +b: Form) ->
    {eval_denote(FIte{FNext{c}, FNext{a}, FNext{b}}, tr, env, t, s) ==
     eval_denote(FNext{FIte{c, a, b}}, tr, env, t, s) : Bool}:
  signed_ite_next_bool(parent_at(tr, 1n+t), s,
    eval_denote(c, tr, env, 1n+t, True{}), eval_denote(c, tr, env, 1n+t, False{}),
    eval_denote(a, tr, env, 1n+t, True{}), eval_denote(a, tr, env, 1n+t, False{}),
    eval_denote(b, tr, env, 1n+t, True{}), eval_denote(b, tr, env, 1n+t, False{}))

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-reference-atoms~1]
def ite_next_sat_eq(+tr: Trace, +env: List<&2, Nat>,
    +t: Nat, +s: Bool, +c: Form, +a: Form, +b: Form) ->
    {eval_sat(FIte{FNext{c}, FNext{a}, FNext{b}}, tr, env, t, s) ==
     eval_sat(FNext{FIte{c, a, b}}, tr, env, t, s) : Bool}:
  bool_and_cong(
    eval_def(FIte{FNext{c}, FNext{a}, FNext{b}}, tr, env, t),
    eval_def(FNext{FIte{c, a, b}}, tr, env, t),
    eval_denote(FIte{FNext{c}, FNext{a}, FNext{b}}, tr, env, t, s),
    eval_denote(FNext{FIte{c, a, b}}, tr, env, t, s),
    ite_next_def_eq(tr, env, t, c, a, b),
    ite_next_denote_eq(tr, env, t, s, c, a, b))

# [proof->req~behavioral-formula-denotation~1]
# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-reference-atoms~1]
def or_next_eq_not_imp_next(+tr: Trace, +env: List<&2, Nat>,
    +t: Nat, +s: Bool, +p: Form, +a: Form) ->
    {eval_sat(f_or(p, FNext{a}), tr, env, t, s) ==
     eval_sat(f_imp(FNot{p}, FNext{a}), tr, env, t, s) : Bool}:
  match s:
    case True{}: {==}
    case False{}: {==}

# [proof->req~behavioral-signed-normalization~1]
# [proof->req~behavioral-past-formulas~1]
def denote_polarity_cover(+f: Form, +tr: Trace, +env: List<&2, Nat>, +t: Nat) ->
    {Bool.or(eval_denote(f, tr, env, t, True{}),
       eval_denote(f, tr, env, t, False{})) == True{} : Bool}:
  match f:
    case FTruth{}: {==}
    case FAtomP{}: polarity_cover_bool(maybe_bool_val(step_p(step_at(tr, t))))
    case FAtomQ{}: polarity_cover_bool(maybe_bool_val(step_q(step_at(tr, t))))
    case FVarEq{target}: polarity_cover_bool(NatLib.nat_eq(env_head(env), target))
    case FNot{a}:
      Equal.trans(Bool,
        Bool.or(eval_denote(a, tr, env, t, False{}), eval_denote(a, tr, env, t, True{})),
        Bool.or(eval_denote(a, tr, env, t, True{}), eval_denote(a, tr, env, t, False{})),
        True{},
        bool_or_comm(eval_denote(a, tr, env, t, False{}), eval_denote(a, tr, env, t, True{})),
        denote_polarity_cover(a, tr, env, t))
    case FBin{op, a, b}:
      bin_cover_bool(
        eval_denote(a, tr, env, t, True{}), eval_denote(a, tr, env, t, False{}),
        eval_denote(b, tr, env, t, True{}), eval_denote(b, tr, env, t, False{}),
        op,
        denote_polarity_cover(a, tr, env, t),
        denote_polarity_cover(b, tr, env, t))
    case FIte{c, a, b}:
      ite_cover_bool(
        eval_denote(c, tr, env, t, True{}), eval_denote(c, tr, env, t, False{}),
        eval_denote(a, tr, env, t, True{}), eval_denote(a, tr, env, t, False{}),
        eval_denote(b, tr, env, t, True{}), eval_denote(b, tr, env, t, False{}),
        denote_polarity_cover(c, tr, env, t),
        denote_polarity_cover(a, tr, env, t),
        denote_polarity_cover(b, tr, env, t))
    case FNext{a}:
      imp_cover_bool(parent_at(tr, 1n+t),
        eval_denote(a, tr, env, 1n+t, True{}), eval_denote(a, tr, env, 1n+t, False{}),
        denote_polarity_cover(a, tr, env, 1n+t))
    case FAlways{a}:
      always_from_cover(trace_tail_alive(tr),
        parent_at(tr, t), eval_denote(a, tr, env, t, True{}), eval_denote(a, tr, env, t, False{}),
        parent_at(tr, 1n+t), eval_denote(a, tr, env, 1n+t, True{}), eval_denote(a, tr, env, 1n+t, False{}),
        parent_at(tr, 2n+t), eval_denote(a, tr, env, 2n+t, True{}), eval_denote(a, tr, env, 2n+t, False{}),
        parent_at(tr, 3n+t), eval_denote(a, tr, env, 3n+t, True{}), eval_denote(a, tr, env, 3n+t, False{}),
        denote_polarity_cover(a, tr, env, t),
        denote_polarity_cover(a, tr, env, 1n+t),
        denote_polarity_cover(a, tr, env, 2n+t),
        denote_polarity_cover(a, tr, env, 3n+t))
    case FEvent{a}:
      Equal.trans(Bool,
        Bool.or(
          check_event_from(trace_tail_alive(tr),
            parent_at(tr, t), eval_denote(a, tr, env, t, True{}),
            parent_at(tr, 1n+t), eval_denote(a, tr, env, 1n+t, True{}),
            parent_at(tr, 2n+t), eval_denote(a, tr, env, 2n+t, True{}),
            parent_at(tr, 3n+t), eval_denote(a, tr, env, 3n+t, True{})),
          check_always_from(
            parent_at(tr, t), eval_denote(a, tr, env, t, False{}),
            parent_at(tr, 1n+t), eval_denote(a, tr, env, 1n+t, False{}),
            parent_at(tr, 2n+t), eval_denote(a, tr, env, 2n+t, False{}),
            parent_at(tr, 3n+t), eval_denote(a, tr, env, 3n+t, False{}))),
        Bool.or(
          check_always_from(
            parent_at(tr, t), eval_denote(a, tr, env, t, False{}),
            parent_at(tr, 1n+t), eval_denote(a, tr, env, 1n+t, False{}),
            parent_at(tr, 2n+t), eval_denote(a, tr, env, 2n+t, False{}),
            parent_at(tr, 3n+t), eval_denote(a, tr, env, 3n+t, False{})),
          check_event_from(trace_tail_alive(tr),
            parent_at(tr, t), eval_denote(a, tr, env, t, True{}),
            parent_at(tr, 1n+t), eval_denote(a, tr, env, 1n+t, True{}),
            parent_at(tr, 2n+t), eval_denote(a, tr, env, 2n+t, True{}),
            parent_at(tr, 3n+t), eval_denote(a, tr, env, 3n+t, True{}))),
        True{},
        bool_or_comm(
          check_event_from(trace_tail_alive(tr),
            parent_at(tr, t), eval_denote(a, tr, env, t, True{}),
            parent_at(tr, 1n+t), eval_denote(a, tr, env, 1n+t, True{}),
            parent_at(tr, 2n+t), eval_denote(a, tr, env, 2n+t, True{}),
            parent_at(tr, 3n+t), eval_denote(a, tr, env, 3n+t, True{})),
          check_always_from(
            parent_at(tr, t), eval_denote(a, tr, env, t, False{}),
            parent_at(tr, 1n+t), eval_denote(a, tr, env, 1n+t, False{}),
            parent_at(tr, 2n+t), eval_denote(a, tr, env, 2n+t, False{}),
            parent_at(tr, 3n+t), eval_denote(a, tr, env, 3n+t, False{}))),
        always_from_cover(trace_tail_alive(tr),
          parent_at(tr, t), eval_denote(a, tr, env, t, False{}), eval_denote(a, tr, env, t, True{}),
          parent_at(tr, 1n+t), eval_denote(a, tr, env, 1n+t, False{}), eval_denote(a, tr, env, 1n+t, True{}),
          parent_at(tr, 2n+t), eval_denote(a, tr, env, 2n+t, False{}), eval_denote(a, tr, env, 2n+t, True{}),
          parent_at(tr, 3n+t), eval_denote(a, tr, env, 3n+t, False{}), eval_denote(a, tr, env, 3n+t, True{}),
          Equal.trans(Bool,
            Bool.or(eval_denote(a, tr, env, t, False{}), eval_denote(a, tr, env, t, True{})),
            Bool.or(eval_denote(a, tr, env, t, True{}), eval_denote(a, tr, env, t, False{})),
            True{},
            bool_or_comm(eval_denote(a, tr, env, t, False{}), eval_denote(a, tr, env, t, True{})),
            denote_polarity_cover(a, tr, env, t)),
          Equal.trans(Bool,
            Bool.or(eval_denote(a, tr, env, 1n+t, False{}), eval_denote(a, tr, env, 1n+t, True{})),
            Bool.or(eval_denote(a, tr, env, 1n+t, True{}), eval_denote(a, tr, env, 1n+t, False{})),
            True{},
            bool_or_comm(eval_denote(a, tr, env, 1n+t, False{}), eval_denote(a, tr, env, 1n+t, True{})),
            denote_polarity_cover(a, tr, env, 1n+t)),
          Equal.trans(Bool,
            Bool.or(eval_denote(a, tr, env, 2n+t, False{}), eval_denote(a, tr, env, 2n+t, True{})),
            Bool.or(eval_denote(a, tr, env, 2n+t, True{}), eval_denote(a, tr, env, 2n+t, False{})),
            True{},
            bool_or_comm(eval_denote(a, tr, env, 2n+t, False{}), eval_denote(a, tr, env, 2n+t, True{})),
            denote_polarity_cover(a, tr, env, 2n+t)),
          Equal.trans(Bool,
            Bool.or(eval_denote(a, tr, env, 3n+t, False{}), eval_denote(a, tr, env, 3n+t, True{})),
            Bool.or(eval_denote(a, tr, env, 3n+t, True{}), eval_denote(a, tr, env, 3n+t, False{})),
            True{},
            bool_or_comm(eval_denote(a, tr, env, 3n+t, False{}), eval_denote(a, tr, env, 3n+t, True{})),
            denote_polarity_cover(a, tr, env, 3n+t))))
    case FPrev{a}:
      match t:
        case 0n: {==}
        case 1n+tp:
          prev_cover_bool(parent_at(tr, tp),
            eval_denote(a, tr, env, tp, True{}), eval_denote(a, tr, env, tp, False{}),
            denote_polarity_cover(a, tr, env, tp))
    case FInitially{a}:
      imp_cover_bool(starts_at(tr, t),
        eval_denote(a, tr, env, t, True{}), eval_denote(a, tr, env, t, False{}),
        denote_polarity_cover(a, tr, env, t))
    case FLetDom{body}:
      denote_polarity_cover(body, tr, maybe_nat_val(step_let_val(step_at(tr, t))) <> env, t)
    case FAllDom{body}:
      +qd: QuantDom = step_quant_dom(step_at(tr, t))
      qdom_all_cover(qd,
        eval_denote(body, tr, qdom_x0(qd) <> env, t, True{}),
        eval_denote(body, tr, qdom_x0(qd) <> env, t, False{}),
        eval_denote(body, tr, qdom_x1(qd) <> env, t, True{}),
        eval_denote(body, tr, qdom_x1(qd) <> env, t, False{}),
        denote_polarity_cover(body, tr, qdom_x0(qd) <> env, t),
        denote_polarity_cover(body, tr, qdom_x1(qd) <> env, t))
    case FSomeDom{body}:
      +qd: QuantDom = step_quant_dom(step_at(tr, t))
      qdom_some_cover(qd,
        eval_denote(body, tr, qdom_x0(qd) <> env, t, True{}),
        eval_denote(body, tr, qdom_x0(qd) <> env, t, False{}),
        eval_denote(body, tr, qdom_x1(qd) <> env, t, True{}),
        eval_denote(body, tr, qdom_x1(qd) <> env, t, False{}),
        denote_polarity_cover(body, tr, qdom_x0(qd) <> env, t),
        denote_polarity_cover(body, tr, qdom_x1(qd) <> env, t))
