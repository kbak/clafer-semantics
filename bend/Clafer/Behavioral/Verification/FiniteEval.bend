import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Nat.bend as NatLib
import ../../../Common/Fin.bend as FinLib
import ../../Core/MCS.bend as MCS
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Past.bend as Past
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula
import ./Lasso.bend as Lasso
import ./Machine.bend as Machine

# Finite-universe quantifier evaluation, pure-Data CoreFormula -> MSpec compiler
# (supporting unbounded-time past, future, quantifiers, and letSet captures),
# attached-constraint checking, and guarded candidate check_at/check_raw API.
# Canonical Lean references:
#   Clafer/Behavioral/{FiniteSets,FiniteEvaluation,Verification}.lean
# (Juodisius et al. §5, pinned errata T1/T3/T6/T7/T10/T12).

# ---------------------------------------------------------------------------
# Basic helpers, verdict enum, and CoreObs alias
# ---------------------------------------------------------------------------

def bin_congr(-A: Data, -B: Data, -C: Data, +a1: A, +a2: A, +b1: B, +b2: B,
    ea: {a1 == a2 : A}, eb: {b1 == b2 : B}, f: A -> B -> C) -> {f(a1, b1) == f(a2, b2) : C}:
  Equal.trans(C, f(a1, b1), f(a2, b1), f(a2, b2),
    Equal.cong(A, C, x => f(x, b1), a1, a2, ea),
    Equal.cong(B, C, y => f(a2, y), b1, b2, eb))

def bool_or_false_r(+b: Bool) -> {Bool.or(b, False{}) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def bool_not_not(+b: Bool) -> {Bool.not(Bool.not(b)) == b : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def bool_not_or(+a: Bool, +b: Bool) ->
    {Bool.not(Bool.or(a, b)) == Bool.and(Bool.not(a), Bool.not(b)) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

# [impl->req~behavioral-finite-checker~1]
type CheckVerdict is Data:
  VMalformed{}
  VUnsupported{}
  VViolated{}
  VSatisfied{}

# [impl->req~behavioral-finite-checker~1]
def check_verdict_eq(+a: CheckVerdict, +b: CheckVerdict) -> Bool:
  match a b:
    case VMalformed{} VMalformed{}: True{}
    case VUnsupported{} VUnsupported{}: True{}
    case VViolated{} VViolated{}: True{}
    case VSatisfied{} VSatisfied{}: True{}
    case _ _: False{}

# Direct alias for Formula.ObsCtx<nc, nu, last>.
# [impl->req~behavioral-finite-checker~1]
def CoreObs(nc: Nat, nu: Nat, last: Nat) -> Data:
  Formula.ObsCtx<nc, nu, last>

def list_len(-A: Data, +xs: List<&2, A>) -> Nat:
  match xs:
    case Nil{}: 0n
    case _ <> t: 1n+list_len(A, t)

def list_append(-A: Data, +xs: List<&2, A>, +ys: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}: ys
    case h <> t: h <> list_append(A, t, ys)

def list_append_nil_r(-A: Data, +xs: List<&2, A>) -> {list_append(A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case h <> t:
      Equal.cong(List<&2, A>, List<&2, A>, r => h <> r,
        list_append(A, t, Nil{}), t, list_append_nil_r(A, t))

def list_append_assoc(-A: Data, +xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
    {list_append(A, list_append(A, xs, ys), zs) == list_append(A, xs, list_append(A, ys, zs)) :
     List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case h <> t:
      Equal.cong(List<&2, A>, List<&2, A>, r => h <> r,
        list_append(A, list_append(A, t, ys), zs),
        list_append(A, t, list_append(A, ys, zs)),
        list_append_assoc(A, t, ys, zs))

def len_list_append(-A: Data, +xs: List<&2, A>, +ys: List<&2, A>) ->
    {list_len(A, list_append(A, xs, ys)) == Nat.add(list_len(A, xs), list_len(A, ys)) : Nat}:
  match xs:
    case Nil{}: {==}
    case _ <> t:
      Equal.cong(Nat, Nat, n => 1n+n,
        list_len(A, list_append(A, t, ys)),
        Nat.add(list_len(A, t), list_len(A, ys)),
        len_list_append(A, t, ys))

def vec_to_list(-A: Data, +k: Nat, +xs: FinLib.Vec(A, k)) -> List<&2, A>:
  match k:
    case 0n: Nil{}
    case 1n+kp:
      match xs:
        case FinLib.Cell{h, t}: h <> vec_to_list(A, kp, t)

def len_vec_to_list(-A: Data, +k: Nat, +xs: FinLib.Vec(A, k)) ->
    {list_len(A, vec_to_list(A, k, xs)) == k : Nat}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match xs:
        case FinLib.Cell{_, t}:
          Equal.cong(Nat, Nat, n => 1n+n, list_len(A, vec_to_list(A, kp, t)), kp,
            len_vec_to_list(A, kp, t))

def get_indices(+n: Nat, +i: FinLib.At(n)) ->
    {FinLib.get(FinLib.At(n), n, FinLib.indices(n), i) == i : FinLib.At(n)}:
  match n:
    case 0n:
      Empty.absurd({FinLib.get(FinLib.At(0n), 0n, FinLib.indices(0n), i) == i : FinLib.At(0n)}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{ip}:
          Equal.trans(FinLib.At(1n+p),
            FinLib.get(FinLib.At(1n+p), p, FinLib.vec_map_next(p, p, FinLib.indices(p)), ip),
            FinLib.NextIndex{FinLib.get(FinLib.At(p), p, FinLib.indices(p), ip)},
            FinLib.NextIndex{ip},
            FinLib.get_vec_map_next(p, p, FinLib.indices(p), ip),
            Equal.cong(FinLib.At(p), FinLib.At(1n+p), x => FinLib.NextIndex{x},
              FinLib.get(FinLib.At(p), p, FinLib.indices(p), ip), ip, get_indices(p, ip)))

# ---------------------------------------------------------------------------
# Section 1: Finite quantifier evaluator & Law 15 (quant_finite_agrees)
# ---------------------------------------------------------------------------

# [impl->req~behavioral-finite-checker~1]
def quant_finite(+nu: Nat, +q: Formula.QuantKind,
    +dom: FinLib.Vec(Bool, nu), +pred: FinLib.Vec(Bool, nu)) -> Bool:
  Formula.quant_eval_mask(nu, q, dom, pred)

# Constructive witness that some u : At(nu) satisfies dom[u] == True and pred[u] == b.
# [impl->req~behavioral-finite-checker~1]
type MemberWitness<-nu: Nat, -dom: FinLib.Vec(Bool, nu),
    -pred: FinLib.Vec(Bool, nu), -b: Bool> is Data:
  MemWit{
    +u: FinLib.At(nu),
    +hdom: {FinLib.get(Bool, nu, dom, u) == True{} : Bool},
    +hpred: {FinLib.get(Bool, nu, pred, u) == b : Bool}
  }

def lift_member_witness(-p: Nat, -hd: Bool, -td: FinLib.Vec(Bool, p),
    -hp: Bool, -tp: FinLib.Vec(Bool, p), -b: Bool,
    +w: MemberWitness<p, td, tp, b>) ->
    MemberWitness<1n+p, FinLib.Cell{hd, td}, FinLib.Cell{hp, tp}, b>:
  match w:
    case MemWit{u, hdom, hpred}: MemWit{FinLib.NextIndex{u}, hdom, hpred}

# [proof->req~behavioral-finite-checker~1]
def quant_all_at(+nu: Nat, +dom: FinLib.Vec(Bool, nu), +pred: FinLib.Vec(Bool, nu),
    +u: FinLib.At(nu),
    +hall: {quant_finite(nu, Formula.QAll{}, dom, pred) == True{} : Bool},
    +hdom: {FinLib.get(Bool, nu, dom, u) == True{} : Bool}) ->
    {FinLib.get(Bool, nu, pred, u) == True{} : Bool}:
  match nu:
    case 0n:
      Empty.absurd({FinLib.get(Bool, 0n, pred, u) == True{} : Bool}, u)
    case 1n+p:
      match dom pred:
        case FinLib.Cell{hd, td} FinLib.Cell{hp, tp}:
          match u:
            case FinLib.ZeroIndex{}:
              Logic.imp_sound(hd, hp,
                Logic.and_left(Logic.imp_bool(hd, hp),
                  FinLib.vec_all_true(p, Lifetime.vec_imp(p, td, tp)), hall), hdom)
            case FinLib.NextIndex{up}:
              quant_all_at(p, td, tp, up,
                Logic.and_right(Logic.imp_bool(hd, hp),
                  FinLib.vec_all_true(p, Lifetime.vec_imp(p, td, tp)), hall), hdom)

# [proof->req~behavioral-finite-checker~1]
def quant_all_false_to_wit(+nu: Nat, +dom: FinLib.Vec(Bool, nu), +pred: FinLib.Vec(Bool, nu),
    +hf: {quant_finite(nu, Formula.QAll{}, dom, pred) == False{} : Bool}) ->
    MemberWitness<nu, dom, pred, False{}>:
  match nu:
    case 0n:
      match dom pred:
        case FinLib.VNil{} FinLib.VNil{}:
          Logic.false_eq_true_absurd(Equal.sym(Bool, True{}, False{}, hf),
            MemberWitness<0n, FinLib.VNil{}, FinLib.VNil{}, False{}>)
    case 1n+p:
      match dom pred:
        case FinLib.Cell{True{}, td} FinLib.Cell{False{}, tp}:
          MemWit{FinLib.ZeroIndex{}, {==}, {==}}
        case FinLib.Cell{False{}, td} FinLib.Cell{hp, tp}:
          lift_member_witness(p, False{}, td, hp, tp, False{},
            quant_all_false_to_wit(p, td, tp, hf))
        case FinLib.Cell{True{}, td} FinLib.Cell{True{}, tp}:
          lift_member_witness(p, True{}, td, True{}, tp, False{},
            quant_all_false_to_wit(p, td, tp, hf))

# [proof->req~behavioral-finite-checker~1]
def quant_some_to_wit(+nu: Nat, +dom: FinLib.Vec(Bool, nu), +pred: FinLib.Vec(Bool, nu),
    +hs: {quant_finite(nu, Formula.QSome{}, dom, pred) == True{} : Bool}) ->
    MemberWitness<nu, dom, pred, True{}>:
  match nu:
    case 0n:
      match dom pred:
        case FinLib.VNil{} FinLib.VNil{}:
          Logic.false_eq_true_absurd(hs, MemberWitness<0n, FinLib.VNil{}, FinLib.VNil{}, True{}>)
    case 1n+p:
      match dom pred:
        case FinLib.Cell{True{}, td} FinLib.Cell{True{}, tp}:
          MemWit{FinLib.ZeroIndex{}, {==}, {==}}
        case FinLib.Cell{False{}, td} FinLib.Cell{hp, tp}:
          lift_member_witness(p, False{}, td, hp, tp, True{},
            quant_some_to_wit(p, td, tp, hs))
        case FinLib.Cell{True{}, td} FinLib.Cell{False{}, tp}:
          lift_member_witness(p, True{}, td, False{}, tp, True{},
            quant_some_to_wit(p, td, tp, hs))

# [proof->req~behavioral-finite-checker~1]
def quant_some_of_wit(+nu: Nat, +dom: FinLib.Vec(Bool, nu), +pred: FinLib.Vec(Bool, nu),
    +w: MemberWitness<nu, dom, pred, True{}>) ->
    {quant_finite(nu, Formula.QSome{}, dom, pred) == True{} : Bool}:
  match nu:
    case 0n:
      match w:
        case MemWit{u, _, _}:
          Empty.absurd({quant_finite(0n, Formula.QSome{}, dom, pred) == True{} : Bool}, u)
    case 1n+p:
      match dom pred w:
        case FinLib.Cell{hd, td} FinLib.Cell{hp, tp} MemWit{u, hdom, hpred}:
          match u:
            case FinLib.ZeroIndex{}:
              Equal.cong(Bool, Bool,
                x => Bool.or(x, FinLib.vec_any_true(p, Lifetime.vec_and(p, td, tp))),
                Bool.and(hd, hp), True{}, Logic.and_join(hd, hp, hdom, hpred))
            case FinLib.NextIndex{up}:
              Logic.or_right_true(Bool.and(hd, hp),
                FinLib.vec_any_true(p, Lifetime.vec_and(p, td, tp)),
                quant_some_of_wit(p, td, tp, MemWit{up, hdom, hpred}))

def imp_eq_not_and_not(+hd: Bool, +hp: Bool) ->
    {Logic.imp_bool(hd, hp) == Bool.not(Bool.and(hd, Bool.not(hp))) : Bool}:
  match hd hp:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def quant_all_eq_not_some_not(+nu: Nat, +dom: FinLib.Vec(Bool, nu), +pred: FinLib.Vec(Bool, nu)) ->
    {quant_finite(nu, Formula.QAll{}, dom, pred) ==
     Bool.not(quant_finite(nu, Formula.QSome{}, dom, Lifetime.vec_not(nu, pred))) : Bool}:
  match nu:
    case 0n:
      match dom pred:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+p:
      match dom pred:
        case FinLib.Cell{hd, td} FinLib.Cell{hp, tp}:
          +hstep = imp_eq_not_and_not(hd, hp)
          +ih = quant_all_eq_not_some_not(p, td, tp)
          +rest = FinLib.vec_any_true(p, Lifetime.vec_and(p, td, Lifetime.vec_not(p, tp)))
          Equal.trans(Bool,
            Bool.and(Logic.imp_bool(hd, hp), FinLib.vec_all_true(p, Lifetime.vec_imp(p, td, tp))),
            Bool.and(Bool.not(Bool.and(hd, Bool.not(hp))), Bool.not(rest)),
            Bool.not(Bool.or(Bool.and(hd, Bool.not(hp)), rest)),
            Lifetime.bool_and_congr(
              Logic.imp_bool(hd, hp), Bool.not(Bool.and(hd, Bool.not(hp))),
              FinLib.vec_all_true(p, Lifetime.vec_imp(p, td, tp)), Bool.not(rest), hstep, ih),
            Equal.sym(Bool,
              Bool.not(Bool.or(Bool.and(hd, Bool.not(hp)), rest)),
              Bool.and(Bool.not(Bool.and(hd, Bool.not(hp))), Bool.not(rest)),
              bool_not_or(Bool.and(hd, Bool.not(hp)), rest)))

def nat_eq_zero_eq_le_zero(+n: Nat) -> {NatLib.nat_eq(n, 0n) == NatLib.is_le(n, 0n) : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def and_le0_le1(+n: Nat) ->
    {Bool.and(NatLib.is_le(n, 0n), NatLib.is_le(n, 1n)) == NatLib.is_le(n, 0n) : Bool}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def not_vec_any_eq_count_zero(+k: Nat, +xs: FinLib.Vec(Bool, k)) ->
    {Bool.not(FinLib.vec_any_true(k, xs)) == NatLib.is_le(FinLib.count_true(k, xs), 0n) : Bool}:
  match k:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+kp:
      match xs:
        case FinLib.Cell{True{}, _}: {==}
        case FinLib.Cell{False{}, t}: not_vec_any_eq_count_zero(kp, t)

def count_eq_one_iff_any_and_le_one(+k: Nat, +xs: FinLib.Vec(Bool, k)) ->
    {NatLib.nat_eq(FinLib.count_true(k, xs), 1n) ==
     Bool.and(FinLib.vec_any_true(k, xs), NatLib.is_le(FinLib.count_true(k, xs), 1n)) : Bool}:
  match k:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+kp:
      match xs:
        case FinLib.Cell{True{}, t}: nat_eq_zero_eq_le_zero(FinLib.count_true(kp, t))
        case FinLib.Cell{False{}, t}: count_eq_one_iff_any_and_le_one(kp, t)

def quant_one_eq_some_and_lone(+nu: Nat, +dom: FinLib.Vec(Bool, nu), +pred: FinLib.Vec(Bool, nu)) ->
    {quant_finite(nu, Formula.QOne{}, dom, pred) ==
     Bool.and(quant_finite(nu, Formula.QSome{}, dom, pred),
       quant_finite(nu, Formula.QLone{}, dom, pred)) : Bool}:
  count_eq_one_iff_any_and_le_one(nu, Lifetime.vec_and(nu, dom, pred))

def quant_empty_all(+nu: Nat, +pred: FinLib.Vec(Bool, nu)) ->
    {quant_finite(nu, Formula.QAll{}, Lifetime.vec_const(nu, False{}), pred) == True{} : Bool}:
  match nu:
    case 0n:
      match pred:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match pred:
        case FinLib.Cell{_, tp}: quant_empty_all(p, tp)

def quant_empty_some(+nu: Nat, +pred: FinLib.Vec(Bool, nu)) ->
    {quant_finite(nu, Formula.QSome{}, Lifetime.vec_const(nu, False{}), pred) == False{} : Bool}:
  match nu:
    case 0n:
      match pred:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match pred:
        case FinLib.Cell{_, tp}: quant_empty_some(p, tp)

# Law 15: quant_finite agrees with all 5 finite quantifier laws + empty-domain semantics.
# [proof->req~behavioral-finite-checker~1]
def quant_finite_agrees(+nu: Nat, +dom: FinLib.Vec(Bool, nu), +pred: FinLib.Vec(Bool, nu)) ->
    Logic.And(
      {quant_finite(nu, Formula.QAll{}, dom, pred) ==
       Bool.not(quant_finite(nu, Formula.QSome{}, dom, Lifetime.vec_not(nu, pred))) : Bool},
      Logic.And(
        {quant_finite(nu, Formula.QNo{}, dom, pred) ==
         Bool.not(quant_finite(nu, Formula.QSome{}, dom, pred)) : Bool},
        Logic.And(
          {quant_finite(nu, Formula.QOne{}, dom, pred) ==
           Bool.and(quant_finite(nu, Formula.QSome{}, dom, pred),
             quant_finite(nu, Formula.QLone{}, dom, pred)) : Bool},
          Logic.And(
            {quant_finite(nu, Formula.QOne{}, dom, pred) ==
             NatLib.nat_eq(FinLib.count_true(nu, Lifetime.vec_and(nu, dom, pred)), 1n) : Bool},
            Logic.And(
              {quant_finite(nu, Formula.QLone{}, dom, pred) ==
               NatLib.is_le(FinLib.count_true(nu, Lifetime.vec_and(nu, dom, pred)), 1n) : Bool},
              Logic.And(
                {quant_finite(nu, Formula.QAll{}, Lifetime.vec_const(nu, False{}), pred) == True{} : Bool},
                {quant_finite(nu, Formula.QSome{}, Lifetime.vec_const(nu, False{}), pred) == False{} : Bool})))))):
  (quant_all_eq_not_some_not(nu, dom, pred),
    ({==},
      (quant_one_eq_some_and_lone(nu, dom, pred),
        ({==},
          ({==},
            (quant_empty_all(nu, pred), quant_empty_some(nu, pred)))))))

# ---------------------------------------------------------------------------
# Section 2: Pure-Data CoreFormula -> Machine.MSpec<last> compiler
# ---------------------------------------------------------------------------

type MUnaryOp is Data:
  U_Not{}
  U_Next{}
  U_Prev{}

type MBinOp is Data:
  B_And{}
  B_Or{}
  B_Since{}
  B_Until{}
  B_WeakUntil{}

def apply_munary(-last: Nat, +op: MUnaryOp, +m: Machine.MSpec<last>) -> Machine.MSpec<last>:
  match op:
    case U_Not{}: Machine.MNot{m}
    case U_Next{}: Machine.MNext{m}
    case U_Prev{}: Machine.MPrev{m}

def apply_mbin(-last: Nat, +op: MBinOp,
    +a: Machine.MSpec<last>, +b: Machine.MSpec<last>) -> Machine.MSpec<last>:
  match op:
    case B_And{}: Machine.MAnd{a, b}
    case B_Or{}: Machine.MOr{a, b}
    case B_Since{}: Machine.MSince{a, b}
    case B_Until{}: Machine.MUntil{a, b}
    case B_WeakUntil{}: Machine.MOr{Machine.MUntil{a, b}, Machine.MAlways{a}}

def map_msig_atom_list(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +a: Formula.AtomRef,
    +envs: List<&2, Environment.ListEnv<nu>>) -> List<&2, Machine.MSpec<last>>:
  match envs:
    case Nil{}: Nil{}
    case e <> es:
      Machine.MSig{Formula.eval_atom_sig(nc, nu, last, ctx, e, a)} <>
        map_msig_atom_list(nc, nu, last, ctx, a, es)

def map_const_true_list(-last: Nat, -A: Data, +xs: List<&2, A>) -> List<&2, Machine.MSpec<last>>:
  match xs:
    case Nil{}: Nil{}
    case _ <> t: Machine.MConst{True{}} <> map_const_true_list(last, A, t)

def map_munary_list(-last: Nat, +op: MUnaryOp,
    +xs: List<&2, Machine.MSpec<last>>) -> List<&2, Machine.MSpec<last>>:
  match xs:
    case Nil{}: Nil{}
    case h <> t: apply_munary(last, op, h) <> map_munary_list(last, op, t)

def zip_mbin_list(-last: Nat, +op: MBinOp,
    +xs: List<&2, Machine.MSpec<last>>,
    +ys: List<&2, Machine.MSpec<last>>) -> List<&2, Machine.MSpec<last>>:
  match xs ys:
    case Nil{} _: Nil{}
    case _ <> _ Nil{}: Nil{}
    case hx <> tx hy <> ty: apply_mbin(last, op, hx, hy) <> zip_mbin_list(last, op, tx, ty)

def take_vec_mspec(-last: Nat, +k: Nat, +xs: List<&2, Machine.MSpec<last>>) ->
    FinLib.Vec(Machine.MSpec<last>, k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+kp:
      match xs:
        case Nil{}: FinLib.Cell{Machine.MConst{True{}}, take_vec_mspec(last, kp, Nil{})}
        case h <> t: FinLib.Cell{h, take_vec_mspec(last, kp, t)}

def drop_list_mspec(-last: Nat, +k: Nat, +xs: List<&2, Machine.MSpec<last>>) ->
    List<&2, Machine.MSpec<last>>:
  match k:
    case 0n: xs
    case 1n+kp:
      match xs:
        case Nil{}: Nil{}
        case _ <> t: drop_list_mspec(last, kp, t)

# Transpose slot-major domain vector (1n+last -> nu -> Bool) to object-major (nu -> Sig(last)).
def extract_dom_col(+nu: Nat, +m: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), m), +u: FinLib.At(nu)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+mp:
      match dms:
        case FinLib.Cell{h, t}:
          FinLib.Cell{FinLib.get(Bool, nu, h, u), extract_dom_col(nu, mp, t, u)}

def transpose_dom_go(+nu: Nat, +last: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +k: Nat, +us: FinLib.Vec(FinLib.At(nu), k)) -> FinLib.Vec(Lifetime.Sig(last), k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+kp:
      match us:
        case FinLib.Cell{u, tl}:
          FinLib.Cell{extract_dom_col(nu, 1n+last, dms, u),
            transpose_dom_go(nu, last, dms, kp, tl)}

def transpose_dom(+nu: Nat, +last: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)) -> FinLib.Vec(Lifetime.Sig(last), nu):
  transpose_dom_go(nu, last, dms, nu, FinLib.indices(nu))

# Finite Boolean machine combinators for all 5 quantifiers (pure Data, zero closures).
def quant_all_machine(+last: Nat, +k: Nat,
    +ds: FinLib.Vec(Lifetime.Sig(last), k),
    +bs: FinLib.Vec(Machine.MSpec<last>, k)) -> Machine.MSpec<last>:
  match k:
    case 0n: Machine.MConst{True{}}
    case 1n+kp:
      match ds bs:
        case FinLib.Cell{hd, td} FinLib.Cell{hb, tb}:
          Machine.MAnd{
            Machine.MOr{Machine.MNot{Machine.MSig{hd}}, hb},
            quant_all_machine(last, kp, td, tb)}

def quant_some_machine(+last: Nat, +k: Nat,
    +ds: FinLib.Vec(Lifetime.Sig(last), k),
    +bs: FinLib.Vec(Machine.MSpec<last>, k)) -> Machine.MSpec<last>:
  match k:
    case 0n: Machine.MConst{False{}}
    case 1n+kp:
      match ds bs:
        case FinLib.Cell{hd, td} FinLib.Cell{hb, tb}:
          Machine.MOr{
            Machine.MAnd{Machine.MSig{hd}, hb},
            quant_some_machine(last, kp, td, tb)}

def quant_lone_machine(+last: Nat, +k: Nat,
    +ds: FinLib.Vec(Lifetime.Sig(last), k),
    +bs: FinLib.Vec(Machine.MSpec<last>, k)) -> Machine.MSpec<last>:
  match k:
    case 0n: Machine.MConst{True{}}
    case 1n+kp:
      match ds bs:
        case FinLib.Cell{hd, td} FinLib.Cell{hb, tb}:
          Machine.MAnd{
            Machine.MOr{
              Machine.MNot{Machine.MAnd{Machine.MSig{hd}, hb}},
              Machine.MNot{quant_some_machine(last, kp, td, tb)}},
            quant_lone_machine(last, kp, td, tb)}

def quant_machine(+nu: Nat, +last: Nat, +q: Formula.QuantKind,
    +ds: FinLib.Vec(Lifetime.Sig(last), nu),
    +bs: FinLib.Vec(Machine.MSpec<last>, nu)) -> Machine.MSpec<last>:
  match q:
    case Formula.QAll{}: quant_all_machine(last, nu, ds, bs)
    case Formula.QSome{}: quant_some_machine(last, nu, ds, bs)
    case Formula.QNo{}: Machine.MNot{quant_some_machine(last, nu, ds, bs)}
    case Formula.QOne{}:
      Machine.MAnd{quant_some_machine(last, nu, ds, bs), quant_lone_machine(last, nu, ds, bs)}
    case Formula.QLone{}: quant_lone_machine(last, nu, ds, bs)

def flat_quant_list(+nu: Nat, +envs: List<&2, Environment.ListEnv<nu>>) ->
    List<&2, Environment.ListEnv<nu>>:
  match envs:
    case Nil{}: Nil{}
    case e <> es:
      list_append(Environment.ListEnv<nu>,
        vec_to_list(Environment.ListEnv<nu>, nu,
          Formula.quant_envs_one(nu, e, nu, FinLib.indices(nu))),
        flat_quant_list(nu, es))

def unflat_quant_list(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +q: Formula.QuantKind, +dom: Formula.DomRef,
    +envs: List<&2, Environment.ListEnv<nu>>,
    +ms: List<&2, Machine.MSpec<last>>) -> List<&2, Machine.MSpec<last>>:
  match envs:
    case Nil{}: Nil{}
    case e <> es:
      +ds = transpose_dom(nu, last, Formula.eval_dom_sig(nc, nu, last, ctx, e, dom))
      quant_machine(nu, last, q, ds, take_vec_mspec(last, nu, ms)) <>
        unflat_quant_list(nc, nu, last, ctx, q, dom, es, drop_list_mspec(last, nu, ms))

# Slot-dispatched lockstep machine for CLetSet captures (supports arbitrary nested past/future).
def dispatch_let_go(+last: Nat, +k: Nat,
    +idxs: FinLib.Vec(FinLib.At(1n+last), k),
    +ms: FinLib.Vec(Machine.MSpec<last>, k)) -> Machine.MSpec<last>:
  match k:
    case 0n: Machine.MConst{False{}}
    case 1n+kp:
      match idxs ms:
        case FinLib.Cell{s, ts} FinLib.Cell{hm, tm}:
          Machine.MOr{
            Machine.MAnd{Machine.MSig{Environment.singleton_mask(1n+last, s)}, hm},
            dispatch_let_go(last, kp, ts, tm)}

def dispatch_let(+last: Nat, +ms: FinLib.Vec(Machine.MSpec<last>, 1n+last)) -> Machine.MSpec<last>:
  dispatch_let_go(last, 1n+last, FinLib.indices(1n+last), ms)

def flat_let_list(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +dom: Formula.DomRef,
    +envs: List<&2, Environment.ListEnv<nu>>) -> List<&2, Environment.ListEnv<nu>>:
  match envs:
    case Nil{}: Nil{}
    case e <> es:
      list_append(Environment.ListEnv<nu>,
        vec_to_list(Environment.ListEnv<nu>, 1n+last,
          Formula.let_envs_one(nu, e, 1n+last, Formula.eval_dom_sig(nc, nu, last, ctx, e, dom))),
        flat_let_list(nc, nu, last, ctx, dom, es))

def unflat_let_list(+nu: Nat, +last: Nat,
    +envs: List<&2, Environment.ListEnv<nu>>,
    +ms: List<&2, Machine.MSpec<last>>) -> List<&2, Machine.MSpec<last>>:
  match envs:
    case Nil{}: Nil{}
    case _ <> es:
      dispatch_let(last, take_vec_mspec(last, 1n+last, ms)) <>
        unflat_let_list(nu, last, es, drop_list_mspec(last, 1n+last, ms))

# Batch pure-Data CoreFormula -> Machine.MSpec<last> compiler (structurally recursive on c).
# [impl->req~behavioral-finite-checker~1]
# [impl->req~behavioral-past-verification~1]
def compile_core_list(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>,
    +c: Formula.CoreFormula,
    +envs: List<&2, Environment.ListEnv<nu>>) -> List<&2, Machine.MSpec<last>>:
  match c:
    case Formula.CAtom{a}: map_msig_atom_list(nc, nu, last, ctx, a, envs)
    case Formula.CTruth{}: map_const_true_list(last, Environment.ListEnv<nu>, envs)
    case Formula.CNot{p}:
      map_munary_list(last, U_Not{}, compile_core_list(nc, nu, last, ctx, p, envs))
    case Formula.CAnd{p, q}:
      zip_mbin_list(last, B_And{},
        compile_core_list(nc, nu, last, ctx, p, envs),
        compile_core_list(nc, nu, last, ctx, q, envs))
    case Formula.COr{p, q}:
      zip_mbin_list(last, B_Or{},
        compile_core_list(nc, nu, last, ctx, p, envs),
        compile_core_list(nc, nu, last, ctx, q, envs))
    case Formula.CNext{p}:
      map_munary_list(last, U_Next{}, compile_core_list(nc, nu, last, ctx, p, envs))
    case Formula.CUntil{p, q}:
      zip_mbin_list(last, B_Until{},
        compile_core_list(nc, nu, last, ctx, p, envs),
        compile_core_list(nc, nu, last, ctx, q, envs))
    case Formula.CWeakUntil{p, q}:
      zip_mbin_list(last, B_WeakUntil{},
        compile_core_list(nc, nu, last, ctx, p, envs),
        compile_core_list(nc, nu, last, ctx, q, envs))
    case Formula.CPrevious{p}:
      map_munary_list(last, U_Prev{}, compile_core_list(nc, nu, last, ctx, p, envs))
    case Formula.CSince{p, q}:
      zip_mbin_list(last, B_Since{},
        compile_core_list(nc, nu, last, ctx, p, envs),
        compile_core_list(nc, nu, last, ctx, q, envs))
    case Formula.CQuant{q, dom, body}:
      unflat_quant_list(nc, nu, last, ctx, q, dom, envs,
        compile_core_list(nc, nu, last, ctx, body, flat_quant_list(nu, envs)))
    case Formula.CLetSet{dom, body}:
      unflat_let_list(nu, last, envs,
        compile_core_list(nc, nu, last, ctx, body, flat_let_list(nc, nu, last, ctx, dom, envs)))

def head_mspec(-last: Nat, +xs: List<&2, Machine.MSpec<last>>) -> Machine.MSpec<last>:
  match xs:
    case Nil{}: Machine.MConst{True{}}
    case h <> _: h

# Single-environment CoreFormula -> Machine.MSpec<last> compiler.
# [impl->req~behavioral-finite-checker~1]
# [impl->req~behavioral-past-verification~1]
def compile_core_machine(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>,
    +c: Formula.CoreFormula) -> Machine.MSpec<last>:
  head_mspec(last, compile_core_list(nc, nu, last, ctx, c, env <> Nil{}))

# Unbounded-time machine evaluation of any CoreFormula at natural time t.
# [impl->req~behavioral-finite-checker~1]
# [impl->req~behavioral-past-verification~1]
# [impl->req~behavioral-past-formulas~1]
def eval_core_machine(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>,
    +c: Formula.CoreFormula, +t: Nat) -> Bool:
  +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
  Machine.mrun(last, lp, compile_core_machine(nc, nu, last, ctx, env, c), t)

# ---------------------------------------------------------------------------
# Section 3: List-homomorphism proofs for compile_core_list
# ---------------------------------------------------------------------------

def len_map_msig(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +a: Formula.AtomRef, +envs: List<&2, Environment.ListEnv<nu>>) ->
    {list_len(Machine.MSpec<last>, map_msig_atom_list(nc, nu, last, ctx, a, envs)) ==
     list_len(Environment.ListEnv<nu>, envs) : Nat}:
  match envs:
    case Nil{}: {==}
    case _ <> es:
      Equal.cong(Nat, Nat, n => 1n+n,
        list_len(Machine.MSpec<last>, map_msig_atom_list(nc, nu, last, ctx, a, es)),
        list_len(Environment.ListEnv<nu>, es), len_map_msig(nc, nu, last, ctx, a, es))

def len_map_const_true(-last: Nat, -A: Data, +xs: List<&2, A>) ->
    {list_len(Machine.MSpec<last>, map_const_true_list(last, A, xs)) == list_len(A, xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case _ <> t:
      Equal.cong(Nat, Nat, n => 1n+n,
        list_len(Machine.MSpec<last>, map_const_true_list(last, A, t)),
        list_len(A, t), len_map_const_true(last, A, t))

def len_map_munary(-last: Nat, +op: MUnaryOp, +xs: List<&2, Machine.MSpec<last>>) ->
    {list_len(Machine.MSpec<last>, map_munary_list(last, op, xs)) ==
     list_len(Machine.MSpec<last>, xs) : Nat}:
  match xs:
    case Nil{}: {==}
    case _ <> t:
      Equal.cong(Nat, Nat, n => 1n+n,
        list_len(Machine.MSpec<last>, map_munary_list(last, op, t)),
        list_len(Machine.MSpec<last>, t), len_map_munary(last, op, t))

def len_zip_mbin(-last: Nat, +op: MBinOp,
    +xs: List<&2, Machine.MSpec<last>>, +ys: List<&2, Machine.MSpec<last>>,
    h: {list_len(Machine.MSpec<last>, xs) == list_len(Machine.MSpec<last>, ys) : Nat}) ->
    {list_len(Machine.MSpec<last>, zip_mbin_list(last, op, xs, ys)) ==
     list_len(Machine.MSpec<last>, xs) : Nat}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} _ <> ty:
      NatLib.nat_zero_succ_absurd(list_len(Machine.MSpec<last>, ty), h,
        {0n == 0n : Nat})
    case _ <> tx Nil{}:
      NatLib.nat_zero_succ_absurd(list_len(Machine.MSpec<last>, tx),
        Equal.sym(Nat, 1n+list_len(Machine.MSpec<last>, tx), 0n, h),
        {0n == 1n+list_len(Machine.MSpec<last>, tx) : Nat})
    case _ <> tx _ <> ty:
      Equal.cong(Nat, Nat, n => 1n+n,
        list_len(Machine.MSpec<last>, zip_mbin_list(last, op, tx, ty)),
        list_len(Machine.MSpec<last>, tx),
        len_zip_mbin(last, op, tx, ty,
          NatLib.nat_succ_inj(list_len(Machine.MSpec<last>, tx),
            list_len(Machine.MSpec<last>, ty), h)))

def len_unflat_quant(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +q: Formula.QuantKind, +dom: Formula.DomRef,
    +envs: List<&2, Environment.ListEnv<nu>>, +ms: List<&2, Machine.MSpec<last>>) ->
    {list_len(Machine.MSpec<last>, unflat_quant_list(nc, nu, last, ctx, q, dom, envs, ms)) ==
     list_len(Environment.ListEnv<nu>, envs) : Nat}:
  match envs:
    case Nil{}: {==}
    case _ <> es:
      Equal.cong(Nat, Nat, n => 1n+n,
        list_len(Machine.MSpec<last>,
          unflat_quant_list(nc, nu, last, ctx, q, dom, es, drop_list_mspec(last, nu, ms))),
        list_len(Environment.ListEnv<nu>, es),
        len_unflat_quant(nc, nu, last, ctx, q, dom, es, drop_list_mspec(last, nu, ms)))

def len_unflat_let(+nu: Nat, +last: Nat,
    +envs: List<&2, Environment.ListEnv<nu>>, +ms: List<&2, Machine.MSpec<last>>) ->
    {list_len(Machine.MSpec<last>, unflat_let_list(nu, last, envs, ms)) ==
     list_len(Environment.ListEnv<nu>, envs) : Nat}:
  match envs:
    case Nil{}: {==}
    case _ <> es:
      Equal.cong(Nat, Nat, n => 1n+n,
        list_len(Machine.MSpec<last>,
          unflat_let_list(nu, last, es, drop_list_mspec(last, 1n+last, ms))),
        list_len(Environment.ListEnv<nu>, es),
        len_unflat_let(nu, last, es, drop_list_mspec(last, 1n+last, ms)))

def compile_core_list_len(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +c: Formula.CoreFormula,
    +envs: List<&2, Environment.ListEnv<nu>>) ->
    {list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, c, envs)) ==
     list_len(Environment.ListEnv<nu>, envs) : Nat}:
  match c:
    case Formula.CAtom{a}: len_map_msig(nc, nu, last, ctx, a, envs)
    case Formula.CTruth{}: len_map_const_true(last, Environment.ListEnv<nu>, envs)
    case Formula.CNot{p}:
      Equal.trans(Nat,
        list_len(Machine.MSpec<last>, map_munary_list(last, U_Not{}, compile_core_list(nc, nu, last, ctx, p, envs))),
        list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, envs)),
        list_len(Environment.ListEnv<nu>, envs),
        len_map_munary(last, U_Not{}, compile_core_list(nc, nu, last, ctx, p, envs)),
        compile_core_list_len(nc, nu, last, ctx, p, envs))
    case Formula.CAnd{p, q}:
      +lp = compile_core_list_len(nc, nu, last, ctx, p, envs)
      +lq = compile_core_list_len(nc, nu, last, ctx, q, envs)
      Equal.trans(Nat,
        list_len(Machine.MSpec<last>, zip_mbin_list(last, B_And{},
          compile_core_list(nc, nu, last, ctx, p, envs), compile_core_list(nc, nu, last, ctx, q, envs))),
        list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, envs)),
        list_len(Environment.ListEnv<nu>, envs),
        len_zip_mbin(last, B_And{}, compile_core_list(nc, nu, last, ctx, p, envs),
          compile_core_list(nc, nu, last, ctx, q, envs),
          Equal.trans(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, envs)),
            list_len(Environment.ListEnv<nu>, envs),
            list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, envs)),
            lp, Equal.sym(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, envs)),
              list_len(Environment.ListEnv<nu>, envs), lq))), lp)
    case Formula.COr{p, q}:
      +lp = compile_core_list_len(nc, nu, last, ctx, p, envs)
      +lq = compile_core_list_len(nc, nu, last, ctx, q, envs)
      Equal.trans(Nat,
        list_len(Machine.MSpec<last>, zip_mbin_list(last, B_Or{},
          compile_core_list(nc, nu, last, ctx, p, envs), compile_core_list(nc, nu, last, ctx, q, envs))),
        list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, envs)),
        list_len(Environment.ListEnv<nu>, envs),
        len_zip_mbin(last, B_Or{}, compile_core_list(nc, nu, last, ctx, p, envs),
          compile_core_list(nc, nu, last, ctx, q, envs),
          Equal.trans(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, envs)),
            list_len(Environment.ListEnv<nu>, envs),
            list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, envs)),
            lp, Equal.sym(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, envs)),
              list_len(Environment.ListEnv<nu>, envs), lq))), lp)
    case Formula.CNext{p}:
      Equal.trans(Nat,
        list_len(Machine.MSpec<last>, map_munary_list(last, U_Next{}, compile_core_list(nc, nu, last, ctx, p, envs))),
        list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, envs)),
        list_len(Environment.ListEnv<nu>, envs),
        len_map_munary(last, U_Next{}, compile_core_list(nc, nu, last, ctx, p, envs)),
        compile_core_list_len(nc, nu, last, ctx, p, envs))
    case Formula.CUntil{p, q}:
      +lp = compile_core_list_len(nc, nu, last, ctx, p, envs)
      +lq = compile_core_list_len(nc, nu, last, ctx, q, envs)
      Equal.trans(Nat,
        list_len(Machine.MSpec<last>, zip_mbin_list(last, B_Until{},
          compile_core_list(nc, nu, last, ctx, p, envs), compile_core_list(nc, nu, last, ctx, q, envs))),
        list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, envs)),
        list_len(Environment.ListEnv<nu>, envs),
        len_zip_mbin(last, B_Until{}, compile_core_list(nc, nu, last, ctx, p, envs),
          compile_core_list(nc, nu, last, ctx, q, envs),
          Equal.trans(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, envs)),
            list_len(Environment.ListEnv<nu>, envs),
            list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, envs)),
            lp, Equal.sym(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, envs)),
              list_len(Environment.ListEnv<nu>, envs), lq))), lp)
    case Formula.CWeakUntil{p, q}:
      +lp = compile_core_list_len(nc, nu, last, ctx, p, envs)
      +lq = compile_core_list_len(nc, nu, last, ctx, q, envs)
      Equal.trans(Nat,
        list_len(Machine.MSpec<last>, zip_mbin_list(last, B_WeakUntil{},
          compile_core_list(nc, nu, last, ctx, p, envs), compile_core_list(nc, nu, last, ctx, q, envs))),
        list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, envs)),
        list_len(Environment.ListEnv<nu>, envs),
        len_zip_mbin(last, B_WeakUntil{}, compile_core_list(nc, nu, last, ctx, p, envs),
          compile_core_list(nc, nu, last, ctx, q, envs),
          Equal.trans(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, envs)),
            list_len(Environment.ListEnv<nu>, envs),
            list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, envs)),
            lp, Equal.sym(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, envs)),
              list_len(Environment.ListEnv<nu>, envs), lq))), lp)
    case Formula.CPrevious{p}:
      Equal.trans(Nat,
        list_len(Machine.MSpec<last>, map_munary_list(last, U_Prev{}, compile_core_list(nc, nu, last, ctx, p, envs))),
        list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, envs)),
        list_len(Environment.ListEnv<nu>, envs),
        len_map_munary(last, U_Prev{}, compile_core_list(nc, nu, last, ctx, p, envs)),
        compile_core_list_len(nc, nu, last, ctx, p, envs))
    case Formula.CSince{p, q}:
      +lp = compile_core_list_len(nc, nu, last, ctx, p, envs)
      +lq = compile_core_list_len(nc, nu, last, ctx, q, envs)
      Equal.trans(Nat,
        list_len(Machine.MSpec<last>, zip_mbin_list(last, B_Since{},
          compile_core_list(nc, nu, last, ctx, p, envs), compile_core_list(nc, nu, last, ctx, q, envs))),
        list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, envs)),
        list_len(Environment.ListEnv<nu>, envs),
        len_zip_mbin(last, B_Since{}, compile_core_list(nc, nu, last, ctx, p, envs),
          compile_core_list(nc, nu, last, ctx, q, envs),
          Equal.trans(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, envs)),
            list_len(Environment.ListEnv<nu>, envs),
            list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, envs)),
            lp, Equal.sym(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, envs)),
              list_len(Environment.ListEnv<nu>, envs), lq))), lp)
    case Formula.CQuant{q, dom, body}:
      len_unflat_quant(nc, nu, last, ctx, q, dom, envs,
        compile_core_list(nc, nu, last, ctx, body, flat_quant_list(nu, envs)))
    case Formula.CLetSet{dom, body}:
      len_unflat_let(nu, last, envs,
        compile_core_list(nc, nu, last, ctx, body, flat_let_list(nc, nu, last, ctx, dom, envs)))

def map_msig_append(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +a: Formula.AtomRef, +xs: List<&2, Environment.ListEnv<nu>>, +ys: List<&2, Environment.ListEnv<nu>>) ->
    {map_msig_atom_list(nc, nu, last, ctx, a, list_append(Environment.ListEnv<nu>, xs, ys)) ==
     list_append(Machine.MSpec<last>,
       map_msig_atom_list(nc, nu, last, ctx, a, xs),
       map_msig_atom_list(nc, nu, last, ctx, a, ys)) : List<&2, Machine.MSpec<last>>}:
  match xs:
    case Nil{}: {==}
    case e <> t:
      Equal.cong(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
        r => Machine.MSig{Formula.eval_atom_sig(nc, nu, last, ctx, e, a)} <> r,
        map_msig_atom_list(nc, nu, last, ctx, a, list_append(Environment.ListEnv<nu>, t, ys)),
        list_append(Machine.MSpec<last>, map_msig_atom_list(nc, nu, last, ctx, a, t),
          map_msig_atom_list(nc, nu, last, ctx, a, ys)),
        map_msig_append(nc, nu, last, ctx, a, t, ys))

def map_const_true_append(-last: Nat, -A: Data, +xs: List<&2, A>, +ys: List<&2, A>) ->
    {map_const_true_list(last, A, list_append(A, xs, ys)) ==
     list_append(Machine.MSpec<last>,
       map_const_true_list(last, A, xs),
       map_const_true_list(last, A, ys)) : List<&2, Machine.MSpec<last>>}:
  match xs:
    case Nil{}: {==}
    case _ <> t:
      Equal.cong(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
        r => Machine.MConst{True{}} <> r,
        map_const_true_list(last, A, list_append(A, t, ys)),
        list_append(Machine.MSpec<last>, map_const_true_list(last, A, t),
          map_const_true_list(last, A, ys)),
        map_const_true_append(last, A, t, ys))

def map_munary_append(-last: Nat, +op: MUnaryOp,
    +xs: List<&2, Machine.MSpec<last>>, +ys: List<&2, Machine.MSpec<last>>) ->
    {map_munary_list(last, op, list_append(Machine.MSpec<last>, xs, ys)) ==
     list_append(Machine.MSpec<last>,
       map_munary_list(last, op, xs), map_munary_list(last, op, ys)) :
     List<&2, Machine.MSpec<last>>}:
  match xs:
    case Nil{}: {==}
    case h <> t:
      Equal.cong(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
        r => apply_munary(last, op, h) <> r,
        map_munary_list(last, op, list_append(Machine.MSpec<last>, t, ys)),
        list_append(Machine.MSpec<last>, map_munary_list(last, op, t), map_munary_list(last, op, ys)),
        map_munary_append(last, op, t, ys))

def zip_mbin_append(-last: Nat, +op: MBinOp,
    +xs1: List<&2, Machine.MSpec<last>>, +ys1: List<&2, Machine.MSpec<last>>,
    +xs2: List<&2, Machine.MSpec<last>>, +ys2: List<&2, Machine.MSpec<last>>,
    h: {list_len(Machine.MSpec<last>, xs1) == list_len(Machine.MSpec<last>, ys1) : Nat}) ->
    {zip_mbin_list(last, op,
       list_append(Machine.MSpec<last>, xs1, xs2),
       list_append(Machine.MSpec<last>, ys1, ys2)) ==
     list_append(Machine.MSpec<last>,
       zip_mbin_list(last, op, xs1, ys1),
       zip_mbin_list(last, op, xs2, ys2)) : List<&2, Machine.MSpec<last>>}:
  match xs1 ys1:
    case Nil{} Nil{}: {==}
    case Nil{} _ <> ty:
      NatLib.nat_zero_succ_absurd(list_len(Machine.MSpec<last>, ty), h,
        {zip_mbin_list(last, op, xs2, list_append(Machine.MSpec<last>, ys1, ys2)) ==
         zip_mbin_list(last, op, xs2, ys2) : List<&2, Machine.MSpec<last>>})
    case _ <> tx Nil{}:
      NatLib.nat_zero_succ_absurd(list_len(Machine.MSpec<last>, tx),
        Equal.sym(Nat, 1n+list_len(Machine.MSpec<last>, tx), 0n, h),
        {zip_mbin_list(last, op, list_append(Machine.MSpec<last>, xs1, xs2), ys2) ==
         zip_mbin_list(last, op, xs2, ys2) : List<&2, Machine.MSpec<last>>})
    case hx <> tx hy <> ty:
      Equal.cong(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
        r => apply_mbin(last, op, hx, hy) <> r,
        zip_mbin_list(last, op, list_append(Machine.MSpec<last>, tx, xs2),
          list_append(Machine.MSpec<last>, ty, ys2)),
        list_append(Machine.MSpec<last>, zip_mbin_list(last, op, tx, ty),
          zip_mbin_list(last, op, xs2, ys2)),
        zip_mbin_append(last, op, tx, ty, xs2, ys2,
          NatLib.nat_succ_inj(list_len(Machine.MSpec<last>, tx),
            list_len(Machine.MSpec<last>, ty), h)))

def take_vec_append_exact(-last: Nat, +k: Nat, +r: Nat,
    +ms1: List<&2, Machine.MSpec<last>>, +ms2: List<&2, Machine.MSpec<last>>,
    h: {list_len(Machine.MSpec<last>, ms1) == Nat.add(k, r) : Nat}) ->
    {take_vec_mspec(last, k, list_append(Machine.MSpec<last>, ms1, ms2)) ==
     take_vec_mspec(last, k, ms1) : FinLib.Vec(Machine.MSpec<last>, k)}:
  match k ms1:
    case 0n _: {==}
    case 1n+kp Nil{}:
      NatLib.nat_zero_succ_absurd(Nat.add(kp, r), h,
        {take_vec_mspec(last, 1n+kp, ms2) ==
         FinLib.Cell{Machine.MConst{True{}}, take_vec_mspec(last, kp, Nil{})} :
         FinLib.Vec(Machine.MSpec<last>, 1n+kp)})
    case 1n+kp hm <> tm:
      Equal.cong(FinLib.Vec(Machine.MSpec<last>, kp), FinLib.Vec(Machine.MSpec<last>, 1n+kp),
        v => FinLib.Cell{hm, v},
        take_vec_mspec(last, kp, list_append(Machine.MSpec<last>, tm, ms2)),
        take_vec_mspec(last, kp, tm),
        take_vec_append_exact(last, kp, r, tm, ms2,
          NatLib.nat_succ_inj(list_len(Machine.MSpec<last>, tm), Nat.add(kp, r), h)))

def drop_list_append_exact(-last: Nat, +k: Nat, +r: Nat,
    +ms1: List<&2, Machine.MSpec<last>>, +ms2: List<&2, Machine.MSpec<last>>,
    h: {list_len(Machine.MSpec<last>, ms1) == Nat.add(k, r) : Nat}) ->
    {drop_list_mspec(last, k, list_append(Machine.MSpec<last>, ms1, ms2)) ==
     list_append(Machine.MSpec<last>, drop_list_mspec(last, k, ms1), ms2) :
     List<&2, Machine.MSpec<last>>}:
  match k ms1:
    case 0n _: {==}
    case 1n+kp Nil{}:
      NatLib.nat_zero_succ_absurd(Nat.add(kp, r), h,
        {drop_list_mspec(last, 1n+kp, ms2) == ms2 : List<&2, Machine.MSpec<last>>})
    case 1n+kp _ <> tm:
      drop_list_append_exact(last, kp, r, tm, ms2,
        NatLib.nat_succ_inj(list_len(Machine.MSpec<last>, tm), Nat.add(kp, r), h))

def len_drop_exact(-last: Nat, +k: Nat, +r: Nat,
    +ms: List<&2, Machine.MSpec<last>>,
    h: {list_len(Machine.MSpec<last>, ms) == Nat.add(k, r) : Nat}) ->
    {list_len(Machine.MSpec<last>, drop_list_mspec(last, k, ms)) == r : Nat}:
  match k ms:
    case 0n _: h
    case 1n+kp Nil{}:
      NatLib.nat_zero_succ_absurd(Nat.add(kp, r), h, {0n == r : Nat})
    case 1n+kp _ <> tm:
      len_drop_exact(last, kp, r, tm,
        NatLib.nat_succ_inj(list_len(Machine.MSpec<last>, tm), Nat.add(kp, r), h))

def list_eq_nil_of_len_zero(-A: Data, +xs: List<&2, A>, h: {list_len(A, xs) == 0n : Nat}) ->
    {xs == Nil{} : List<&2, A>}:
  match xs:
    case Nil{}: {==}
    case h0 <> t:
      NatLib.nat_zero_succ_absurd(list_len(A, t),
        Equal.sym(Nat, 1n+list_len(A, t), 0n, h), {h0 <> t == Nil{} : List<&2, A>})

def flat_quant_append(+nu: Nat, +xs: List<&2, Environment.ListEnv<nu>>,
    +ys: List<&2, Environment.ListEnv<nu>>) ->
    {flat_quant_list(nu, list_append(Environment.ListEnv<nu>, xs, ys)) ==
     list_append(Environment.ListEnv<nu>, flat_quant_list(nu, xs), flat_quant_list(nu, ys)) :
     List<&2, Environment.ListEnv<nu>>}:
  match xs:
    case Nil{}: {==}
    case e <> t:
      +qe = vec_to_list(Environment.ListEnv<nu>, nu,
        Formula.quant_envs_one(nu, e, nu, FinLib.indices(nu)))
      Equal.trans(List<&2, Environment.ListEnv<nu>>,
        list_append(Environment.ListEnv<nu>, qe,
          flat_quant_list(nu, list_append(Environment.ListEnv<nu>, t, ys))),
        list_append(Environment.ListEnv<nu>, qe,
          list_append(Environment.ListEnv<nu>, flat_quant_list(nu, t), flat_quant_list(nu, ys))),
        list_append(Environment.ListEnv<nu>,
          list_append(Environment.ListEnv<nu>, qe, flat_quant_list(nu, t)),
          flat_quant_list(nu, ys)),
        Equal.cong(List<&2, Environment.ListEnv<nu>>, List<&2, Environment.ListEnv<nu>>,
          r => list_append(Environment.ListEnv<nu>, qe, r),
          flat_quant_list(nu, list_append(Environment.ListEnv<nu>, t, ys)),
          list_append(Environment.ListEnv<nu>, flat_quant_list(nu, t), flat_quant_list(nu, ys)),
          flat_quant_append(nu, t, ys)),
        Equal.sym(List<&2, Environment.ListEnv<nu>>,
          list_append(Environment.ListEnv<nu>,
            list_append(Environment.ListEnv<nu>, qe, flat_quant_list(nu, t)),
            flat_quant_list(nu, ys)),
          list_append(Environment.ListEnv<nu>, qe,
            list_append(Environment.ListEnv<nu>, flat_quant_list(nu, t), flat_quant_list(nu, ys))),
          list_append_assoc(Environment.ListEnv<nu>, qe, flat_quant_list(nu, t),
            flat_quant_list(nu, ys))))

def unflat_quant_append(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +q: Formula.QuantKind, +dom: Formula.DomRef,
    +xs: List<&2, Environment.ListEnv<nu>>, +ys: List<&2, Environment.ListEnv<nu>>,
    +ms1: List<&2, Machine.MSpec<last>>, +ms2: List<&2, Machine.MSpec<last>>,
    h: {list_len(Machine.MSpec<last>, ms1) ==
        list_len(Environment.ListEnv<nu>, flat_quant_list(nu, xs)) : Nat}) ->
    {unflat_quant_list(nc, nu, last, ctx, q, dom,
       list_append(Environment.ListEnv<nu>, xs, ys),
       list_append(Machine.MSpec<last>, ms1, ms2)) ==
     list_append(Machine.MSpec<last>,
       unflat_quant_list(nc, nu, last, ctx, q, dom, xs, ms1),
       unflat_quant_list(nc, nu, last, ctx, q, dom, ys, ms2)) :
     List<&2, Machine.MSpec<last>>}:
  match xs:
    case Nil{}:
      +hnil = list_eq_nil_of_len_zero(Machine.MSpec<last>, ms1, h)
      Equal.cong(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
        r => unflat_quant_list(nc, nu, last, ctx, q, dom, ys,
               list_append(Machine.MSpec<last>, r, ms2)),
        ms1, Nil{}, hnil)
    case e <> t:
      +qe = vec_to_list(Environment.ListEnv<nu>, nu,
        Formula.quant_envs_one(nu, e, nu, FinLib.indices(nu)))
      +r = list_len(Environment.ListEnv<nu>, flat_quant_list(nu, t))
      +hlen = Equal.trans(Nat, list_len(Machine.MSpec<last>, ms1),
        list_len(Environment.ListEnv<nu>, list_append(Environment.ListEnv<nu>, qe, flat_quant_list(nu, t))),
        Nat.add(nu, r), h,
        Equal.trans(Nat,
          list_len(Environment.ListEnv<nu>, list_append(Environment.ListEnv<nu>, qe, flat_quant_list(nu, t))),
          Nat.add(list_len(Environment.ListEnv<nu>, qe), r), Nat.add(nu, r),
          len_list_append(Environment.ListEnv<nu>, qe, flat_quant_list(nu, t)),
          Equal.cong(Nat, Nat, k => Nat.add(k, r), list_len(Environment.ListEnv<nu>, qe), nu,
            len_vec_to_list(Environment.ListEnv<nu>, nu,
              Formula.quant_envs_one(nu, e, nu, FinLib.indices(nu))))))
      +ds = transpose_dom(nu, last, Formula.eval_dom_sig(nc, nu, last, ctx, e, dom))
      +htake = take_vec_append_exact(last, nu, r, ms1, ms2, hlen)
      +hdrop = drop_list_append_exact(last, nu, r, ms1, ms2, hlen)
      +hr = len_drop_exact(last, nu, r, ms1, hlen)
      bin_congr(FinLib.Vec(Machine.MSpec<last>, nu), List<&2, Machine.MSpec<last>>,
        List<&2, Machine.MSpec<last>>,
        take_vec_mspec(last, nu, list_append(Machine.MSpec<last>, ms1, ms2)),
        take_vec_mspec(last, nu, ms1),
        unflat_quant_list(nc, nu, last, ctx, q, dom,
          list_append(Environment.ListEnv<nu>, t, ys),
          drop_list_mspec(last, nu, list_append(Machine.MSpec<last>, ms1, ms2))),
        list_append(Machine.MSpec<last>,
          unflat_quant_list(nc, nu, last, ctx, q, dom, t, drop_list_mspec(last, nu, ms1)),
          unflat_quant_list(nc, nu, last, ctx, q, dom, ys, ms2)),
        htake,
        Equal.trans(List<&2, Machine.MSpec<last>>,
          unflat_quant_list(nc, nu, last, ctx, q, dom,
            list_append(Environment.ListEnv<nu>, t, ys),
            drop_list_mspec(last, nu, list_append(Machine.MSpec<last>, ms1, ms2))),
          unflat_quant_list(nc, nu, last, ctx, q, dom,
            list_append(Environment.ListEnv<nu>, t, ys),
            list_append(Machine.MSpec<last>, drop_list_mspec(last, nu, ms1), ms2)),
          list_append(Machine.MSpec<last>,
            unflat_quant_list(nc, nu, last, ctx, q, dom, t, drop_list_mspec(last, nu, ms1)),
            unflat_quant_list(nc, nu, last, ctx, q, dom, ys, ms2)),
          Equal.cong(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
            z => unflat_quant_list(nc, nu, last, ctx, q, dom,
                   list_append(Environment.ListEnv<nu>, t, ys), z),
            drop_list_mspec(last, nu, list_append(Machine.MSpec<last>, ms1, ms2)),
            list_append(Machine.MSpec<last>, drop_list_mspec(last, nu, ms1), ms2), hdrop),
          unflat_quant_append(nc, nu, last, ctx, q, dom, t, ys,
            drop_list_mspec(last, nu, ms1), ms2, hr)),
        v => tail => quant_machine(nu, last, q, ds, v) <> tail)

def flat_let_append(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +dom: Formula.DomRef,
    +xs: List<&2, Environment.ListEnv<nu>>, +ys: List<&2, Environment.ListEnv<nu>>) ->
    {flat_let_list(nc, nu, last, ctx, dom, list_append(Environment.ListEnv<nu>, xs, ys)) ==
     list_append(Environment.ListEnv<nu>,
       flat_let_list(nc, nu, last, ctx, dom, xs),
       flat_let_list(nc, nu, last, ctx, dom, ys)) : List<&2, Environment.ListEnv<nu>>}:
  match xs:
    case Nil{}: {==}
    case e <> t:
      +le = vec_to_list(Environment.ListEnv<nu>, 1n+last,
        Formula.let_envs_one(nu, e, 1n+last, Formula.eval_dom_sig(nc, nu, last, ctx, e, dom)))
      Equal.trans(List<&2, Environment.ListEnv<nu>>,
        list_append(Environment.ListEnv<nu>, le,
          flat_let_list(nc, nu, last, ctx, dom, list_append(Environment.ListEnv<nu>, t, ys))),
        list_append(Environment.ListEnv<nu>, le,
          list_append(Environment.ListEnv<nu>,
            flat_let_list(nc, nu, last, ctx, dom, t),
            flat_let_list(nc, nu, last, ctx, dom, ys))),
        list_append(Environment.ListEnv<nu>,
          list_append(Environment.ListEnv<nu>, le, flat_let_list(nc, nu, last, ctx, dom, t)),
          flat_let_list(nc, nu, last, ctx, dom, ys)),
        Equal.cong(List<&2, Environment.ListEnv<nu>>, List<&2, Environment.ListEnv<nu>>,
          r => list_append(Environment.ListEnv<nu>, le, r),
          flat_let_list(nc, nu, last, ctx, dom, list_append(Environment.ListEnv<nu>, t, ys)),
          list_append(Environment.ListEnv<nu>,
            flat_let_list(nc, nu, last, ctx, dom, t),
            flat_let_list(nc, nu, last, ctx, dom, ys)),
          flat_let_append(nc, nu, last, ctx, dom, t, ys)),
        Equal.sym(List<&2, Environment.ListEnv<nu>>,
          list_append(Environment.ListEnv<nu>,
            list_append(Environment.ListEnv<nu>, le, flat_let_list(nc, nu, last, ctx, dom, t)),
            flat_let_list(nc, nu, last, ctx, dom, ys)),
          list_append(Environment.ListEnv<nu>, le,
            list_append(Environment.ListEnv<nu>,
              flat_let_list(nc, nu, last, ctx, dom, t),
              flat_let_list(nc, nu, last, ctx, dom, ys))),
          list_append_assoc(Environment.ListEnv<nu>, le,
            flat_let_list(nc, nu, last, ctx, dom, t),
            flat_let_list(nc, nu, last, ctx, dom, ys))))

def unflat_let_append(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +dom: Formula.DomRef,
    +xs: List<&2, Environment.ListEnv<nu>>, +ys: List<&2, Environment.ListEnv<nu>>,
    +ms1: List<&2, Machine.MSpec<last>>, +ms2: List<&2, Machine.MSpec<last>>,
    h: {list_len(Machine.MSpec<last>, ms1) ==
        list_len(Environment.ListEnv<nu>, flat_let_list(nc, nu, last, ctx, dom, xs)) : Nat}) ->
    {unflat_let_list(nu, last,
       list_append(Environment.ListEnv<nu>, xs, ys),
       list_append(Machine.MSpec<last>, ms1, ms2)) ==
     list_append(Machine.MSpec<last>,
       unflat_let_list(nu, last, xs, ms1),
       unflat_let_list(nu, last, ys, ms2)) : List<&2, Machine.MSpec<last>>}:
  match xs:
    case Nil{}:
      +hnil = list_eq_nil_of_len_zero(Machine.MSpec<last>, ms1, h)
      Equal.cong(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
        r => unflat_let_list(nu, last, ys, list_append(Machine.MSpec<last>, r, ms2)),
        ms1, Nil{}, hnil)
    case e <> t:
      +le = vec_to_list(Environment.ListEnv<nu>, 1n+last,
        Formula.let_envs_one(nu, e, 1n+last, Formula.eval_dom_sig(nc, nu, last, ctx, e, dom)))
      +r = list_len(Environment.ListEnv<nu>, flat_let_list(nc, nu, last, ctx, dom, t))
      +hlen = Equal.trans(Nat, list_len(Machine.MSpec<last>, ms1),
        list_len(Environment.ListEnv<nu>,
          list_append(Environment.ListEnv<nu>, le, flat_let_list(nc, nu, last, ctx, dom, t))),
        Nat.add(1n+last, r), h,
        Equal.trans(Nat,
          list_len(Environment.ListEnv<nu>,
            list_append(Environment.ListEnv<nu>, le, flat_let_list(nc, nu, last, ctx, dom, t))),
          Nat.add(list_len(Environment.ListEnv<nu>, le), r), Nat.add(1n+last, r),
          len_list_append(Environment.ListEnv<nu>, le, flat_let_list(nc, nu, last, ctx, dom, t)),
          Equal.cong(Nat, Nat, k => Nat.add(k, r), list_len(Environment.ListEnv<nu>, le), 1n+last,
            len_vec_to_list(Environment.ListEnv<nu>, 1n+last,
              Formula.let_envs_one(nu, e, 1n+last, Formula.eval_dom_sig(nc, nu, last, ctx, e, dom))))))
      +htake = take_vec_append_exact(last, 1n+last, r, ms1, ms2, hlen)
      +hdrop = drop_list_append_exact(last, 1n+last, r, ms1, ms2, hlen)
      +hr = len_drop_exact(last, 1n+last, r, ms1, hlen)
      bin_congr(FinLib.Vec(Machine.MSpec<last>, 1n+last), List<&2, Machine.MSpec<last>>,
        List<&2, Machine.MSpec<last>>,
        take_vec_mspec(last, 1n+last, list_append(Machine.MSpec<last>, ms1, ms2)),
        take_vec_mspec(last, 1n+last, ms1),
        unflat_let_list(nu, last,
          list_append(Environment.ListEnv<nu>, t, ys),
          drop_list_mspec(last, 1n+last, list_append(Machine.MSpec<last>, ms1, ms2))),
        list_append(Machine.MSpec<last>,
          unflat_let_list(nu, last, t, drop_list_mspec(last, 1n+last, ms1)),
          unflat_let_list(nu, last, ys, ms2)),
        htake,
        Equal.trans(List<&2, Machine.MSpec<last>>,
          unflat_let_list(nu, last,
            list_append(Environment.ListEnv<nu>, t, ys),
            drop_list_mspec(last, 1n+last, list_append(Machine.MSpec<last>, ms1, ms2))),
          unflat_let_list(nu, last,
            list_append(Environment.ListEnv<nu>, t, ys),
            list_append(Machine.MSpec<last>, drop_list_mspec(last, 1n+last, ms1), ms2)),
          list_append(Machine.MSpec<last>,
            unflat_let_list(nu, last, t, drop_list_mspec(last, 1n+last, ms1)),
            unflat_let_list(nu, last, ys, ms2)),
          Equal.cong(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
            z => unflat_let_list(nu, last, list_append(Environment.ListEnv<nu>, t, ys), z),
            drop_list_mspec(last, 1n+last, list_append(Machine.MSpec<last>, ms1, ms2)),
            list_append(Machine.MSpec<last>, drop_list_mspec(last, 1n+last, ms1), ms2), hdrop),
          unflat_let_append(nc, nu, last, ctx, dom, t, ys,
            drop_list_mspec(last, 1n+last, ms1), ms2, hr)),
        v => tail => dispatch_let(last, v) <> tail)

def compile_core_unary_append(+nc: Nat, +nu: Nat, +last: Nat,
    +op: MUnaryOp, +xs: List<&2, Machine.MSpec<last>>, +ys: List<&2, Machine.MSpec<last>>,
    +all: List<&2, Machine.MSpec<last>>,
    hall: {all == list_append(Machine.MSpec<last>, xs, ys) : List<&2, Machine.MSpec<last>>}) ->
    {map_munary_list(last, op, all) ==
     list_append(Machine.MSpec<last>, map_munary_list(last, op, xs),
       map_munary_list(last, op, ys)) : List<&2, Machine.MSpec<last>>}:
  Equal.trans(List<&2, Machine.MSpec<last>>,
    map_munary_list(last, op, all),
    map_munary_list(last, op, list_append(Machine.MSpec<last>, xs, ys)),
    list_append(Machine.MSpec<last>, map_munary_list(last, op, xs), map_munary_list(last, op, ys)),
    Equal.cong(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
      r => map_munary_list(last, op, r), all, list_append(Machine.MSpec<last>, xs, ys), hall),
    map_munary_append(last, op, xs, ys))

def compile_core_bin_append(-last: Nat, +op: MBinOp,
    +xs1: List<&2, Machine.MSpec<last>>, +xs2: List<&2, Machine.MSpec<last>>,
    +ys1: List<&2, Machine.MSpec<last>>, +ys2: List<&2, Machine.MSpec<last>>,
    +allx: List<&2, Machine.MSpec<last>>, +ally: List<&2, Machine.MSpec<last>>,
    hx: {allx == list_append(Machine.MSpec<last>, xs1, xs2) : List<&2, Machine.MSpec<last>>},
    hy: {ally == list_append(Machine.MSpec<last>, ys1, ys2) : List<&2, Machine.MSpec<last>>},
    hl: {list_len(Machine.MSpec<last>, xs1) == list_len(Machine.MSpec<last>, ys1) : Nat}) ->
    {zip_mbin_list(last, op, allx, ally) ==
     list_append(Machine.MSpec<last>, zip_mbin_list(last, op, xs1, ys1),
       zip_mbin_list(last, op, xs2, ys2)) : List<&2, Machine.MSpec<last>>}:
  Equal.trans(List<&2, Machine.MSpec<last>>,
    zip_mbin_list(last, op, allx, ally),
    zip_mbin_list(last, op,
      list_append(Machine.MSpec<last>, xs1, xs2), list_append(Machine.MSpec<last>, ys1, ys2)),
    list_append(Machine.MSpec<last>, zip_mbin_list(last, op, xs1, ys1),
      zip_mbin_list(last, op, xs2, ys2)),
    bin_congr(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
      List<&2, Machine.MSpec<last>>,
      allx, list_append(Machine.MSpec<last>, xs1, xs2),
      ally, list_append(Machine.MSpec<last>, ys1, ys2), hx, hy,
      a => b => zip_mbin_list(last, op, a, b)),
    zip_mbin_append(last, op, xs1, ys1, xs2, ys2, hl))

def compile_core_list_append(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +c: Formula.CoreFormula,
    +xs: List<&2, Environment.ListEnv<nu>>, +ys: List<&2, Environment.ListEnv<nu>>) ->
    {compile_core_list(nc, nu, last, ctx, c, list_append(Environment.ListEnv<nu>, xs, ys)) ==
     list_append(Machine.MSpec<last>,
       compile_core_list(nc, nu, last, ctx, c, xs),
       compile_core_list(nc, nu, last, ctx, c, ys)) : List<&2, Machine.MSpec<last>>}:
  match c:
    case Formula.CAtom{a}: map_msig_append(nc, nu, last, ctx, a, xs, ys)
    case Formula.CTruth{}: map_const_true_append(last, Environment.ListEnv<nu>, xs, ys)
    case Formula.CNot{p}:
      compile_core_unary_append(nc, nu, last, U_Not{},
        compile_core_list(nc, nu, last, ctx, p, xs), compile_core_list(nc, nu, last, ctx, p, ys),
        compile_core_list(nc, nu, last, ctx, p, list_append(Environment.ListEnv<nu>, xs, ys)),
        compile_core_list_append(nc, nu, last, ctx, p, xs, ys))
    case Formula.CAnd{p, q}:
      +lp = compile_core_list_len(nc, nu, last, ctx, p, xs)
      +lq = compile_core_list_len(nc, nu, last, ctx, q, xs)
      compile_core_bin_append(last, B_And{},
        compile_core_list(nc, nu, last, ctx, p, xs), compile_core_list(nc, nu, last, ctx, p, ys),
        compile_core_list(nc, nu, last, ctx, q, xs), compile_core_list(nc, nu, last, ctx, q, ys),
        compile_core_list(nc, nu, last, ctx, p, list_append(Environment.ListEnv<nu>, xs, ys)),
        compile_core_list(nc, nu, last, ctx, q, list_append(Environment.ListEnv<nu>, xs, ys)),
        compile_core_list_append(nc, nu, last, ctx, p, xs, ys),
        compile_core_list_append(nc, nu, last, ctx, q, xs, ys),
        Equal.trans(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, xs)),
          list_len(Environment.ListEnv<nu>, xs),
          list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, xs)),
          lp, Equal.sym(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, xs)),
            list_len(Environment.ListEnv<nu>, xs), lq)))
    case Formula.COr{p, q}:
      +lp = compile_core_list_len(nc, nu, last, ctx, p, xs)
      +lq = compile_core_list_len(nc, nu, last, ctx, q, xs)
      compile_core_bin_append(last, B_Or{},
        compile_core_list(nc, nu, last, ctx, p, xs), compile_core_list(nc, nu, last, ctx, p, ys),
        compile_core_list(nc, nu, last, ctx, q, xs), compile_core_list(nc, nu, last, ctx, q, ys),
        compile_core_list(nc, nu, last, ctx, p, list_append(Environment.ListEnv<nu>, xs, ys)),
        compile_core_list(nc, nu, last, ctx, q, list_append(Environment.ListEnv<nu>, xs, ys)),
        compile_core_list_append(nc, nu, last, ctx, p, xs, ys),
        compile_core_list_append(nc, nu, last, ctx, q, xs, ys),
        Equal.trans(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, xs)),
          list_len(Environment.ListEnv<nu>, xs),
          list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, xs)),
          lp, Equal.sym(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, xs)),
            list_len(Environment.ListEnv<nu>, xs), lq)))
    case Formula.CNext{p}:
      compile_core_unary_append(nc, nu, last, U_Next{},
        compile_core_list(nc, nu, last, ctx, p, xs), compile_core_list(nc, nu, last, ctx, p, ys),
        compile_core_list(nc, nu, last, ctx, p, list_append(Environment.ListEnv<nu>, xs, ys)),
        compile_core_list_append(nc, nu, last, ctx, p, xs, ys))
    case Formula.CUntil{p, q}:
      +lp = compile_core_list_len(nc, nu, last, ctx, p, xs)
      +lq = compile_core_list_len(nc, nu, last, ctx, q, xs)
      compile_core_bin_append(last, B_Until{},
        compile_core_list(nc, nu, last, ctx, p, xs), compile_core_list(nc, nu, last, ctx, p, ys),
        compile_core_list(nc, nu, last, ctx, q, xs), compile_core_list(nc, nu, last, ctx, q, ys),
        compile_core_list(nc, nu, last, ctx, p, list_append(Environment.ListEnv<nu>, xs, ys)),
        compile_core_list(nc, nu, last, ctx, q, list_append(Environment.ListEnv<nu>, xs, ys)),
        compile_core_list_append(nc, nu, last, ctx, p, xs, ys),
        compile_core_list_append(nc, nu, last, ctx, q, xs, ys),
        Equal.trans(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, xs)),
          list_len(Environment.ListEnv<nu>, xs),
          list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, xs)),
          lp, Equal.sym(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, xs)),
            list_len(Environment.ListEnv<nu>, xs), lq)))
    case Formula.CWeakUntil{p, q}:
      +lp = compile_core_list_len(nc, nu, last, ctx, p, xs)
      +lq = compile_core_list_len(nc, nu, last, ctx, q, xs)
      compile_core_bin_append(last, B_WeakUntil{},
        compile_core_list(nc, nu, last, ctx, p, xs), compile_core_list(nc, nu, last, ctx, p, ys),
        compile_core_list(nc, nu, last, ctx, q, xs), compile_core_list(nc, nu, last, ctx, q, ys),
        compile_core_list(nc, nu, last, ctx, p, list_append(Environment.ListEnv<nu>, xs, ys)),
        compile_core_list(nc, nu, last, ctx, q, list_append(Environment.ListEnv<nu>, xs, ys)),
        compile_core_list_append(nc, nu, last, ctx, p, xs, ys),
        compile_core_list_append(nc, nu, last, ctx, q, xs, ys),
        Equal.trans(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, xs)),
          list_len(Environment.ListEnv<nu>, xs),
          list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, xs)),
          lp, Equal.sym(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, xs)),
            list_len(Environment.ListEnv<nu>, xs), lq)))
    case Formula.CPrevious{p}:
      compile_core_unary_append(nc, nu, last, U_Prev{},
        compile_core_list(nc, nu, last, ctx, p, xs), compile_core_list(nc, nu, last, ctx, p, ys),
        compile_core_list(nc, nu, last, ctx, p, list_append(Environment.ListEnv<nu>, xs, ys)),
        compile_core_list_append(nc, nu, last, ctx, p, xs, ys))
    case Formula.CSince{p, q}:
      +lp = compile_core_list_len(nc, nu, last, ctx, p, xs)
      +lq = compile_core_list_len(nc, nu, last, ctx, q, xs)
      compile_core_bin_append(last, B_Since{},
        compile_core_list(nc, nu, last, ctx, p, xs), compile_core_list(nc, nu, last, ctx, p, ys),
        compile_core_list(nc, nu, last, ctx, q, xs), compile_core_list(nc, nu, last, ctx, q, ys),
        compile_core_list(nc, nu, last, ctx, p, list_append(Environment.ListEnv<nu>, xs, ys)),
        compile_core_list(nc, nu, last, ctx, q, list_append(Environment.ListEnv<nu>, xs, ys)),
        compile_core_list_append(nc, nu, last, ctx, p, xs, ys),
        compile_core_list_append(nc, nu, last, ctx, q, xs, ys),
        Equal.trans(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, p, xs)),
          list_len(Environment.ListEnv<nu>, xs),
          list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, xs)),
          lp, Equal.sym(Nat, list_len(Machine.MSpec<last>, compile_core_list(nc, nu, last, ctx, q, xs)),
            list_len(Environment.ListEnv<nu>, xs), lq)))
    case Formula.CQuant{q, dom, body}:
      +fxs = flat_quant_list(nu, xs)
      +fys = flat_quant_list(nu, ys)
      +hb = Equal.trans(List<&2, Machine.MSpec<last>>,
        compile_core_list(nc, nu, last, ctx,
          body, flat_quant_list(nu, list_append(Environment.ListEnv<nu>, xs, ys))),
        compile_core_list(nc, nu, last, ctx, body, list_append(Environment.ListEnv<nu>, fxs, fys)),
        list_append(Machine.MSpec<last>,
          compile_core_list(nc, nu, last, ctx, body, fxs),
          compile_core_list(nc, nu, last, ctx, body, fys)),
        Equal.cong(List<&2, Environment.ListEnv<nu>>, List<&2, Machine.MSpec<last>>,
          es => compile_core_list(nc, nu, last, ctx, body, es),
          flat_quant_list(nu, list_append(Environment.ListEnv<nu>, xs, ys)),
          list_append(Environment.ListEnv<nu>, fxs, fys), flat_quant_append(nu, xs, ys)),
        compile_core_list_append(nc, nu, last, ctx, body, fxs, fys))
      Equal.trans(List<&2, Machine.MSpec<last>>,
        unflat_quant_list(nc, nu, last, ctx, q, dom,
          list_append(Environment.ListEnv<nu>, xs, ys),
          compile_core_list(nc, nu, last, ctx,
            body, flat_quant_list(nu, list_append(Environment.ListEnv<nu>, xs, ys)))),
        unflat_quant_list(nc, nu, last, ctx, q, dom,
          list_append(Environment.ListEnv<nu>, xs, ys),
          list_append(Machine.MSpec<last>,
            compile_core_list(nc, nu, last, ctx, body, fxs),
            compile_core_list(nc, nu, last, ctx, body, fys))),
        list_append(Machine.MSpec<last>,
          unflat_quant_list(nc, nu, last, ctx, q, dom, xs, compile_core_list(nc, nu, last, ctx, body, fxs)),
          unflat_quant_list(nc, nu, last, ctx, q, dom, ys, compile_core_list(nc, nu, last, ctx, body, fys))),
        Equal.cong(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
          ms => unflat_quant_list(nc, nu, last, ctx, q, dom,
                  list_append(Environment.ListEnv<nu>, xs, ys), ms),
          compile_core_list(nc, nu, last, ctx,
            body, flat_quant_list(nu, list_append(Environment.ListEnv<nu>, xs, ys))),
          list_append(Machine.MSpec<last>,
            compile_core_list(nc, nu, last, ctx, body, fxs),
            compile_core_list(nc, nu, last, ctx, body, fys)), hb),
        unflat_quant_append(nc, nu, last, ctx, q, dom, xs, ys,
          compile_core_list(nc, nu, last, ctx, body, fxs),
          compile_core_list(nc, nu, last, ctx, body, fys),
          compile_core_list_len(nc, nu, last, ctx, body, fxs)))
    case Formula.CLetSet{dom, body}:
      +fxs = flat_let_list(nc, nu, last, ctx, dom, xs)
      +fys = flat_let_list(nc, nu, last, ctx, dom, ys)
      +hb = Equal.trans(List<&2, Machine.MSpec<last>>,
        compile_core_list(nc, nu, last, ctx,
          body, flat_let_list(nc, nu, last, ctx, dom, list_append(Environment.ListEnv<nu>, xs, ys))),
        compile_core_list(nc, nu, last, ctx, body, list_append(Environment.ListEnv<nu>, fxs, fys)),
        list_append(Machine.MSpec<last>,
          compile_core_list(nc, nu, last, ctx, body, fxs),
          compile_core_list(nc, nu, last, ctx, body, fys)),
        Equal.cong(List<&2, Environment.ListEnv<nu>>, List<&2, Machine.MSpec<last>>,
          es => compile_core_list(nc, nu, last, ctx, body, es),
          flat_let_list(nc, nu, last, ctx, dom, list_append(Environment.ListEnv<nu>, xs, ys)),
          list_append(Environment.ListEnv<nu>, fxs, fys), flat_let_append(nc, nu, last, ctx, dom, xs, ys)),
        compile_core_list_append(nc, nu, last, ctx, body, fxs, fys))
      Equal.trans(List<&2, Machine.MSpec<last>>,
        unflat_let_list(nu, last,
          list_append(Environment.ListEnv<nu>, xs, ys),
          compile_core_list(nc, nu, last, ctx,
            body, flat_let_list(nc, nu, last, ctx, dom, list_append(Environment.ListEnv<nu>, xs, ys)))),
        unflat_let_list(nu, last,
          list_append(Environment.ListEnv<nu>, xs, ys),
          list_append(Machine.MSpec<last>,
            compile_core_list(nc, nu, last, ctx, body, fxs),
            compile_core_list(nc, nu, last, ctx, body, fys))),
        list_append(Machine.MSpec<last>,
          unflat_let_list(nu, last, xs, compile_core_list(nc, nu, last, ctx, body, fxs)),
          unflat_let_list(nu, last, ys, compile_core_list(nc, nu, last, ctx, body, fys))),
        Equal.cong(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
          ms => unflat_let_list(nu, last, list_append(Environment.ListEnv<nu>, xs, ys), ms),
          compile_core_list(nc, nu, last, ctx,
            body, flat_let_list(nc, nu, last, ctx, dom, list_append(Environment.ListEnv<nu>, xs, ys))),
          list_append(Machine.MSpec<last>,
            compile_core_list(nc, nu, last, ctx, body, fxs),
            compile_core_list(nc, nu, last, ctx, body, fys)), hb),
        unflat_let_append(nc, nu, last, ctx, dom, xs, ys,
          compile_core_list(nc, nu, last, ctx, body, fxs),
          compile_core_list(nc, nu, last, ctx, body, fys),
          compile_core_list_len(nc, nu, last, ctx, body, fxs)))

def list_len1_cons(-last: Nat, +xs: List<&2, Machine.MSpec<last>>,
    h: {list_len(Machine.MSpec<last>, xs) == 1n : Nat}) ->
    {xs == head_mspec(last, xs) <> Nil{} : List<&2, Machine.MSpec<last>>}:
  match xs:
    case Nil{}:
      NatLib.nat_zero_succ_absurd(0n, h,
        {Nil{} == Machine.MConst{True{}} <> Nil{} : List<&2, Machine.MSpec<last>>})
    case hm <> tm:
      Equal.cong(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
        r => hm <> r, tm, Nil{},
        list_eq_nil_of_len_zero(Machine.MSpec<last>, tm,
          NatLib.nat_succ_inj(list_len(Machine.MSpec<last>, tm), 0n, h)))

def compile_core_list_cons(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +c: Formula.CoreFormula,
    +e: Environment.ListEnv<nu>, +es: List<&2, Environment.ListEnv<nu>>) ->
    {compile_core_list(nc, nu, last, ctx, c, e <> es) ==
     compile_core_machine(nc, nu, last, ctx, e, c) <> compile_core_list(nc, nu, last, ctx, c, es) :
     List<&2, Machine.MSpec<last>>}:
  +h1 = list_len1_cons(last, compile_core_list(nc, nu, last, ctx, c, e <> Nil{}),
    compile_core_list_len(nc, nu, last, ctx, c, e <> Nil{}))
  Equal.trans(List<&2, Machine.MSpec<last>>,
    compile_core_list(nc, nu, last, ctx, c, list_append(Environment.ListEnv<nu>, e <> Nil{}, es)),
    list_append(Machine.MSpec<last>,
      compile_core_list(nc, nu, last, ctx, c, e <> Nil{}),
      compile_core_list(nc, nu, last, ctx, c, es)),
    compile_core_machine(nc, nu, last, ctx, e, c) <> compile_core_list(nc, nu, last, ctx, c, es),
    compile_core_list_append(nc, nu, last, ctx, c, e <> Nil{}, es),
    Equal.cong(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>,
      r => list_append(Machine.MSpec<last>, r, compile_core_list(nc, nu, last, ctx, c, es)),
      compile_core_list(nc, nu, last, ctx, c, e <> Nil{}),
      compile_core_machine(nc, nu, last, ctx, e, c) <> Nil{}, h1))

def head_map_munary_len1(-last: Nat, +op: MUnaryOp, +xs: List<&2, Machine.MSpec<last>>,
    h: {list_len(Machine.MSpec<last>, xs) == 1n : Nat}) ->
    {head_mspec(last, map_munary_list(last, op, xs)) ==
     apply_munary(last, op, head_mspec(last, xs)) : Machine.MSpec<last>}:
  Equal.cong(List<&2, Machine.MSpec<last>>, Machine.MSpec<last>,
    r => head_mspec(last, map_munary_list(last, op, r)),
    xs, head_mspec(last, xs) <> Nil{}, list_len1_cons(last, xs, h))

def head_zip_mbin_len1(-last: Nat, +op: MBinOp,
    +xs: List<&2, Machine.MSpec<last>>, +ys: List<&2, Machine.MSpec<last>>,
    hx: {list_len(Machine.MSpec<last>, xs) == 1n : Nat},
    hy: {list_len(Machine.MSpec<last>, ys) == 1n : Nat}) ->
    {head_mspec(last, zip_mbin_list(last, op, xs, ys)) ==
     apply_mbin(last, op, head_mspec(last, xs), head_mspec(last, ys)) : Machine.MSpec<last>}:
  bin_congr(List<&2, Machine.MSpec<last>>, List<&2, Machine.MSpec<last>>, Machine.MSpec<last>,
    xs, head_mspec(last, xs) <> Nil{}, ys, head_mspec(last, ys) <> Nil{},
    list_len1_cons(last, xs, hx), list_len1_cons(last, ys, hy),
    a => b => head_mspec(last, zip_mbin_list(last, op, a, b)))

# ---------------------------------------------------------------------------
# Section 4: Quantifier and letSet machine evaluation laws
# ---------------------------------------------------------------------------

def sigs_at_t(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat,
    +k: Nat, +ds: FinLib.Vec(Lifetime.Sig(last), k)) -> FinLib.Vec(Bool, k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+kp:
      match ds:
        case FinLib.Cell{hd, td}:
          FinLib.Cell{Lifetime.sig_at(last, loop, hd, t), sigs_at_t(last, loop, t, kp, td)}

def mruns_at_t(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat,
    +k: Nat, +bs: FinLib.Vec(Machine.MSpec<last>, k)) -> FinLib.Vec(Bool, k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+kp:
      match bs:
        case FinLib.Cell{hb, tb}:
          FinLib.Cell{Machine.mrun(last, loop, hb, t), mruns_at_t(last, loop, t, kp, tb)}

def eval_core_vec(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +c: Formula.CoreFormula, +t: Nat, +k: Nat,
    +es: FinLib.Vec(Environment.ListEnv<nu>, k)) -> FinLib.Vec(Bool, k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+kp:
      match es:
        case FinLib.Cell{e, te}:
          FinLib.Cell{eval_core_machine(nc, nu, last, ctx, e, c, t),
            eval_core_vec(nc, nu, last, ctx, c, t, kp, te)}

def get_eval_core_vec(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +c: Formula.CoreFormula, +t: Nat, +k: Nat,
    +es: FinLib.Vec(Environment.ListEnv<nu>, k), +i: FinLib.At(k)) ->
    {FinLib.get(Bool, k, eval_core_vec(nc, nu, last, ctx, c, t, k, es), i) ==
     eval_core_machine(nc, nu, last, ctx, FinLib.get(Environment.ListEnv<nu>, k, es, i), c, t) : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, eval_core_vec(nc, nu, last, ctx, c, t, 0n, es), i) ==
         eval_core_machine(nc, nu, last, ctx, FinLib.get(Environment.ListEnv<nu>, 0n, es, i), c, t) : Bool}, i)
    case 1n+kp:
      match es:
        case FinLib.Cell{_, te}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip}: get_eval_core_vec(nc, nu, last, ctx, c, t, kp, te, ip)

def compile_vec_to_list_mruns(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +c: Formula.CoreFormula, +t: Nat,
    +k: Nat, +es: FinLib.Vec(Environment.ListEnv<nu>, k)) ->
    {mruns_at_t(last, Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx)), t, k,
       take_vec_mspec(last, k,
         compile_core_list(nc, nu, last, ctx, c, vec_to_list(Environment.ListEnv<nu>, k, es)))) ==
     eval_core_vec(nc, nu, last, ctx, c, t, k, es) : FinLib.Vec(Bool, k)}:
  match k:
    case 0n:
      match es:
        case FinLib.VNil{}: {==}
    case 1n+kp:
      match es:
        case FinLib.Cell{e, te}:
          +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
          +hcons = compile_core_list_cons(nc, nu, last, ctx, c, e,
            vec_to_list(Environment.ListEnv<nu>, kp, te))
          Equal.trans(FinLib.Vec(Bool, 1n+kp),
            mruns_at_t(last, lp, t, 1n+kp,
              take_vec_mspec(last, 1n+kp,
                compile_core_list(nc, nu, last, ctx,
                  c, e <> vec_to_list(Environment.ListEnv<nu>, kp, te)))),
            FinLib.Cell{eval_core_machine(nc, nu, last, ctx, e, c, t),
              mruns_at_t(last, lp, t, kp,
                take_vec_mspec(last, kp,
                  compile_core_list(nc, nu, last, ctx,
                    c, vec_to_list(Environment.ListEnv<nu>, kp, te))))},
            FinLib.Cell{eval_core_machine(nc, nu, last, ctx, e, c, t),
              eval_core_vec(nc, nu, last, ctx, c, t, kp, te)},
            Equal.cong(List<&2, Machine.MSpec<last>>, FinLib.Vec(Bool, 1n+kp),
              ms => mruns_at_t(last, lp, t, 1n+kp, take_vec_mspec(last, 1n+kp, ms)),
              compile_core_list(nc, nu, last, ctx,
                c, e <> vec_to_list(Environment.ListEnv<nu>, kp, te)),
              compile_core_machine(nc, nu, last, ctx, e, c) <>
                compile_core_list(nc, nu, last, ctx,
                  c, vec_to_list(Environment.ListEnv<nu>, kp, te)), hcons),
            Equal.cong(FinLib.Vec(Bool, kp), FinLib.Vec(Bool, 1n+kp),
              v => FinLib.Cell{eval_core_machine(nc, nu, last, ctx, e, c, t), v},
              mruns_at_t(last, lp, t, kp,
                take_vec_mspec(last, kp,
                  compile_core_list(nc, nu, last, ctx,
                    c, vec_to_list(Environment.ListEnv<nu>, kp, te)))),
              eval_core_vec(nc, nu, last, ctx, c, t, kp, te),
              compile_vec_to_list_mruns(nc, nu, last, ctx, c, t, kp, te)))

def mrun_sig_imp(+last: Nat, +loop: FinLib.At(1n+last),
    +d: Lifetime.Sig(last), +b: Machine.MSpec<last>, +t: Nat) ->
    {Machine.mrun(last, loop, Machine.MOr{Machine.MNot{Machine.MSig{d}}, b}, t) ==
     Logic.imp_bool(Lifetime.sig_at(last, loop, d, t), Machine.mrun(last, loop, b, t)) : Bool}:
  Equal.trans(Bool,
    Machine.mrun(last, loop, Machine.MOr{Machine.MNot{Machine.MSig{d}}, b}, t),
    Bool.or(Bool.not(Lifetime.sig_at(last, loop, d, t)), Machine.mrun(last, loop, b, t)),
    Logic.imp_bool(Lifetime.sig_at(last, loop, d, t), Machine.mrun(last, loop, b, t)),
    Equal.trans(Bool,
      Machine.mrun(last, loop, Machine.MOr{Machine.MNot{Machine.MSig{d}}, b}, t),
      Bool.or(Machine.mrun(last, loop, Machine.MNot{Machine.MSig{d}}, t), Machine.mrun(last, loop, b, t)),
      Bool.or(Bool.not(Lifetime.sig_at(last, loop, d, t)), Machine.mrun(last, loop, b, t)),
      Machine.mrun_or(last, loop, Machine.MNot{Machine.MSig{d}}, b, t),
      Equal.cong(Bool, Bool, x => Bool.or(x, Machine.mrun(last, loop, b, t)),
        Machine.mrun(last, loop, Machine.MNot{Machine.MSig{d}}, t),
        Bool.not(Lifetime.sig_at(last, loop, d, t)),
        Equal.trans(Bool,
          Machine.mrun(last, loop, Machine.MNot{Machine.MSig{d}}, t),
          Bool.not(Machine.mrun(last, loop, Machine.MSig{d}, t)),
          Bool.not(Lifetime.sig_at(last, loop, d, t)),
          Machine.mrun_not(last, loop, Machine.MSig{d}, t),
          Equal.cong(Bool, Bool, Bool.not, Machine.mrun(last, loop, Machine.MSig{d}, t),
            Lifetime.sig_at(last, loop, d, t), Machine.mrun_sig(last, loop, d, t))))),
    Equal.sym(Bool,
      Logic.imp_bool(Lifetime.sig_at(last, loop, d, t), Machine.mrun(last, loop, b, t)),
      Bool.or(Bool.not(Lifetime.sig_at(last, loop, d, t)), Machine.mrun(last, loop, b, t)),
      Lifetime.imp_eq_or_not(Lifetime.sig_at(last, loop, d, t), Machine.mrun(last, loop, b, t))))

def mrun_sig_and(+last: Nat, +loop: FinLib.At(1n+last),
    +d: Lifetime.Sig(last), +b: Machine.MSpec<last>, +t: Nat) ->
    {Machine.mrun(last, loop, Machine.MAnd{Machine.MSig{d}, b}, t) ==
     Bool.and(Lifetime.sig_at(last, loop, d, t), Machine.mrun(last, loop, b, t)) : Bool}:
  Equal.trans(Bool,
    Machine.mrun(last, loop, Machine.MAnd{Machine.MSig{d}, b}, t),
    Bool.and(Machine.mrun(last, loop, Machine.MSig{d}, t), Machine.mrun(last, loop, b, t)),
    Bool.and(Lifetime.sig_at(last, loop, d, t), Machine.mrun(last, loop, b, t)),
    Machine.mrun_and(last, loop, Machine.MSig{d}, b, t),
    Equal.cong(Bool, Bool, x => Bool.and(x, Machine.mrun(last, loop, b, t)),
      Machine.mrun(last, loop, Machine.MSig{d}, t),
      Lifetime.sig_at(last, loop, d, t), Machine.mrun_sig(last, loop, d, t)))

def mrun_quant_all(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat,
    +k: Nat, +ds: FinLib.Vec(Lifetime.Sig(last), k), +bs: FinLib.Vec(Machine.MSpec<last>, k)) ->
    {Machine.mrun(last, loop, quant_all_machine(last, k, ds, bs), t) ==
     FinLib.vec_all_true(k,
       Lifetime.vec_imp(k, sigs_at_t(last, loop, t, k, ds), mruns_at_t(last, loop, t, k, bs))) : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match ds bs:
        case FinLib.Cell{hd, td} FinLib.Cell{hb, tb}:
          Equal.trans(Bool,
            Machine.mrun(last, loop,
              Machine.MAnd{Machine.MOr{Machine.MNot{Machine.MSig{hd}}, hb},
                quant_all_machine(last, kp, td, tb)}, t),
            Bool.and(Machine.mrun(last, loop, Machine.MOr{Machine.MNot{Machine.MSig{hd}}, hb}, t),
              Machine.mrun(last, loop, quant_all_machine(last, kp, td, tb), t)),
            Bool.and(Logic.imp_bool(Lifetime.sig_at(last, loop, hd, t), Machine.mrun(last, loop, hb, t)),
              FinLib.vec_all_true(kp,
                Lifetime.vec_imp(kp, sigs_at_t(last, loop, t, kp, td), mruns_at_t(last, loop, t, kp, tb)))),
            Machine.mrun_and(last, loop, Machine.MOr{Machine.MNot{Machine.MSig{hd}}, hb},
              quant_all_machine(last, kp, td, tb), t),
            Lifetime.bool_and_congr(
              Machine.mrun(last, loop, Machine.MOr{Machine.MNot{Machine.MSig{hd}}, hb}, t),
              Logic.imp_bool(Lifetime.sig_at(last, loop, hd, t), Machine.mrun(last, loop, hb, t)),
              Machine.mrun(last, loop, quant_all_machine(last, kp, td, tb), t),
              FinLib.vec_all_true(kp,
                Lifetime.vec_imp(kp, sigs_at_t(last, loop, t, kp, td), mruns_at_t(last, loop, t, kp, tb))),
              mrun_sig_imp(last, loop, hd, hb, t), mrun_quant_all(last, loop, t, kp, td, tb)))

def mrun_quant_some(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat,
    +k: Nat, +ds: FinLib.Vec(Lifetime.Sig(last), k), +bs: FinLib.Vec(Machine.MSpec<last>, k)) ->
    {Machine.mrun(last, loop, quant_some_machine(last, k, ds, bs), t) ==
     FinLib.vec_any_true(k,
       Lifetime.vec_and(k, sigs_at_t(last, loop, t, k, ds), mruns_at_t(last, loop, t, k, bs))) : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match ds bs:
        case FinLib.Cell{hd, td} FinLib.Cell{hb, tb}:
          Equal.trans(Bool,
            Machine.mrun(last, loop,
              Machine.MOr{Machine.MAnd{Machine.MSig{hd}, hb},
                quant_some_machine(last, kp, td, tb)}, t),
            Bool.or(Machine.mrun(last, loop, Machine.MAnd{Machine.MSig{hd}, hb}, t),
              Machine.mrun(last, loop, quant_some_machine(last, kp, td, tb), t)),
            Bool.or(Bool.and(Lifetime.sig_at(last, loop, hd, t), Machine.mrun(last, loop, hb, t)),
              FinLib.vec_any_true(kp,
                Lifetime.vec_and(kp, sigs_at_t(last, loop, t, kp, td), mruns_at_t(last, loop, t, kp, tb)))),
            Machine.mrun_or(last, loop, Machine.MAnd{Machine.MSig{hd}, hb},
              quant_some_machine(last, kp, td, tb), t),
            Lifetime.bool_or_congr(
              Machine.mrun(last, loop, Machine.MAnd{Machine.MSig{hd}, hb}, t),
              Bool.and(Lifetime.sig_at(last, loop, hd, t), Machine.mrun(last, loop, hb, t)),
              Machine.mrun(last, loop, quant_some_machine(last, kp, td, tb), t),
              FinLib.vec_any_true(kp,
                Lifetime.vec_and(kp, sigs_at_t(last, loop, t, kp, td), mruns_at_t(last, loop, t, kp, tb))),
              mrun_sig_and(last, loop, hd, hb, t), mrun_quant_some(last, loop, t, kp, td, tb)))

def count_step(+x: Bool, +c: Nat) -> Nat:
  match x:
    case True{}: 1n+c
    case False{}: c

def count_true_cell(+k: Nat, +x: Bool, +xs: FinLib.Vec(Bool, k)) ->
    {FinLib.count_true(1n+k, FinLib.Cell{x, xs}) == count_step(x, FinLib.count_true(k, xs)) : Nat}:
  match x:
    case True{}: {==}
    case False{}: {==}

def lone_step_bool(+x: Bool, +c: Nat) ->
    {Bool.and(Bool.or(Bool.not(x), NatLib.is_le(c, 0n)), NatLib.is_le(c, 1n)) ==
     NatLib.is_le(count_step(x, c), 1n) : Bool}:
  match x:
    case False{}: {==}
    case True{}: and_le0_le1(c)

def as_mspec(-last: Nat, +m: Machine.MSpec<last>) -> Machine.MSpec<last>:
  m

def mrun_quant_lone(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat,
    +k: Nat, +ds: FinLib.Vec(Lifetime.Sig(last), k), +bs: FinLib.Vec(Machine.MSpec<last>, k)) ->
    {Machine.mrun(last, loop, quant_lone_machine(last, k, ds, bs), t) ==
     NatLib.is_le(FinLib.count_true(k,
       Lifetime.vec_and(k, sigs_at_t(last, loop, t, k, ds), mruns_at_t(last, loop, t, k, bs))), 1n) : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match ds bs:
        case FinLib.Cell{hd, td} FinLib.Cell{hb, tb}:
          +m_x = as_mspec(last, Machine.MAnd{Machine.MSig{hd}, hb})
          +m_any = quant_some_machine(last, kp, td, tb)
          +m_l = quant_lone_machine(last, kp, td, tb)
          +x = Bool.and(Lifetime.sig_at(last, loop, hd, t), Machine.mrun(last, loop, hb, t))
          +rest = Lifetime.vec_and(kp, sigs_at_t(last, loop, t, kp, td), mruns_at_t(last, loop, t, kp, tb))
          +hnot_x = Equal.trans(Bool, Machine.mrun(last, loop, Machine.MNot{m_x}, t),
            Bool.not(Machine.mrun(last, loop, m_x, t)), Bool.not(x),
            Machine.mrun_not(last, loop, m_x, t),
            Equal.cong(Bool, Bool, Bool.not, Machine.mrun(last, loop, m_x, t), x,
              mrun_sig_and(last, loop, hd, hb, t)))
          +hnot_any = Equal.trans(Bool, Machine.mrun(last, loop, Machine.MNot{m_any}, t),
            Bool.not(FinLib.vec_any_true(kp, rest)), NatLib.is_le(FinLib.count_true(kp, rest), 0n),
            Equal.trans(Bool, Machine.mrun(last, loop, Machine.MNot{m_any}, t),
              Bool.not(Machine.mrun(last, loop, m_any, t)), Bool.not(FinLib.vec_any_true(kp, rest)),
              Machine.mrun_not(last, loop, m_any, t),
              Equal.cong(Bool, Bool, Bool.not, Machine.mrun(last, loop, m_any, t),
                FinLib.vec_any_true(kp, rest), mrun_quant_some(last, loop, t, kp, td, tb))),
            not_vec_any_eq_count_zero(kp, rest))
          +h_or = Equal.trans(Bool,
            Machine.mrun(last, loop, Machine.MOr{Machine.MNot{m_x}, Machine.MNot{m_any}}, t),
            Bool.or(Machine.mrun(last, loop, Machine.MNot{m_x}, t),
              Machine.mrun(last, loop, Machine.MNot{m_any}, t)),
            Bool.or(Bool.not(x), NatLib.is_le(FinLib.count_true(kp, rest), 0n)),
            Machine.mrun_or(last, loop, Machine.MNot{m_x}, Machine.MNot{m_any}, t),
            Lifetime.bool_or_congr(
              Machine.mrun(last, loop, Machine.MNot{m_x}, t), Bool.not(x),
              Machine.mrun(last, loop, Machine.MNot{m_any}, t),
              NatLib.is_le(FinLib.count_true(kp, rest), 0n), hnot_x, hnot_any))
          Equal.trans(Bool,
            Machine.mrun(last, loop, Machine.MAnd{Machine.MOr{Machine.MNot{m_x}, Machine.MNot{m_any}}, m_l}, t),
            NatLib.is_le(count_step(x, FinLib.count_true(kp, rest)), 1n),
            NatLib.is_le(FinLib.count_true(1n+kp, FinLib.Cell{x, rest}), 1n),
            Equal.trans(Bool,
              Machine.mrun(last, loop, Machine.MAnd{Machine.MOr{Machine.MNot{m_x}, Machine.MNot{m_any}}, m_l}, t),
              Bool.and(Bool.or(Bool.not(x), NatLib.is_le(FinLib.count_true(kp, rest), 0n)),
                NatLib.is_le(FinLib.count_true(kp, rest), 1n)),
              NatLib.is_le(count_step(x, FinLib.count_true(kp, rest)), 1n),
              Equal.trans(Bool,
                Machine.mrun(last, loop, Machine.MAnd{Machine.MOr{Machine.MNot{m_x}, Machine.MNot{m_any}}, m_l}, t),
                Bool.and(Machine.mrun(last, loop, Machine.MOr{Machine.MNot{m_x}, Machine.MNot{m_any}}, t),
                  Machine.mrun(last, loop, m_l, t)),
                Bool.and(Bool.or(Bool.not(x), NatLib.is_le(FinLib.count_true(kp, rest), 0n)),
                  NatLib.is_le(FinLib.count_true(kp, rest), 1n)),
                Machine.mrun_and(last, loop, Machine.MOr{Machine.MNot{m_x}, Machine.MNot{m_any}}, m_l, t),
                Lifetime.bool_and_congr(
                  Machine.mrun(last, loop, Machine.MOr{Machine.MNot{m_x}, Machine.MNot{m_any}}, t),
                  Bool.or(Bool.not(x), NatLib.is_le(FinLib.count_true(kp, rest), 0n)),
                  Machine.mrun(last, loop, m_l, t),
                  NatLib.is_le(FinLib.count_true(kp, rest), 1n),
                  h_or, mrun_quant_lone(last, loop, t, kp, td, tb))),
              lone_step_bool(x, FinLib.count_true(kp, rest))),
            Equal.cong(Nat, Bool, n => NatLib.is_le(n, 1n),
              count_step(x, FinLib.count_true(kp, rest)),
              FinLib.count_true(1n+kp, FinLib.Cell{x, rest}),
              Equal.sym(Nat, FinLib.count_true(1n+kp, FinLib.Cell{x, rest}),
                count_step(x, FinLib.count_true(kp, rest)), count_true_cell(kp, x, rest))))

def mrun_quant_machine(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last), +t: Nat,
    +q: Formula.QuantKind, +ds: FinLib.Vec(Lifetime.Sig(last), nu),
    +bs: FinLib.Vec(Machine.MSpec<last>, nu)) ->
    {Machine.mrun(last, loop, quant_machine(nu, last, q, ds, bs), t) ==
     quant_finite(nu, q, sigs_at_t(last, loop, t, nu, ds), mruns_at_t(last, loop, t, nu, bs)) : Bool}:
  match q:
    case Formula.QAll{}: mrun_quant_all(last, loop, t, nu, ds, bs)
    case Formula.QSome{}: mrun_quant_some(last, loop, t, nu, ds, bs)
    case Formula.QNo{}:
      Equal.trans(Bool,
        Machine.mrun(last, loop, Machine.MNot{quant_some_machine(last, nu, ds, bs)}, t),
        Bool.not(Machine.mrun(last, loop, quant_some_machine(last, nu, ds, bs), t)),
        Bool.not(FinLib.vec_any_true(nu,
          Lifetime.vec_and(nu, sigs_at_t(last, loop, t, nu, ds), mruns_at_t(last, loop, t, nu, bs)))),
        Machine.mrun_not(last, loop, quant_some_machine(last, nu, ds, bs), t),
        Equal.cong(Bool, Bool, Bool.not,
          Machine.mrun(last, loop, quant_some_machine(last, nu, ds, bs), t),
          FinLib.vec_any_true(nu,
            Lifetime.vec_and(nu, sigs_at_t(last, loop, t, nu, ds), mruns_at_t(last, loop, t, nu, bs))),
          mrun_quant_some(last, loop, t, nu, ds, bs)))
    case Formula.QOne{}:
      +d = sigs_at_t(last, loop, t, nu, ds)
      +p = mruns_at_t(last, loop, t, nu, bs)
      Equal.trans(Bool,
        Machine.mrun(last, loop,
          Machine.MAnd{quant_some_machine(last, nu, ds, bs), quant_lone_machine(last, nu, ds, bs)}, t),
        Bool.and(quant_finite(nu, Formula.QSome{}, d, p), quant_finite(nu, Formula.QLone{}, d, p)),
        quant_finite(nu, Formula.QOne{}, d, p),
        Equal.trans(Bool,
          Machine.mrun(last, loop,
            Machine.MAnd{quant_some_machine(last, nu, ds, bs), quant_lone_machine(last, nu, ds, bs)}, t),
          Bool.and(Machine.mrun(last, loop, quant_some_machine(last, nu, ds, bs), t),
            Machine.mrun(last, loop, quant_lone_machine(last, nu, ds, bs), t)),
          Bool.and(quant_finite(nu, Formula.QSome{}, d, p), quant_finite(nu, Formula.QLone{}, d, p)),
          Machine.mrun_and(last, loop, quant_some_machine(last, nu, ds, bs),
            quant_lone_machine(last, nu, ds, bs), t),
          Lifetime.bool_and_congr(
            Machine.mrun(last, loop, quant_some_machine(last, nu, ds, bs), t),
            quant_finite(nu, Formula.QSome{}, d, p),
            Machine.mrun(last, loop, quant_lone_machine(last, nu, ds, bs), t),
            quant_finite(nu, Formula.QLone{}, d, p),
            mrun_quant_some(last, loop, t, nu, ds, bs),
            mrun_quant_lone(last, loop, t, nu, ds, bs))),
        Equal.sym(Bool, quant_finite(nu, Formula.QOne{}, d, p),
          Bool.and(quant_finite(nu, Formula.QSome{}, d, p), quant_finite(nu, Formula.QLone{}, d, p)),
          quant_one_eq_some_and_lone(nu, d, p)))
    case Formula.QLone{}: mrun_quant_lone(last, loop, t, nu, ds, bs)

def get_extract_dom_col(+nu: Nat, +m: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), m), +u: FinLib.At(nu), +s: FinLib.At(m)) ->
    {FinLib.get(Bool, m, extract_dom_col(nu, m, dms, u), s) ==
     FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), m, dms, s), u) : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, extract_dom_col(nu, 0n, dms, u), s) ==
         FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), 0n, dms, s), u) : Bool}, s)
    case 1n+mp:
      match dms:
        case FinLib.Cell{_, tl}:
          match s:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{sp}: get_extract_dom_col(nu, mp, tl, u, sp)

def sigs_at_t_transpose_go(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last), +t: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last),
    +k: Nat, +us: FinLib.Vec(FinLib.At(nu), k), +i: FinLib.At(k)) ->
    {FinLib.get(Bool, k, sigs_at_t(last, loop, t, k, transpose_dom_go(nu, last, dms, k, us)), i) ==
     FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, Lifetime.slot_at(last, loop, t)),
       FinLib.get(FinLib.At(nu), k, us, i)) : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, sigs_at_t(last, loop, t, 0n, transpose_dom_go(nu, last, dms, 0n, us)), i) ==
         FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, Lifetime.slot_at(last, loop, t)),
           FinLib.get(FinLib.At(nu), 0n, us, i)) : Bool}, i)
    case 1n+kp:
      match us:
        case FinLib.Cell{u, tl}:
          match i:
            case FinLib.ZeroIndex{}:
              get_extract_dom_col(nu, 1n+last, dms, u, Lifetime.slot_at(last, loop, t))
            case FinLib.NextIndex{ip}:
              sigs_at_t_transpose_go(nu, last, loop, t, dms, kp, tl, ip)

def sigs_at_t_transpose(+nu: Nat, +last: Nat, +loop: FinLib.At(1n+last), +t: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), 1n+last)) ->
    {sigs_at_t(last, loop, t, nu, transpose_dom(nu, last, dms)) ==
     FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, Lifetime.slot_at(last, loop, t)) :
     FinLib.Vec(Bool, nu)}:
  FinLib.vec_bool_ext(nu,
    sigs_at_t(last, loop, t, nu, transpose_dom(nu, last, dms)),
    FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, Lifetime.slot_at(last, loop, t)),
    +u =>
      Equal.trans(Bool,
        FinLib.get(Bool, nu, sigs_at_t(last, loop, t, nu, transpose_dom(nu, last, dms)), u),
        FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, Lifetime.slot_at(last, loop, t)),
          FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), u)),
        FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, Lifetime.slot_at(last, loop, t)), u),
        sigs_at_t_transpose_go(nu, last, loop, t, dms, nu, FinLib.indices(nu), u),
        Equal.cong(FinLib.At(nu), Bool,
          x => FinLib.get(Bool, nu,
                 FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, Lifetime.slot_at(last, loop, t)), x),
          FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), u), u, get_indices(nu, u))))

# Slot-dispatch correctness via or_matching (clean O(1)-lemma proof, no nodup machinery).
def or_matching(+n: Nat, +k: Nat, +idxs: FinLib.Vec(FinLib.At(n), k),
    +vals: FinLib.Vec(Bool, k), +r: FinLib.At(n)) -> Bool:
  match k:
    case 0n: False{}
    case 1n+kp:
      match idxs vals:
        case FinLib.Cell{s, ts} FinLib.Cell{v, tv}:
          Bool.or(Bool.and(FinLib.fin_eq(n, s, r), v), or_matching(n, kp, ts, tv, r))

def mrun_dispatch_let_go(+last: Nat, +loop: FinLib.At(1n+last), +t: Nat,
    +k: Nat, +idxs: FinLib.Vec(FinLib.At(1n+last), k), +ms: FinLib.Vec(Machine.MSpec<last>, k)) ->
    {Machine.mrun(last, loop, dispatch_let_go(last, k, idxs, ms), t) ==
     or_matching(1n+last, k, idxs, mruns_at_t(last, loop, t, k, ms), Lifetime.slot_at(last, loop, t)) : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match idxs ms:
        case FinLib.Cell{s, ts} FinLib.Cell{hm, tm}:
          +r = Lifetime.slot_at(last, loop, t)
          +hhead = Equal.trans(Bool,
            Machine.mrun(last, loop,
              Machine.MAnd{Machine.MSig{Environment.singleton_mask(1n+last, s)}, hm}, t),
            Bool.and(Lifetime.sig_at(last, loop, Environment.singleton_mask(1n+last, s), t),
              Machine.mrun(last, loop, hm, t)),
            Bool.and(FinLib.fin_eq(1n+last, s, r), Machine.mrun(last, loop, hm, t)),
            mrun_sig_and(last, loop, Environment.singleton_mask(1n+last, s), hm, t),
            Equal.cong(Bool, Bool, x => Bool.and(x, Machine.mrun(last, loop, hm, t)),
              FinLib.get(Bool, 1n+last, Environment.singleton_mask(1n+last, s), r),
              FinLib.fin_eq(1n+last, s, r),
              Environment.get_singleton_mask(1n+last, s, r)))
          Equal.trans(Bool,
            Machine.mrun(last, loop,
              Machine.MOr{
                Machine.MAnd{Machine.MSig{Environment.singleton_mask(1n+last, s)}, hm},
                dispatch_let_go(last, kp, ts, tm)}, t),
            Bool.or(
              Machine.mrun(last, loop,
                Machine.MAnd{Machine.MSig{Environment.singleton_mask(1n+last, s)}, hm}, t),
              Machine.mrun(last, loop, dispatch_let_go(last, kp, ts, tm), t)),
            Bool.or(Bool.and(FinLib.fin_eq(1n+last, s, r), Machine.mrun(last, loop, hm, t)),
              or_matching(1n+last, kp, ts, mruns_at_t(last, loop, t, kp, tm), r)),
            Machine.mrun_or(last, loop,
              Machine.MAnd{Machine.MSig{Environment.singleton_mask(1n+last, s)}, hm},
              dispatch_let_go(last, kp, ts, tm), t),
            Lifetime.bool_or_congr(
              Machine.mrun(last, loop,
                Machine.MAnd{Machine.MSig{Environment.singleton_mask(1n+last, s)}, hm}, t),
              Bool.and(FinLib.fin_eq(1n+last, s, r), Machine.mrun(last, loop, hm, t)),
              Machine.mrun(last, loop, dispatch_let_go(last, kp, ts, tm), t),
              or_matching(1n+last, kp, ts, mruns_at_t(last, loop, t, kp, tm), r),
              hhead, mrun_dispatch_let_go(last, loop, t, kp, ts, tm)))

def or_matching_map_next_zero(+p: Nat, +k: Nat, +xs: FinLib.Vec(FinLib.At(p), k),
    +vals: FinLib.Vec(Bool, k)) ->
    {or_matching(1n+p, k, FinLib.vec_map_next(p, k, xs), vals, FinLib.ZeroIndex{}) == False{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match xs vals:
        case FinLib.Cell{_, tx} FinLib.Cell{_, tv}:
          or_matching_map_next_zero(p, kp, tx, tv)

def or_matching_map_next_succ(+p: Nat, +k: Nat, +xs: FinLib.Vec(FinLib.At(p), k),
    +vals: FinLib.Vec(Bool, k), +rp: FinLib.At(p)) ->
    {or_matching(1n+p, k, FinLib.vec_map_next(p, k, xs), vals, FinLib.NextIndex{rp}) ==
     or_matching(p, k, xs, vals, rp) : Bool}:
  match k:
    case 0n: {==}
    case 1n+kp:
      match xs vals:
        case FinLib.Cell{hx, tx} FinLib.Cell{hv, tv}:
          Equal.cong(Bool, Bool, x => Bool.or(Bool.and(FinLib.fin_eq(p, hx, rp), hv), x),
            or_matching(1n+p, kp, FinLib.vec_map_next(p, kp, tx), tv, FinLib.NextIndex{rp}),
            or_matching(p, kp, tx, tv, rp),
            or_matching_map_next_succ(p, kp, tx, tv, rp))

def or_matching_indices(+n: Nat, +vals: FinLib.Vec(Bool, n), +r: FinLib.At(n)) ->
    {or_matching(n, n, FinLib.indices(n), vals, r) == FinLib.get(Bool, n, vals, r) : Bool}:
  match n:
    case 0n:
      Empty.absurd({or_matching(0n, 0n, FinLib.indices(0n), vals, r) == FinLib.get(Bool, 0n, vals, r) : Bool}, r)
    case 1n+p:
      match vals:
        case FinLib.Cell{hv, tv}:
          match r:
            case FinLib.ZeroIndex{}:
              Equal.trans(Bool,
                Bool.or(hv, or_matching(1n+p, p, FinLib.vec_map_next(p, p, FinLib.indices(p)), tv, FinLib.ZeroIndex{})),
                Bool.or(hv, False{}), hv,
                Equal.cong(Bool, Bool, x => Bool.or(hv, x),
                  or_matching(1n+p, p, FinLib.vec_map_next(p, p, FinLib.indices(p)), tv, FinLib.ZeroIndex{}),
                  False{}, or_matching_map_next_zero(p, p, FinLib.indices(p), tv)),
                bool_or_false_r(hv))
            case FinLib.NextIndex{rp}:
              Equal.trans(Bool,
                or_matching(1n+p, p, FinLib.vec_map_next(p, p, FinLib.indices(p)), tv, FinLib.NextIndex{rp}),
                or_matching(p, p, FinLib.indices(p), tv, rp), FinLib.get(Bool, p, tv, rp),
                or_matching_map_next_succ(p, p, FinLib.indices(p), tv, rp),
                or_matching_indices(p, tv, rp))

def mrun_dispatch_let(+last: Nat, +loop: FinLib.At(1n+last),
    +ms: FinLib.Vec(Machine.MSpec<last>, 1n+last), +t: Nat) ->
    {Machine.mrun(last, loop, dispatch_let(last, ms), t) ==
     FinLib.get(Bool, 1n+last, mruns_at_t(last, loop, t, 1n+last, ms),
       Lifetime.slot_at(last, loop, t)) : Bool}:
  Equal.trans(Bool,
    Machine.mrun(last, loop, dispatch_let(last, ms), t),
    or_matching(1n+last, 1n+last, FinLib.indices(1n+last),
      mruns_at_t(last, loop, t, 1n+last, ms), Lifetime.slot_at(last, loop, t)),
    FinLib.get(Bool, 1n+last, mruns_at_t(last, loop, t, 1n+last, ms),
      Lifetime.slot_at(last, loop, t)),
    mrun_dispatch_let_go(last, loop, t, 1n+last, FinLib.indices(1n+last), ms),
    or_matching_indices(1n+last, mruns_at_t(last, loop, t, 1n+last, ms),
      Lifetime.slot_at(last, loop, t)))

def get_let_envs_one(+nu: Nat, +e: Environment.ListEnv<nu>, +k: Nat,
    +dms: FinLib.Vec(FinLib.Vec(Bool, nu), k), +i: FinLib.At(k)) ->
    {FinLib.get(Environment.ListEnv<nu>, k, Formula.let_envs_one(nu, e, k, dms), i) ==
     Environment.push_list_env(nu, e, FinLib.get(FinLib.Vec(Bool, nu), k, dms, i)) :
     Environment.ListEnv<nu>}:
  match k:
    case 0n:
      Empty.absurd(
        {FinLib.get(Environment.ListEnv<nu>, 0n, Formula.let_envs_one(nu, e, 0n, dms), i) ==
         Environment.push_list_env(nu, e, FinLib.get(FinLib.Vec(Bool, nu), 0n, dms, i)) :
         Environment.ListEnv<nu>}, i)
    case 1n+kp:
      match dms:
        case FinLib.Cell{_, td}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{ip}: get_let_envs_one(nu, e, kp, td, ip)

# ---------------------------------------------------------------------------
# Section 5: Law 16 (core_finite_agrees) across all 12 CoreFormula constructors
# ---------------------------------------------------------------------------

# [proof->req~behavioral-finite-checker~1]
def eval_core_atom(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +a: Formula.AtomRef, +t: Nat) ->
    {eval_core_machine(nc, nu, last, ctx, env, Formula.CAtom{a}, t) ==
     Lifetime.sig_at(last, Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx)),
       Formula.eval_atom_sig(nc, nu, last, ctx, env, a), t) : Bool}:
  Machine.mrun_sig(last, Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx)),
    Formula.eval_atom_sig(nc, nu, last, ctx, env, a), t)

# [proof->req~behavioral-finite-checker~1]
def eval_core_truth(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +t: Nat) ->
    {eval_core_machine(nc, nu, last, ctx, env, Formula.CTruth{}, t) == True{} : Bool}:
  Machine.mrun_const(last, Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx)), True{}, t)

# [proof->req~behavioral-finite-checker~1]
def eval_core_not(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.CoreFormula, +t: Nat) ->
    {eval_core_machine(nc, nu, last, ctx, env, Formula.CNot{p}, t) ==
     Bool.not(eval_core_machine(nc, nu, last, ctx, env, p, t)) : Bool}:
  +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
  Equal.trans(Bool,
    eval_core_machine(nc, nu, last, ctx, env, Formula.CNot{p}, t),
    Machine.mrun(last, lp, Machine.MNot{compile_core_machine(nc, nu, last, ctx, env, p)}, t),
    Bool.not(eval_core_machine(nc, nu, last, ctx, env, p, t)),
    Equal.cong(Machine.MSpec<last>, Bool, m => Machine.mrun(last, lp, m, t),
      compile_core_machine(nc, nu, last, ctx, env, Formula.CNot{p}),
      Machine.MNot{compile_core_machine(nc, nu, last, ctx, env, p)},
      head_map_munary_len1(last, U_Not{}, compile_core_list(nc, nu, last, ctx, p, env <> Nil{}),
        compile_core_list_len(nc, nu, last, ctx, p, env <> Nil{}))),
    Machine.mrun_not(last, lp, compile_core_machine(nc, nu, last, ctx, env, p), t))

# [proof->req~behavioral-finite-checker~1]
def eval_core_and(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.CoreFormula, +q: Formula.CoreFormula, +t: Nat) ->
    {eval_core_machine(nc, nu, last, ctx, env, Formula.CAnd{p, q}, t) ==
     Bool.and(eval_core_machine(nc, nu, last, ctx, env, p, t),
       eval_core_machine(nc, nu, last, ctx, env, q, t)) : Bool}:
  +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
  +mp = compile_core_machine(nc, nu, last, ctx, env, p)
  +mq = compile_core_machine(nc, nu, last, ctx, env, q)
  Equal.trans(Bool,
    eval_core_machine(nc, nu, last, ctx, env, Formula.CAnd{p, q}, t),
    Machine.mrun(last, lp, Machine.MAnd{mp, mq}, t),
    Bool.and(Machine.mrun(last, lp, mp, t), Machine.mrun(last, lp, mq, t)),
    Equal.cong(Machine.MSpec<last>, Bool, m => Machine.mrun(last, lp, m, t),
      compile_core_machine(nc, nu, last, ctx, env, Formula.CAnd{p, q}), Machine.MAnd{mp, mq},
      head_zip_mbin_len1(last, B_And{},
        compile_core_list(nc, nu, last, ctx, p, env <> Nil{}),
        compile_core_list(nc, nu, last, ctx, q, env <> Nil{}),
        compile_core_list_len(nc, nu, last, ctx, p, env <> Nil{}),
        compile_core_list_len(nc, nu, last, ctx, q, env <> Nil{}))),
    Machine.mrun_and(last, lp, mp, mq, t))

# [proof->req~behavioral-finite-checker~1]
def eval_core_or(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.CoreFormula, +q: Formula.CoreFormula, +t: Nat) ->
    {eval_core_machine(nc, nu, last, ctx, env, Formula.COr{p, q}, t) ==
     Bool.or(eval_core_machine(nc, nu, last, ctx, env, p, t),
       eval_core_machine(nc, nu, last, ctx, env, q, t)) : Bool}:
  +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
  +mp = compile_core_machine(nc, nu, last, ctx, env, p)
  +mq = compile_core_machine(nc, nu, last, ctx, env, q)
  Equal.trans(Bool,
    eval_core_machine(nc, nu, last, ctx, env, Formula.COr{p, q}, t),
    Machine.mrun(last, lp, Machine.MOr{mp, mq}, t),
    Bool.or(Machine.mrun(last, lp, mp, t), Machine.mrun(last, lp, mq, t)),
    Equal.cong(Machine.MSpec<last>, Bool, m => Machine.mrun(last, lp, m, t),
      compile_core_machine(nc, nu, last, ctx, env, Formula.COr{p, q}), Machine.MOr{mp, mq},
      head_zip_mbin_len1(last, B_Or{},
        compile_core_list(nc, nu, last, ctx, p, env <> Nil{}),
        compile_core_list(nc, nu, last, ctx, q, env <> Nil{}),
        compile_core_list_len(nc, nu, last, ctx, p, env <> Nil{}),
        compile_core_list_len(nc, nu, last, ctx, q, env <> Nil{}))),
    Machine.mrun_or(last, lp, mp, mq, t))

# [proof->req~behavioral-finite-checker~1]
def eval_core_next(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.CoreFormula, +t: Nat) ->
    {eval_core_machine(nc, nu, last, ctx, env, Formula.CNext{p}, t) ==
     eval_core_machine(nc, nu, last, ctx, env, p, 1n+t) : Bool}:
  +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
  Equal.trans(Bool,
    eval_core_machine(nc, nu, last, ctx, env, Formula.CNext{p}, t),
    Machine.mrun(last, lp, Machine.MNext{compile_core_machine(nc, nu, last, ctx, env, p)}, t),
    eval_core_machine(nc, nu, last, ctx, env, p, 1n+t),
    Equal.cong(Machine.MSpec<last>, Bool, m => Machine.mrun(last, lp, m, t),
      compile_core_machine(nc, nu, last, ctx, env, Formula.CNext{p}),
      Machine.MNext{compile_core_machine(nc, nu, last, ctx, env, p)},
      head_map_munary_len1(last, U_Next{}, compile_core_list(nc, nu, last, ctx, p, env <> Nil{}),
        compile_core_list_len(nc, nu, last, ctx, p, env <> Nil{}))),
    Machine.mrun_next(last, lp, compile_core_machine(nc, nu, last, ctx, env, p), t))

def eval_core_prev_rhs(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.CoreFormula, +t: Nat) -> Bool:
  match t:
    case 0n: False{}
    case 1n+tp: eval_core_machine(nc, nu, last, ctx, env, p, tp)

def eval_core_since_rhs(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.CoreFormula, +q: Formula.CoreFormula, +t: Nat) -> Bool:
  match t:
    case 0n: eval_core_machine(nc, nu, last, ctx, env, q, 0n)
    case 1n+tp:
      Bool.or(eval_core_machine(nc, nu, last, ctx, env, q, 1n+tp),
        Bool.and(eval_core_machine(nc, nu, last, ctx, env, p, 1n+tp),
          eval_core_machine(nc, nu, last, ctx, env, Formula.CSince{p, q}, tp)))

# [proof->req~behavioral-past-verification~1]
# [proof->req~behavioral-past-formulas~1]
def eval_core_previous(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.CoreFormula, +t: Nat) ->
    {eval_core_machine(nc, nu, last, ctx, env, Formula.CPrevious{p}, t) ==
     eval_core_prev_rhs(nc, nu, last, ctx, env, p, t) : Bool}:
  match t:
    case 0n:
      +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
      +mp = compile_core_machine(nc, nu, last, ctx, env, p)
      +h0 = Equal.cong(Machine.MSpec<last>, Bool, m => Machine.mrun(last, lp, m, 0n),
        compile_core_machine(nc, nu, last, ctx, env, Formula.CPrevious{p}), Machine.MPrev{mp},
        head_map_munary_len1(last, U_Prev{}, compile_core_list(nc, nu, last, ctx, p, env <> Nil{}),
          compile_core_list_len(nc, nu, last, ctx, p, env <> Nil{})))
      Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CPrevious{p}, 0n),
        Machine.mrun(last, lp, Machine.MPrev{mp}, 0n), False{}, h0,
        Machine.machine_previous_zero(last, lp, mp))
    case 1n+tp:
      +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
      +mp = compile_core_machine(nc, nu, last, ctx, env, p)
      +h0 = Equal.cong(Machine.MSpec<last>, Bool, m => Machine.mrun(last, lp, m, 1n+tp),
        compile_core_machine(nc, nu, last, ctx, env, Formula.CPrevious{p}), Machine.MPrev{mp},
        head_map_munary_len1(last, U_Prev{}, compile_core_list(nc, nu, last, ctx, p, env <> Nil{}),
          compile_core_list_len(nc, nu, last, ctx, p, env <> Nil{})))
      Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CPrevious{p}, 1n+tp),
        Machine.mrun(last, lp, Machine.MPrev{mp}, 1n+tp), Machine.mrun(last, lp, mp, tp), h0,
        Machine.machine_previous_succ(last, lp, mp, tp))

# [proof->req~behavioral-past-verification~1]
# [proof->req~behavioral-past-formulas~1]
def eval_core_since(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.CoreFormula, +q: Formula.CoreFormula, +t: Nat) ->
    {eval_core_machine(nc, nu, last, ctx, env, Formula.CSince{p, q}, t) ==
     eval_core_since_rhs(nc, nu, last, ctx, env, p, q, t) : Bool}:
  match t:
    case 0n:
      +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
      +mp = compile_core_machine(nc, nu, last, ctx, env, p)
      +mq = compile_core_machine(nc, nu, last, ctx, env, q)
      +hc = head_zip_mbin_len1(last, B_Since{},
        compile_core_list(nc, nu, last, ctx, p, env <> Nil{}),
        compile_core_list(nc, nu, last, ctx, q, env <> Nil{}),
        compile_core_list_len(nc, nu, last, ctx, p, env <> Nil{}),
        compile_core_list_len(nc, nu, last, ctx, q, env <> Nil{}))
      +h0 = Equal.cong(Machine.MSpec<last>, Bool, m => Machine.mrun(last, lp, m, 0n),
        compile_core_machine(nc, nu, last, ctx, env, Formula.CSince{p, q}), Machine.MSince{mp, mq}, hc)
      Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CSince{p, q}, 0n),
        Machine.mrun(last, lp, Machine.MSince{mp, mq}, 0n), Machine.mrun(last, lp, mq, 0n),
        h0, Machine.machine_since_zero(last, lp, mp, mq))
    case 1n+tp:
      +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
      +mp = compile_core_machine(nc, nu, last, ctx, env, p)
      +mq = compile_core_machine(nc, nu, last, ctx, env, q)
      +hc = head_zip_mbin_len1(last, B_Since{},
        compile_core_list(nc, nu, last, ctx, p, env <> Nil{}),
        compile_core_list(nc, nu, last, ctx, q, env <> Nil{}),
        compile_core_list_len(nc, nu, last, ctx, p, env <> Nil{}),
        compile_core_list_len(nc, nu, last, ctx, q, env <> Nil{}))
      +h0 = Equal.cong(Machine.MSpec<last>, Bool, m => Machine.mrun(last, lp, m, 1n+tp),
        compile_core_machine(nc, nu, last, ctx, env, Formula.CSince{p, q}), Machine.MSince{mp, mq}, hc)
      Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CSince{p, q}, 1n+tp),
        Bool.or(Machine.mrun(last, lp, mq, 1n+tp),
          Bool.and(Machine.mrun(last, lp, mp, 1n+tp),
            Machine.mrun(last, lp, Machine.MSince{mp, mq}, tp))),
        Bool.or(Machine.mrun(last, lp, mq, 1n+tp),
          Bool.and(Machine.mrun(last, lp, mp, 1n+tp),
            eval_core_machine(nc, nu, last, ctx, env, Formula.CSince{p, q}, tp))),
        Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CSince{p, q}, 1n+tp),
          Machine.mrun(last, lp, Machine.MSince{mp, mq}, 1n+tp),
          Bool.or(Machine.mrun(last, lp, mq, 1n+tp),
            Bool.and(Machine.mrun(last, lp, mp, 1n+tp),
              Machine.mrun(last, lp, Machine.MSince{mp, mq}, tp))),
          h0, Machine.machine_since_succ(last, lp, mp, mq, tp)),
        Equal.cong(Machine.MSpec<last>, Bool,
          m => Bool.or(Machine.mrun(last, lp, mq, 1n+tp),
                 Bool.and(Machine.mrun(last, lp, mp, 1n+tp), Machine.mrun(last, lp, m, tp))),
          Machine.MSince{mp, mq},
          compile_core_machine(nc, nu, last, ctx, env, Formula.CSince{p, q}),
          Equal.sym(Machine.MSpec<last>,
            compile_core_machine(nc, nu, last, ctx, env, Formula.CSince{p, q}),
            Machine.MSince{mp, mq}, hc)))

# [proof->req~behavioral-finite-checker~1]
# [proof->req~behavioral-past-verification~1]
def eval_core_until(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.CoreFormula, +q: Formula.CoreFormula, +t: Nat) ->
    {eval_core_machine(nc, nu, last, ctx, env, Formula.CUntil{p, q}, t) ==
     Bool.or(eval_core_machine(nc, nu, last, ctx, env, q, t),
       Bool.and(eval_core_machine(nc, nu, last, ctx, env, p, t),
         eval_core_machine(nc, nu, last, ctx, env, Formula.CUntil{p, q}, 1n+t))) : Bool}:
  +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
  +mp = compile_core_machine(nc, nu, last, ctx, env, p)
  +mq = compile_core_machine(nc, nu, last, ctx, env, q)
  +hc = head_zip_mbin_len1(last, B_Until{},
    compile_core_list(nc, nu, last, ctx, p, env <> Nil{}),
    compile_core_list(nc, nu, last, ctx, q, env <> Nil{}),
    compile_core_list_len(nc, nu, last, ctx, p, env <> Nil{}),
    compile_core_list_len(nc, nu, last, ctx, q, env <> Nil{}))
  Equal.trans(Bool,
    eval_core_machine(nc, nu, last, ctx, env, Formula.CUntil{p, q}, t),
    Bool.or(Machine.mrun(last, lp, mq, t),
      Bool.and(Machine.mrun(last, lp, mp, t), Machine.mrun(last, lp, Machine.MUntil{mp, mq}, 1n+t))),
    Bool.or(Machine.mrun(last, lp, mq, t),
      Bool.and(Machine.mrun(last, lp, mp, t),
        eval_core_machine(nc, nu, last, ctx, env, Formula.CUntil{p, q}, 1n+t))),
    Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CUntil{p, q}, t),
      Machine.mrun(last, lp, Machine.MUntil{mp, mq}, t),
      Bool.or(Machine.mrun(last, lp, mq, t),
        Bool.and(Machine.mrun(last, lp, mp, t), Machine.mrun(last, lp, Machine.MUntil{mp, mq}, 1n+t))),
      Equal.cong(Machine.MSpec<last>, Bool, m => Machine.mrun(last, lp, m, t),
        compile_core_machine(nc, nu, last, ctx, env, Formula.CUntil{p, q}), Machine.MUntil{mp, mq}, hc),
      Machine.machine_run_until_unfold(last, lp, mp, mq, t)),
    Equal.cong(Machine.MSpec<last>, Bool,
      m => Bool.or(Machine.mrun(last, lp, mq, t),
             Bool.and(Machine.mrun(last, lp, mp, t), Machine.mrun(last, lp, m, 1n+t))),
      Machine.MUntil{mp, mq}, compile_core_machine(nc, nu, last, ctx, env, Formula.CUntil{p, q}),
      Equal.sym(Machine.MSpec<last>,
        compile_core_machine(nc, nu, last, ctx, env, Formula.CUntil{p, q}),
        Machine.MUntil{mp, mq}, hc)))

def mrun_always_unfold(+last: Nat, +loop: FinLib.At(1n+last),
    +m: Machine.MSpec<last>, +t: Nat) ->
    {Machine.mrun(last, loop, Machine.MAlways{m}, t) ==
     Bool.and(Machine.mrun(last, loop, m, t), Machine.mrun(last, loop, Machine.MAlways{m}, 1n+t)) : Bool}:
  +u = as_mspec(last, Machine.MUntil{Machine.MConst{True{}}, Machine.MNot{m}})
  Equal.trans(Bool,
    Machine.mrun(last, loop, Machine.MAlways{m}, t),
    Bool.not(Bool.or(Bool.not(Machine.mrun(last, loop, m, t)),
      Bool.and(True{}, Machine.mrun(last, loop, u, 1n+t)))),
    Bool.and(Machine.mrun(last, loop, m, t), Machine.mrun(last, loop, Machine.MAlways{m}, 1n+t)),
    Equal.trans(Bool, Machine.mrun(last, loop, Machine.MAlways{m}, t),
      Bool.not(Machine.mrun(last, loop, u, t)),
      Bool.not(Bool.or(Bool.not(Machine.mrun(last, loop, m, t)),
        Bool.and(True{}, Machine.mrun(last, loop, u, 1n+t)))),
      Machine.mrun_always_eq_not_until(last, loop, m, t),
      Equal.cong(Bool, Bool, Bool.not, Machine.mrun(last, loop, u, t),
        Bool.or(Bool.not(Machine.mrun(last, loop, m, t)),
          Bool.and(True{}, Machine.mrun(last, loop, u, 1n+t))),
        Equal.trans(Bool, Machine.mrun(last, loop, u, t),
          Bool.or(Machine.mrun(last, loop, Machine.MNot{m}, t),
            Bool.and(Machine.mrun(last, loop, Machine.MConst{True{}}, t),
              Machine.mrun(last, loop, u, 1n+t))),
          Bool.or(Bool.not(Machine.mrun(last, loop, m, t)),
            Bool.and(True{}, Machine.mrun(last, loop, u, 1n+t))),
          Machine.machine_run_until_unfold(last, loop, Machine.MConst{True{}}, Machine.MNot{m}, t),
          Lifetime.bool_or_congr(
            Machine.mrun(last, loop, Machine.MNot{m}, t), Bool.not(Machine.mrun(last, loop, m, t)),
            Bool.and(Machine.mrun(last, loop, Machine.MConst{True{}}, t), Machine.mrun(last, loop, u, 1n+t)),
            Bool.and(True{}, Machine.mrun(last, loop, u, 1n+t)),
            Machine.mrun_not(last, loop, m, t),
            Equal.cong(Bool, Bool, x => Bool.and(x, Machine.mrun(last, loop, u, 1n+t)),
              Machine.mrun(last, loop, Machine.MConst{True{}}, t), True{},
              Machine.mrun_const(last, loop, True{}, t)))))),
    Equal.trans(Bool,
      Bool.not(Bool.or(Bool.not(Machine.mrun(last, loop, m, t)), Machine.mrun(last, loop, u, 1n+t))),
      Bool.and(Bool.not(Bool.not(Machine.mrun(last, loop, m, t))),
        Bool.not(Machine.mrun(last, loop, u, 1n+t))),
      Bool.and(Machine.mrun(last, loop, m, t), Machine.mrun(last, loop, Machine.MAlways{m}, 1n+t)),
      bool_not_or(Bool.not(Machine.mrun(last, loop, m, t)), Machine.mrun(last, loop, u, 1n+t)),
      Lifetime.bool_and_congr(
        Bool.not(Bool.not(Machine.mrun(last, loop, m, t))), Machine.mrun(last, loop, m, t),
        Bool.not(Machine.mrun(last, loop, u, 1n+t)), Machine.mrun(last, loop, Machine.MAlways{m}, 1n+t),
        bool_not_not(Machine.mrun(last, loop, m, t)),
        Equal.sym(Bool, Machine.mrun(last, loop, Machine.MAlways{m}, 1n+t),
          Bool.not(Machine.mrun(last, loop, u, 1n+t)),
          Machine.mrun_always_eq_not_until(last, loop, m, 1n+t)))))

def weak_until_or_step(+p: Bool, +q: Bool, +u: Bool, +g: Bool) ->
    {Bool.or(Bool.or(q, Bool.and(p, u)), Bool.and(p, g)) ==
     Bool.or(q, Bool.and(p, Bool.or(u, g))) : Bool}:
  match p q u g:
    case False{} False{} _ _: {==}
    case False{} True{} _ _: {==}
    case True{} False{} False{} False{}: {==}
    case True{} False{} False{} True{}: {==}
    case True{} False{} True{} False{}: {==}
    case True{} False{} True{} True{}: {==}
    case True{} True{} _ _: {==}

# [proof->req~behavioral-finite-checker~1]
def eval_core_weak_until(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +p: Formula.CoreFormula, +q: Formula.CoreFormula, +t: Nat) ->
    {eval_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}, t) ==
     Bool.or(eval_core_machine(nc, nu, last, ctx, env, q, t),
       Bool.and(eval_core_machine(nc, nu, last, ctx, env, p, t),
         eval_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}, 1n+t))) : Bool}:
  +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
  +mp = compile_core_machine(nc, nu, last, ctx, env, p)
  +mq = compile_core_machine(nc, nu, last, ctx, env, q)
  +mw = as_mspec(last, Machine.MOr{Machine.MUntil{mp, mq}, Machine.MAlways{mp}})
  +hc = head_zip_mbin_len1(last, B_WeakUntil{},
    compile_core_list(nc, nu, last, ctx, p, env <> Nil{}),
    compile_core_list(nc, nu, last, ctx, q, env <> Nil{}),
    compile_core_list_len(nc, nu, last, ctx, p, env <> Nil{}),
    compile_core_list_len(nc, nu, last, ctx, q, env <> Nil{}))
  +vp = Machine.mrun(last, lp, mp, t)
  +vq = Machine.mrun(last, lp, mq, t)
  +vu = Machine.mrun(last, lp, Machine.MUntil{mp, mq}, 1n+t)
  +vg = Machine.mrun(last, lp, Machine.MAlways{mp}, 1n+t)
  +h0 = Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}, t),
    Machine.mrun(last, lp, mw, t),
    Bool.or(Machine.mrun(last, lp, Machine.MUntil{mp, mq}, t),
      Machine.mrun(last, lp, Machine.MAlways{mp}, t)),
    Equal.cong(Machine.MSpec<last>, Bool, m => Machine.mrun(last, lp, m, t),
      compile_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}), mw, hc),
    Machine.mrun_or(last, lp, Machine.MUntil{mp, mq}, Machine.MAlways{mp}, t))
  +hnext = Equal.trans(Bool, Bool.or(vu, vg), Machine.mrun(last, lp, mw, 1n+t),
    eval_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}, 1n+t),
    Equal.sym(Bool, Machine.mrun(last, lp, mw, 1n+t), Bool.or(vu, vg),
      Machine.mrun_or(last, lp, Machine.MUntil{mp, mq}, Machine.MAlways{mp}, 1n+t)),
    Equal.cong(Machine.MSpec<last>, Bool, m => Machine.mrun(last, lp, m, 1n+t),
      mw, compile_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}),
      Equal.sym(Machine.MSpec<last>,
        compile_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}), mw, hc)))
  Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}, t),
    Bool.or(vq, Bool.and(vp, Bool.or(vu, vg))),
    Bool.or(vq, Bool.and(vp, eval_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}, 1n+t))),
    Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}, t),
      Bool.or(Bool.or(vq, Bool.and(vp, vu)), Bool.and(vp, vg)),
      Bool.or(vq, Bool.and(vp, Bool.or(vu, vg))),
      Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}, t),
        Bool.or(Machine.mrun(last, lp, Machine.MUntil{mp, mq}, t),
          Machine.mrun(last, lp, Machine.MAlways{mp}, t)),
        Bool.or(Bool.or(vq, Bool.and(vp, vu)), Bool.and(vp, vg)),
        h0,
        Lifetime.bool_or_congr(
          Machine.mrun(last, lp, Machine.MUntil{mp, mq}, t), Bool.or(vq, Bool.and(vp, vu)),
          Machine.mrun(last, lp, Machine.MAlways{mp}, t), Bool.and(vp, vg),
          Machine.machine_run_until_unfold(last, lp, mp, mq, t),
          mrun_always_unfold(last, lp, mp, t))),
      weak_until_or_step(vp, vq, vu, vg)),
    Equal.cong(Bool, Bool, x => Bool.or(vq, Bool.and(vp, x)), Bool.or(vu, vg),
      eval_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}, 1n+t), hnext))

# [proof->req~behavioral-finite-checker~1]
def eval_core_quant(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +q: Formula.QuantKind, +dom: Formula.DomRef,
    +body: Formula.CoreFormula, +t: Nat) ->
    {eval_core_machine(nc, nu, last, ctx, env, Formula.CQuant{q, dom, body}, t) ==
     quant_finite(nu, q,
       FinLib.get(FinLib.Vec(Bool, nu), 1n+last, Formula.eval_dom_sig(nc, nu, last, ctx, env, dom),
         Lifetime.slot_at(last, Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx)), t)),
       eval_core_vec(nc, nu, last, ctx, body, t, nu,
         Formula.quant_envs_one(nu, env, nu, FinLib.indices(nu)))) : Bool}:
  +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
  +dms = Formula.eval_dom_sig(nc, nu, last, ctx, env, dom)
  +ds = transpose_dom(nu, last, dms)
  +qes = Formula.quant_envs_one(nu, env, nu, FinLib.indices(nu))
  +qlist = vec_to_list(Environment.ListEnv<nu>, nu, qes)
  +hnil = Equal.cong(List<&2, Environment.ListEnv<nu>>, Bool,
    es => Machine.mrun(last, lp, quant_machine(nu, last, q, ds,
            take_vec_mspec(last, nu, compile_core_list(nc, nu, last, ctx, body, es))), t),
    list_append(Environment.ListEnv<nu>, qlist, Nil{}), qlist,
    list_append_nil_r(Environment.ListEnv<nu>, qlist))
  Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CQuant{q, dom, body}, t),
    quant_finite(nu, q, sigs_at_t(last, lp, t, nu, ds),
      mruns_at_t(last, lp, t, nu,
        take_vec_mspec(last, nu, compile_core_list(nc, nu, last, ctx, body, qlist)))),
    quant_finite(nu, q, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, Lifetime.slot_at(last, lp, t)),
      eval_core_vec(nc, nu, last, ctx, body, t, nu, qes)),
    Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CQuant{q, dom, body}, t),
      Machine.mrun(last, lp, quant_machine(nu, last, q, ds,
        take_vec_mspec(last, nu, compile_core_list(nc, nu, last, ctx, body, qlist))), t),
      quant_finite(nu, q, sigs_at_t(last, lp, t, nu, ds),
        mruns_at_t(last, lp, t, nu,
          take_vec_mspec(last, nu, compile_core_list(nc, nu, last, ctx, body, qlist)))),
      hnil,
      mrun_quant_machine(nu, last, lp, t, q, ds,
        take_vec_mspec(last, nu, compile_core_list(nc, nu, last, ctx, body, qlist)))),
    bin_congr(FinLib.Vec(Bool, nu), FinLib.Vec(Bool, nu), Bool,
      sigs_at_t(last, lp, t, nu, ds),
      FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, Lifetime.slot_at(last, lp, t)),
      mruns_at_t(last, lp, t, nu,
        take_vec_mspec(last, nu, compile_core_list(nc, nu, last, ctx, body, qlist))),
      eval_core_vec(nc, nu, last, ctx, body, t, nu, qes),
      sigs_at_t_transpose(nu, last, lp, t, dms),
      compile_vec_to_list_mruns(nc, nu, last, ctx, body, t, nu, qes),
      d => p => quant_finite(nu, q, d, p)))

# [proof->req~behavioral-finite-checker~1]
def eval_core_let_set(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +dom: Formula.DomRef, +body: Formula.CoreFormula, +t: Nat) ->
    {eval_core_machine(nc, nu, last, ctx, env, Formula.CLetSet{dom, body}, t) ==
     eval_core_machine(nc, nu, last, ctx,
       Environment.push_list_env(nu, env,
         FinLib.get(FinLib.Vec(Bool, nu), 1n+last, Formula.eval_dom_sig(nc, nu, last, ctx, env, dom),
           Lifetime.slot_at(last, Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx)), t))),
       body, t) : Bool}:
  +lp = Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
  +s = Lifetime.slot_at(last, lp, t)
  +dms = Formula.eval_dom_sig(nc, nu, last, ctx, env, dom)
  +les = Formula.let_envs_one(nu, env, 1n+last, dms)
  +llist = vec_to_list(Environment.ListEnv<nu>, 1n+last, les)
  +hnil = Equal.cong(List<&2, Environment.ListEnv<nu>>, Bool,
    es => Machine.mrun(last, lp, dispatch_let(last,
            take_vec_mspec(last, 1n+last, compile_core_list(nc, nu, last, ctx, body, es))), t),
    list_append(Environment.ListEnv<nu>, llist, Nil{}), llist,
    list_append_nil_r(Environment.ListEnv<nu>, llist))
  Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CLetSet{dom, body}, t),
    FinLib.get(Bool, 1n+last, eval_core_vec(nc, nu, last, ctx, body, t, 1n+last, les), s),
    eval_core_machine(nc, nu, last, ctx,
      Environment.push_list_env(nu, env, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, s)), body, t),
    Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CLetSet{dom, body}, t),
      FinLib.get(Bool, 1n+last,
        mruns_at_t(last, lp, t, 1n+last,
          take_vec_mspec(last, 1n+last, compile_core_list(nc, nu, last, ctx, body, llist))), s),
      FinLib.get(Bool, 1n+last, eval_core_vec(nc, nu, last, ctx, body, t, 1n+last, les), s),
      Equal.trans(Bool, eval_core_machine(nc, nu, last, ctx, env, Formula.CLetSet{dom, body}, t),
        Machine.mrun(last, lp, dispatch_let(last,
          take_vec_mspec(last, 1n+last, compile_core_list(nc, nu, last, ctx, body, llist))), t),
        FinLib.get(Bool, 1n+last,
          mruns_at_t(last, lp, t, 1n+last,
            take_vec_mspec(last, 1n+last, compile_core_list(nc, nu, last, ctx, body, llist))), s),
        hnil,
        mrun_dispatch_let(last, lp,
          take_vec_mspec(last, 1n+last, compile_core_list(nc, nu, last, ctx, body, llist)), t)),
      Equal.cong(FinLib.Vec(Bool, 1n+last), Bool, v => FinLib.get(Bool, 1n+last, v, s),
        mruns_at_t(last, lp, t, 1n+last,
          take_vec_mspec(last, 1n+last, compile_core_list(nc, nu, last, ctx, body, llist))),
        eval_core_vec(nc, nu, last, ctx, body, t, 1n+last, les),
        compile_vec_to_list_mruns(nc, nu, last, ctx, body, t, 1n+last, les))),
    Equal.trans(Bool,
      FinLib.get(Bool, 1n+last, eval_core_vec(nc, nu, last, ctx, body, t, 1n+last, les), s),
      eval_core_machine(nc, nu, last, ctx, FinLib.get(Environment.ListEnv<nu>, 1n+last, les, s), body, t),
      eval_core_machine(nc, nu, last, ctx,
        Environment.push_list_env(nu, env, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, s)), body, t),
      get_eval_core_vec(nc, nu, last, ctx, body, t, 1n+last, les, s),
      Equal.cong(Environment.ListEnv<nu>, Bool, e => eval_core_machine(nc, nu, last, ctx, e, body, t),
        FinLib.get(Environment.ListEnv<nu>, 1n+last, les, s),
        Environment.push_list_env(nu, env, FinLib.get(FinLib.Vec(Bool, nu), 1n+last, dms, s)),
        get_let_envs_one(nu, env, 1n+last, dms, s))))

# Indexed semantic equation for Law 16 across all 12 CoreFormula constructors at every t : Nat.
# [impl->req~behavioral-finite-checker~1]
def CoreAgreesAt(-nc: Nat, -nu: Nat, -last: Nat, -ctx: Formula.ObsCtx<nc, nu, last>,
    -env: Environment.ListEnv<nu>, +c: Formula.CoreFormula, +t: Nat) -> Data:
  match c:
    case Formula.CAtom{a}:
      {eval_core_machine(nc, nu, last, ctx, env, Formula.CAtom{a}, t) ==
       Lifetime.sig_at(last, Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx)),
         Formula.eval_atom_sig(nc, nu, last, ctx, env, a), t) : Bool}
    case Formula.CTruth{}:
      {eval_core_machine(nc, nu, last, ctx, env, Formula.CTruth{}, t) == True{} : Bool}
    case Formula.CNot{p}:
      {eval_core_machine(nc, nu, last, ctx, env, Formula.CNot{p}, t) ==
       Bool.not(eval_core_machine(nc, nu, last, ctx, env, p, t)) : Bool}
    case Formula.CAnd{p, q}:
      {eval_core_machine(nc, nu, last, ctx, env, Formula.CAnd{p, q}, t) ==
       Bool.and(eval_core_machine(nc, nu, last, ctx, env, p, t),
         eval_core_machine(nc, nu, last, ctx, env, q, t)) : Bool}
    case Formula.COr{p, q}:
      {eval_core_machine(nc, nu, last, ctx, env, Formula.COr{p, q}, t) ==
       Bool.or(eval_core_machine(nc, nu, last, ctx, env, p, t),
         eval_core_machine(nc, nu, last, ctx, env, q, t)) : Bool}
    case Formula.CNext{p}:
      {eval_core_machine(nc, nu, last, ctx, env, Formula.CNext{p}, t) ==
       eval_core_machine(nc, nu, last, ctx, env, p, 1n+t) : Bool}
    case Formula.CUntil{p, q}:
      {eval_core_machine(nc, nu, last, ctx, env, Formula.CUntil{p, q}, t) ==
       Bool.or(eval_core_machine(nc, nu, last, ctx, env, q, t),
         Bool.and(eval_core_machine(nc, nu, last, ctx, env, p, t),
           eval_core_machine(nc, nu, last, ctx, env, Formula.CUntil{p, q}, 1n+t))) : Bool}
    case Formula.CWeakUntil{p, q}:
      {eval_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}, t) ==
       Bool.or(eval_core_machine(nc, nu, last, ctx, env, q, t),
         Bool.and(eval_core_machine(nc, nu, last, ctx, env, p, t),
           eval_core_machine(nc, nu, last, ctx, env, Formula.CWeakUntil{p, q}, 1n+t))) : Bool}
    case Formula.CPrevious{p}:
      {eval_core_machine(nc, nu, last, ctx, env, Formula.CPrevious{p}, t) ==
       eval_core_prev_rhs(nc, nu, last, ctx, env, p, t) : Bool}
    case Formula.CSince{p, q}:
      {eval_core_machine(nc, nu, last, ctx, env, Formula.CSince{p, q}, t) ==
       eval_core_since_rhs(nc, nu, last, ctx, env, p, q, t) : Bool}
    case Formula.CQuant{q, dom, body}:
      {eval_core_machine(nc, nu, last, ctx, env, Formula.CQuant{q, dom, body}, t) ==
       quant_finite(nu, q,
         FinLib.get(FinLib.Vec(Bool, nu), 1n+last, Formula.eval_dom_sig(nc, nu, last, ctx, env, dom),
           Lifetime.slot_at(last, Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx)), t)),
         eval_core_vec(nc, nu, last, ctx, body, t, nu,
           Formula.quant_envs_one(nu, env, nu, FinLib.indices(nu)))) : Bool}
    case Formula.CLetSet{dom, body}:
      {eval_core_machine(nc, nu, last, ctx, env, Formula.CLetSet{dom, body}, t) ==
       eval_core_machine(nc, nu, last, ctx,
         Environment.push_list_env(nu, env,
           FinLib.get(FinLib.Vec(Bool, nu), 1n+last, Formula.eval_dom_sig(nc, nu, last, ctx, env, dom),
             Lifetime.slot_at(last, Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx)), t))),
         body, t) : Bool}

# Law 16: eval_core_machine satisfies exact semantic equations for every CoreFormula at every t : Nat.
# [proof->req~behavioral-finite-checker~1]
# [proof->req~behavioral-past-verification~1]
# [proof->req~behavioral-past-formulas~1]
def core_finite_agrees(+nc: Nat, +nu: Nat, +last: Nat, +ctx: Formula.ObsCtx<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +c: Formula.CoreFormula, +t: Nat) ->
    CoreAgreesAt(nc, nu, last, ctx, env, c, t):
  match c:
    case Formula.CAtom{a}: eval_core_atom(nc, nu, last, ctx, env, a, t)
    case Formula.CTruth{}: eval_core_truth(nc, nu, last, ctx, env, t)
    case Formula.CNot{p}: eval_core_not(nc, nu, last, ctx, env, p, t)
    case Formula.CAnd{p, q}: eval_core_and(nc, nu, last, ctx, env, p, q, t)
    case Formula.COr{p, q}: eval_core_or(nc, nu, last, ctx, env, p, q, t)
    case Formula.CNext{p}: eval_core_next(nc, nu, last, ctx, env, p, t)
    case Formula.CUntil{p, q}: eval_core_until(nc, nu, last, ctx, env, p, q, t)
    case Formula.CWeakUntil{p, q}: eval_core_weak_until(nc, nu, last, ctx, env, p, q, t)
    case Formula.CPrevious{p}: eval_core_previous(nc, nu, last, ctx, env, p, t)
    case Formula.CSince{p, q}: eval_core_since(nc, nu, last, ctx, env, p, q, t)
    case Formula.CQuant{q, dom, body}: eval_core_quant(nc, nu, last, ctx, env, q, dom, body, t)
    case Formula.CLetSet{dom, body}: eval_core_let_set(nc, nu, last, ctx, env, dom, body, t)

# ---------------------------------------------------------------------------
# Section 6: Attached constraints, guarded check_at/check_raw, & Law 18
# ---------------------------------------------------------------------------

# Always-over-all-time obligation for a single context identity u (Core.attachedFinite).
# [impl->req~behavioral-finite-checker~1]
# [impl->req~behavioral-past-verification~1]
def attached_for_obj(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +u: FinLib.At(nu), +c: Formula.CoreFormula) -> Bool:
  +tr = Formula.obs_trace(nc, nu, last, ctx)
  +lp = Trace.trace_loop(nc, nu, last, tr)
  Machine.mrun(last, lp,
    Machine.MAlways{
      Machine.MOr{
        Machine.MNot{Machine.MSig{Formula.live_sig_of(nc, nu, last, tr, u)}},
        compile_core_machine(nc, nu, last, ctx, Environment.closed_list_env(nu, u), c)}}, 0n)

def attached_over_objs(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +hd: FinLib.Vec(Bool, nu),
    +c: Formula.CoreFormula, +k: Nat, +us: FinLib.Vec(FinLib.At(nu), k)) -> Bool:
  match k:
    case 0n: True{}
    case 1n+kp:
      match us:
        case FinLib.Cell{u, tl}:
          Bool.and(
            Logic.imp_bool(FinLib.get(Bool, nu, hd, u), attached_for_obj(nc, nu, last, ctx, u, c)),
            attached_over_objs(nc, nu, last, ctx, hd, c, kp, tl))

# Attached core evaluation across every live head[decl] identity at every time t : Nat.
# [impl->req~behavioral-finite-checker~1]
def attached_finite(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +decl: FinLib.At(nc), +c: Formula.CoreFormula) -> Bool:
  +ids = Trace.trace_ids(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
  +hd = FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), decl)
  attached_over_objs(nc, nu, last, ctx, hd, c, nu, FinLib.indices(nu))

def mrun_always_at_from(+last: Nat, +loop: FinLib.At(1n+last),
    +m: Machine.MSpec<last>, +k: Nat, +t: Nat,
    +h: {Machine.mrun(last, loop, Machine.MAlways{m}, t) == True{} : Bool}) ->
    {Machine.mrun(last, loop, m, Nat.add(t, k)) == True{} : Bool}:
  match k:
    case 0n:
      +h0 = Logic.and_left(Machine.mrun(last, loop, m, t),
        Machine.mrun(last, loop, Machine.MAlways{m}, 1n+t),
        Equal.trans(Bool,
          Bool.and(Machine.mrun(last, loop, m, t), Machine.mrun(last, loop, Machine.MAlways{m}, 1n+t)),
          Machine.mrun(last, loop, Machine.MAlways{m}, t), True{},
          Equal.sym(Bool, Machine.mrun(last, loop, Machine.MAlways{m}, t),
            Bool.and(Machine.mrun(last, loop, m, t), Machine.mrun(last, loop, Machine.MAlways{m}, 1n+t)),
            mrun_always_unfold(last, loop, m, t)), h))
      %Equal.sym(Nat, Nat.add(t, 0n), t, NatLib.add_zero_r(t)) :
        {Machine.mrun(last, loop, m, _) == True{} : Bool}
      h0
    case 1n+kp:
      +hs = Logic.and_right(Machine.mrun(last, loop, m, t),
        Machine.mrun(last, loop, Machine.MAlways{m}, 1n+t),
        Equal.trans(Bool,
          Bool.and(Machine.mrun(last, loop, m, t), Machine.mrun(last, loop, Machine.MAlways{m}, 1n+t)),
          Machine.mrun(last, loop, Machine.MAlways{m}, t), True{},
          Equal.sym(Bool, Machine.mrun(last, loop, Machine.MAlways{m}, t),
            Bool.and(Machine.mrun(last, loop, m, t), Machine.mrun(last, loop, Machine.MAlways{m}, 1n+t)),
            mrun_always_unfold(last, loop, m, t)), h))
      %Equal.sym(Nat, Nat.add(t, 1n+kp), 1n+Nat.add(t, kp), NatLib.add_succ_r(t, kp)) :
        {Machine.mrun(last, loop, m, _) == True{} : Bool}
      mrun_always_at_from(last, loop, m, kp, 1n+t, hs)

# [proof->req~behavioral-past-verification~1]
def mrun_always_at(+last: Nat, +loop: FinLib.At(1n+last),
    +m: Machine.MSpec<last>, +t: Nat,
    +h: {Machine.mrun(last, loop, Machine.MAlways{m}, 0n) == True{} : Bool}) ->
    {Machine.mrun(last, loop, m, t) == True{} : Bool}:
  mrun_always_at_from(last, loop, m, t, 0n, h)

# [proof->req~behavioral-finite-checker~1]
def attached_for_obj_sound(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +u: FinLib.At(nu), +c: Formula.CoreFormula, +t: Nat,
    +ha: {attached_for_obj(nc, nu, last, ctx, u, c) == True{} : Bool},
    +hl: {Lifetime.sig_at(last, Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx)),
            Formula.live_sig_of(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx), u), t) == True{} : Bool}) ->
    {eval_core_machine(nc, nu, last, ctx, Environment.closed_list_env(nu, u), c, t) == True{} : Bool}:
  +tr = Formula.obs_trace(nc, nu, last, ctx)
  +lp = Trace.trace_loop(nc, nu, last, tr)
  +lsig = Formula.live_sig_of(nc, nu, last, tr, u)
  +mc = compile_core_machine(nc, nu, last, ctx, Environment.closed_list_env(nu, u), c)
  +himp = Equal.trans(Bool,
    Logic.imp_bool(Lifetime.sig_at(last, lp, lsig, t), Machine.mrun(last, lp, mc, t)),
    Machine.mrun(last, lp, Machine.MOr{Machine.MNot{Machine.MSig{lsig}}, mc}, t), True{},
    Equal.sym(Bool,
      Machine.mrun(last, lp, Machine.MOr{Machine.MNot{Machine.MSig{lsig}}, mc}, t),
      Logic.imp_bool(Lifetime.sig_at(last, lp, lsig, t), Machine.mrun(last, lp, mc, t)),
      mrun_sig_imp(last, lp, lsig, mc, t)),
    mrun_always_at(last, lp, Machine.MOr{Machine.MNot{Machine.MSig{lsig}}, mc}, t, ha))
  Logic.imp_sound(Lifetime.sig_at(last, lp, lsig, t), Machine.mrun(last, lp, mc, t), himp, hl)

def attached_over_objs_at(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +hd: FinLib.Vec(Bool, nu),
    +c: Formula.CoreFormula, +k: Nat, +us: FinLib.Vec(FinLib.At(nu), k), +i: FinLib.At(k),
    +ha: {attached_over_objs(nc, nu, last, ctx, hd, c, k, us) == True{} : Bool},
    +hhd: {FinLib.get(Bool, nu, hd, FinLib.get(FinLib.At(nu), k, us, i)) == True{} : Bool}) ->
    {attached_for_obj(nc, nu, last, ctx, FinLib.get(FinLib.At(nu), k, us, i), c) == True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd(
        {attached_for_obj(nc, nu, last, ctx, FinLib.get(FinLib.At(nu), 0n, us, i), c) == True{} : Bool}, i)
    case 1n+kp:
      match us:
        case FinLib.Cell{u, tl}:
          match i:
            case FinLib.ZeroIndex{}:
              Logic.imp_sound(FinLib.get(Bool, nu, hd, u), attached_for_obj(nc, nu, last, ctx, u, c),
                Logic.and_left(
                  Logic.imp_bool(FinLib.get(Bool, nu, hd, u), attached_for_obj(nc, nu, last, ctx, u, c)),
                  attached_over_objs(nc, nu, last, ctx, hd, c, kp, tl), ha), hhd)
            case FinLib.NextIndex{ip}:
              attached_over_objs_at(nc, nu, last, ctx, hd, c, kp, tl, ip,
                Logic.and_right(
                  Logic.imp_bool(FinLib.get(Bool, nu, hd, u), attached_for_obj(nc, nu, last, ctx, u, c)),
                  attached_over_objs(nc, nu, last, ctx, hd, c, kp, tl), ha), hhd)

# [proof->req~behavioral-finite-checker~1]
def attached_finite_sound(+nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +decl: FinLib.At(nc), +c: Formula.CoreFormula,
    +u: FinLib.At(nu), +t: Nat,
    +ha: {attached_finite(nc, nu, last, ctx, decl, c) == True{} : Bool},
    +hhd: {FinLib.get(Bool, nu, FinLib.get(FinLib.Vec(Bool, nu), nc,
             Trace.ids_head(nc, nu, Trace.trace_ids(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))),
             decl), u) == True{} : Bool},
    +hl: {Lifetime.sig_at(last, Trace.trace_loop(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx)),
            Formula.live_sig_of(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx), u), t) == True{} : Bool}) ->
    {eval_core_machine(nc, nu, last, ctx, Environment.closed_list_env(nu, u), c, t) == True{} : Bool}:
  +ids = Trace.trace_ids(nc, nu, last, Formula.obs_trace(nc, nu, last, ctx))
  +hd = FinLib.get(FinLib.Vec(Bool, nu), nc, Trace.ids_head(nc, nu, ids), decl)
  +ei = get_indices(nu, u)
  +hhd_i = Equal.trans(Bool,
    FinLib.get(Bool, nu, hd, FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), u)),
    FinLib.get(Bool, nu, hd, u), True{},
    Equal.cong(FinLib.At(nu), Bool, x => FinLib.get(Bool, nu, hd, x),
      FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), u), u, ei), hhd)
  +hobj_i = attached_over_objs_at(nc, nu, last, ctx, hd, c, nu, FinLib.indices(nu), u, ha, hhd_i)
  +hobj = Equal.trans(Bool,
    attached_for_obj(nc, nu, last, ctx, u, c),
    attached_for_obj(nc, nu, last, ctx, FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), u), c),
    True{},
    Equal.cong(FinLib.At(nu), Bool, x => attached_for_obj(nc, nu, last, ctx, x, c),
      u, FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), u),
      Equal.sym(FinLib.At(nu), FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), u), u, ei)),
    hobj_i)
  attached_for_obj_sound(nc, nu, last, ctx, u, c, t, hobj, hl)

def bool_to_verdict(+b: Bool) -> CheckVerdict:
  match b:
    case True{}: VSatisfied{}
    case False{}: VViolated{}

def check_at_core(+ok: Bool, +nc: Nat, +nu: Nat, +last: Nat,
    +m_obs: Maybe<&2, Formula.ObsCtx<nc, nu, last>>,
    +env: Environment.ListEnv<nu>, +c: Formula.CoreFormula, +t: Nat) -> CheckVerdict:
  match ok:
    case False{}: VMalformed{}
    case True{}:
      match m_obs:
        case None{}: VUnsupported{}
        case Some{ctx}: bool_to_verdict(eval_core_machine(nc, nu, last, ctx, env, c, t))

# Guarded candidate checker API (Clafer/Behavioral/Verification.lean::checkAt / checkRaw).
# [impl->req~behavioral-finite-checker~1]
# [impl->req~behavioral-past-verification~1]
def check_at(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +m_obs: Maybe<&2, Formula.ObsCtx<nc, nu, last>>,
    +env: Environment.ListEnv<nu>, +c: Formula.CoreFormula, +t: Nat) -> CheckVerdict:
  check_at_core(Lasso.lasso_checks(nc, nu, last, core, tr), nc, nu, last, m_obs, env, c, t)

def check_raw_core(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +mtr: Maybe<&2, Trace.LassoTrace<nc, nu, last>>,
    +m_obs: Maybe<&2, Formula.ObsCtx<nc, nu, last>>,
    +env: Environment.ListEnv<nu>, +c: Formula.CoreFormula, +t: Nat) -> CheckVerdict:
  match mtr:
    case None{}: VMalformed{}
    case Some{tr}: check_at(nc, nu, last, core, tr, m_obs, env, c, t)

# [impl->req~behavioral-finite-checker~1]
def check_raw(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +raw: Lasso.RawLasso<nc, nu, 1n+last>,
    +m_obs: Maybe<&2, Formula.ObsCtx<nc, nu, last>>,
    +env: Environment.ListEnv<nu>, +c: Formula.CoreFormula, +t: Nat) -> CheckVerdict:
  check_raw_core(nc, nu, last, core, Lasso.raw_admit(nc, nu, last, raw), m_obs, env, c, t)

def check_at_some_core(+ok: Bool, +ev: Bool) -> CheckVerdict:
  match ok:
    case False{}: VMalformed{}
    case True{}: bool_to_verdict(ev)

def check_at_some_eq_core(+ok: Bool, +nc: Nat, +nu: Nat, +last: Nat,
    +ctx: Formula.ObsCtx<nc, nu, last>, +env: Environment.ListEnv<nu>,
    +c: Formula.CoreFormula, +t: Nat) ->
    {check_at_core(ok, nc, nu, last, Some{ctx}, env, c, t) ==
     check_at_some_core(ok, eval_core_machine(nc, nu, last, ctx, env, c, t)) : CheckVerdict}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def check_at_sat_step(+ok: Bool, +ev: Bool) ->
    {check_verdict_eq(check_at_some_core(ok, ev), VSatisfied{}) == Bool.and(ok, ev) : Bool}:
  match ok ev:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

# [proof->req~behavioral-finite-checker~1]
def check_at_satisfied_eq(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +ctx: Formula.ObsCtx<nc, nu, last>, +env: Environment.ListEnv<nu>,
    +c: Formula.CoreFormula, +t: Nat) ->
    {check_verdict_eq(check_at(nc, nu, last, core, tr, Some{ctx}, env, c, t), VSatisfied{}) ==
     Bool.and(Lasso.lasso_checks(nc, nu, last, core, tr),
       eval_core_machine(nc, nu, last, ctx, env, c, t)) : Bool}:
  +ok = Lasso.lasso_checks(nc, nu, last, core, tr)
  +ev = eval_core_machine(nc, nu, last, ctx, env, c, t)
  Equal.trans(Bool,
    check_verdict_eq(check_at_core(ok, nc, nu, last, Some{ctx}, env, c, t), VSatisfied{}),
    check_verdict_eq(check_at_some_core(ok, ev), VSatisfied{}), Bool.and(ok, ev),
    Equal.cong(CheckVerdict, Bool, v => check_verdict_eq(v, VSatisfied{}),
      check_at_core(ok, nc, nu, last, Some{ctx}, env, c, t), check_at_some_core(ok, ev),
      check_at_some_eq_core(ok, nc, nu, last, ctx, env, c, t)),
    check_at_sat_step(ok, ev))

# [proof->req~behavioral-finite-checker~1]
def check_at_satisfied_sound(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +ctx: Formula.ObsCtx<nc, nu, last>, +env: Environment.ListEnv<nu>,
    +c: Formula.CoreFormula, +t: Nat,
    +h: {check_at(nc, nu, last, core, tr, Some{ctx}, env, c, t) == VSatisfied{} : CheckVerdict}) ->
    Logic.And(
      {Lasso.lasso_checks(nc, nu, last, core, tr) == True{} : Bool},
      {eval_core_machine(nc, nu, last, ctx, env, c, t) == True{} : Bool}):
  +hb = Equal.trans(Bool,
    Bool.and(Lasso.lasso_checks(nc, nu, last, core, tr),
      eval_core_machine(nc, nu, last, ctx, env, c, t)),
    check_verdict_eq(check_at(nc, nu, last, core, tr, Some{ctx}, env, c, t), VSatisfied{}), True{},
    Equal.sym(Bool,
      check_verdict_eq(check_at(nc, nu, last, core, tr, Some{ctx}, env, c, t), VSatisfied{}),
      Bool.and(Lasso.lasso_checks(nc, nu, last, core, tr),
        eval_core_machine(nc, nu, last, ctx, env, c, t)),
      check_at_satisfied_eq(nc, nu, last, core, tr, ctx, env, c, t)),
    Equal.cong(CheckVerdict, Bool, v => check_verdict_eq(v, VSatisfied{}),
      check_at(nc, nu, last, core, tr, Some{ctx}, env, c, t), VSatisfied{}, h))
  (Logic.and_left(Lasso.lasso_checks(nc, nu, last, core, tr),
     eval_core_machine(nc, nu, last, ctx, env, c, t), hb),
   Logic.and_right(Lasso.lasso_checks(nc, nu, last, core, tr),
     eval_core_machine(nc, nu, last, ctx, env, c, t), hb))

# [proof->req~behavioral-finite-checker~1]
def check_at_satisfied_complete(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +ctx: Formula.ObsCtx<nc, nu, last>, +env: Environment.ListEnv<nu>,
    +c: Formula.CoreFormula, +t: Nat,
    +hv: {Lasso.lasso_checks(nc, nu, last, core, tr) == True{} : Bool},
    +he: {eval_core_machine(nc, nu, last, ctx, env, c, t) == True{} : Bool}) ->
    {check_at(nc, nu, last, core, tr, Some{ctx}, env, c, t) == VSatisfied{} : CheckVerdict}:
  +ok = Lasso.lasso_checks(nc, nu, last, core, tr)
  +ev = eval_core_machine(nc, nu, last, ctx, env, c, t)
  Equal.trans(CheckVerdict,
    check_at_core(ok, nc, nu, last, Some{ctx}, env, c, t),
    check_at_some_core(ok, ev), VSatisfied{},
    check_at_some_eq_core(ok, nc, nu, last, ctx, env, c, t),
    bin_congr(Bool, Bool, CheckVerdict, ok, True{}, ev, True{}, hv, he,
      a => b => check_at_some_core(a, b)))

# [proof->req~behavioral-finite-checker~1]
def check_at_missing_adapter(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +env: Environment.ListEnv<nu>, +c: Formula.CoreFormula, +t: Nat,
    +hv: {Lasso.lasso_checks(nc, nu, last, core, tr) == True{} : Bool}) ->
    {check_at(nc, nu, last, core, tr, None{}, env, c, t) == VUnsupported{} : CheckVerdict}:
  Equal.cong(Bool, CheckVerdict,
    b => check_at_core(b, nc, nu, last, None{}, env, c, t),
    Lasso.lasso_checks(nc, nu, last, core, tr), True{}, hv)

# [proof->req~behavioral-finite-checker~1]
def check_raw_malformed(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +raw: Lasso.RawLasso<nc, nu, 1n+last>,
    +m_obs: Maybe<&2, Formula.ObsCtx<nc, nu, last>>,
    +env: Environment.ListEnv<nu>, +c: Formula.CoreFormula, +t: Nat,
    +hnone: {Lasso.raw_admit(nc, nu, last, raw) == None{} : Maybe<&2, Trace.LassoTrace<nc, nu, last>>}) ->
    {check_raw(nc, nu, last, core, raw, m_obs, env, c, t) == VMalformed{} : CheckVerdict}:
  Equal.cong(Maybe<&2, Trace.LassoTrace<nc, nu, last>>, CheckVerdict,
    m => check_raw_core(nc, nu, last, core, m, m_obs, env, c, t),
    Lasso.raw_admit(nc, nu, last, raw), None{}, hnone)

# Law 18: combined correctness of check_at, missing-adapter handling, and malformed raw rejection.
# [proof->req~behavioral-finite-checker~1]
def check_at_correct_and_missing_adapter(+nc: Nat, +nu: Nat, +last: Nat,
    +core: MCS.EffectiveCore<nc>, +tr: Trace.LassoTrace<nc, nu, last>,
    +raw: Lasso.RawLasso<nc, nu, 1n+last>,
    +m_obs: Maybe<&2, Formula.ObsCtx<nc, nu, last>>,
    +ctx: Formula.ObsCtx<nc, nu, last>, +env: Environment.ListEnv<nu>,
    +c: Formula.CoreFormula, +t: Nat,
    +hv: {Lasso.lasso_checks(nc, nu, last, core, tr) == True{} : Bool},
    +hnone: {Lasso.raw_admit(nc, nu, last, raw) == None{} : Maybe<&2, Trace.LassoTrace<nc, nu, last>>}) ->
    Logic.And(
      {check_verdict_eq(check_at(nc, nu, last, core, tr, Some{ctx}, env, c, t), VSatisfied{}) ==
       Bool.and(Lasso.lasso_checks(nc, nu, last, core, tr),
         eval_core_machine(nc, nu, last, ctx, env, c, t)) : Bool},
      Logic.And(
        {check_at(nc, nu, last, core, tr, None{}, env, c, t) == VUnsupported{} : CheckVerdict},
        {check_raw(nc, nu, last, core, raw, m_obs, env, c, t) == VMalformed{} : CheckVerdict})):
  (check_at_satisfied_eq(nc, nu, last, core, tr, ctx, env, c, t),
    (check_at_missing_adapter(nc, nu, last, core, tr, env, c, t, hv),
      check_raw_malformed(nc, nu, last, core, raw, m_obs, env, c, t, hnone)))
