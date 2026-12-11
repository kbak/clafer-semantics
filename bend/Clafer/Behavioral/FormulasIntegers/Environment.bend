import Base
import ../../../Common/Fin.bend as FinLib
import ../TracesLifetime/Trace.bend as Trace
import ../TracesLifetime/Lifetime.bend as Lifetime

# Time-spanning behavioral environments and fixed-parent presence signals
# (Juodisius et al. §5 pp. 2:26–28, adopted D1 departure).
# Canonical Lean reference: Clafer/Behavioral/Environment.lean.

# ---------------------------------------------------------------------------
# Depth-indexed captured environment (pure Data, zero closures)
# ---------------------------------------------------------------------------

# Lexically indexed captured sets as bitmasks over the finite identity pool
# At(nu), retaining the fixed attachment context `this_obj`.
# [impl->req~behavioral-environments~1]
type Env<-nu: Nat, -depth: Nat> is Data:
  Env{
    +this_obj: FinLib.At(nu),
    +locals: FinLib.Vec(FinLib.Vec(Bool, nu), depth)
  }

def env_this(-nu: Nat, -depth: Nat, env: Env<nu, depth>) -> FinLib.At(nu):
  match env:
    case Env{this_obj, _}: this_obj

def env_locals(-nu: Nat, -depth: Nat, env: Env<nu, depth>) ->
    FinLib.Vec(FinLib.Vec(Bool, nu), depth):
  match env:
    case Env{_, locals}: locals

# [impl->req~behavioral-environments~1]
def closed_env(+nu: Nat, +this_obj: FinLib.At(nu)) -> Env<nu, 0n>:
  Env{this_obj, FinLib.VNil{}}

# [impl->req~behavioral-environments~1]
def push_env(+nu: Nat, +depth: Nat, +env: Env<nu, depth>,
    +s: FinLib.Vec(Bool, nu)) -> Env<nu, 1n+depth>:
  match env:
    case Env{this_obj, locals}: Env{this_obj, FinLib.Cell{s, locals}}

# Singleton identity bitmask over At(nu).
# [impl->req~behavioral-environments~1]
def singleton_mask(+nu: Nat, +x: FinLib.At(nu)) -> FinLib.Vec(Bool, nu):
  match nu:
    case 0n: Empty.absurd(FinLib.Vec(Bool, 0n), x)
    case 1n+p:
      match x:
        case FinLib.ZeroIndex{}: FinLib.Cell{True{}, Lifetime.vec_const(p, False{})}
        case FinLib.NextIndex{j}: FinLib.Cell{False{}, singleton_mask(p, j)}

# [impl->req~behavioral-environments~1]
def push_singleton(+nu: Nat, +depth: Nat, +env: Env<nu, depth>,
    +x: FinLib.At(nu)) -> Env<nu, 1n+depth>:
  push_env(nu, depth, env, singleton_mask(nu, x))

# [impl->req~behavioral-environments~1]
def lookup_env(+nu: Nat, +depth: Nat, +env: Env<nu, depth>,
    +idx: FinLib.At(depth)) -> FinLib.Vec(Bool, nu):
  match env:
    case Env{_, locals}: FinLib.get(FinLib.Vec(Bool, nu), depth, locals, idx)

# ---------------------------------------------------------------------------
# Depth-erased list environment for unindexed Formula / Core evaluation
# ---------------------------------------------------------------------------

# [impl->req~behavioral-environments~1]
type ListEnv<-nu: Nat> is Data:
  ListEnv{
    +this_obj: FinLib.At(nu),
    +locals: List<&2, FinLib.Vec(Bool, nu)>
  }

def list_env_this(-nu: Nat, env: ListEnv<nu>) -> FinLib.At(nu):
  match env:
    case ListEnv{this_obj, _}: this_obj

def list_env_locals(-nu: Nat, env: ListEnv<nu>) -> List<&2, FinLib.Vec(Bool, nu)>:
  match env:
    case ListEnv{_, locals}: locals

# [impl->req~behavioral-environments~1]
def closed_list_env(+nu: Nat, +this_obj: FinLib.At(nu)) -> ListEnv<nu>:
  ListEnv{this_obj, Nil{}}

# [impl->req~behavioral-environments~1]
def push_list_env(+nu: Nat, +env: ListEnv<nu>, +s: FinLib.Vec(Bool, nu)) -> ListEnv<nu>:
  match env:
    case ListEnv{this_obj, locals}: ListEnv{this_obj, s <> locals}

# [impl->req~behavioral-environments~1]
def push_list_singleton(+nu: Nat, +env: ListEnv<nu>, +x: FinLib.At(nu)) -> ListEnv<nu>:
  push_list_env(nu, env, singleton_mask(nu, x))

def lookup_list_mask(+nu: Nat, +xs: List<&2, FinLib.Vec(Bool, nu)>, +idx: Nat) ->
    FinLib.Vec(Bool, nu):
  match xs idx:
    case Nil{} _: Lifetime.vec_const(nu, False{})
    case h <> _ 0n: h
    case _ <> t 1n+p: lookup_list_mask(nu, t, p)

# [impl->req~behavioral-environments~1]
def lookup_list_env(+nu: Nat, +env: ListEnv<nu>, +idx: Nat) -> FinLib.Vec(Bool, nu):
  match env:
    case ListEnv{_, locals}: lookup_list_mask(nu, locals, idx)

def vec_masks_to_list(+nu: Nat, +depth: Nat,
    +xs: FinLib.Vec(FinLib.Vec(Bool, nu), depth)) -> List<&2, FinLib.Vec(Bool, nu)>:
  match depth:
    case 0n: Nil{}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}: hd <> vec_masks_to_list(nu, p, tl)

# [impl->req~behavioral-environments~1]
def env_to_list(+nu: Nat, +depth: Nat, +env: Env<nu, depth>) -> ListEnv<nu>:
  match env:
    case Env{this_obj, locals}: ListEnv{this_obj, vec_masks_to_list(nu, depth, locals)}

# ---------------------------------------------------------------------------
# Fixed actual parent presence signal (matches Trace.ParentPresent)
# ---------------------------------------------------------------------------

def parent_present_live(+nu: Nat, +lv: FinLib.Vec(Bool, nu),
    +is_root: Bool, +mp: Maybe<&2, FinLib.At(nu)>) -> Bool:
  match is_root:
    case True{}: True{}
    case False{}:
      match mp:
        case None{}: False{}
        case Some{p}: FinLib.get(Bool, nu, lv, p)

def parent_present_vec(+nu: Nat, +m: Nat,
    +lvs: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +is_root: Bool, +mp: Maybe<&2, FinLib.At(nu)>) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match lvs:
        case FinLib.Cell{lv, tl}:
          FinLib.Cell{parent_present_live(nu, lv, is_root, mp),
            parent_present_vec(nu, k, tl, is_root, mp)}

# Slot-indexed parent presence signal for context identity `x`:
# True{} at slot s iff x is the synthetic root OR parent(x) == Some{p} and p is live at s.
# Matches Clafer/Behavioral/Environment.lean::Trace.ParentPresent.
# [impl->req~behavioral-formula-denotation~1]
def parent_present_sig(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>, +x: FinLib.At(nu)) -> Lifetime.Sig(last):
  +ids: Trace.Identities<n, nu> = Trace.trace_ids(n, nu, last, tr)
  parent_present_vec(nu, 1n+last, Trace.trace_live(n, nu, last, tr),
    FinLib.fin_eq(nu, x, Trace.ids_root(n, nu, ids)),
    FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(n, nu, ids), x))

# ---------------------------------------------------------------------------
# Environment and parent-presence laws
# ---------------------------------------------------------------------------

# [proof->req~behavioral-environments~1]
def push_env_this(+nu: Nat, +depth: Nat, +env: Env<nu, depth>,
    +s: FinLib.Vec(Bool, nu)) ->
    {env_this(nu, 1n+depth, push_env(nu, depth, env, s)) == env_this(nu, depth, env) :
     FinLib.At(nu)}:
  match env:
    case Env{_, _}: {==}

# [proof->req~behavioral-environments~1]
def lookup_push_zero(+nu: Nat, +depth: Nat, +env: Env<nu, depth>,
    +s: FinLib.Vec(Bool, nu)) ->
    {lookup_env(nu, 1n+depth, push_env(nu, depth, env, s), FinLib.ZeroIndex{}) == s :
     FinLib.Vec(Bool, nu)}:
  match env:
    case Env{_, _}: {==}

# [proof->req~behavioral-environments~1]
def lookup_push_succ(+nu: Nat, +depth: Nat, +env: Env<nu, depth>,
    +s: FinLib.Vec(Bool, nu), +i: FinLib.At(depth)) ->
    {lookup_env(nu, 1n+depth, push_env(nu, depth, env, s), FinLib.NextIndex{i}) ==
     lookup_env(nu, depth, env, i) : FinLib.Vec(Bool, nu)}:
  match env:
    case Env{_, _}: {==}

# [proof->req~behavioral-environments~1]
def get_singleton_mask(+nu: Nat, +x: FinLib.At(nu), +y: FinLib.At(nu)) ->
    {FinLib.get(Bool, nu, singleton_mask(nu, x), y) == FinLib.fin_eq(nu, x, y) : Bool}:
  match nu:
    case 0n:
      Empty.absurd(
        {FinLib.get(Bool, 0n, singleton_mask(0n, x), y) == FinLib.fin_eq(0n, x, y) : Bool}, x)
    case 1n+p:
      match x y:
        case FinLib.ZeroIndex{} FinLib.ZeroIndex{}: {==}
        case FinLib.ZeroIndex{} FinLib.NextIndex{j}:
          Lifetime.get_vec_const(p, False{}, j)
        case FinLib.NextIndex{_} FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{a} FinLib.NextIndex{b}: get_singleton_mask(p, a, b)

def parent_present_vec_root(+nu: Nat, +m: Nat,
    +lvs: FinLib.Vec(FinLib.Vec(Bool, nu), m),
    +mp: Maybe<&2, FinLib.At(nu)>) ->
    {parent_present_vec(nu, m, lvs, True{}, mp) == Lifetime.vec_const(m, True{}) :
     FinLib.Vec(Bool, m)}:
  match m:
    case 0n: {==}
    case 1n+k:
      match lvs:
        case FinLib.Cell{_, tl}:
          Equal.cong(FinLib.Vec(Bool, k), FinLib.Vec(Bool, 1n+k),
            r => FinLib.Cell{True{}, r},
            parent_present_vec(nu, k, tl, True{}, mp),
            Lifetime.vec_const(k, True{}),
            parent_present_vec_root(nu, k, tl, mp))

# [proof->req~behavioral-formula-denotation~1]
def parent_present_root(+n: Nat, +nu: Nat, +last: Nat,
    +tr: Trace.LassoTrace<n, nu, last>) ->
    {parent_present_sig(n, nu, last, tr, Trace.ids_root(n, nu, Trace.trace_ids(n, nu, last, tr))) ==
     Lifetime.sig_const(last, True{}) : Lifetime.Sig(last)}:
  +ids: Trace.Identities<n, nu> = Trace.trace_ids(n, nu, last, tr)
  +r: FinLib.At(nu) = Trace.ids_root(n, nu, ids)
  +mp: Maybe<&2, FinLib.At(nu)> = FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(n, nu, ids), r)
  Equal.trans(Lifetime.Sig(last),
    parent_present_vec(nu, 1n+last, Trace.trace_live(n, nu, last, tr), FinLib.fin_eq(nu, r, r), mp),
    parent_present_vec(nu, 1n+last, Trace.trace_live(n, nu, last, tr), True{}, mp),
    Lifetime.sig_const(last, True{}),
    Equal.cong(Bool, Lifetime.Sig(last),
      b => parent_present_vec(nu, 1n+last, Trace.trace_live(n, nu, last, tr), b, mp),
      FinLib.fin_eq(nu, r, r), True{}, FinLib.fin_eq_refl(nu, r)),
    parent_present_vec_root(nu, 1n+last, Trace.trace_live(n, nu, last, tr), mp))
