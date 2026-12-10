import Base
import ../constraint_integer/Binding.bend as Binding
import ../constraint_support/Support.bend as Support
import ../constraint_typing/Scope.bend as Scope
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic/Fixture.bend as Logic

# SoSyM Appendix 4 D.1–D.4: explicit lexical evaluation environments carrying
# `this` and positional singleton object bindings, with admissibility separated
# from the raw data structure so equations remain meaningful on raw environments.

# Pure Data context-indexed value list for lexical binders (nearest binder first).
# [impl->req~clafer-constraint-environments~1]
type EnvCons<-U: Data, -Tail: Data> is Data:
  EnvCons{+val: U, +tail: Tail}

# [impl->req~clafer-constraint-environments~1]
def EnvVals(-U: Data, +s: Support.Support, ctx: List<&2, Scope.Local<s>>) -> Data:
  match ctx:
    case []: Unit
    case b <> rest: EnvCons<U, EnvVals(U, s, rest)>

def nil_vals(-U: Data, +s: Support.Support) -> EnvVals(U, s, []):
  Unit{}

def cons_vals(-U: Data, +s: Support.Support, -b: Scope.Local<s>,
    -rest: List<&2, Scope.Local<s>>, val: U, tail: EnvVals(U, s, rest)) ->
    EnvVals(U, s, b <> rest):
  EnvCons{val, tail}

# [impl->req~clafer-constraint-environments~1]
type Environment<-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>> is Data:
  Environment{+this_obj: U, +vals: EnvVals(U, s, ctx)}

# [impl->req~clafer-constraint-environments~1]
def this_of(-U: Data, +s: Support.Support, -ctx: List<&2, Scope.Local<s>>,
    env: Environment<U, s, ctx>) -> U:
  match env:
    case Environment{this_obj, vals}: this_obj

def vals_of(-U: Data, +s: Support.Support, -ctx: List<&2, Scope.Local<s>>,
    env: Environment<U, s, ctx>) -> EnvVals(U, s, ctx):
  match env:
    case Environment{this_obj, vals}: vals

# [impl->req~clafer-constraint-environments~1]
def closed(-U: Data, +s: Support.Support, x: U) -> Environment<U, s, []>:
  Environment{x, Unit{}}

# [impl->req~clafer-constraint-environments~1]
def push(-U: Data, +s: Support.Support, -ctx: List<&2, Scope.Local<s>>,
    -b: Scope.Local<s>, x: U, env: Environment<U, s, ctx>) -> Environment<U, s, b <> ctx>:
  match env:
    case Environment{this_obj, vals}:
      Environment{this_obj, EnvCons{x, vals}}

# Internal list & variable transport helpers for total positional lookup.
def list_head(-A: Data, fallback: A, xs: List<&2, A>) -> A:
  match xs:
    case []: fallback
    case h <> t: h

def list_tail(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case []: []
    case h <> t: t

def var_closed_affine(+s: Support.Support, -x: Support.Vertex(s), v: Scope.Var<s, [], x>) -> Empty:
  match v:
    case Scope.HereVar{b, rest, ctx_eq, elem_eq}:
      Logic.false_true(Equal.cong(List<&2, Scope.Local<s>>, Bool,
        xs => Scope.is_nonempty_locals(s, xs), [], b <> rest, ctx_eq))
    case Scope.ThereVar{b, rest, ctx_eq, outer}:
      Logic.false_true(Equal.cong(List<&2, Scope.Local<s>>, Bool,
        xs => Scope.is_nonempty_locals(s, xs), [], b <> rest, ctx_eq))

def transport_var(+s: Support.Support, -c1: List<&2, Scope.Local<s>>, -c2: List<&2, Scope.Local<s>>,
    -x: Support.Vertex(s), eq: {c1 == c2 : List<&2, Scope.Local<s>>}, v: Scope.Var<s, c2, x>) ->
    Scope.Var<s, c1, x>:
  %Equal.sym(List<&2, Scope.Local<s>>, c1, c2, eq) : Scope.Var<s, _, x>
  v

def lookup_vals(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    -x: Support.Vertex(s), vals: EnvVals(U, s, ctx), v: Scope.Var<s, ctx, x>) -> U:
  match ctx:
    case []:
      Empty.absurd(U, var_closed_affine(s, x, v))
    case b <> rest:
      match vals:
        case EnvCons{val, tail}:
          match v:
            case Scope.HereVar{b2, rest2, ctx_eq, elem_eq}:
              val
            case Scope.ThereVar{b2, rest2, ctx_eq, outer}:
              rest_eq = Equal.cong(List<&2, Scope.Local<s>>, List<&2, Scope.Local<s>>,
                xs => list_tail(Scope.Local<s>, xs), b <> rest, b2 <> rest2, ctx_eq)
              lookup_vals(U, s, rest, x, tail, transport_var(s, rest, rest2, x, rest_eq, outer))

# [impl->req~clafer-constraint-environments~1]
def lookup(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    -x: Support.Vertex(s), env: Environment<U, s, ctx>, v: Scope.Var<s, ctx, x>) -> U:
  lookup_vals(U, s, ctx, x, vals_of(U, s, ctx, env), v)

# Core environment equations (Clafer.Constraints.Environment.push_this / push_here / push_there).
# [proof->req~clafer-constraint-environments~1]
def push_this(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +b: Scope.Local<s>, +x: U, +env: Environment<U, s, ctx>) ->
    {this_of(U, s, b <> ctx, push(U, s, ctx, b, x, env)) == this_of(U, s, ctx, env) : U}:
  match env:
    case Environment{this_obj, vals}: {==}

# [proof->req~clafer-constraint-environments~1]
def push_here(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +b: Scope.Local<s>, +x: U, +env: Environment<U, s, ctx>) ->
    {lookup(U, s, b <> ctx, Scope.local_element(s, b),
       push(U, s, ctx, b, x, env), Scope.var_here(s, b, ctx)) == x : U}:
  match env:
    case Environment{this_obj, vals}: {==}

# [proof->req~clafer-constraint-environments~1]
def push_there(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +b: Scope.Local<s>, +x: U, +env: Environment<U, s, ctx>,
    -y: Support.Vertex(s), +v: Scope.Var<s, ctx, y>) ->
    {lookup(U, s, b <> ctx, y,
       push(U, s, ctx, b, x, env), Scope.var_there(s, b, ctx, y, v)) ==
     lookup(U, s, ctx, y, env, v) : U}:
  match env:
    case Environment{this_obj, vals}: {==}

# Independent admissibility predicate over a model code.
# [impl->req~clafer-constraint-environments~1]
def ValsAdmissible(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, env_vals: EnvVals(U, s, ctx)) -> Type:
  match ctx:
    case []: Unit
    case b <> rest:
      match env_vals:
        case EnvCons{val, tail}:
          Vertex.Contains(U, Binding.obj_at(s, U, m, Scope.local_element(s, b)), val) &
          ValsAdmissible(U, s, m, rest, tail)

# [impl->req~clafer-constraint-environments~1]
def Admissible(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Environment<U, s, ctx>) -> Type:
  Vertex.Contains(U, Binding.obj_at(s, U, m, Support.context(s)), this_of(U, s, ctx, env)) &
  ValsAdmissible(U, s, m, ctx, vals_of(U, s, ctx, env))

# [proof->req~clafer-constraint-environments~1]
def closed_admissible(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +x: U, hx: Vertex.Contains(U, Binding.obj_at(s, U, m, Support.context(s)), x)) ->
    Admissible(U, s, m, [], closed(U, s, x)):
  (hx, Unit{})

# [proof->req~clafer-constraint-environments~1]
def push_admissible(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Environment<U, s, ctx>,
    adm: Admissible(U, s, m, ctx, env),
    +b: Scope.Local<s>, +x: U,
    hx: Vertex.Contains(U, Binding.obj_at(s, U, m, Scope.local_element(s, b)), x)) ->
    Admissible(U, s, m, b <> ctx, push(U, s, ctx, b, x, env)):
  match env:
    case Environment{this_obj, vals}:
      match adm:
        case (h_this, h_vals):
          (h_this, (hx, h_vals))

# [proof->req~clafer-constraint-environments~1]
def admissible_this(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -env: Environment<U, s, ctx>,
    adm: Admissible(U, s, m, ctx, env)) ->
    Vertex.Contains(U, Binding.obj_at(s, U, m, Support.context(s)), this_of(U, s, ctx, env)):
  match adm:
    case (h_this, h_vals): h_this

def admissible_vals(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -env: Environment<U, s, ctx>,
    adm: Admissible(U, s, m, ctx, env)) ->
    ValsAdmissible(U, s, m, ctx, vals_of(U, s, ctx, env)):
  match adm:
    case (h_this, h_vals): h_vals

def vals_admissible_lookup(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -x: Support.Vertex(s),
    +vals: EnvVals(U, s, ctx), adm: ValsAdmissible(U, s, m, ctx, vals),
    +v: Scope.Var<s, ctx, x>) ->
    Vertex.Contains(U, Binding.obj_at(s, U, m, x), lookup_vals(U, s, ctx, x, vals, v)):
  match ctx:
    case []:
      Empty.absurd(
        Vertex.Contains(U, Binding.obj_at(s, U, m, x), lookup_vals(U, s, [], x, vals, v)),
        var_closed_affine(s, x, v))
    case b <> rest:
      match vals:
        case EnvCons{val, tail}:
          match adm:
            case (h_head, h_tail):
              match v:
                case Scope.HereVar{b2, rest2, ctx_eq, elem_eq}:
                  b_eq = Equal.cong(List<&2, Scope.Local<s>>, Scope.Local<s>,
                    xs => list_head(Scope.Local<s>, b, xs), b <> rest, b2 <> rest2, ctx_eq)
                  x_eq = Equal.trans(Support.Vertex(s),
                    Scope.local_element(s, b), Scope.local_element(s, b2), x,
                    Equal.cong(Scope.Local<s>, Support.Vertex(s),
                      loc => Scope.local_element(s, loc), b, b2, b_eq),
                    elem_eq)
                  %x_eq : Vertex.Contains(U, Binding.obj_at(s, U, m, _), val)
                  h_head
                case Scope.ThereVar{b2, rest2, ctx_eq, outer}:
                  rest_eq = Equal.cong(List<&2, Scope.Local<s>>, List<&2, Scope.Local<s>>,
                    xs => list_tail(Scope.Local<s>, xs), b <> rest, b2 <> rest2, ctx_eq)
                  vals_admissible_lookup(U, s, m, rest, x, tail, h_tail,
                    transport_var(s, rest, rest2, x, rest_eq, outer))

# [proof->req~clafer-constraint-environments~1]
def admissible_lookup(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, -x: Support.Vertex(s),
    +env: Environment<U, s, ctx>, adm: Admissible(U, s, m, ctx, env),
    +v: Scope.Var<s, ctx, x>) ->
    Vertex.Contains(U, Binding.obj_at(s, U, m, x), lookup(U, s, ctx, x, env, v)):
  match adm:
    case (h_this, h_vals):
      vals_admissible_lookup(U, s, m, ctx, x, vals_of(U, s, ctx, env), h_vals, v)

# Extensional agreement on environments yields propositional equality.
def ValsAgree(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    vals1: EnvVals(U, s, ctx), vals2: EnvVals(U, s, ctx)) -> Data:
  match ctx:
    case []: Unit
    case b <> rest:
      match vals1 vals2:
        case EnvCons{v1, t1} EnvCons{v2, t2}:
          Support.PairD<{v1 == v2 : U}, ValsAgree(U, s, rest, t1, t2)>

def vals_agree_refl(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +vals: EnvVals(U, s, ctx)) -> ValsAgree(U, s, ctx, vals, vals):
  match ctx:
    case []: Unit{}
    case b <> rest:
      match vals:
        case EnvCons{v, t}: Support.PairD{{==}, vals_agree_refl(U, s, rest, t)}

def unit_eq(+a: Unit, +b: Unit) -> {a == b : Unit}:
  match a b:
    case Unit{} Unit{}: {==}

def env_cons_cong(-U: Data, -T: Data, +a1: U, +a2: U, +t1: T, +t2: T,
    ea: {a1 == a2 : U}, et: {t1 == t2 : T}) -> {EnvCons{a1, t1} == EnvCons{a2, t2} : EnvCons<U, T>}:
  Equal.trans(EnvCons<U, T>, EnvCons{a1, t1}, EnvCons{a2, t1}, EnvCons{a2, t2},
    Equal.cong(U, EnvCons<U, T>, x => EnvCons{x, t1}, a1, a2, ea),
    Equal.cong(T, EnvCons<U, T>, y => EnvCons{a2, y}, t1, t2, et))

def vals_ext(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +vals1: EnvVals(U, s, ctx), +vals2: EnvVals(U, s, ctx),
    agree: ValsAgree(U, s, ctx, vals1, vals2)) -> {vals1 == vals2 : EnvVals(U, s, ctx)}:
  match ctx:
    case []: unit_eq(vals1, vals2)
    case b <> rest:
      match vals1 vals2:
        case EnvCons{v1, t1} EnvCons{v2, t2}:
          match agree:
            case Support.PairD{ev, et}:
              env_cons_cong(U, EnvVals(U, s, rest), v1, v2, t1, t2, ev,
                vals_ext(U, s, rest, t1, t2, et))

def env_cong(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +x1: U, +x2: U, +v1: EnvVals(U, s, ctx), +v2: EnvVals(U, s, ctx),
    ex: {x1 == x2 : U}, ev: {v1 == v2 : EnvVals(U, s, ctx)}) ->
    {Environment{x1, v1} == Environment{x2, v2} : Environment<U, s, ctx>}:
  Equal.trans(Environment<U, s, ctx>,
    Environment{x1, v1}, Environment{x2, v1}, Environment{x2, v2},
    Equal.cong(U, Environment<U, s, ctx>, x => Environment{x, v1}, x1, x2, ex),
    Equal.cong(EnvVals(U, s, ctx), Environment<U, s, ctx>, v => Environment{x2, v}, v1, v2, ev))

# [proof->req~clafer-constraint-environments~1]
def env_ext(-U: Data, +s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +env1: Environment<U, s, ctx>, +env2: Environment<U, s, ctx>,
    this_eq: {this_of(U, s, ctx, env1) == this_of(U, s, ctx, env2) : U},
    vals_eq: ValsAgree(U, s, ctx, vals_of(U, s, ctx, env1), vals_of(U, s, ctx, env2))) ->
    {env1 == env2 : Environment<U, s, ctx>}:
  match env1 env2:
    case Environment{x1, v1} Environment{x2, v2}:
      env_cong(U, s, ctx, x1, x2, v1, v2, this_eq, vals_ext(U, s, ctx, v1, v2, vals_eq))
