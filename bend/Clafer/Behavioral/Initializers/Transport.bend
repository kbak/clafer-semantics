import Base
import ../../../Common/Logic.bend as Logic
import ../../../Common/Fin.bend as FinLib
import ../TracesLifetime/Trace.bend as Trace
import ../FormulasIntegers/Environment.bend as Environment
import ../FormulasIntegers/Formula.bend as Formula

# Original-context initializer observations and capture-avoiding frame transport
# (Juodisius et al. §5 Definitions 4–5 / §6.1, T2/T7–T9, accepted #171 RHS
# transport contract).
# Canonical Lean reference: Clafer/Behavioral/InitializerTransport.lean.
#
# All types and operations are 100% Data-first (zero closures, zero unsafe).

# ---------------------------------------------------------------------------
# 1. Origin selector and child-binder attachment frame
# ---------------------------------------------------------------------------

# Authored attachment origin for an initializer's RHS context.
# Selection depends on the authored declaration view, never on live navigation.
# [impl->req~behavioral-initializer-contract~1]
type Origin is Data:
  ORoot{}
  OParent{}

# [impl->req~behavioral-initializer-contract~1]
def origin_eq(+a: Origin, +b: Origin) -> Bool:
  match a b:
    case ORoot{} ORoot{}: True{}
    case OParent{} OParent{}: True{}
    case _ _: False{}

# [proof->req~behavioral-initializer-contract~1]
def origin_eq_refl(+a: Origin) -> {origin_eq(a, a) == True{} : Bool}:
  match a:
    case ORoot{}: {==}
    case OParent{}: {==}

# [proof->req~behavioral-initializer-contract~1]
def origin_eq_sound(+a: Origin, +b: Origin,
    +h: {origin_eq(a, b) == True{} : Bool}) -> {a == b : Origin}:
  match a b:
    case ORoot{} ORoot{}: {==}
    case ORoot{} OParent{}: Logic.false_eq_true_absurd(h, {ORoot{} == OParent{} : Origin})
    case OParent{} ORoot{}: Logic.false_eq_true_absurd(h, {OParent{} == ORoot{} : Origin})
    case OParent{} OParent{}: {==}

# [proof->req~behavioral-initializer-contract~1]
def origin_eq_complete(+a: Origin, +b: Origin,
    h: {a == b : Origin}) -> {origin_eq(a, b) == True{} : Bool}:
  %h : {origin_eq(a, _) == True{} : Bool}
  origin_eq_refl(a)

# Attachment frame separating the generated child binder (slot 0 of `child`)
# from the original attachment identity `origin` and source captures (slots 1..depth).
# Matches Clafer/Behavioral/InitializerTransport.lean::Frame.
# [impl->req~behavioral-environments~1]
type Frame<-nu: Nat, -depth: Nat> is Data:
  Frame{
    +origin: FinLib.At(nu),
    +child: Environment.Env<nu, 1n+depth>
  }

def frame_origin(-nu: Nat, -depth: Nat, f: Frame<nu, depth>) -> FinLib.At(nu):
  match f:
    case Frame{orig, _}: orig

def frame_child(-nu: Nat, -depth: Nat, f: Frame<nu, depth>) ->
    Environment.Env<nu, 1n+depth>:
  match f:
    case Frame{_, ch}: ch

def frame_child_this(-nu: Nat, -depth: Nat, f: Frame<nu, depth>) -> FinLib.At(nu):
  Environment.env_this(nu, 1n+depth, frame_child(nu, depth, f))

# Replace the attachment context `this_obj` while keeping lexical captures intact.
# [impl->req~behavioral-environments~1]
def env_with_this(+nu: Nat, +depth: Nat, +env: Environment.Env<nu, depth>,
    +x: FinLib.At(nu)) -> Environment.Env<nu, depth>:
  match env:
    case Environment.Env{_, locals}: Environment.Env{x, locals}

# Move an original environment into child `x`: `origin` retains `env.this_obj`,
# `child.this_obj` becomes `x`, slot 0 holds the generated child singleton `{x}`,
# and source captures occupy successor slots 1..depth.
# Matches Clafer/Behavioral/InitializerTransport.lean::move.
# [impl->req~behavioral-environments~1]
def move_frame(+nu: Nat, +depth: Nat, +env: Environment.Env<nu, depth>,
    +x: FinLib.At(nu)) -> Frame<nu, depth>:
  match env:
    case Environment.Env{orig, locals}:
      Frame{orig,
        Environment.Env{x, FinLib.Cell{Environment.singleton_mask(nu, x), locals}}}

# Drop the generated child slot 0 and restore `this_obj = f.origin`.
# Matches Clafer/Behavioral/InitializerTransport.lean::Frame.restore.
# [impl->req~behavioral-environments~1]
def restore_frame(+nu: Nat, +depth: Nat, +f: Frame<nu, depth>) ->
    Environment.Env<nu, depth>:
  match f:
    case Frame{orig, Environment.Env{_, FinLib.Cell{_, locals}}}:
      Environment.Env{orig, locals}

# Insert a source binder `s` after the generated child slot (at index 1),
# keeping `f.origin` and `f.child.this_obj` unchanged and avoiding capture.
# Matches Clafer/Behavioral/InitializerTransport.lean::Frame.push.
# [impl->req~behavioral-environments~1]
def push_frame(+nu: Nat, +depth: Nat, +f: Frame<nu, depth>,
    +s: FinLib.Vec(Bool, nu)) -> Frame<nu, 1n+depth>:
  move_frame(nu, 1n+depth,
    Environment.push_env(nu, depth, restore_frame(nu, depth, f), s),
    frame_child_this(nu, depth, f))

# Depth-erased list environment view of a restored frame for Formula evaluation.
# [impl->req~behavioral-environments~1]
def restore_list_env(+nu: Nat, +depth: Nat, +f: Frame<nu, depth>) ->
    Environment.ListEnv<nu>:
  Environment.env_to_list(nu, depth, restore_frame(nu, depth, f))

# ---------------------------------------------------------------------------
# 2. Strict 3-way partial choose and Maybe helpers
# ---------------------------------------------------------------------------

# [impl->req~behavioral-reference-atoms~1]
def is_some(-A: Data, +m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

def MaybeIsNone(-A: Data, m: Maybe<&2, A>) -> Data:
  match m:
    case None{}: Unit
    case Some{_}: Empty

def none_eq_some_empty(-A: Data, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  %h : MaybeIsNone(A, _)
  Unit{}

def none_eq_some_absurd(-A: Data, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}, -R: Type) -> R:
  Empty.absurd(R, none_eq_some_empty(A, x, h))

# Strict conditional value selection: condition AND both branches (including the
# unselected branch) must be defined (`Some`).
# Matches Clafer/Behavioral/InitializerTransport.lean::choose.
# [impl->req~behavioral-reference-atoms~1]
def choose_opt(-A: Data, +c: Maybe<&2, Bool>,
    +yes: Maybe<&2, A>, +no: Maybe<&2, A>) -> Maybe<&2, A>:
  match c:
    case None{}: None{}
    case Some{b}:
      match b:
        case True{}:
          match yes:
            case None{}: None{}
            case Some{a}:
              match no:
                case None{}: None{}
                case Some{_}: Some{a}
        case False{}:
          match yes:
            case None{}: None{}
            case Some{_}:
              match no:
                case None{}: None{}
                case Some{z}: Some{z}

# ---------------------------------------------------------------------------
# 3. Fixed-identity original attachment (root vs static parent)
# ---------------------------------------------------------------------------

# Resolve the original attachment identity once from static ownership.
# Matches Clafer/Behavioral/InitializerTransport.lean::original.
# [impl->req~behavioral-initializer-contract~1]
def original_obj(+nc: Nat, +nu: Nat, +ids: Trace.Identities<nc, nu>,
    +orig: Origin, +x: FinLib.At(nu)) -> Maybe<&2, FinLib.At(nu)>:
  match orig:
    case ORoot{}: Some{Trace.ids_root(nc, nu, ids)}
    case OParent{}:
      FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(nc, nu, ids), x)

def attach_env_from(-nu: Nat, -depth: Nat,
    +caps: FinLib.Vec(FinLib.Vec(Bool, nu), depth),
    +mo: Maybe<&2, FinLib.At(nu)>) -> Maybe<&2, Environment.Env<nu, depth>>:
  match mo:
    case None{}: None{}
    case Some{o}: Some{Environment.Env{o, caps}}

# Build the original environment from resolved ownership; missing parent stays None.
# [impl->req~behavioral-environments~1]
# [impl->req~behavioral-initializer-contract~1]
def attach_env(+nc: Nat, +nu: Nat, +depth: Nat,
    +ids: Trace.Identities<nc, nu>, +orig: Origin,
    +caps: FinLib.Vec(FinLib.Vec(Bool, nu), depth),
    +x: FinLib.At(nu)) -> Maybe<&2, Environment.Env<nu, depth>>:
  attach_env_from(nu, depth, caps, original_obj(nc, nu, ids, orig, x))

def attach_frame_from(+nu: Nat, +depth: Nat,
    +caps: FinLib.Vec(FinLib.Vec(Bool, nu), depth), +x: FinLib.At(nu),
    +mo: Maybe<&2, FinLib.At(nu)>) -> Maybe<&2, Frame<nu, depth>>:
  match mo:
    case None{}: None{}
    case Some{o}: Some{move_frame(nu, depth, Environment.Env{o, caps}, x)}

# Construct a transported child frame from resolved ownership.
# Matches Clafer/Behavioral/InitializerTransport.lean::attach.
# [impl->req~behavioral-environments~1]
# [impl->req~behavioral-initializer-contract~1]
def attach_frame(+nc: Nat, +nu: Nat, +depth: Nat,
    +ids: Trace.Identities<nc, nu>, +orig: Origin,
    +caps: FinLib.Vec(FinLib.Vec(Bool, nu), depth),
    +x: FinLib.At(nu)) -> Maybe<&2, Frame<nu, depth>>:
  attach_frame_from(nu, depth, caps, x, original_obj(nc, nu, ids, orig, x))

# Restore an optional transported frame to its original environment.
# [impl->req~behavioral-environments~1]
def restore_maybe_frame(+nu: Nat, +depth: Nat,
    +mf: Maybe<&2, Frame<nu, depth>>) -> Maybe<&2, Environment.Env<nu, depth>>:
  match mf:
    case None{}: None{}
    case Some{f}: Some{restore_frame(nu, depth, f)}

# ---------------------------------------------------------------------------
# 4. Proved Theorems (Laws 1–4 + capture-avoidance & observation preservation)
# ---------------------------------------------------------------------------

# Law 1: Restoring a moved frame recovers the exact original environment
# (Clafer/Behavioral/InitializerTransport.lean::restore_move).
# [proof->req~behavioral-environments~1]
def transport_restore_move(+nu: Nat, +depth: Nat,
    +env: Environment.Env<nu, depth>, +x: FinLib.At(nu)) ->
    {restore_frame(nu, depth, move_frame(nu, depth, env, x)) == env :
     Environment.Env<nu, depth>}:
  match env:
    case Environment.Env{_, _}: {==}

# Law 2: Restoring a pushed frame agrees with pushing onto the restored environment
# (Clafer/Behavioral/InitializerTransport.lean::restore_push).
# [proof->req~behavioral-environments~1]
def transport_restore_push(+nu: Nat, +depth: Nat,
    +f: Frame<nu, depth>, +s: FinLib.Vec(Bool, nu)) ->
    {restore_frame(nu, 1n+depth, push_frame(nu, depth, f, s)) ==
     Environment.push_env(nu, depth, restore_frame(nu, depth, f), s) :
     Environment.Env<nu, 1n+depth>}:
  transport_restore_move(nu, 1n+depth,
    Environment.push_env(nu, depth, restore_frame(nu, depth, f), s),
    frame_child_this(nu, depth, f))

# Generated child slot 0 and shifted source-capture lookup laws (capture avoidance).
# [proof->req~behavioral-environments~1]
def move_frame_slot_zero(+nu: Nat, +depth: Nat,
    +env: Environment.Env<nu, depth>, +x: FinLib.At(nu)) ->
    {Environment.lookup_env(nu, 1n+depth,
       frame_child(nu, depth, move_frame(nu, depth, env, x)), FinLib.ZeroIndex{}) ==
     Environment.singleton_mask(nu, x) : FinLib.Vec(Bool, nu)}:
  match env:
    case Environment.Env{_, _}: {==}

# [proof->req~behavioral-environments~1]
def move_frame_slot_succ(+nu: Nat, +depth: Nat,
    +env: Environment.Env<nu, depth>, +x: FinLib.At(nu), +i: FinLib.At(depth)) ->
    {Environment.lookup_env(nu, 1n+depth,
       frame_child(nu, depth, move_frame(nu, depth, env, x)), FinLib.NextIndex{i}) ==
     Environment.lookup_env(nu, depth, env, i) : FinLib.Vec(Bool, nu)}:
  match env:
    case Environment.Env{_, _}: {==}

# [proof->req~behavioral-environments~1]
def push_frame_slot_one(+nu: Nat, +depth: Nat,
    +f: Frame<nu, depth>, +s: FinLib.Vec(Bool, nu)) ->
    {Environment.lookup_env(nu, 1n+(1n+depth),
       frame_child(nu, 1n+depth, push_frame(nu, depth, f, s)),
       FinLib.NextIndex{FinLib.ZeroIndex{}}) == s : FinLib.Vec(Bool, nu)}:
  match f:
    case Frame{_, Environment.Env{_, FinLib.Cell{_, _}}}: {==}

# [proof->req~behavioral-environments~1]
def push_frame_slot_succ2(+nu: Nat, +depth: Nat,
    +f: Frame<nu, depth>, +s: FinLib.Vec(Bool, nu), +i: FinLib.At(depth)) ->
    {Environment.lookup_env(nu, 1n+(1n+depth),
       frame_child(nu, 1n+depth, push_frame(nu, depth, f, s)),
       FinLib.NextIndex{FinLib.NextIndex{i}}) ==
     Environment.lookup_env(nu, depth, restore_frame(nu, depth, f), i) :
     FinLib.Vec(Bool, nu)}:
  match f:
    case Frame{_, Environment.Env{_, FinLib.Cell{_, _}}}: {==}

# Source formula evaluation is preserved verbatim through frame move and push
# (Clafer/Behavioral/InitializerTransport.lean::{formula_preserved, binder_preserved}).
# [proof->req~behavioral-environments~1]
def transport_formula_preserved(+n: Nat, +nu: Nat, +last: Nat, +depth: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.Env<nu, depth>, +x: FinLib.At(nu),
    +phi: Formula.SourceFormula, +t: Nat) ->
    {Formula.eval_at(n, nu, last, ctx, sign,
       restore_list_env(nu, depth, move_frame(nu, depth, env, x)), phi, t) ==
     Formula.eval_at(n, nu, last, ctx, sign,
       Environment.env_to_list(nu, depth, env), phi, t) : Bool}:
  Equal.cong(Environment.Env<nu, depth>, Bool,
    e => Formula.eval_at(n, nu, last, ctx, sign, Environment.env_to_list(nu, depth, e), phi, t),
    restore_frame(nu, depth, move_frame(nu, depth, env, x)), env,
    transport_restore_move(nu, depth, env, x))

# [proof->req~behavioral-environments~1]
def transport_binder_formula_preserved(+n: Nat, +nu: Nat, +last: Nat, +depth: Nat,
    +ctx: Formula.ObsCtx<n, nu, last>, +sign: Bool,
    +env: Environment.Env<nu, depth>, +x: FinLib.At(nu),
    +s: FinLib.Vec(Bool, nu), +phi: Formula.SourceFormula, +t: Nat) ->
    {Formula.eval_at(n, nu, last, ctx, sign,
       restore_list_env(nu, 1n+depth,
         push_frame(nu, depth, move_frame(nu, depth, env, x), s)), phi, t) ==
     Formula.eval_at(n, nu, last, ctx, sign,
       Environment.env_to_list(nu, 1n+depth, Environment.push_env(nu, depth, env, s)),
       phi, t) : Bool}:
  +e1: Environment.Env<nu, 1n+depth> =
    restore_frame(nu, 1n+depth, push_frame(nu, depth, move_frame(nu, depth, env, x), s))
  +e2: Environment.Env<nu, 1n+depth> =
    Environment.push_env(nu, depth, restore_frame(nu, depth, move_frame(nu, depth, env, x)), s)
  +e3: Environment.Env<nu, 1n+depth> = Environment.push_env(nu, depth, env, s)
  +heq: {e1 == e3 : Environment.Env<nu, 1n+depth>} =
    Equal.trans(Environment.Env<nu, 1n+depth>, e1, e2, e3,
      transport_restore_push(nu, depth, move_frame(nu, depth, env, x), s),
      Equal.cong(Environment.Env<nu, depth>, Environment.Env<nu, 1n+depth>,
        e => Environment.push_env(nu, depth, e, s),
        restore_frame(nu, depth, move_frame(nu, depth, env, x)), env,
        transport_restore_move(nu, depth, env, x)))
  Equal.cong(Environment.Env<nu, 1n+depth>, Bool,
    e => Formula.eval_at(n, nu, last, ctx, sign, Environment.env_to_list(nu, 1n+depth, e), phi, t),
    e1, e3, heq)

# Law 3: Strict 3-way partial choose is defined iff condition and both branches
# are defined (Clafer/Behavioral/InitializerTransport.lean::choose_defined).
# [proof->req~behavioral-reference-atoms~1]
def transport_choose_defined_iff(-A: Data, +c: Maybe<&2, Bool>,
    +yes: Maybe<&2, A>, +no: Maybe<&2, A>) ->
    {is_some(A, choose_opt(A, c, yes, no)) ==
     Bool.and(is_some(Bool, c), Bool.and(is_some(A, yes), is_some(A, no))) : Bool}:
  match c:
    case None{}: {==}
    case Some{b}:
      match b:
        case True{}:
          match yes:
            case None{}: {==}
            case Some{_}:
              match no:
                case None{}: {==}
                case Some{_}: {==}
        case False{}:
          match yes:
            case None{}: {==}
            case Some{_}:
              match no:
                case None{}: {==}
                case Some{_}: {==}

def restore_attach_frame_from(+nu: Nat, +depth: Nat,
    +caps: FinLib.Vec(FinLib.Vec(Bool, nu), depth), +x: FinLib.At(nu),
    +mo: Maybe<&2, FinLib.At(nu)>) ->
    {restore_maybe_frame(nu, depth, attach_frame_from(nu, depth, caps, x, mo)) ==
     attach_env_from(nu, depth, caps, mo) :
     Maybe<&2, Environment.Env<nu, depth>>}:
  match mo:
    case None{}: {==}
    case Some{_}: {==}

# Restoring an attached frame always recovers `attach_env` (including None).
# [proof->req~behavioral-environments~1]
def restore_attach_frame(+nc: Nat, +nu: Nat, +depth: Nat,
    +ids: Trace.Identities<nc, nu>, +orig: Origin,
    +caps: FinLib.Vec(FinLib.Vec(Bool, nu), depth), +x: FinLib.At(nu)) ->
    {restore_maybe_frame(nu, depth, attach_frame(nc, nu, depth, ids, orig, caps, x)) ==
     attach_env(nc, nu, depth, ids, orig, caps, x) :
     Maybe<&2, Environment.Env<nu, depth>>}:
  restore_attach_frame_from(nu, depth, caps, x, original_obj(nc, nu, ids, orig, x))

# [proof->req~behavioral-environments~1]
def attach_env_root(+nc: Nat, +nu: Nat, +depth: Nat,
    +ids: Trace.Identities<nc, nu>,
    +caps: FinLib.Vec(FinLib.Vec(Bool, nu), depth), +x: FinLib.At(nu)) ->
    {attach_env(nc, nu, depth, ids, ORoot{}, caps, x) ==
     Some{Environment.Env{Trace.ids_root(nc, nu, ids), caps}} :
     Maybe<&2, Environment.Env<nu, depth>>}:
  {==}

# [proof->req~behavioral-environments~1]
def attach_env_parent(+nc: Nat, +nu: Nat, +depth: Nat,
    +ids: Trace.Identities<nc, nu>,
    +caps: FinLib.Vec(FinLib.Vec(Bool, nu), depth),
    +x: FinLib.At(nu), +p: FinLib.At(nu),
    +hpar: {FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(nc, nu, ids), x) ==
            Some{p} : Maybe<&2, FinLib.At(nu)>}) ->
    {attach_env(nc, nu, depth, ids, OParent{}, caps, x) ==
     Some{Environment.Env{p, caps}} :
     Maybe<&2, Environment.Env<nu, depth>>}:
  %Equal.sym(Maybe<&2, FinLib.At(nu)>,
     FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(nc, nu, ids), x),
     Some{p}, hpar) :
    {attach_env_from(nu, depth, caps, _) == Some{Environment.Env{p, caps}} :
     Maybe<&2, Environment.Env<nu, depth>>}
  {==}

# [proof->req~behavioral-environments~1]
def attach_frame_root(+nc: Nat, +nu: Nat, +depth: Nat,
    +ids: Trace.Identities<nc, nu>,
    +caps: FinLib.Vec(FinLib.Vec(Bool, nu), depth), +x: FinLib.At(nu)) ->
    {attach_frame(nc, nu, depth, ids, ORoot{}, caps, x) ==
     Some{move_frame(nu, depth, Environment.Env{Trace.ids_root(nc, nu, ids), caps}, x)} :
     Maybe<&2, Frame<nu, depth>>}:
  {==}

# [proof->req~behavioral-environments~1]
def attach_frame_parent(+nc: Nat, +nu: Nat, +depth: Nat,
    +ids: Trace.Identities<nc, nu>,
    +caps: FinLib.Vec(FinLib.Vec(Bool, nu), depth),
    +x: FinLib.At(nu), +p: FinLib.At(nu),
    +hpar: {FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(nc, nu, ids), x) ==
            Some{p} : Maybe<&2, FinLib.At(nu)>}) ->
    {attach_frame(nc, nu, depth, ids, OParent{}, caps, x) ==
     Some{move_frame(nu, depth, Environment.Env{p, caps}, x)} :
     Maybe<&2, Frame<nu, depth>>}:
  %Equal.sym(Maybe<&2, FinLib.At(nu)>,
     FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(nc, nu, ids), x),
     Some{p}, hpar) :
    {attach_frame_from(nu, depth, caps, x, _) ==
     Some{move_frame(nu, depth, Environment.Env{p, caps}, x)} :
     Maybe<&2, Frame<nu, depth>>}
  {==}

# Missing parent ownership stays absent (None) under OParent attachment.
# [proof->req~behavioral-environments~1]
def attach_parent_none(+nc: Nat, +nu: Nat, +depth: Nat,
    +ids: Trace.Identities<nc, nu>,
    +caps: FinLib.Vec(FinLib.Vec(Bool, nu), depth), +x: FinLib.At(nu),
    +hnone: {FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(nc, nu, ids), x) ==
             None{} : Maybe<&2, FinLib.At(nu)>}) ->
    Logic.And(
      {attach_env(nc, nu, depth, ids, OParent{}, caps, x) == None{} :
       Maybe<&2, Environment.Env<nu, depth>>},
      {attach_frame(nc, nu, depth, ids, OParent{}, caps, x) == None{} :
       Maybe<&2, Frame<nu, depth>>}):
  (Equal.cong(Maybe<&2, FinLib.At(nu)>, Maybe<&2, Environment.Env<nu, depth>>,
     mo => attach_env_from(nu, depth, caps, mo),
     FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(nc, nu, ids), x),
     None{}, hnone),
   Equal.cong(Maybe<&2, FinLib.At(nu)>, Maybe<&2, Frame<nu, depth>>,
     mo => attach_frame_from(nu, depth, caps, x, mo),
     FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(nc, nu, ids), x),
     None{}, hnone))

# Law 4: Fixed-identity attachment under root and owned parent, for both
# restored environments (`attach_env`) and transported frames (`attach_frame`)
# (Clafer/Behavioral/InitializerTransport.lean::{attach_root, attach_parent}).
# [proof->req~behavioral-environments~1]
# [proof->req~behavioral-initializer-contract~1]
def transport_attach_parent_root(+nc: Nat, +nu: Nat, +depth: Nat,
    +ids: Trace.Identities<nc, nu>,
    +caps: FinLib.Vec(FinLib.Vec(Bool, nu), depth),
    +x: FinLib.At(nu), +p: FinLib.At(nu),
    +hpar: {FinLib.get(Maybe<&2, FinLib.At(nu)>, nu, Trace.ids_parent(nc, nu, ids), x) ==
            Some{p} : Maybe<&2, FinLib.At(nu)>}) ->
    Logic.And(
      {attach_env(nc, nu, depth, ids, ORoot{}, caps, x) ==
       Some{Environment.Env{Trace.ids_root(nc, nu, ids), caps}} :
       Maybe<&2, Environment.Env<nu, depth>>},
      Logic.And(
        {attach_env(nc, nu, depth, ids, OParent{}, caps, x) ==
         Some{Environment.Env{p, caps}} :
         Maybe<&2, Environment.Env<nu, depth>>},
        Logic.And(
          {attach_frame(nc, nu, depth, ids, ORoot{}, caps, x) ==
           Some{move_frame(nu, depth, Environment.Env{Trace.ids_root(nc, nu, ids), caps}, x)} :
           Maybe<&2, Frame<nu, depth>>},
          {attach_frame(nc, nu, depth, ids, OParent{}, caps, x) ==
           Some{move_frame(nu, depth, Environment.Env{p, caps}, x)} :
           Maybe<&2, Frame<nu, depth>>}))):
  (attach_env_root(nc, nu, depth, ids, caps, x),
   (attach_env_parent(nc, nu, depth, ids, caps, x, p, hpar),
    (attach_frame_root(nc, nu, depth, ids, caps, x),
     attach_frame_parent(nc, nu, depth, ids, caps, x, p, hpar))))
