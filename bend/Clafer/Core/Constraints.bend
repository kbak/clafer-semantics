import Base
import ../../Common/Logic.bend as Logic
import ../../Common/Nat.bend as NatLib
import ../../Common/Int.bend as IntLib
import ../../Common/Fin.bend as FinLib
import ../../Common/List.bend as ListLib

# Resolved core Clafer constraints: finite supports, typing, lexical binding,
# strict partial denotation, singleton integer extraction, Q7 version comparison,
# and kernel-checked semantic laws (SoSyM §6.2.2, D.1–D.4, Appendix 6).

# ---------------------------------------------------------------------------
# 1. Support, types, locals, operators, and core constraint AST
# ---------------------------------------------------------------------------

def Mask(nu: Nat) -> Data:
  FinLib.Vec(Bool, nu)

def RelMat(nu: Nat) -> Data:
  FinLib.Vec(FinLib.Vec(Bool, nu), nu)

def choose_maybe(-A: Data, +hit: Bool, +val: A, +rest: Maybe<&2, A>) -> Maybe<&2, A>:
  match hit:
    case True{}: Some{val}
    case False{}: rest

def guard_maybe(-A: Data, +ok: Bool, +m: Maybe<&2, A>) -> Maybe<&2, A>:
  match ok:
    case True{}: m
    case False{}: None{}

# [impl->req~clafer-core-support~1]
type MapKind is Data:
  KParent{}
  KRef{}
  KSuper{}

def map_kind_eq(+a: MapKind, +b: MapKind) -> Bool:
  match a b:
    case KParent{} KParent{}: True{}
    case KRef{} KRef{}: True{}
    case KSuper{} KSuper{}: True{}
    case _ _: False{}

# [impl->req~clafer-core-support~1]
type MapRef<-nc: Nat> is Data:
  MapRef{+owner: FinLib.At(nc), +kind: MapKind, +src: FinLib.At(nc), +tgt: FinLib.At(nc)}

# [impl->req~clafer-core-support~1]
type Support<-nc: Nat, -nm: Nat> is Data:
  Support{+class_ids: FinLib.Vec(Nat, nc), +is_int: FinLib.Vec(Bool, nc), +maps: FinLib.Vec(MapRef<nc>, nm)}

def support_class_ids(-nc: Nat, -nm: Nat, s: Support<nc, nm>) -> FinLib.Vec(Nat, nc):
  match s:
    case Support{cids, _, _}: cids

def support_is_int(-nc: Nat, -nm: Nat, s: Support<nc, nm>) -> FinLib.Vec(Bool, nc):
  match s:
    case Support{_, ii, _}: ii

def support_maps(-nc: Nat, -nm: Nat, s: Support<nc, nm>) -> FinLib.Vec(MapRef<nc>, nm):
  match s:
    case Support{_, _, ms}: ms

# [impl->req~clafer-core-typing~1]
type Collection<-nc: Nat> is Data:
  CSet{+c: FinLib.At(nc)}
  CBag{+c: FinLib.At(nc)}
  CRel{+src: FinLib.At(nc), +tgt: FinLib.At(nc)}

def collection_eq(+nc: Nat, +a: Collection<nc>, +b: Collection<nc>) -> Bool:
  match a b:
    case CSet{c1} CSet{c2}: FinLib.fin_eq(nc, c1, c2)
    case CBag{c1} CBag{c2}: FinLib.fin_eq(nc, c1, c2)
    case CRel{s1, t1} CRel{s2, t2}: Bool.and(FinLib.fin_eq(nc, s1, s2), FinLib.fin_eq(nc, t1, t2))
    case _ _: False{}

# [impl->req~clafer-core-typing~1]
type Ty<-nc: Nat> is Data:
  TColl{+col: Collection<nc>}
  TBool{}
  TInt{}

def ty_eq(+nc: Nat, +a: Ty<nc>, +b: Ty<nc>) -> Bool:
  match a b:
    case TColl{c1} TColl{c2}: collection_eq(nc, c1, c2)
    case TBool{} TBool{}: True{}
    case TInt{} TInt{}: True{}
    case _ _: False{}

# [impl->req~clafer-core-binding~1]
type Local<-nc: Nat> is Data:
  Local{+id: Nat, +cls: FinLib.At(nc)}

def local_id(-nc: Nat, l: Local<nc>) -> Nat:
  match l:
    case Local{i, _}: i

# [impl->req~clafer-core-typing~1]
type SetOp is Data:
  SUnion{}
  SInter{}
  SDiff{}

# [impl->req~clafer-core-typing~1]
type ArithOp is Data:
  AAdd{}
  ASub{}

# [impl->req~clafer-core-typing~1]
type CmpOp is Data:
  CLe{}
  CLt{}
  CEq{}
  CNe{}

# [impl->req~clafer-core-typing~1]
type Expr<-nc: Nat, -nm: Nat> is Data:
  EThis{}
  EVar{+id: Nat}
  EClass{+c: FinLib.At(nc)}
  EMap{+m: FinLib.At(nm)}
  EEmpty{+c: FinLib.At(nc)}
  EJoin{+lhs: Expr<nc, nm>, +rhs: Expr<nc, nm>}
  ESetOp{+op: SetOp, +lhs: Expr<nc, nm>, +rhs: Expr<nc, nm>}
  ECard{+e: Expr<nc, nm>}
  EWidenObj{+e: Expr<nc, nm>}
  EWidenRel{+e: Expr<nc, nm>}
  EIntLit{+z: IntLib.Integer}
  EExtractInt{+e: Expr<nc, nm>}
  EArith{+op: ArithOp, +lhs: Expr<nc, nm>, +rhs: Expr<nc, nm>}
  ECmp{+op: CmpOp, +lhs: Expr<nc, nm>, +rhs: Expr<nc, nm>}
  EEq{+lhs: Expr<nc, nm>, +rhs: Expr<nc, nm>}
  EBoolLit{+b: Bool}
  ENot{+e: Expr<nc, nm>}
  EAnd{+lhs: Expr<nc, nm>, +rhs: Expr<nc, nm>}
  EOr{+lhs: Expr<nc, nm>, +rhs: Expr<nc, nm>}
  EAll{+binder: Nat, +dom: Expr<nc, nm>, +body: Expr<nc, nm>}
  ESome{+binder: Nat, +dom: Expr<nc, nm>, +body: Expr<nc, nm>}
  ENo{+e: Expr<nc, nm>}
  EOne{+e: Expr<nc, nm>}
  ELone{+e: Expr<nc, nm>}

# Resolved syntax sugar matching Clafer/Constraints/Typing.lean.
# [impl->req~clafer-core-typing~1]
def e_implies(-nc: Nat, -nm: Nat, +p: Expr<nc, nm>, +q: Expr<nc, nm>) -> Expr<nc, nm>:
  ENot{EAnd{p, ENot{q}}}

# [impl->req~clafer-core-typing~1]
def e_iff(-nc: Nat, -nm: Nat, +p: Expr<nc, nm>, +q: Expr<nc, nm>) -> Expr<nc, nm>:
  EAnd{e_implies(nc, nm, p, q), e_implies(nc, nm, q, p)}

# [impl->req~clafer-core-typing~1]
def e_ge(-nc: Nat, -nm: Nat, +p: Expr<nc, nm>, +q: Expr<nc, nm>) -> Expr<nc, nm>:
  ENot{ECmp{CLt{}, p, q}}

# [impl->req~clafer-core-typing~1]
def e_some_coll(-nc: Nat, -nm: Nat, +e: Expr<nc, nm>) -> Expr<nc, nm>:
  ECmp{CLt{}, EIntLit{IntLib.zero()}, ECard{e}}

# ---------------------------------------------------------------------------
# 2. Support resolution, binder hygiene, and zero-fuel typechecker
# ---------------------------------------------------------------------------

def all_classes_known(+k: Nat, +cids: FinLib.Vec(Nat, k), +known_ids: List<&2, Nat>) -> Bool:
  match k:
    case 0n: True{}
    case 1n+p:
      match cids:
        case FinLib.Cell{hd, tl}: Bool.and(ListLib.mem_nat(hd, known_ids), all_classes_known(p, tl, known_ids))

def all_ints_primitive(+k: Nat, +cids: FinLib.Vec(Nat, k),
    +is_int: FinLib.Vec(Bool, k), +int_ids: List<&2, Nat>) -> Bool:
  match k:
    case 0n: True{}
    case 1n+p:
      match cids is_int:
        case FinLib.Cell{cid, tc} FinLib.Cell{ii, ti}:
          Bool.and(Logic.imp_bool(ii, ListLib.mem_nat(cid, int_ids)), all_ints_primitive(p, tc, ti, int_ids))

def map_ref_kind_valid(+kind: MapKind, +oid: Nat, +sid: Nat, +tid: Nat) -> Bool:
  match kind:
    case KParent{}: Bool.or(NatLib.nat_eq(oid, sid), NatLib.nat_eq(oid, tid))
    case KRef{}: True{}
    case KSuper{}: Bool.and(NatLib.nat_eq(oid, sid), Bool.not(NatLib.nat_eq(sid, tid)))

def map_ref_valid_bool(+nc: Nat, +cids: FinLib.Vec(Nat, nc), +mr: MapRef<nc>) -> Bool:
  match mr:
    case MapRef{owner, kind, src, tgt}:
      map_ref_kind_valid(kind, FinLib.get(Nat, nc, cids, owner),
        FinLib.get(Nat, nc, cids, src), FinLib.get(Nat, nc, cids, tgt))

def all_maps_valid(+nc: Nat, +k: Nat, +cids: FinLib.Vec(Nat, nc), +maps: FinLib.Vec(MapRef<nc>, k)) -> Bool:
  match k:
    case 0n: True{}
    case 1n+p:
      match maps:
        case FinLib.Cell{hd, tl}: Bool.and(map_ref_valid_bool(nc, cids, hd), all_maps_valid(nc, p, cids, tl))

# [impl->req~clafer-core-support~1]
def support_resolved_bool(+nc: Nat, +nm: Nat, +sup: Support<nc, nm>,
    +known_ids: List<&2, Nat>, +int_ids: List<&2, Nat>) -> Bool:
  match sup:
    case Support{cids, ii, ms}:
      Bool.and(all_classes_known(nc, cids, known_ids),
        Bool.and(all_ints_primitive(nc, cids, ii, int_ids), all_maps_valid(nc, nm, cids, ms)))

# [impl->req~clafer-core-binding~1]
def local_ids(-nc: Nat, +locals: List<&2, Local<nc>>) -> List<&2, Nat>:
  match locals:
    case Nil{}: Nil{}
    case Local{i, _} <> rest: i <> local_ids(nc, rest)

# [impl->req~clafer-core-binding~1]
def local_id_mem(-nc: Nat, +id: Nat, +locals: List<&2, Local<nc>>) -> Bool:
  ListLib.mem_nat(id, local_ids(nc, locals))

# [impl->req~clafer-core-binding~1]
def binders_nodup_bool(-nc: Nat, +locals: List<&2, Local<nc>>) -> Bool:
  ListLib.nodup_nat(local_ids(nc, locals))

def find_super_go(+nc: Nat, +k: Nat, +maps: FinLib.Vec(MapRef<nc>, k), +c: FinLib.At(nc)) ->
    Maybe<&2, FinLib.At(nc)>:
  match k:
    case 0n: None{}
    case 1n+p:
      match maps:
        case FinLib.Cell{MapRef{_, KSuper{}, src, tgt}, tl}:
          choose_maybe(FinLib.At(nc), FinLib.fin_eq(nc, src, c), tgt, find_super_go(nc, p, tl, c))
        case FinLib.Cell{_, tl}: find_super_go(nc, p, tl, c)

# [impl->req~clafer-core-typing~1]
def widen_step(+nc: Nat, +nm: Nat, +sup: Support<nc, nm>, +c: FinLib.At(nc)) -> FinLib.At(nc):
  Maybe.default(&2, FinLib.At(nc), find_super_go(nc, nm, support_maps(nc, nm, sup), c), c)

def default_context(+nc: Nat) -> Maybe<&2, FinLib.At(nc)>:
  match nc:
    case 0n: None{}
    case 1n+_: Some{FinLib.ZeroIndex{}}

def tc_opt_set(-nc: Nat, +oc: Maybe<&2, FinLib.At(nc)>) -> Maybe<&2, Ty<nc>>:
  match oc:
    case None{}: None{}
    case Some{c}: Some{TColl{CSet{c}}}

def tc_map_ty(-nc: Nat, +mr: MapRef<nc>) -> Maybe<&2, Ty<nc>>:
  match mr:
    case MapRef{_, _, s, t}: Some{TColl{CRel{s, t}}}

def tc_join(+nc: Nat, +tl: Maybe<&2, Ty<nc>>, +tr: Maybe<&2, Ty<nc>>) -> Maybe<&2, Ty<nc>>:
  match tl tr:
    case Some{TColl{CSet{x}}} Some{TColl{CRel{x2, y}}}:
      guard_maybe(Ty<nc>, FinLib.fin_eq(nc, x, x2), Some{TColl{CSet{y}}})
    case Some{TColl{CBag{x}}} Some{TColl{CRel{x2, y}}}:
      guard_maybe(Ty<nc>, FinLib.fin_eq(nc, x, x2), Some{TColl{CSet{y}}})
    case Some{TColl{CRel{x, y}}} Some{TColl{CRel{y2, z}}}:
      guard_maybe(Ty<nc>, FinLib.fin_eq(nc, y, y2), Some{TColl{CRel{x, z}}})
    case _ _: None{}

def tc_set_op(+nc: Nat, +tl: Maybe<&2, Ty<nc>>, +tr: Maybe<&2, Ty<nc>>) -> Maybe<&2, Ty<nc>>:
  match tl tr:
    case Some{TColl{c1}} Some{TColl{c2}}: guard_maybe(Ty<nc>, collection_eq(nc, c1, c2), Some{TColl{c1}})
    case _ _: None{}

def tc_coll_to(-nc: Nat, +res: Ty<nc>, +t: Maybe<&2, Ty<nc>>) -> Maybe<&2, Ty<nc>>:
  match t:
    case Some{TColl{_}}: Some{res}
    case _: None{}

def tc_widen_obj(+nc: Nat, +nm: Nat, +sup: Support<nc, nm>, +t: Maybe<&2, Ty<nc>>) -> Maybe<&2, Ty<nc>>:
  match t:
    case Some{TColl{CSet{c}}}: Some{TColl{CSet{widen_step(nc, nm, sup, c)}}}
    case Some{TColl{CBag{c}}}: Some{TColl{CBag{widen_step(nc, nm, sup, c)}}}
    case _: None{}

def tc_widen_rel(+nc: Nat, +nm: Nat, +sup: Support<nc, nm>, +t: Maybe<&2, Ty<nc>>) -> Maybe<&2, Ty<nc>>:
  match t:
    case Some{TColl{CRel{s, tg}}}: Some{TColl{CRel{widen_step(nc, nm, sup, s), widen_step(nc, nm, sup, tg)}}}
    case _: None{}

def tc_extract_int(+nc: Nat, +nm: Nat, +sup: Support<nc, nm>, +t: Maybe<&2, Ty<nc>>) -> Maybe<&2, Ty<nc>>:
  match t:
    case Some{TColl{CSet{c}}}: guard_maybe(Ty<nc>, FinLib.get(Bool, nc, support_is_int(nc, nm, sup), c), Some{TInt{}})
    case Some{TColl{CBag{c}}}: guard_maybe(Ty<nc>, FinLib.get(Bool, nc, support_is_int(nc, nm, sup), c), Some{TInt{}})
    case _: None{}

def tc_int_bin(-nc: Nat, +res: Ty<nc>, +tl: Maybe<&2, Ty<nc>>, +tr: Maybe<&2, Ty<nc>>) -> Maybe<&2, Ty<nc>>:
  match tl tr:
    case Some{TInt{}} Some{TInt{}}: Some{res}
    case _ _: None{}

def tc_eq(+nc: Nat, +tl: Maybe<&2, Ty<nc>>, +tr: Maybe<&2, Ty<nc>>) -> Maybe<&2, Ty<nc>>:
  match tl tr:
    case Some{t1} Some{t2}: guard_maybe(Ty<nc>, ty_eq(nc, t1, t2), Some{TBool{}})
    case _ _: None{}

def tc_bool_un(-nc: Nat, +t: Maybe<&2, Ty<nc>>) -> Maybe<&2, Ty<nc>>:
  match t:
    case Some{TBool{}}: Some{TBool{}}
    case _: None{}

def tc_bool_bin(-nc: Nat, +tl: Maybe<&2, Ty<nc>>, +tr: Maybe<&2, Ty<nc>>) -> Maybe<&2, Ty<nc>>:
  match tl tr:
    case Some{TBool{}} Some{TBool{}}: Some{TBool{}}
    case _ _: None{}

def tc_dom_cls(-nc: Nat, +td: Maybe<&2, Ty<nc>>) -> Maybe<&2, FinLib.At(nc)>:
  match td:
    case Some{TColl{CSet{c}}}: Some{c}
    case Some{TColl{CBag{c}}}: Some{c}
    case _: None{}

def TcEnv(-nc: Nat) -> Data:
  List<&2, Logic.And(Nat, Maybe<&2, FinLib.At(nc)>)>

def locals_to_tc(-nc: Nat, +ls: List<&2, Local<nc>>) -> TcEnv(nc):
  match ls:
    case Nil{}: Nil{}
    case Local{i, c} <> rest: (i, Some{c}) <> locals_to_tc(nc, rest)

def tc_env_mem(-nc: Nat, +id: Nat, +ls: TcEnv(nc)) -> Bool:
  match ls:
    case Nil{}: False{}
    case (k, _) <> rest: Bool.or(NatLib.nat_eq(k, id), tc_env_mem(nc, id, rest))

def tc_env_lookup_hit(-nc: Nat, +hit: Bool, +oc: Maybe<&2, FinLib.At(nc)>,
    +rest: Maybe<&2, FinLib.At(nc)>) -> Maybe<&2, FinLib.At(nc)>:
  match hit:
    case True{}: oc
    case False{}: rest

def tc_env_lookup(-nc: Nat, +id: Nat, +ls: TcEnv(nc)) -> Maybe<&2, FinLib.At(nc)>:
  match ls:
    case Nil{}: None{}
    case (k, oc) <> rest: tc_env_lookup_hit(nc, NatLib.nat_eq(k, id), oc, tc_env_lookup(nc, id, rest))

def tc_quant_finish(-nc: Nat, +dup: Bool, +dc: Maybe<&2, FinLib.At(nc)>,
    +tb: Maybe<&2, Ty<nc>>) -> Maybe<&2, Ty<nc>>:
  match dup dc:
    case False{} Some{_}: tc_bool_un(nc, tb)
    case _ _: None{}

def typecheck_go(+nc: Nat, +nm: Nat, +sup: Support<nc, nm>,
    +ctx: Maybe<&2, FinLib.At(nc)>, +e: Expr<nc, nm>, +ls: TcEnv(nc)) -> Maybe<&2, Ty<nc>>:
  match e:
    case EThis{}: tc_opt_set(nc, ctx)
    case EVar{id}: tc_opt_set(nc, tc_env_lookup(nc, id, ls))
    case EClass{c}: Some{TColl{CSet{c}}}
    case EMap{m}: tc_map_ty(nc, FinLib.get(MapRef<nc>, nm, support_maps(nc, nm, sup), m))
    case EEmpty{c}: Some{TColl{CSet{c}}}
    case EJoin{l, r}: tc_join(nc, typecheck_go(nc, nm, sup, ctx, l, ls), typecheck_go(nc, nm, sup, ctx, r, ls))
    case ESetOp{_, l, r}: tc_set_op(nc, typecheck_go(nc, nm, sup, ctx, l, ls), typecheck_go(nc, nm, sup, ctx, r, ls))
    case ECard{a}: tc_coll_to(nc, TInt{}, typecheck_go(nc, nm, sup, ctx, a, ls))
    case EWidenObj{a}: tc_widen_obj(nc, nm, sup, typecheck_go(nc, nm, sup, ctx, a, ls))
    case EWidenRel{a}: tc_widen_rel(nc, nm, sup, typecheck_go(nc, nm, sup, ctx, a, ls))
    case EIntLit{_}: Some{TInt{}}
    case EExtractInt{a}: tc_extract_int(nc, nm, sup, typecheck_go(nc, nm, sup, ctx, a, ls))
    case EArith{_, l, r}: tc_int_bin(nc, TInt{}, typecheck_go(nc, nm, sup, ctx, l, ls), typecheck_go(nc, nm, sup, ctx, r, ls))
    case ECmp{_, l, r}: tc_int_bin(nc, TBool{}, typecheck_go(nc, nm, sup, ctx, l, ls), typecheck_go(nc, nm, sup, ctx, r, ls))
    case EEq{l, r}: tc_eq(nc, typecheck_go(nc, nm, sup, ctx, l, ls), typecheck_go(nc, nm, sup, ctx, r, ls))
    case EBoolLit{_}: Some{TBool{}}
    case ENot{a}: tc_bool_un(nc, typecheck_go(nc, nm, sup, ctx, a, ls))
    case EAnd{l, r}: tc_bool_bin(nc, typecheck_go(nc, nm, sup, ctx, l, ls), typecheck_go(nc, nm, sup, ctx, r, ls))
    case EOr{l, r}: tc_bool_bin(nc, typecheck_go(nc, nm, sup, ctx, l, ls), typecheck_go(nc, nm, sup, ctx, r, ls))
    case EAll{x, dom, body}:
      +dc: Maybe<&2, FinLib.At(nc)> = tc_dom_cls(nc, typecheck_go(nc, nm, sup, ctx, dom, ls))
      tc_quant_finish(nc, tc_env_mem(nc, x, ls), dc, typecheck_go(nc, nm, sup, ctx, body, (x, dc) <> ls))
    case ESome{x, dom, body}:
      +dc: Maybe<&2, FinLib.At(nc)> = tc_dom_cls(nc, typecheck_go(nc, nm, sup, ctx, dom, ls))
      tc_quant_finish(nc, tc_env_mem(nc, x, ls), dc, typecheck_go(nc, nm, sup, ctx, body, (x, dc) <> ls))
    case ENo{a}: tc_coll_to(nc, TBool{}, typecheck_go(nc, nm, sup, ctx, a, ls))
    case EOne{a}: tc_coll_to(nc, TBool{}, typecheck_go(nc, nm, sup, ctx, a, ls))
    case ELone{a}: tc_coll_to(nc, TBool{}, typecheck_go(nc, nm, sup, ctx, a, ls))

# [impl->req~clafer-core-typing~1]
# [impl->req~clafer-core-binding~1]
def typecheck_with_ctx(+nc: Nat, +nm: Nat, +sup: Support<nc, nm>,
    +ctx: Maybe<&2, FinLib.At(nc)>, +locals: List<&2, Local<nc>>, +e: Expr<nc, nm>) -> Maybe<&2, Ty<nc>>:
  guard_maybe(Ty<nc>, binders_nodup_bool(nc, locals), typecheck_go(nc, nm, sup, ctx, e, locals_to_tc(nc, locals)))

# [impl->req~clafer-core-typing~1]
# [impl->req~clafer-core-binding~1]
def typecheck(+nc: Nat, +nm: Nat, +sup: Support<nc, nm>,
    +locals: List<&2, Local<nc>>, +e: Expr<nc, nm>) -> Maybe<&2, Ty<nc>>:
  typecheck_with_ctx(nc, nm, sup, default_context(nc), locals, e)

# ---------------------------------------------------------------------------
# 3. Finite bindings, environments, masks/relations, and integer extraction
# ---------------------------------------------------------------------------

# [impl->req~clafer-integer-extraction~1]
type ObjTag is Data:
  StructObj{+id: Nat}
  IntObj{+val: IntLib.Integer}

# [impl->req~clafer-constraint-environments~1]
type FinBinding<-nc: Nat, -nm: Nat, -nu: Nat> is Data:
  FinBinding{
    +tags: FinLib.Vec(ObjTag, nu),
    +classes: FinLib.Vec(Mask(nu), nc),
    +maps: FinLib.Vec(RelMat(nu), nm)
  }

def binding_tags(-nc: Nat, -nm: Nat, -nu: Nat, b: FinBinding<nc, nm, nu>) -> FinLib.Vec(ObjTag, nu):
  match b:
    case FinBinding{ts, _, _}: ts

def binding_classes(-nc: Nat, -nm: Nat, -nu: Nat, b: FinBinding<nc, nm, nu>) -> FinLib.Vec(Mask(nu), nc):
  match b:
    case FinBinding{_, cs, _}: cs

def binding_maps(-nc: Nat, -nm: Nat, -nu: Nat, b: FinBinding<nc, nm, nu>) -> FinLib.Vec(RelMat(nu), nm):
  match b:
    case FinBinding{_, _, ms}: ms

# Data-kinded lexical environment: nearest local binding first for lexical shadowing.
# [impl->req~clafer-constraint-environments~1]
type Env<-nu: Nat> is Data:
  Env{+this_obj: FinLib.At(nu), +locals: List<&2, Logic.And(Nat, FinLib.At(nu))>}

def env_this(-nu: Nat, env: Env<nu>) -> FinLib.At(nu):
  match env:
    case Env{t, _}: t

def env_locals(-nu: Nat, env: Env<nu>) -> List<&2, Logic.And(Nat, FinLib.At(nu))>:
  match env:
    case Env{_, ls}: ls

# [impl->req~clafer-constraint-environments~1]
def closed_env(-nu: Nat, +this_obj: FinLib.At(nu)) -> Env<nu>:
  Env{this_obj, Nil{}}

# [impl->req~clafer-constraint-environments~1]
def push_env(-nu: Nat, +env: Env<nu>, +id: Nat, +u: FinLib.At(nu)) -> Env<nu>:
  match env:
    case Env{t, ls}: Env{t, (id, u) <> ls}

# [impl->req~clafer-constraint-environments~1]
def lookup_env_local(-nu: Nat, +id: Nat, +locals: List<&2, Logic.And(Nat, FinLib.At(nu))>) ->
    Maybe<&2, FinLib.At(nu)>:
  match locals:
    case Nil{}: None{}
    case (k, u) <> rest: choose_maybe(FinLib.At(nu), NatLib.nat_eq(k, id), u, lookup_env_local(nu, id, rest))

# [impl->req~clafer-constraint-denotation~1]
type Value<-nu: Nat> is Data:
  VMask{+m: Mask(nu)}
  VRel{+r: RelMat(nu)}
  VBool{+b: Bool}
  VInt{+z: IntLib.Integer}

def OptVal(-nu: Nat) -> Data:
  Maybe<&2, Value<nu>>

def OptInt() -> Data:
  Maybe<&2, IntLib.Integer>

# Mask and relation-matrix operations (Q3 ordinary intersection).
# [impl->req~clafer-constraint-denotation~1]
def empty_mask(+nu: Nat) -> Mask(nu):
  match nu:
    case 0n: FinLib.VNil{}
    case 1n+p: FinLib.Cell{False{}, empty_mask(p)}

# [impl->req~clafer-constraint-denotation~1]
def singleton_mask(+nu: Nat, +u: FinLib.At(nu)) -> Mask(nu):
  match nu:
    case 0n: Empty.absurd(Mask(0n), u)
    case 1n+p:
      match u:
        case FinLib.ZeroIndex{}: FinLib.Cell{True{}, empty_mask(p)}
        case FinLib.NextIndex{j}: FinLib.Cell{False{}, singleton_mask(p, j)}

def mask_eq(+n: Nat, +a: Mask(n), +b: Mask(n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}: Bool.and(Logic.bool_eq(ha, hb), mask_eq(p, ta, tb))

def rel_eq_go(+nu: Nat, +k: Nat, +a: FinLib.Vec(Mask(nu), k), +b: FinLib.Vec(Mask(nu), k)) -> Bool:
  match k:
    case 0n: True{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ra, ta} FinLib.Cell{rb, tb}: Bool.and(mask_eq(nu, ra, rb), rel_eq_go(nu, p, ta, tb))

def bit_set_op(+op: SetOp, +a: Bool, +b: Bool) -> Bool:
  match op:
    case SUnion{}: Bool.or(a, b)
    case SInter{}: Bool.and(a, b)
    case SDiff{}: Bool.and(a, Bool.not(b))

# [impl->req~clafer-constraint-denotation~1]
def mask_set_op(+n: Nat, +op: SetOp, +a: Mask(n), +b: Mask(n)) -> Mask(n):
  match n:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ha, ta} FinLib.Cell{hb, tb}:
          FinLib.Cell{bit_set_op(op, ha, hb), mask_set_op(p, op, ta, tb)}

def rel_set_op_go(+nu: Nat, +k: Nat, +op: SetOp, +a: FinLib.Vec(Mask(nu), k),
    +b: FinLib.Vec(Mask(nu), k)) -> FinLib.Vec(Mask(nu), k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match a b:
        case FinLib.Cell{ra, ta} FinLib.Cell{rb, tb}:
          FinLib.Cell{mask_set_op(nu, op, ra, rb), rel_set_op_go(nu, p, op, ta, tb)}

def mask_or_if(+nu: Nat, +hit: Bool, +row: Mask(nu), +acc: Mask(nu)) -> Mask(nu):
  match hit:
    case True{}: mask_set_op(nu, SUnion{}, row, acc)
    case False{}: acc

def rel_image_go(+nu: Nat, +k: Nat, +m: Mask(k), +rows: FinLib.Vec(Mask(nu), k)) -> Mask(nu):
  match k:
    case 0n: empty_mask(nu)
    case 1n+p:
      match m rows:
        case FinLib.Cell{hm, tm} FinLib.Cell{row, trows}:
          mask_or_if(nu, hm, row, rel_image_go(nu, p, tm, trows))

# [impl->req~clafer-constraint-denotation~1]
def rel_image(+nu: Nat, +m: Mask(nu), +r: RelMat(nu)) -> Mask(nu):
  rel_image_go(nu, nu, m, r)

def rel_join_go(+nu: Nat, +k: Nat, +r1: FinLib.Vec(Mask(nu), k), +r2: RelMat(nu)) -> FinLib.Vec(Mask(nu), k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match r1:
        case FinLib.Cell{row, rest}: FinLib.Cell{rel_image(nu, row, r2), rel_join_go(nu, p, rest, r2)}

# [impl->req~clafer-constraint-denotation~1]
def rel_join(+nu: Nat, +r1: RelMat(nu), +r2: RelMat(nu)) -> RelMat(nu):
  rel_join_go(nu, nu, r1, r2)

def rel_count_go(+nu: Nat, +k: Nat, +r: FinLib.Vec(Mask(nu), k)) -> Nat:
  match k:
    case 0n: 0n
    case 1n+p:
      match r:
        case FinLib.Cell{row, rest}: Nat.add(FinLib.count_true(nu, row), rel_count_go(nu, p, rest))

# Exact singleton integer extraction (None{} on empty, >1 elements, or StructObj).
def tag_to_int(+tag: ObjTag) -> OptInt():
  match tag:
    case StructObj{_}: None{}
    case IntObj{z}: Some{z}

def extract_int_hit_check(+any_more: Bool, +tag: ObjTag) -> OptInt():
  match any_more:
    case True{}: None{}
    case False{}: tag_to_int(tag)

# [impl->req~clafer-integer-extraction~1]
def extract_int(+nu: Nat, +tags: FinLib.Vec(ObjTag, nu), +mask: Mask(nu)) -> OptInt():
  match nu:
    case 0n: None{}
    case 1n+p:
      match tags mask:
        case FinLib.Cell{_, tl_tags} FinLib.Cell{False{}, tl_mask}: extract_int(p, tl_tags, tl_mask)
        case FinLib.Cell{hd_tag, _} FinLib.Cell{True{}, tl_mask}:
          extract_int_hit_check(FinLib.vec_any_true(p, tl_mask), hd_tag)

def compare_versions_step(+md: OptInt(), +me: OptInt()) -> Maybe<&2, Bool>:
  match md me:
    case Some{d} Some{e}: Some{IntLib.int_le_bool(e, d)}
    case _ _: None{}

# Accepted Q7 version comparison: server.version <= display.version (i.e. display >= server).
# [impl->req~clafer-version-navigation~1]
def compare_versions(+nu: Nat, +tags: FinLib.Vec(ObjTag, nu),
    +disp_mask: Mask(nu), +srv_mask: Mask(nu)) -> Maybe<&2, Bool>:
  compare_versions_step(extract_int(nu, tags, disp_mask), extract_int(nu, tags, srv_mask))

# ---------------------------------------------------------------------------
# 4. Strict partial evaluator, predicate satisfaction, and binding pullback
# ---------------------------------------------------------------------------

def nat_max(+a: Nat, +b: Nat) -> Nat:
  match a b:
    case 0n _: b
    case 1n+_ 0n: a
    case 1n+ap 1n+bp: 1n+nat_max(ap, bp)

def expr_depth_pred(-nc: Nat, -nm: Nat, +e: Expr<nc, nm>) -> Nat:
  match e:
    case EThis{}: 0n
    case EVar{_}: 0n
    case EClass{_}: 0n
    case EMap{_}: 0n
    case EEmpty{_}: 0n
    case EJoin{l, r}: 1n+nat_max(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r))
    case ESetOp{_, l, r}: 1n+nat_max(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r))
    case ECard{a}: 1n+expr_depth_pred(nc, nm, a)
    case EWidenObj{a}: 1n+expr_depth_pred(nc, nm, a)
    case EWidenRel{a}: 1n+expr_depth_pred(nc, nm, a)
    case EIntLit{_}: 0n
    case EExtractInt{a}: 1n+expr_depth_pred(nc, nm, a)
    case EArith{_, l, r}: 1n+nat_max(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r))
    case ECmp{_, l, r}: 1n+nat_max(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r))
    case EEq{l, r}: 1n+nat_max(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r))
    case EBoolLit{_}: 0n
    case ENot{a}: 1n+expr_depth_pred(nc, nm, a)
    case EAnd{l, r}: 1n+nat_max(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r))
    case EOr{l, r}: 1n+nat_max(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r))
    case EAll{_, d, bd}: 1n+nat_max(expr_depth_pred(nc, nm, d), expr_depth_pred(nc, nm, bd))
    case ESome{_, d, bd}: 1n+nat_max(expr_depth_pred(nc, nm, d), expr_depth_pred(nc, nm, bd))
    case ENo{a}: 1n+expr_depth_pred(nc, nm, a)
    case EOne{a}: 1n+expr_depth_pred(nc, nm, a)
    case ELone{a}: 1n+expr_depth_pred(nc, nm, a)

def eval_var_opt(+nu: Nat, +ou: Maybe<&2, FinLib.At(nu)>) -> OptVal(nu):
  match ou:
    case None{}: None{}
    case Some{u}: Some{VMask{singleton_mask(nu, u)}}

def eval_not(-nu: Nat, +v: OptVal(nu)) -> OptVal(nu):
  match v:
    case Some{VBool{x}}: Some{VBool{Bool.not(x)}}
    case _: None{}

def apply_bool_bin(+is_and: Bool, +a: Bool, +b: Bool) -> Bool:
  match is_and:
    case True{}: Bool.and(a, b)
    case False{}: Bool.or(a, b)

# Strict Boolean and quantifier combiner: None{} on either side propagates.
# [impl->req~clafer-constraint-semantic-laws~1]
def eval_bool_bin(-nu: Nat, +is_and: Bool, +v1: OptVal(nu), +v2: OptVal(nu)) -> OptVal(nu):
  match v1 v2:
    case Some{VBool{a}} Some{VBool{b}}: Some{VBool{apply_bool_bin(is_and, a, b)}}
    case _ _: None{}

def apply_arith(+op: ArithOp, +a: IntLib.Integer, +b: IntLib.Integer) -> IntLib.Integer:
  match op:
    case AAdd{}: IntLib.int_add(a, b)
    case ASub{}: IntLib.int_sub(a, b)

def eval_arith(-nu: Nat, +op: ArithOp, +v1: OptVal(nu), +v2: OptVal(nu)) -> OptVal(nu):
  match v1 v2:
    case Some{VInt{a}} Some{VInt{b}}: Some{VInt{apply_arith(op, a, b)}}
    case _ _: None{}

def apply_cmp(+op: CmpOp, +a: IntLib.Integer, +b: IntLib.Integer) -> Bool:
  match op:
    case CLe{}: IntLib.int_le_bool(a, b)
    case CLt{}: IntLib.int_lt_bool(a, b)
    case CEq{}: IntLib.int_eq(a, b)
    case CNe{}: Bool.not(IntLib.int_eq(a, b))

def eval_cmp(-nu: Nat, +op: CmpOp, +v1: OptVal(nu), +v2: OptVal(nu)) -> OptVal(nu):
  match v1 v2:
    case Some{VInt{a}} Some{VInt{b}}: Some{VBool{apply_cmp(op, a, b)}}
    case _ _: None{}

def eval_eq(+nu: Nat, +v1: OptVal(nu), +v2: OptVal(nu)) -> OptVal(nu):
  match v1 v2:
    case Some{VMask{m1}} Some{VMask{m2}}: Some{VBool{mask_eq(nu, m1, m2)}}
    case Some{VRel{r1}} Some{VRel{r2}}: Some{VBool{rel_eq_go(nu, nu, r1, r2)}}
    case Some{VBool{a}} Some{VBool{b}}: Some{VBool{Logic.bool_eq(a, b)}}
    case Some{VInt{a}} Some{VInt{b}}: Some{VBool{IntLib.int_eq(a, b)}}
    case _ _: None{}

def eval_set_op(+nu: Nat, +op: SetOp, +v1: OptVal(nu), +v2: OptVal(nu)) -> OptVal(nu):
  match v1 v2:
    case Some{VMask{m1}} Some{VMask{m2}}: Some{VMask{mask_set_op(nu, op, m1, m2)}}
    case Some{VRel{r1}} Some{VRel{r2}}: Some{VRel{rel_set_op_go(nu, nu, op, r1, r2)}}
    case _ _: None{}

def eval_join(+nu: Nat, +v1: OptVal(nu), +v2: OptVal(nu)) -> OptVal(nu):
  match v1 v2:
    case Some{VMask{m}} Some{VRel{r}}: Some{VMask{rel_image(nu, m, r)}}
    case Some{VRel{r1}} Some{VRel{r2}}: Some{VRel{rel_join(nu, r1, r2)}}
    case _ _: None{}

type CardMode is Data:
  CMInt{}
  CMNo{}
  CMOne{}
  CMLone{}

def apply_card_mode(-nu: Nat, +mode: CardMode, +n: Nat) -> Value<nu>:
  match mode:
    case CMInt{}: VInt{IntLib.of_nat(n)}
    case CMNo{}: VBool{NatLib.nat_eq(n, 0n)}
    case CMOne{}: VBool{NatLib.nat_eq(n, 1n)}
    case CMLone{}: VBool{NatLib.is_le(n, 1n)}

def eval_card_op(+nu: Nat, +mode: CardMode, +v: OptVal(nu)) -> OptVal(nu):
  match v:
    case Some{VMask{m}}: Some{apply_card_mode(nu, mode, FinLib.count_true(nu, m))}
    case Some{VRel{r}}: Some{apply_card_mode(nu, mode, rel_count_go(nu, nu, r))}
    case _: None{}

def wrap_int_opt(-nu: Nat, +mi: OptInt()) -> OptVal(nu):
  match mi:
    case None{}: None{}
    case Some{z}: Some{VInt{z}}

def eval_extract_int(+nu: Nat, +tags: FinLib.Vec(ObjTag, nu), +v: OptVal(nu)) -> OptVal(nu):
  match v:
    case Some{VMask{m}}: wrap_int_opt(nu, extract_int(nu, tags, m))
    case _: None{}

# Structural phase marker with left-to-right binder order (d, step, k, e, mask, us).
type EvalStep<-nu: Nat> is Data:
  SExpr{}
  SQuant{+next: EvalStep<nu>, +is_all: Bool, +binder: Nat}
  SQuantDom{+next: EvalStep<nu>, +dv: OptVal(nu)}

def eval_go(+nc: Nat, +nm: Nat, +nu: Nat, +d: Nat, +step: EvalStep<nu>, +k: Nat, +e: Expr<nc, nm>,
    +mask: Mask(k), +us: FinLib.Vec(FinLib.At(nu), k), +b: FinBinding<nc, nm, nu>, +env: Env<nu>) -> OptVal(nu):
  match d:
    case 0n: None{}
    case 1n+dp:
      match step:
        case SExpr{}:
          match e:
            case EThis{}: Some{VMask{singleton_mask(nu, env_this(nu, env))}}
            case EVar{id}: eval_var_opt(nu, lookup_env_local(nu, id, env_locals(nu, env)))
            case EClass{c}: Some{VMask{FinLib.get(Mask(nu), nc, binding_classes(nc, nm, nu, b), c)}}
            case EMap{m}: Some{VRel{FinLib.get(RelMat(nu), nm, binding_maps(nc, nm, nu, b), m)}}
            case EEmpty{_}: Some{VMask{empty_mask(nu)}}
            case EJoin{l, r}:
              eval_join(nu, eval_go(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env),
                eval_go(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env))
            case ESetOp{op, l, r}:
              eval_set_op(nu, op, eval_go(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env),
                eval_go(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env))
            case ECard{a}: eval_card_op(nu, CMInt{}, eval_go(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env))
            case EWidenObj{a}: eval_go(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env)
            case EWidenRel{a}: eval_go(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env)
            case EIntLit{z}: Some{VInt{z}}
            case EExtractInt{a}:
              eval_extract_int(nu, binding_tags(nc, nm, nu, b),
                eval_go(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env))
            case EArith{op, l, r}:
              eval_arith(nu, op, eval_go(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env),
                eval_go(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env))
            case ECmp{op, l, r}:
              eval_cmp(nu, op, eval_go(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env),
                eval_go(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env))
            case EEq{l, r}:
              eval_eq(nu, eval_go(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env),
                eval_go(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env))
            case EBoolLit{bv}: Some{VBool{bv}}
            case ENot{a}: eval_not(nu, eval_go(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env))
            case EAnd{l, r}:
              eval_bool_bin(nu, True{}, eval_go(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env),
                eval_go(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env))
            case EOr{l, r}:
              eval_bool_bin(nu, False{}, eval_go(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env),
                eval_go(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env))
            case EAll{x, dom, body}:
              eval_go(nc, nm, nu, dp,
                SQuantDom{SQuant{SExpr{}, True{}, x}, eval_go(nc, nm, nu, dp, SExpr{}, 0n, dom, FinLib.VNil{}, FinLib.VNil{}, b, env)},
                0n, body, FinLib.VNil{}, FinLib.VNil{}, b, env)
            case ESome{x, dom, body}:
              eval_go(nc, nm, nu, dp,
                SQuantDom{SQuant{SExpr{}, False{}, x}, eval_go(nc, nm, nu, dp, SExpr{}, 0n, dom, FinLib.VNil{}, FinLib.VNil{}, b, env)},
                0n, body, FinLib.VNil{}, FinLib.VNil{}, b, env)
            case ENo{a}: eval_card_op(nu, CMNo{}, eval_go(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env))
            case EOne{a}: eval_card_op(nu, CMOne{}, eval_go(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env))
            case ELone{a}: eval_card_op(nu, CMLone{}, eval_go(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env))
        case SQuantDom{next, dv}:
          match dv:
            case None{}: None{}
            case Some{VMask{m}}: eval_go(nc, nm, nu, 1n+dp, next, nu, e, m, FinLib.indices(nu), b, env)
            case Some{VRel{_}}: None{}
            case Some{VBool{_}}: None{}
            case Some{VInt{_}}: None{}
        case SQuant{next, is_all, binder}:
          match k:
            case 0n: Some{VBool{is_all}}
            case 1n+p:
              match mask us:
                case FinLib.Cell{False{}, tm} FinLib.Cell{_, tu}:
                  eval_go(nc, nm, nu, 1n+dp, SQuant{next, is_all, binder}, p, e, tm, tu, b, env)
                case FinLib.Cell{True{}, tm} FinLib.Cell{u, tu}:
                  eval_bool_bin(nu, is_all,
                    eval_go(nc, nm, nu, 1n+dp, next, 0n, e, FinLib.VNil{}, FinLib.VNil{}, b, push_env(nu, env, binder, u)),
                    eval_go(nc, nm, nu, 1n+dp, SQuant{next, is_all, binder}, p, e, tm, tu, b, env))

def ev(+nc: Nat, +nm: Nat, +nu: Nat, +d: Nat, +e: Expr<nc, nm>,
    +b: FinBinding<nc, nm, nu>, +env: Env<nu>) -> OptVal(nu):
  eval_go(nc, nm, nu, d, SExpr{}, 0n, e, FinLib.VNil{}, FinLib.VNil{}, b, env)

# [impl->req~clafer-constraint-denotation~1]
def eval(+nc: Nat, +nm: Nat, +nu: Nat,
    +b: FinBinding<nc, nm, nu>, +env: Env<nu>, +e: Expr<nc, nm>) -> OptVal(nu):
  ev(nc, nm, nu, 1n+expr_depth_pred(nc, nm, e), e, b, env)

# Derived closed source-constraint predicate meaning over a context class.
def val_is_true(-nu: Nat, +v: OptVal(nu)) -> Bool:
  match v:
    case Some{VBool{True{}}}: True{}
    case _: False{}

def constraint_holds_over(+nc: Nat, +nm: Nat, +nu: Nat, +b: FinBinding<nc, nm, nu>, +e: Expr<nc, nm>,
    +k: Nat, +mask: Mask(k), +us: FinLib.Vec(FinLib.At(nu), k)) -> Bool:
  match k:
    case 0n: True{}
    case 1n+p:
      match mask us:
        case FinLib.Cell{False{}, tm} FinLib.Cell{_, tu}: constraint_holds_over(nc, nm, nu, b, e, p, tm, tu)
        case FinLib.Cell{True{}, tm} FinLib.Cell{u, tu}:
          Bool.and(val_is_true(nu, eval(nc, nm, nu, b, closed_env(nu, u), e)),
            constraint_holds_over(nc, nm, nu, b, e, p, tm, tu))

# [impl->req~clafer-constraint-predicates~1]
def constraint_holds_bool(+nc: Nat, +nm: Nat, +nu: Nat,
    +b: FinBinding<nc, nm, nu>, +ctx: FinLib.At(nc), +e: Expr<nc, nm>) -> Bool:
  constraint_holds_over(nc, nm, nu, b, e, nu,
    FinLib.get(Mask(nu), nc, binding_classes(nc, nm, nu, b), ctx), FinLib.indices(nu))

# Support-binding pullback (for Compile/gluing preservation).
def rebind_classes_go(+nc2: Nat, +nu: Nat, +k: Nat, +vc: FinLib.Vec(FinLib.At(nc2), k),
    +classes: FinLib.Vec(Mask(nu), nc2)) -> FinLib.Vec(Mask(nu), k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match vc:
        case FinLib.Cell{hd, tl}: FinLib.Cell{FinLib.get(Mask(nu), nc2, classes, hd), rebind_classes_go(nc2, nu, p, tl, classes)}

def rebind_maps_go(+nm2: Nat, +nu: Nat, +k: Nat, +vm: FinLib.Vec(FinLib.At(nm2), k),
    +maps: FinLib.Vec(RelMat(nu), nm2)) -> FinLib.Vec(RelMat(nu), k):
  match k:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match vm:
        case FinLib.Cell{hd, tl}: FinLib.Cell{FinLib.get(RelMat(nu), nm2, maps, hd), rebind_maps_go(nm2, nu, p, tl, maps)}

# [impl->req~clafer-constraint-preservation~1]
def rebind_binding(+nc1: Nat, +nm1: Nat, +nc2: Nat, +nm2: Nat, +nu: Nat,
    +vc: FinLib.Vec(FinLib.At(nc2), nc1), +vm: FinLib.Vec(FinLib.At(nm2), nm1),
    +b: FinBinding<nc2, nm2, nu>) -> FinBinding<nc1, nm1, nu>:
  match b:
    case FinBinding{ts, cs, ms}:
      FinBinding{ts, rebind_classes_go(nc2, nu, nc1, vc, cs), rebind_maps_go(nm2, nu, nm1, vm, ms)}

# ---------------------------------------------------------------------------
# 5. Kernel-checked semantic laws and supporting theorems
# ---------------------------------------------------------------------------

# Law 1: Widening preserves denotation for both unary objects and binary relations.
# [proof->req~clafer-constraint-semantic-laws~1]
# [proof->req~clafer-constraint-denotation~1]
def widen_denote_invariant(+nc: Nat, +nm: Nat, +nu: Nat,
    +b: FinBinding<nc, nm, nu>, +env: Env<nu>, +e: Expr<nc, nm>) ->
    Logic.And(
      {eval(nc, nm, nu, b, env, EWidenObj{e}) == eval(nc, nm, nu, b, env, e) : OptVal(nu)},
      {eval(nc, nm, nu, b, env, EWidenRel{e}) == eval(nc, nm, nu, b, env, e) : OptVal(nu)}):
  ({==}, {==})

# Law 2: Empty-domain universal quantification is vacuously true for any body (even undefined).
def eval_quant_empty(+nc: Nat, +nm: Nat, +nu: Nat, +dp: Nat, +is_all: Bool, +x: Nat,
    +k: Nat, +body: Expr<nc, nm>, +us: FinLib.Vec(FinLib.At(nu), k),
    +b: FinBinding<nc, nm, nu>, +env: Env<nu>) ->
    {eval_go(nc, nm, nu, 1n+dp, SQuant{SExpr{}, is_all, x}, k, body, empty_mask(k), us, b, env) ==
     Some{VBool{is_all}} : OptVal(nu)}:
  match k:
    case 0n: {==}
    case 1n+p:
      match us:
        case FinLib.Cell{_, tu}: eval_quant_empty(nc, nm, nu, dp, is_all, x, p, body, tu, b, env)

# [proof->req~clafer-constraint-semantic-laws~1]
# [proof->req~clafer-constraint-denotation~1]
def empty_universal_true(+nc: Nat, +nm: Nat, +nu: Nat, +b: FinBinding<nc, nm, nu>, +env: Env<nu>,
    +x: Nat, +c: FinLib.At(nc), +body: Expr<nc, nm>) ->
    {eval(nc, nm, nu, b, env, EAll{x, EEmpty{c}, body}) == Some{VBool{True{}}} : OptVal(nu)}:
  eval_quant_empty(nc, nm, nu, expr_depth_pred(nc, nm, body), True{}, x, nu, body, FinLib.indices(nu), b, env)

# Fuel-independence lemmas for Law 3.
def le_max_l(+a: Nat, +b: Nat) -> NatLib.Le(a, nat_max(a, b)):
  match a b:
    case 0n _: {==}
    case 1n+ap 0n: NatLib.le_refl(ap)
    case 1n+ap 1n+bp: le_max_l(ap, bp)

def le_max_r(+a: Nat, +b: Nat) -> NatLib.Le(b, nat_max(a, b)):
  match a b:
    case 0n _: NatLib.le_refl(b)
    case 1n+_ 0n: {==}
    case 1n+ap 1n+bp: le_max_r(ap, bp)

def le_max_l_to(+a: Nat, +b: Nat, +dp: Nat, h: NatLib.Le(1n+nat_max(a, b), dp)) -> NatLib.Le(1n+a, dp):
  NatLib.le_trans(1n+a, 1n+nat_max(a, b), dp, le_max_l(a, b), h)

def le_max_r_to(+a: Nat, +b: Nat, +dp: Nat, h: NatLib.Le(1n+nat_max(a, b), dp)) -> NatLib.Le(1n+b, dp):
  NatLib.le_trans(1n+b, 1n+nat_max(a, b), dp, le_max_r(a, b), h)

def le_step_r(+a: Nat, +b: Nat, h: NatLib.Le(a, b)) -> NatLib.Le(a, 1n+b):
  match a b:
    case 0n _: {==}
    case 1n+ap 0n: Logic.false_eq_true_absurd(h, NatLib.Le(1n+ap, 1n))
    case 1n+ap 1n+bp: le_step_r(ap, bp, h)

def le_add_l(+delta: Nat, +a: Nat, +b: Nat, h: NatLib.Le(a, b)) -> NatLib.Le(a, Nat.add(delta, b)):
  match delta:
    case 0n: h
    case 1n+p: le_step_r(a, Nat.add(p, b), le_add_l(p, a, b, h))

def nat_sub_add(+a: Nat, +b: Nat, h: NatLib.Le(a, b)) -> {Nat.add(Nat.sub(b, a), a) == b : Nat}:
  match a b:
    case 0n _:
      Equal.trans(Nat, Nat.add(Nat.sub(b, 0n), 0n), Nat.sub(b, 0n), b,
        NatLib.add_zero_r(Nat.sub(b, 0n)), NatLib.sub_zero_r(b))
    case 1n+ap 0n: Logic.false_eq_true_absurd(h, {Nat.add(Nat.sub(0n, 1n+ap), 1n+ap) == 0n : Nat})
    case 1n+ap 1n+bp:
      Equal.trans(Nat, Nat.add(Nat.sub(bp, ap), 1n+ap), 1n+Nat.add(Nat.sub(bp, ap), ap), 1n+bp,
        NatLib.add_succ_r(Nat.sub(bp, ap), ap),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.sub(bp, ap), ap), bp, nat_sub_add(ap, bp, h)))

def bin_cong(-A: Data, -B: Data, -C: Data, -f: A -> B -> C,
    +a1: A, +a2: A, +b1: B, +b2: B, ea: {a1 == a2 : A}, eb: {b1 == b2 : B}) -> {f(a1)(b1) == f(a2)(b2) : C}:
  %ea : {f(a1)(b1) == f(_)(b2) : C}
  %eb : {f(a1)(b1) == f(a1)(_) : C}
  {==}

def quant_fuel_trans(+nc: Nat, +nm: Nat, +nu: Nat, +dp: Nat, +is_all: Bool, +x: Nat,
    +dom: Expr<nc, nm>, +body: Expr<nc, nm>, +b: FinBinding<nc, nm, nu>, +env: Env<nu>,
    ed: {ev(nc, nm, nu, 1n+dp, dom, b, env) == ev(nc, nm, nu, dp, dom, b, env) : OptVal(nu)},
    eb: {eval_go(nc, nm, nu, 1n+dp, SQuantDom{SQuant{SExpr{}, is_all, x}, ev(nc, nm, nu, dp, dom, b, env)},
           0n, body, FinLib.VNil{}, FinLib.VNil{}, b, env) ==
         eval_go(nc, nm, nu, dp, SQuantDom{SQuant{SExpr{}, is_all, x}, ev(nc, nm, nu, dp, dom, b, env)},
           0n, body, FinLib.VNil{}, FinLib.VNil{}, b, env) : OptVal(nu)}) ->
    {eval_go(nc, nm, nu, 1n+dp, SQuantDom{SQuant{SExpr{}, is_all, x}, ev(nc, nm, nu, 1n+dp, dom, b, env)},
       0n, body, FinLib.VNil{}, FinLib.VNil{}, b, env) ==
     eval_go(nc, nm, nu, dp, SQuantDom{SQuant{SExpr{}, is_all, x}, ev(nc, nm, nu, dp, dom, b, env)},
       0n, body, FinLib.VNil{}, FinLib.VNil{}, b, env) : OptVal(nu)}:
  Equal.trans(OptVal(nu),
    eval_go(nc, nm, nu, 1n+dp, SQuantDom{SQuant{SExpr{}, is_all, x}, ev(nc, nm, nu, 1n+dp, dom, b, env)},
      0n, body, FinLib.VNil{}, FinLib.VNil{}, b, env),
    eval_go(nc, nm, nu, 1n+dp, SQuantDom{SQuant{SExpr{}, is_all, x}, ev(nc, nm, nu, dp, dom, b, env)},
      0n, body, FinLib.VNil{}, FinLib.VNil{}, b, env),
    eval_go(nc, nm, nu, dp, SQuantDom{SQuant{SExpr{}, is_all, x}, ev(nc, nm, nu, dp, dom, b, env)},
      0n, body, FinLib.VNil{}, FinLib.VNil{}, b, env),
    Equal.cong(OptVal(nu), OptVal(nu),
      v => eval_go(nc, nm, nu, 1n+dp, SQuantDom{SQuant{SExpr{}, is_all, x}, v}, 0n, body, FinLib.VNil{}, FinLib.VNil{}, b, env),
      ev(nc, nm, nu, 1n+dp, dom, b, env), ev(nc, nm, nu, dp, dom, b, env), ed),
    eb)

def eval_fuel_succ(+nc: Nat, +nm: Nat, +nu: Nat, +d: Nat, +step: EvalStep<nu>, +k: Nat, +e: Expr<nc, nm>,
    +mask: Mask(k), +us: FinLib.Vec(FinLib.At(nu), k), +b: FinBinding<nc, nm, nu>, +env: Env<nu>,
    +hd: NatLib.Le(1n+expr_depth_pred(nc, nm, e), d)) ->
    {eval_go(nc, nm, nu, 1n+d, step, k, e, mask, us, b, env) ==
     eval_go(nc, nm, nu, d, step, k, e, mask, us, b, env) : OptVal(nu)}:
  match d:
    case 0n:
      Logic.false_eq_true_absurd(hd,
        {eval_go(nc, nm, nu, 1n, step, k, e, mask, us, b, env) ==
         eval_go(nc, nm, nu, 0n, step, k, e, mask, us, b, env) : OptVal(nu)})
    case 1n+dp:
      match step:
        case SExpr{}:
          match e:
            case EThis{}: {==}
            case EVar{_}: {==}
            case EClass{_}: {==}
            case EMap{_}: {==}
            case EEmpty{_}: {==}
            case EJoin{l, r}:
              bin_cong(OptVal(nu), OptVal(nu), OptVal(nu), x => y => eval_join(nu, x, y),
                ev(nc, nm, nu, 1n+dp, l, b, env), ev(nc, nm, nu, dp, l, b, env),
                ev(nc, nm, nu, 1n+dp, r, b, env), ev(nc, nm, nu, dp, r, b, env),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_l_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_r_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)))
            case ESetOp{op, l, r}:
              bin_cong(OptVal(nu), OptVal(nu), OptVal(nu), x => y => eval_set_op(nu, op, x, y),
                ev(nc, nm, nu, 1n+dp, l, b, env), ev(nc, nm, nu, dp, l, b, env),
                ev(nc, nm, nu, 1n+dp, r, b, env), ev(nc, nm, nu, dp, r, b, env),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_l_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_r_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)))
            case ECard{a}:
              Equal.cong(OptVal(nu), OptVal(nu), v => eval_card_op(nu, CMInt{}, v),
                ev(nc, nm, nu, 1n+dp, a, b, env), ev(nc, nm, nu, dp, a, b, env),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env, hd))
            case EWidenObj{a}:
              eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env, hd)
            case EWidenRel{a}:
              eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env, hd)
            case EIntLit{_}: {==}
            case EExtractInt{a}:
              Equal.cong(OptVal(nu), OptVal(nu), v => eval_extract_int(nu, binding_tags(nc, nm, nu, b), v),
                ev(nc, nm, nu, 1n+dp, a, b, env), ev(nc, nm, nu, dp, a, b, env),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env, hd))
            case EArith{op, l, r}:
              bin_cong(OptVal(nu), OptVal(nu), OptVal(nu), x => y => eval_arith(nu, op, x, y),
                ev(nc, nm, nu, 1n+dp, l, b, env), ev(nc, nm, nu, dp, l, b, env),
                ev(nc, nm, nu, 1n+dp, r, b, env), ev(nc, nm, nu, dp, r, b, env),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_l_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_r_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)))
            case ECmp{op, l, r}:
              bin_cong(OptVal(nu), OptVal(nu), OptVal(nu), x => y => eval_cmp(nu, op, x, y),
                ev(nc, nm, nu, 1n+dp, l, b, env), ev(nc, nm, nu, dp, l, b, env),
                ev(nc, nm, nu, 1n+dp, r, b, env), ev(nc, nm, nu, dp, r, b, env),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_l_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_r_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)))
            case EEq{l, r}:
              bin_cong(OptVal(nu), OptVal(nu), OptVal(nu), x => y => eval_eq(nu, x, y),
                ev(nc, nm, nu, 1n+dp, l, b, env), ev(nc, nm, nu, dp, l, b, env),
                ev(nc, nm, nu, 1n+dp, r, b, env), ev(nc, nm, nu, dp, r, b, env),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_l_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_r_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)))
            case EBoolLit{_}: {==}
            case ENot{a}:
              Equal.cong(OptVal(nu), OptVal(nu), v => eval_not(nu, v),
                ev(nc, nm, nu, 1n+dp, a, b, env), ev(nc, nm, nu, dp, a, b, env),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env, hd))
            case EAnd{l, r}:
              bin_cong(OptVal(nu), OptVal(nu), OptVal(nu), x => y => eval_bool_bin(nu, True{}, x, y),
                ev(nc, nm, nu, 1n+dp, l, b, env), ev(nc, nm, nu, dp, l, b, env),
                ev(nc, nm, nu, 1n+dp, r, b, env), ev(nc, nm, nu, dp, r, b, env),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_l_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_r_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)))
            case EOr{l, r}:
              bin_cong(OptVal(nu), OptVal(nu), OptVal(nu), x => y => eval_bool_bin(nu, False{}, x, y),
                ev(nc, nm, nu, 1n+dp, l, b, env), ev(nc, nm, nu, dp, l, b, env),
                ev(nc, nm, nu, 1n+dp, r, b, env), ev(nc, nm, nu, dp, r, b, env),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, l, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_l_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, r, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_r_to(expr_depth_pred(nc, nm, l), expr_depth_pred(nc, nm, r), dp, hd)))
            case EAll{x, dom, body}:
              quant_fuel_trans(nc, nm, nu, dp, True{}, x, dom, body, b, env,
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, dom, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_l_to(expr_depth_pred(nc, nm, dom), expr_depth_pred(nc, nm, body), dp, hd)),
                eval_fuel_succ(nc, nm, nu, dp, SQuantDom{SQuant{SExpr{}, True{}, x}, ev(nc, nm, nu, dp, dom, b, env)},
                  0n, body, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_r_to(expr_depth_pred(nc, nm, dom), expr_depth_pred(nc, nm, body), dp, hd)))
            case ESome{x, dom, body}:
              quant_fuel_trans(nc, nm, nu, dp, False{}, x, dom, body, b, env,
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, dom, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_l_to(expr_depth_pred(nc, nm, dom), expr_depth_pred(nc, nm, body), dp, hd)),
                eval_fuel_succ(nc, nm, nu, dp, SQuantDom{SQuant{SExpr{}, False{}, x}, ev(nc, nm, nu, dp, dom, b, env)},
                  0n, body, FinLib.VNil{}, FinLib.VNil{}, b, env,
                  le_max_r_to(expr_depth_pred(nc, nm, dom), expr_depth_pred(nc, nm, body), dp, hd)))
            case ENo{a}:
              Equal.cong(OptVal(nu), OptVal(nu), v => eval_card_op(nu, CMNo{}, v),
                ev(nc, nm, nu, 1n+dp, a, b, env), ev(nc, nm, nu, dp, a, b, env),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env, hd))
            case EOne{a}:
              Equal.cong(OptVal(nu), OptVal(nu), v => eval_card_op(nu, CMOne{}, v),
                ev(nc, nm, nu, 1n+dp, a, b, env), ev(nc, nm, nu, dp, a, b, env),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env, hd))
            case ELone{a}:
              Equal.cong(OptVal(nu), OptVal(nu), v => eval_card_op(nu, CMLone{}, v),
                ev(nc, nm, nu, 1n+dp, a, b, env), ev(nc, nm, nu, dp, a, b, env),
                eval_fuel_succ(nc, nm, nu, dp, SExpr{}, 0n, a, FinLib.VNil{}, FinLib.VNil{}, b, env, hd))
        case SQuantDom{next, dv}:
          match dv:
            case None{}: {==}
            case Some{VMask{m}}: eval_fuel_succ(nc, nm, nu, 1n+dp, next, nu, e, m, FinLib.indices(nu), b, env, hd)
            case Some{VRel{_}}: {==}
            case Some{VBool{_}}: {==}
            case Some{VInt{_}}: {==}
        case SQuant{next, is_all, binder}:
          match k:
            case 0n: {==}
            case 1n+p:
              match mask us:
                case FinLib.Cell{False{}, tm} FinLib.Cell{_, tu}:
                  eval_fuel_succ(nc, nm, nu, 1n+dp, SQuant{next, is_all, binder}, p, e, tm, tu, b, env, hd)
                case FinLib.Cell{True{}, tm} FinLib.Cell{u, tu}:
                  bin_cong(OptVal(nu), OptVal(nu), OptVal(nu), x => y => eval_bool_bin(nu, is_all, x, y),
                    eval_go(nc, nm, nu, 2n+dp, next, 0n, e, FinLib.VNil{}, FinLib.VNil{}, b, push_env(nu, env, binder, u)),
                    eval_go(nc, nm, nu, 1n+dp, next, 0n, e, FinLib.VNil{}, FinLib.VNil{}, b, push_env(nu, env, binder, u)),
                    eval_go(nc, nm, nu, 2n+dp, SQuant{next, is_all, binder}, p, e, tm, tu, b, env),
                    eval_go(nc, nm, nu, 1n+dp, SQuant{next, is_all, binder}, p, e, tm, tu, b, env),
                    eval_fuel_succ(nc, nm, nu, 1n+dp, next, 0n, e, FinLib.VNil{}, FinLib.VNil{}, b,
                      push_env(nu, env, binder, u), hd),
                    eval_fuel_succ(nc, nm, nu, 1n+dp, SQuant{next, is_all, binder}, p, e, tm, tu, b, env, hd))

def eval_fuel_add(+nc: Nat, +nm: Nat, +nu: Nat, +delta: Nat, +d: Nat,
    +e: Expr<nc, nm>, +b: FinBinding<nc, nm, nu>, +env: Env<nu>,
    +hd: NatLib.Le(1n+expr_depth_pred(nc, nm, e), d)) ->
    {ev(nc, nm, nu, Nat.add(delta, d), e, b, env) == ev(nc, nm, nu, d, e, b, env) : OptVal(nu)}:
  match delta:
    case 0n: {==}
    case 1n+p:
      Equal.trans(OptVal(nu),
        ev(nc, nm, nu, 1n+Nat.add(p, d), e, b, env), ev(nc, nm, nu, Nat.add(p, d), e, b, env),
        ev(nc, nm, nu, d, e, b, env),
        eval_fuel_succ(nc, nm, nu, Nat.add(p, d), SExpr{}, 0n, e, FinLib.VNil{}, FinLib.VNil{}, b, env,
          le_add_l(p, 1n+expr_depth_pred(nc, nm, e), d, hd)),
        eval_fuel_add(nc, nm, nu, p, d, e, b, env, hd))

def eval_fuel_ge(+nc: Nat, +nm: Nat, +nu: Nat, +d: Nat, +e: Expr<nc, nm>,
    +b: FinBinding<nc, nm, nu>, +env: Env<nu>, +hd: NatLib.Le(1n+expr_depth_pred(nc, nm, e), d)) ->
    {ev(nc, nm, nu, d, e, b, env) == eval(nc, nm, nu, b, env, e) : OptVal(nu)}:
  %nat_sub_add(1n+expr_depth_pred(nc, nm, e), d, hd) :
    {ev(nc, nm, nu, _, e, b, env) == eval(nc, nm, nu, b, env, e) : OptVal(nu)}
  eval_fuel_add(nc, nm, nu, Nat.sub(d, 1n+expr_depth_pred(nc, nm, e)),
    1n+expr_depth_pred(nc, nm, e), e, b, env, NatLib.le_refl(1n+expr_depth_pred(nc, nm, e)))

# Law 3: Nonempty universal quantification with an undefined domain member yields None{}.
def eval_bool_bin_none_r(-nu: Nat, +is_and: Bool, +hd: OptVal(nu)) ->
    {eval_bool_bin(nu, is_and, hd, None{}) == None{} : OptVal(nu)}:
  match hd:
    case None{}: {==}
    case Some{VMask{_}}: {==}
    case Some{VRel{_}}: {==}
    case Some{VBool{_}}: {==}
    case Some{VInt{_}}: {==}

def get_indices(+n: Nat, +u: FinLib.At(n)) ->
    {FinLib.get(FinLib.At(n), n, FinLib.indices(n), u) == u : FinLib.At(n)}:
  match n:
    case 0n: Empty.absurd({FinLib.get(FinLib.At(0n), 0n, FinLib.indices(0n), u) == u : FinLib.At(0n)}, u)
    case 1n+p:
      match u:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}:
          Equal.trans(FinLib.At(1n+p),
            FinLib.get(FinLib.At(1n+p), p, FinLib.vec_map_next(p, p, FinLib.indices(p)), j),
            FinLib.NextIndex{FinLib.get(FinLib.At(p), p, FinLib.indices(p), j)}, FinLib.NextIndex{j},
            FinLib.get_vec_map_next(p, p, FinLib.indices(p), j),
            Equal.cong(FinLib.At(p), FinLib.At(1n+p), a => FinLib.NextIndex{a},
              FinLib.get(FinLib.At(p), p, FinLib.indices(p), j), j, get_indices(p, j)))

def eval_quant_undef_go(+nc: Nat, +nm: Nat, +nu: Nat, +dp: Nat, +is_all: Bool, +x: Nat,
    +k: Nat, +body: Expr<nc, nm>, +m: Mask(k), +us: FinLib.Vec(FinLib.At(nu), k),
    +b: FinBinding<nc, nm, nu>, +env: Env<nu>, +i: FinLib.At(k),
    hm: {FinLib.get(Bool, k, m, i) == True{} : Bool},
    hu: {ev(nc, nm, nu, 1n+dp, body, b, push_env(nu, env, x, FinLib.get(FinLib.At(nu), k, us, i))) ==
         None{} : OptVal(nu)}) ->
    {eval_go(nc, nm, nu, 1n+dp, SQuant{SExpr{}, is_all, x}, k, body, m, us, b, env) == None{} : OptVal(nu)}:
  match k:
    case 0n:
      Empty.absurd({eval_go(nc, nm, nu, 1n+dp, SQuant{SExpr{}, is_all, x}, 0n, body, m, us, b, env) == None{} : OptVal(nu)}, i)
    case 1n+p:
      match m us i:
        case FinLib.Cell{False{}, tl_m} FinLib.Cell{_, tl_u} FinLib.ZeroIndex{}:
          Logic.false_eq_true_absurd(hm,
            {eval_go(nc, nm, nu, 1n+dp, SQuant{SExpr{}, is_all, x}, p, body, tl_m, tl_u, b, env) == None{} : OptVal(nu)})
        case FinLib.Cell{True{}, tl_m} FinLib.Cell{hd_u, tl_u} FinLib.ZeroIndex{}:
          %Equal.sym(OptVal(nu), ev(nc, nm, nu, 1n+dp, body, b, push_env(nu, env, x, hd_u)), None{}, hu) :
            {eval_bool_bin(nu, is_all, _,
               eval_go(nc, nm, nu, 1n+dp, SQuant{SExpr{}, is_all, x}, p, body, tl_m, tl_u, b, env)) == None{} : OptVal(nu)}
          {==}
        case FinLib.Cell{False{}, tl_m} FinLib.Cell{_, tl_u} FinLib.NextIndex{j}:
          eval_quant_undef_go(nc, nm, nu, dp, is_all, x, p, body, tl_m, tl_u, b, env, j, hm, hu)
        case FinLib.Cell{True{}, tl_m} FinLib.Cell{hd_u, tl_u} FinLib.NextIndex{j}:
          %Equal.sym(OptVal(nu),
            eval_go(nc, nm, nu, 1n+dp, SQuant{SExpr{}, is_all, x}, p, body, tl_m, tl_u, b, env), None{},
            eval_quant_undef_go(nc, nm, nu, dp, is_all, x, p, body, tl_m, tl_u, b, env, j, hm, hu)) :
            {eval_bool_bin(nu, is_all, ev(nc, nm, nu, 1n+dp, body, b, push_env(nu, env, x, hd_u)), _) == None{} : OptVal(nu)}
          eval_bool_bin_none_r(nu, is_all, ev(nc, nm, nu, 1n+dp, body, b, push_env(nu, env, x, hd_u)))

def push_env_eval_rw(+nc: Nat, +nm: Nat, +nu: Nat, +dp: Nat, +b: FinBinding<nc, nm, nu>,
    +env: Env<nu>, +x: Nat, +body: Expr<nc, nm>, +u1: FinLib.At(nu), +u2: FinLib.At(nu),
    eu: {u1 == u2 : FinLib.At(nu)},
    hb: {ev(nc, nm, nu, 1n+dp, body, b, push_env(nu, env, x, u2)) == None{} : OptVal(nu)}) ->
    {ev(nc, nm, nu, 1n+dp, body, b, push_env(nu, env, x, u1)) == None{} : OptVal(nu)}:
  %Equal.sym(FinLib.At(nu), u1, u2, eu) :
    {ev(nc, nm, nu, 1n+dp, body, b, push_env(nu, env, x, _)) == None{} : OptVal(nu)}
  hb

# [proof->req~clafer-constraint-semantic-laws~1]
# [proof->req~clafer-constraint-denotation~1]
def nonempty_undefined_universal_none(+nc: Nat, +nm: Nat, +nu: Nat,
    +b: FinBinding<nc, nm, nu>, +env: Env<nu>, +x: Nat, +dom: Expr<nc, nm>, +body: Expr<nc, nm>,
    +m: Mask(nu), +u: FinLib.At(nu),
    hdom: {eval(nc, nm, nu, b, env, dom) == Some{VMask{m}} : OptVal(nu)},
    hm: {FinLib.get(Bool, nu, m, u) == True{} : Bool},
    hbody: {eval(nc, nm, nu, b, push_env(nu, env, x, u), body) == None{} : OptVal(nu)}) ->
    {eval(nc, nm, nu, b, env, EAll{x, dom, body}) == None{} : OptVal(nu)}:
  +dp: Nat = nat_max(expr_depth_pred(nc, nm, dom), expr_depth_pred(nc, nm, body))
  +hdom_dp: {ev(nc, nm, nu, 1n+dp, dom, b, env) == Some{VMask{m}} : OptVal(nu)} =
    Equal.trans(OptVal(nu), ev(nc, nm, nu, 1n+dp, dom, b, env), eval(nc, nm, nu, b, env, dom), Some{VMask{m}},
      eval_fuel_ge(nc, nm, nu, 1n+dp, dom, b, env,
        le_max_l(expr_depth_pred(nc, nm, dom), expr_depth_pred(nc, nm, body))), hdom)
  +hbody_dp: {ev(nc, nm, nu, 1n+dp, body, b, push_env(nu, env, x, u)) == None{} : OptVal(nu)} =
    Equal.trans(OptVal(nu), ev(nc, nm, nu, 1n+dp, body, b, push_env(nu, env, x, u)),
      eval(nc, nm, nu, b, push_env(nu, env, x, u), body), None{},
      eval_fuel_ge(nc, nm, nu, 1n+dp, body, b, push_env(nu, env, x, u),
        le_max_r(expr_depth_pred(nc, nm, dom), expr_depth_pred(nc, nm, body))), hbody)
  %Equal.sym(OptVal(nu), ev(nc, nm, nu, 1n+dp, dom, b, env), Some{VMask{m}}, hdom_dp) :
    {eval_go(nc, nm, nu, 1n+dp, SQuantDom{SQuant{SExpr{}, True{}, x}, _},
       0n, body, FinLib.VNil{}, FinLib.VNil{}, b, env) == None{} : OptVal(nu)}
  eval_quant_undef_go(nc, nm, nu, dp, True{}, x, nu, body, m, FinLib.indices(nu), b, env, u, hm,
    push_env_eval_rw(nc, nm, nu, dp, b, env, x, body,
      FinLib.get(FinLib.At(nu), nu, FinLib.indices(nu), u), u, get_indices(nu, u), hbody_dp))

# Laws 4, 5, 6: Exact singleton integer extraction, empty failure, wrong-domain failure, and >1 failure.
def vec_any_true_empty(+n: Nat) -> {FinLib.vec_any_true(n, empty_mask(n)) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: vec_any_true_empty(p)

# [proof->req~clafer-integer-extraction~1]
def extract_encoded_singleton(+nu: Nat, +tags: FinLib.Vec(ObjTag, nu),
    +u: FinLib.At(nu), +z: IntLib.Integer, ht: {FinLib.get(ObjTag, nu, tags, u) == IntObj{z} : ObjTag}) ->
    {extract_int(nu, tags, singleton_mask(nu, u)) == Some{z} : OptInt()}:
  match nu:
    case 0n: Empty.absurd({extract_int(0n, tags, singleton_mask(0n, u)) == Some{z} : OptInt()}, u)
    case 1n+p:
      match tags u:
        case FinLib.Cell{hd_tag, _} FinLib.ZeroIndex{}:
          %Equal.sym(Bool, FinLib.vec_any_true(p, empty_mask(p)), False{}, vec_any_true_empty(p)) :
            {extract_int_hit_check(_, hd_tag) == Some{z} : OptInt()}
          %Equal.sym(ObjTag, hd_tag, IntObj{z}, ht) : {tag_to_int(_) == Some{z} : OptInt()}
          {==}
        case FinLib.Cell{_, tl_tags} FinLib.NextIndex{j}: extract_encoded_singleton(p, tl_tags, j, z, ht)

# [proof->req~clafer-integer-extraction~1]
def extract_empty_none(+nu: Nat, +tags: FinLib.Vec(ObjTag, nu)) ->
    {extract_int(nu, tags, empty_mask(nu)) == None{} : OptInt()}:
  match nu:
    case 0n: {==}
    case 1n+p:
      match tags:
        case FinLib.Cell{_, tl_tags}: extract_empty_none(p, tl_tags)

# [proof->req~clafer-integer-extraction~1]
def extract_wrong_domain_none(+nu: Nat, +tags: FinLib.Vec(ObjTag, nu),
    +u: FinLib.At(nu), +k: Nat, ht: {FinLib.get(ObjTag, nu, tags, u) == StructObj{k} : ObjTag}) ->
    {extract_int(nu, tags, singleton_mask(nu, u)) == None{} : OptInt()}:
  match nu:
    case 0n: Empty.absurd({extract_int(0n, tags, singleton_mask(0n, u)) == None{} : OptInt()}, u)
    case 1n+p:
      match tags u:
        case FinLib.Cell{hd_tag, _} FinLib.ZeroIndex{}:
          %Equal.sym(Bool, FinLib.vec_any_true(p, empty_mask(p)), False{}, vec_any_true_empty(p)) :
            {extract_int_hit_check(_, hd_tag) == None{} : OptInt()}
          %Equal.sym(ObjTag, hd_tag, StructObj{k}, ht) : {tag_to_int(_) == None{} : OptInt()}
          {==}
        case FinLib.Cell{_, tl_tags} FinLib.NextIndex{j}: extract_wrong_domain_none(p, tl_tags, j, k, ht)

def vec_any_true_of_get(+n: Nat, +mask: Mask(n), +i: FinLib.At(n),
    h: {FinLib.get(Bool, n, mask, i) == True{} : Bool}) -> {FinLib.vec_any_true(n, mask) == True{} : Bool}:
  match n:
    case 0n: Empty.absurd({FinLib.vec_any_true(0n, mask) == True{} : Bool}, i)
    case 1n+p:
      match mask i:
        case FinLib.Cell{hd, tl} FinLib.ZeroIndex{}: Logic.or_left_true(hd, FinLib.vec_any_true(p, tl), h)
        case FinLib.Cell{hd, tl} FinLib.NextIndex{j}:
          Logic.or_right_true(hd, FinLib.vec_any_true(p, tl), vec_any_true_of_get(p, tl, j, h))

# [proof->req~clafer-integer-extraction~1]
def extract_two_true_none(+nu: Nat, +tags: FinLib.Vec(ObjTag, nu), +mask: Mask(nu),
    +u: FinLib.At(nu), +v: FinLib.At(nu),
    hu: {FinLib.get(Bool, nu, mask, u) == True{} : Bool},
    hv: {FinLib.get(Bool, nu, mask, v) == True{} : Bool},
    hne: {FinLib.fin_eq(nu, u, v) == False{} : Bool}) -> {extract_int(nu, tags, mask) == None{} : OptInt()}:
  match nu:
    case 0n: Empty.absurd({extract_int(0n, tags, mask) == None{} : OptInt()}, u)
    case 1n+p:
      match tags mask u v:
        case FinLib.Cell{hd_t, tl_t} FinLib.Cell{hd_b, tl_m} FinLib.ZeroIndex{} FinLib.ZeroIndex{}:
          Logic.bool_absurd(hne, {extract_int(1n+p, FinLib.Cell{hd_t, tl_t}, FinLib.Cell{hd_b, tl_m}) == None{} : OptInt()})
        case FinLib.Cell{_, tl_t} FinLib.Cell{False{}, tl_m} FinLib.ZeroIndex{} FinLib.NextIndex{_}:
          Logic.false_eq_true_absurd(hu, {extract_int(p, tl_t, tl_m) == None{} : OptInt()})
        case FinLib.Cell{hd_t, _} FinLib.Cell{True{}, tl_m} FinLib.ZeroIndex{} FinLib.NextIndex{jv}:
          %Equal.sym(Bool, FinLib.vec_any_true(p, tl_m), True{}, vec_any_true_of_get(p, tl_m, jv, hv)) :
            {extract_int_hit_check(_, hd_t) == None{} : OptInt()}
          {==}
        case FinLib.Cell{_, tl_t} FinLib.Cell{False{}, tl_m} FinLib.NextIndex{_} FinLib.ZeroIndex{}:
          Logic.false_eq_true_absurd(hv, {extract_int(p, tl_t, tl_m) == None{} : OptInt()})
        case FinLib.Cell{hd_t, _} FinLib.Cell{True{}, tl_m} FinLib.NextIndex{ju} FinLib.ZeroIndex{}:
          %Equal.sym(Bool, FinLib.vec_any_true(p, tl_m), True{}, vec_any_true_of_get(p, tl_m, ju, hu)) :
            {extract_int_hit_check(_, hd_t) == None{} : OptInt()}
          {==}
        case FinLib.Cell{_, tl_t} FinLib.Cell{False{}, tl_m} FinLib.NextIndex{ju} FinLib.NextIndex{jv}:
          extract_two_true_none(p, tl_t, tl_m, ju, jv, hu, hv, hne)
        case FinLib.Cell{hd_t, _} FinLib.Cell{True{}, tl_m} FinLib.NextIndex{ju} FinLib.NextIndex{_}:
          %Equal.sym(Bool, FinLib.vec_any_true(p, tl_m), True{}, vec_any_true_of_get(p, tl_m, ju, hu)) :
            {extract_int_hit_check(_, hd_t) == None{} : OptInt()}
          {==}

# Law 7: Q7 version comparison agrees with !(display < server).
def nat_le_eq_not_lt(+m: Nat, +n: Nat) -> {NatLib.is_le(n, m) == Bool.not(NatLib.is_le(1n+m, n)) : Bool}:
  match m n:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+mp 1n+np: nat_le_eq_not_lt(mp, np)

def int_le_eq_not_lt(+d: IntLib.Integer, +e: IntLib.Integer) ->
    {IntLib.int_le_bool(e, d) == Bool.not(IntLib.int_lt_bool(d, e)) : Bool}:
  match d e:
    case IntLib.Nonnegative{m} IntLib.Nonnegative{n}: nat_le_eq_not_lt(m, n)
    case IntLib.Negative{m} IntLib.Negative{n}: nat_le_eq_not_lt(n, m)
    case IntLib.Nonnegative{_} IntLib.Negative{_}: {==}
    case IntLib.Negative{_} IntLib.Nonnegative{_}: {==}

# [proof->req~clafer-version-navigation~1]
def compare_versions_not_less(+nu: Nat, +tags: FinLib.Vec(ObjTag, nu),
    +ud: FinLib.At(nu), +ue: FinLib.At(nu), +d: IntLib.Integer, +e: IntLib.Integer,
    hd: {FinLib.get(ObjTag, nu, tags, ud) == IntObj{d} : ObjTag},
    he: {FinLib.get(ObjTag, nu, tags, ue) == IntObj{e} : ObjTag}) ->
    {compare_versions(nu, tags, singleton_mask(nu, ud), singleton_mask(nu, ue)) ==
     Some{Bool.not(IntLib.int_lt_bool(d, e))} : Maybe<&2, Bool>}:
  %Equal.sym(OptInt(), extract_int(nu, tags, singleton_mask(nu, ud)), Some{d},
    extract_encoded_singleton(nu, tags, ud, d, hd)) :
    {compare_versions_step(_, extract_int(nu, tags, singleton_mask(nu, ue))) ==
     Some{Bool.not(IntLib.int_lt_bool(d, e))} : Maybe<&2, Bool>}
  %Equal.sym(OptInt(), extract_int(nu, tags, singleton_mask(nu, ue)), Some{e},
    extract_encoded_singleton(nu, tags, ue, e, he)) :
    {compare_versions_step(Some{d}, _) == Some{Bool.not(IntLib.int_lt_bool(d, e))} : Maybe<&2, Bool>}
  Equal.cong(Bool, Maybe<&2, Bool>, b => Some{b},
    IntLib.int_le_bool(e, d), Bool.not(IntLib.int_lt_bool(d, e)), int_le_eq_not_lt(d, e))

# Additional requirement-coverage proofs (shadowing, support, binding, typing, predicates, pullback).
# [proof->req~clafer-constraint-environments~1]
def lookup_push_same(-nu: Nat, +env: Env<nu>, +x: Nat, +u: FinLib.At(nu)) ->
    {lookup_env_local(nu, x, env_locals(nu, push_env(nu, env, x, u))) == Some{u} : Maybe<&2, FinLib.At(nu)>}:
  match env:
    case Env{_, ls}:
      %Equal.sym(Bool, NatLib.nat_eq(x, x), True{}, NatLib.nat_eq_refl(x)) :
        {choose_maybe(FinLib.At(nu), _, u, lookup_env_local(nu, x, ls)) == Some{u} : Maybe<&2, FinLib.At(nu)>}
      {==}

def all_classes_known_at(+k: Nat, +cids: FinLib.Vec(Nat, k), +known_ids: List<&2, Nat>, +c: FinLib.At(k),
    h: {all_classes_known(k, cids, known_ids) == True{} : Bool}) ->
    {ListLib.mem_nat(FinLib.get(Nat, k, cids, c), known_ids) == True{} : Bool}:
  match k:
    case 0n: Empty.absurd({ListLib.mem_nat(FinLib.get(Nat, 0n, cids, c), known_ids) == True{} : Bool}, c)
    case 1n+p:
      match cids c:
        case FinLib.Cell{hd, tl} FinLib.ZeroIndex{}:
          Logic.and_left(ListLib.mem_nat(hd, known_ids), all_classes_known(p, tl, known_ids), h)
        case FinLib.Cell{hd, tl} FinLib.NextIndex{j}:
          all_classes_known_at(p, tl, known_ids, j,
            Logic.and_right(ListLib.mem_nat(hd, known_ids), all_classes_known(p, tl, known_ids), h))

# [proof->req~clafer-core-support~1]
def support_resolved_class_known(+nc: Nat, +nm: Nat, +sup: Support<nc, nm>,
    +known_ids: List<&2, Nat>, +int_ids: List<&2, Nat>, +c: FinLib.At(nc),
    h: {support_resolved_bool(nc, nm, sup, known_ids, int_ids) == True{} : Bool}) ->
    {ListLib.mem_nat(FinLib.get(Nat, nc, support_class_ids(nc, nm, sup), c), known_ids) == True{} : Bool}:
  match sup:
    case Support{cids, ii, ms}:
      all_classes_known_at(nc, cids, known_ids, c,
        Logic.and_left(all_classes_known(nc, cids, known_ids),
          Bool.and(all_ints_primitive(nc, cids, ii, int_ids), all_maps_valid(nc, nm, cids, ms)), h))

# [proof->req~clafer-core-binding~1]
def binders_nodup_fresh_cons(-nc: Nat, +b: Local<nc>, +locals: List<&2, Local<nc>>,
    hfresh: {local_id_mem(nc, local_id(nc, b), locals) == False{} : Bool},
    hnd: {binders_nodup_bool(nc, locals) == True{} : Bool}) ->
    {binders_nodup_bool(nc, b <> locals) == True{} : Bool}:
  match b:
    case Local{i, _}:
      Logic.and_join(Bool.not(ListLib.mem_nat(i, local_ids(nc, locals))),
        ListLib.nodup_nat(local_ids(nc, locals)),
        Equal.cong(Bool, Bool, x => Bool.not(x), ListLib.mem_nat(i, local_ids(nc, locals)), False{}, hfresh), hnd)

def guard_maybe_true(-A: Data, +ok: Bool, +m: Maybe<&2, A>, +v: Maybe<&2, A>,
    hok: {ok == True{} : Bool}, hm: {guard_maybe(A, ok, m) == v : Maybe<&2, A>}) -> {m == v : Maybe<&2, A>}:
  %hok : {guard_maybe(A, _, m) == v : Maybe<&2, A>}
  hm

# [proof->req~clafer-core-typing~1]
def typecheck_e_ge_bool(+nc: Nat, +nm: Nat, +sup: Support<nc, nm>,
    +locals: List<&2, Local<nc>>, +p: Expr<nc, nm>, +q: Expr<nc, nm>,
    +hnd: {binders_nodup_bool(nc, locals) == True{} : Bool},
    hp: {typecheck(nc, nm, sup, locals, p) == Some{TInt{}} : Maybe<&2, Ty<nc>>},
    hq: {typecheck(nc, nm, sup, locals, q) == Some{TInt{}} : Maybe<&2, Ty<nc>>}) ->
    {typecheck(nc, nm, sup, locals, e_ge(nc, nm, p, q)) == Some{TBool{}} : Maybe<&2, Ty<nc>>}:
  %Equal.sym(Bool, binders_nodup_bool(nc, locals), True{}, hnd) :
    {guard_maybe(Ty<nc>, _, tc_bool_un(nc, tc_int_bin(nc, TBool{},
       typecheck_go(nc, nm, sup, default_context(nc), p, locals_to_tc(nc, locals)),
       typecheck_go(nc, nm, sup, default_context(nc), q, locals_to_tc(nc, locals))))) == Some{TBool{}} : Maybe<&2, Ty<nc>>}
  %Equal.sym(Maybe<&2, Ty<nc>>,
    typecheck_go(nc, nm, sup, default_context(nc), p, locals_to_tc(nc, locals)), Some{TInt{}},
    guard_maybe_true(Ty<nc>, binders_nodup_bool(nc, locals),
      typecheck_go(nc, nm, sup, default_context(nc), p, locals_to_tc(nc, locals)), Some{TInt{}}, hnd, hp)) :
    {tc_bool_un(nc, tc_int_bin(nc, TBool{}, _,
       typecheck_go(nc, nm, sup, default_context(nc), q, locals_to_tc(nc, locals)))) == Some{TBool{}} : Maybe<&2, Ty<nc>>}
  %Equal.sym(Maybe<&2, Ty<nc>>,
    typecheck_go(nc, nm, sup, default_context(nc), q, locals_to_tc(nc, locals)), Some{TInt{}},
    guard_maybe_true(Ty<nc>, binders_nodup_bool(nc, locals),
      typecheck_go(nc, nm, sup, default_context(nc), q, locals_to_tc(nc, locals)), Some{TInt{}}, hnd, hq)) :
    {tc_bool_un(nc, tc_int_bin(nc, TBool{}, Some{TInt{}}, _)) == Some{TBool{}} : Maybe<&2, Ty<nc>>}
  {==}

def constraint_holds_over_empty(+nc: Nat, +nm: Nat, +nu: Nat, +b: FinBinding<nc, nm, nu>,
    +e: Expr<nc, nm>, +k: Nat, +us: FinLib.Vec(FinLib.At(nu), k)) ->
    {constraint_holds_over(nc, nm, nu, b, e, k, empty_mask(k), us) == True{} : Bool}:
  match k:
    case 0n: {==}
    case 1n+p:
      match us:
        case FinLib.Cell{_, tu}: constraint_holds_over_empty(nc, nm, nu, b, e, p, tu)

# [proof->req~clafer-constraint-predicates~1]
def constraint_holds_empty_ctx(+nc: Nat, +nm: Nat, +nu: Nat, +b: FinBinding<nc, nm, nu>,
    +ctx: FinLib.At(nc), +e: Expr<nc, nm>,
    hempty: {FinLib.get(Mask(nu), nc, binding_classes(nc, nm, nu, b), ctx) == empty_mask(nu) : Mask(nu)}) ->
    {constraint_holds_bool(nc, nm, nu, b, ctx, e) == True{} : Bool}:
  %Equal.sym(Mask(nu), FinLib.get(Mask(nu), nc, binding_classes(nc, nm, nu, b), ctx), empty_mask(nu), hempty) :
    {constraint_holds_over(nc, nm, nu, b, e, nu, _, FinLib.indices(nu)) == True{} : Bool}
  constraint_holds_over_empty(nc, nm, nu, b, e, nu, FinLib.indices(nu))

def get_rebind_classes(+nc2: Nat, +nu: Nat, +k: Nat, +vc: FinLib.Vec(FinLib.At(nc2), k),
    +classes: FinLib.Vec(Mask(nu), nc2), +c: FinLib.At(k)) ->
    {FinLib.get(Mask(nu), k, rebind_classes_go(nc2, nu, k, vc, classes), c) ==
     FinLib.get(Mask(nu), nc2, classes, FinLib.get(FinLib.At(nc2), k, vc, c)) : Mask(nu)}:
  match k:
    case 0n:
      Empty.absurd({FinLib.get(Mask(nu), 0n, rebind_classes_go(nc2, nu, 0n, vc, classes), c) ==
        FinLib.get(Mask(nu), nc2, classes, FinLib.get(FinLib.At(nc2), 0n, vc, c)) : Mask(nu)}, c)
    case 1n+p:
      match vc c:
        case FinLib.Cell{_, _} FinLib.ZeroIndex{}: {==}
        case FinLib.Cell{_, tl} FinLib.NextIndex{j}: get_rebind_classes(nc2, nu, p, tl, classes, j)

def get_rebind_maps(+nm2: Nat, +nu: Nat, +k: Nat, +vm: FinLib.Vec(FinLib.At(nm2), k),
    +maps: FinLib.Vec(RelMat(nu), nm2), +m: FinLib.At(k)) ->
    {FinLib.get(RelMat(nu), k, rebind_maps_go(nm2, nu, k, vm, maps), m) ==
     FinLib.get(RelMat(nu), nm2, maps, FinLib.get(FinLib.At(nm2), k, vm, m)) : RelMat(nu)}:
  match k:
    case 0n:
      Empty.absurd({FinLib.get(RelMat(nu), 0n, rebind_maps_go(nm2, nu, 0n, vm, maps), m) ==
        FinLib.get(RelMat(nu), nm2, maps, FinLib.get(FinLib.At(nm2), 0n, vm, m)) : RelMat(nu)}, m)
    case 1n+p:
      match vm m:
        case FinLib.Cell{_, _} FinLib.ZeroIndex{}: {==}
        case FinLib.Cell{_, tl} FinLib.NextIndex{j}: get_rebind_maps(nm2, nu, p, tl, maps, j)

# [proof->req~clafer-constraint-preservation~1]
def rebind_eval_class_map(+nc1: Nat, +nm1: Nat, +nc2: Nat, +nm2: Nat, +nu: Nat,
    +vc: FinLib.Vec(FinLib.At(nc2), nc1), +vm: FinLib.Vec(FinLib.At(nm2), nm1),
    +b: FinBinding<nc2, nm2, nu>, +env: Env<nu>, +c: FinLib.At(nc1), +m: FinLib.At(nm1)) ->
    Logic.And(
      {eval(nc1, nm1, nu, rebind_binding(nc1, nm1, nc2, nm2, nu, vc, vm, b), env, EClass{c}) ==
       eval(nc2, nm2, nu, b, env, EClass{FinLib.get(FinLib.At(nc2), nc1, vc, c)}) : OptVal(nu)},
      {eval(nc1, nm1, nu, rebind_binding(nc1, nm1, nc2, nm2, nu, vc, vm, b), env, EMap{m}) ==
       eval(nc2, nm2, nu, b, env, EMap{FinLib.get(FinLib.At(nm2), nm1, vm, m)}) : OptVal(nu)}):
  match b:
    case FinBinding{_, cs, ms}:
      (Equal.cong(Mask(nu), OptVal(nu), x => Some{VMask{x}},
         FinLib.get(Mask(nu), nc1, rebind_classes_go(nc2, nu, nc1, vc, cs), c),
         FinLib.get(Mask(nu), nc2, cs, FinLib.get(FinLib.At(nc2), nc1, vc, c)),
         get_rebind_classes(nc2, nu, nc1, vc, cs, c)),
       Equal.cong(RelMat(nu), OptVal(nu), r => Some{VRel{r}},
         FinLib.get(RelMat(nu), nm1, rebind_maps_go(nm2, nu, nm1, vm, ms), m),
         FinLib.get(RelMat(nu), nm2, ms, FinLib.get(FinLib.At(nm2), nm1, vm, m)),
         get_rebind_maps(nm2, nu, nm1, vm, ms, m)))
