import Base
import ../constraint_support/Support.bend as Support
import ../syntax/Context.bend as Context
import ../syntax/Lists.bend as Lists
import ../syntax/Natural.bend as Natural
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Appendix 4 D.1–D.3.2: constraint collection sorts, value sorts,
# lexical binders with shadowed display names and fresh binder IDs, and
# positional variable occurrences.
type Collection<+s: Support.Support> is Data:
  Objects{+element: Support.Vertex(s)}
  Relation{+source: Support.Vertex(s), +target: Support.Vertex(s)}

type Ty<+s: Support.Support> is Data:
  BooleanTy{}
  IntegerTy{}
  CollectionTy{+shape: Collection<s>}

type Local<+s: Support.Support> is Data:
  Local{
    +id: Context.BinderId,
    +name: Name.Name,
    +element: Support.Vertex(s)
  }

def local_id(+s: Support.Support, b: Local<s>) -> Context.BinderId:
  match b:
    case Local{id,name,element}: id

def local_name(+s: Support.Support, b: Local<s>) -> Name.Name:
  match b:
    case Local{id,name,element}: name

def local_element(+s: Support.Support, b: Local<s>) -> Support.Vertex(s):
  match b:
    case Local{id,name,element}: element

def fresh_in(+s: Support.Support, +id: Context.BinderId, ctx: List<&2,Local<s>>) -> Bool:
  match ctx:
    case []: True{}
    case old <> rest:
      Bool.and(
        Bool.not(Nat.is_eq(Context.binder_value(local_id(s,old)),Context.binder_value(id))),
        fresh_in(s,id,rest))

def and_left_true(+a: Bool, +b: Bool, +h: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(h))

def and_right_true(+a: Bool, +b: Bool, +h: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: h
    case False{}: Index.absurd({b == True{} : Bool},Logic.false_true(h))

def nat_eq_refl_true(+n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p: nat_eq_refl_true(p)

def binder_same_not_neq(+s: Support.Support, +old: Local<s>, +id: Context.BinderId,
    +neq: {Bool.not(Nat.is_eq(Context.binder_value(local_id(s,old)),Context.binder_value(id))) == True{} : Bool},
    +same: {local_id(s,old) == id : Context.BinderId}) -> Empty:
  +eq_val: {Context.binder_value(local_id(s,old)) == Context.binder_value(id) : Nat} =
    Equal.cong(Context.BinderId,Nat,Context.binder_value,local_id(s,old),id,same)
  +refl_true: {Nat.is_eq(Context.binder_value(local_id(s,old)),Context.binder_value(id)) == True{} : Bool} =
    (%eq_val : {Nat.is_eq(Context.binder_value(local_id(s,old)),_) == True{} : Bool}
     nat_eq_refl_true(Context.binder_value(local_id(s,old))))
  +not_true: {Bool.not(True{}) == True{} : Bool} =
    (%refl_true : {Bool.not(_) == True{} : Bool}
     neq)
  Logic.false_true(not_true)

# [proof->req~clafer-core-typing~1]
def fresh_disjoint(+s: Support.Support, +id: Context.BinderId, +ctx: List<&2,Local<s>>, +old: Local<s>,
    +is_fresh: {fresh_in(s,id,ctx) == True{} : Bool},
    mem: Lists.Member(Local<s>,old,ctx),
    +same_id: {local_id(s,old) == id : Context.BinderId}) -> Empty:
  match ctx:
    case []:
      Index.absurd(Empty,mem)
    case head <> rest:
      match mem:
        case Inl{old_eq_head}:
          +neq_head: {Bool.not(Nat.is_eq(Context.binder_value(local_id(s,head)),Context.binder_value(id))) == True{} : Bool} =
            and_left_true(Bool.not(Nat.is_eq(Context.binder_value(local_id(s,head)),Context.binder_value(id))),
              fresh_in(s,id,rest),is_fresh)
          +head_same: {local_id(s,head) == id : Context.BinderId} =
            Equal.trans(Context.BinderId,local_id(s,head),local_id(s,old),id,
              Equal.sym(Context.BinderId,local_id(s,old),local_id(s,head),
                Equal.cong(Local<s>,Context.BinderId,b => local_id(s,b),old,head,old_eq_head)),
              same_id)
          binder_same_not_neq(s,head,id,neq_head,head_same)
        case Inr{in_rest}:
          fresh_disjoint(s,id,rest,old,
            and_right_true(Bool.not(Nat.is_eq(Context.binder_value(local_id(s,head)),Context.binder_value(id))),
              fresh_in(s,id,rest),is_fresh),
            in_rest,same_id)

# Positional lexical variable occurrences (nearest binder first).
# [impl->req~clafer-core-typing~1]
type Var<+s: Support.Support, -ctx: List<&2,Local<s>>, -x: Support.Vertex(s)> is Data:
  HereVar{
    +binder: Local<s>,
    +rest: List<&2,Local<s>>,
    +ctx_eq: {ctx == (binder <> rest) : List<&2,Local<s>>},
    +elem_eq: {local_element(s,binder) == x : Support.Vertex(s)}
  }
  ThereVar{
    +binder: Local<s>,
    +rest: List<&2,Local<s>>,
    +ctx_eq: {ctx == (binder <> rest) : List<&2,Local<s>>},
    +outer: Var<s,rest,x>
  }

def var_here(+s: Support.Support, +b: Local<s>, +rest: List<&2,Local<s>>) ->
    Var<s,b <> rest,local_element(s,b)>:
  HereVar{b,rest,{==},{==}}

def var_there(+s: Support.Support, +b: Local<s>, +rest: List<&2,Local<s>>,
    -x: Support.Vertex(s), v: Var<s,rest,x>) -> Var<s,b <> rest,x>:
  ThereVar{b,rest,{==},v}

def var_index(+s: Support.Support, -ctx: List<&2,Local<s>>, -x: Support.Vertex(s),
    v: Var<s,ctx,x>) -> Nat:
  match v:
    case HereVar{b,rest,ctx_eq,elem_eq}: 0n
    case ThereVar{b,rest,ctx_eq,outer}: 1n+var_index(s,rest,x,outer)

def is_nonempty_locals(-s: Support.Support, xs: List<&2,Local<s>>) -> Bool:
  match xs:
    case []: False{}
    case h <> t: True{}

# [proof->req~clafer-core-typing~1]
def var_closed(+s: Support.Support, -x: Support.Vertex(s), +v: Var<s,[],x>) -> Empty:
  match v:
    case HereVar{b,rest,ctx_eq,elem_eq}:
      Logic.false_true(Equal.cong(List<&2,Local<s>>,Bool,xs => is_nonempty_locals(s,xs),[],b <> rest,ctx_eq))
    case ThereVar{b,rest,ctx_eq,outer}:
      Logic.false_true(Equal.cong(List<&2,Local<s>>,Bool,xs => is_nonempty_locals(s,xs),[],b <> rest,ctx_eq))

def var_index_lt_bounded(+s: Support.Support, +bound: Nat, +ctx: List<&2,Local<s>>,
    -x: Support.Vertex(s), +v: Var<s,ctx,x>,
    +fits: Order.LE(var_index(s,ctx,x,v),bound)) ->
    Order.LE(1n+var_index(s,ctx,x,v),List.length(&2,Local<s>,ctx)):
  match bound:
    case 0n:
      match v:
        case HereVar{b,rest,ctx_eq,elem_eq}:
          %Equal.sym(List<&2,Local<s>>,ctx,b <> rest,ctx_eq) :
            Order.LE(1n,List.length(&2,Local<s>,_))
          Unit{}
        case ThereVar{b,rest,ctx_eq,outer}:
          Index.absurd(Order.LE(1n+(1n+var_index(s,rest,x,outer)),List.length(&2,Local<s>,ctx)),fits)
    case 1n+n:
      match v:
        case HereVar{b,rest,ctx_eq,elem_eq}:
          %Equal.sym(List<&2,Local<s>>,ctx,b <> rest,ctx_eq) :
            Order.LE(1n,List.length(&2,Local<s>,_))
          Unit{}
        case ThereVar{b,rest,ctx_eq,outer}:
          %Equal.sym(List<&2,Local<s>>,ctx,b <> rest,ctx_eq) :
            Order.LE(1n+(1n+var_index(s,rest,x,outer)),List.length(&2,Local<s>,_))
          var_index_lt_bounded(s,n,rest,x,outer,fits)

# [proof->req~clafer-core-typing~1]
def var_index_lt(+s: Support.Support, +ctx: List<&2,Local<s>>, -x: Support.Vertex(s),
    +v: Var<s,ctx,x>) -> Order.LE(1n+var_index(s,ctx,x,v),List.length(&2,Local<s>,ctx)):
  +idx: Nat = var_index(s,ctx,x,v)
  var_index_lt_bounded(s,idx,ctx,x,v,Order.refl(idx))

type VarLookup<+s: Support.Support, +ctx: List<&2,Local<s>>, -x: Support.Vertex(s), -idx: Nat> is Data:
  VarLookup{
    +binder: Local<s>,
    +at_eq: {List.get(&2,Local<s>,ctx,idx) == Some{binder} : Maybe<&2,Local<s>>},
    +elem_eq: {local_element(s,binder) == x : Support.Vertex(s)}
  }

def lift_lookup_tail(+s: Support.Support, +b: Local<s>, +rest: List<&2,Local<s>>,
    -x: Support.Vertex(s), -idx: Nat,
    lk: VarLookup<s,rest,x,idx>) -> VarLookup<s,b <> rest,x,1n+idx>:
  match lk:
    case VarLookup{found,at_eq,elem_eq}:
      VarLookup{found,at_eq,elem_eq}

def var_lookup_bounded(+s: Support.Support, +bound: Nat, +ctx: List<&2,Local<s>>,
    -x: Support.Vertex(s), +v: Var<s,ctx,x>,
    +fits: Order.LE(var_index(s,ctx,x,v),bound)) ->
    VarLookup<s,ctx,x,var_index(s,ctx,x,v)>:
  match bound:
    case 0n:
      match v:
        case HereVar{b,rest,ctx_eq,elem_eq}:
          %Equal.sym(List<&2,Local<s>>,ctx,b <> rest,ctx_eq) :
            VarLookup<s,_,x,0n>
          VarLookup{b,{==},elem_eq}
        case ThereVar{b,rest,ctx_eq,outer}:
          Index.absurd(VarLookup<s,ctx,x,1n+var_index(s,rest,x,outer)>,fits)
    case 1n+n:
      match v:
        case HereVar{b,rest,ctx_eq,elem_eq}:
          %Equal.sym(List<&2,Local<s>>,ctx,b <> rest,ctx_eq) :
            VarLookup<s,_,x,0n>
          VarLookup{b,{==},elem_eq}
        case ThereVar{b,rest,ctx_eq,outer}:
          %Equal.sym(List<&2,Local<s>>,ctx,b <> rest,ctx_eq) :
            VarLookup<s,_,x,1n+var_index(s,rest,x,outer)>
          lift_lookup_tail(s,b,rest,x,var_index(s,rest,x,outer),
            var_lookup_bounded(s,n,rest,x,outer,fits))

# [proof->req~clafer-core-typing~1]
def var_lookup(+s: Support.Support, +ctx: List<&2,Local<s>>, -x: Support.Vertex(s),
    +v: Var<s,ctx,x>) -> VarLookup<s,ctx,x,var_index(s,ctx,x,v)>:
  +idx: Nat = var_index(s,ctx,x,v)
  var_lookup_bounded(s,idx,ctx,x,v,Order.refl(idx))
