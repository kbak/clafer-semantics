import Base
import ./Core.bend as Core
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/DecideWF.bend as DecideWF
import ../syntax/Data.bend as Syntax
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/Rank.bend as FamRank
import ../mcs_family/WellFormed.bend as FamWF
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/coverage/Family.bend as CovFamily
import ../../DPGraph/coverage/Meaning.bend as Coverage
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Batch.bend as Batch
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key
import ../../FormalCD/canonical_restrictions/Choice.bend as Choice

# SoSyM §§5.3–5.5, §6.1–6.2, Table 3/A.1, Appendix 5, B.1/B.5 and #87:
# relational configurations, whole-model structural satisfaction, abstract
# coverage correspondence, derived containment reachability, and object renaming.

# Finite independent resource tuple for affine multi-clause proofs.
def Copies(k: Nat, -P: Type) -> Type:
  match k:
    case 0n: Unit
    case 1n+p: P & Copies(p,P)

# CPS unwrappers for Iso.Rel so match never sees concrete Raw.Code / Iso.Code lambdas.
def unwrap_iso_witness(-P: Data, w: Iso.Witness<P>) -> P:
  match w:
    case Iso.Witness{p}: p

def with_iso_rel(-A: Data, -B: Data, -H: Data, -K: Data,
    -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -code: Iso.Code<H,K>,
    -x: H, -y: K, -R: Type,
    rel: Iso.Rel<A,B,H,K,q,r,code,x,y>,
    k: Iso.Core(H,K,code,x,y) -> Ends.Ends<A,B,H,K,q,r,x,y> -> R) -> R:
  match rel:
    case Iso.Rel{core,ends}: k(core,ends)

# General function-backed cardinal Embedding<H,K,I,J,fi,gi> for Range.transport.
def VecAtFn(-H: Data, -K: Data, -ff: H -> K, len: Nat, xs: Finite.Vec(H,len), ys: Finite.Vec(K,len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+p:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          Finite.Cell<{y == ff(x) : K},VecAtFn(H,K,ff,p,xt,yt)>

def VecAt(-H: Data, -K: Data, f: Fn.Code<H,K>, len: Nat, xs: Finite.Vec(H,len), ys: Finite.Vec(K,len)) -> Data:
  match f:
    case Fn.Code{ff}: VecAtFn(H,K,ff,len,xs,ys)

def BatchRealizes(-H: Data, -K: Data, +f: Fn.Code<H,K>) -> Type:
  @+len: Nat -> @+xs: Finite.Vec(H,len) -> (&ys: Finite.Vec(K,len) -> VecAt(H,K,f,len,xs,ys))

def fn_rel_pred(-H: Data, -K: Data, f: Fn.Code<H,K>, x: H, y: K) -> Data:
  match f:
    case Fn.Code{ff}: {y == ff(x) : K}

def fn_rel_code(-H: Data, -K: Data, +f: Fn.Code<H,K>) -> Iso.Code<H,K>:
  Iso.Code{fn_rel_pred(H,K,f)}

def vec_at_to_related_go(-H: Data, -K: Data, -ff: H -> K,
    +len: Nat, +xs: Finite.Vec(H,len), +ys: Finite.Vec(K,len),
    at: VecAtFn(H,K,ff,len,xs,ys)) ->
    Batch.Related(Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),
      fn_rel_code(H,K,Fn.Code{ff}),len,xs,ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          match at:
            case Finite.Cell{eq,rest}:
              Finite.Cell{
                Iso.Rel{Iso.Witness{eq},Ends.Ends{{==},{==}}},
                vec_at_to_related_go(H,K,ff,p,xt,yt,rest)
              }

def batch_realize_step(-H: Data, -K: Data, -ff: H -> K, +len: Nat, +xs: Finite.Vec(H,len),
    res: &ys: Finite.Vec(K,len) -> VecAtFn(H,K,ff,len,xs,ys)) ->
    Batch.ForwardAt(Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),
      fn_rel_code(H,K,Fn.Code{ff}),len,xs):
  match res:
    case (+ys,at):
      (ys,vec_at_to_related_go(H,K,ff,len,xs,ys,at))

def FnOut(-H: Data, -K: Data, -I: Data, -J: Data,
    +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, f: Fn.Code<H,K>) -> Type:
  match f:
    case Fn.Code{ff}:
      @+x: H -> @+x2: H -> @+y: K -> @+y2: K ->
      {y == ff(x) : K} -> {y2 == ff(x2) : K} ->
      Key.Same(H,I,fi,x,x2) -> Key.Same(K,J,gi,y,y2)

def FnInto(-H: Data, -K: Data, -I: Data, -J: Data,
    +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, f: Fn.Code<H,K>) -> Type:
  match f:
    case Fn.Code{ff}:
      @+x: H -> @+x2: H -> @+y: K -> @+y2: K ->
      {y == ff(x) : K} -> {y2 == ff(x2) : K} ->
      Key.Same(K,J,gi,y,y2) -> Key.Same(H,I,fi,x,x2)

def key_same_cast(-K: Data, -J: Data, +gi: Fn.Code<K,J>,
    -a1: K, -a2: K, -b1: K, -b2: K,
    e1: {a1 == b1 : K}, e2: {a2 == b2 : K},
    same: Key.Same(K,J,gi,a1,a2)) -> Key.Same(K,J,gi,b1,b2):
  %e1 : Key.Same(K,J,gi,_,b2)
  %e2 : Key.Same(K,J,gi,a1,_)
  same

def functional_embedding(-H: Data, -K: Data, -I: Data, -J: Data,
    +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +f: Fn.Code<H,K>,
    real: BatchRealizes(H,K,f),
    out_fn: FnOut(H,K,I,J,fi,gi,f),
    into_fn: FnInto(H,K,I,J,fi,gi,f)) ->
    Embedding.Embedding<H,K,I,J,fi,gi>:
  match f:
    case Fn.Code{ff}:
      +rcode: Iso.Code<H,K> = fn_rel_code(H,K,Fn.Code{ff})
      Embedding.Embedding{
        rcode,
        len => xs => batch_realize_step(H,K,ff,len,xs,real(len,xs)),
        x => x2 => y => y2 => same => rel1 => rel2 =>
          with_iso_rel(Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),rcode,x,y,
            Key.Same(K,J,gi,y,y2),rel1,c1 => ends1 =>
          with_iso_rel(Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),rcode,x2,y2,
            Key.Same(K,J,gi,y,y2),rel2,c2 => ends2 =>
            out_fn(x,x2,y,y2,
              unwrap_iso_witness({y == ff(x) : K},c1),
              unwrap_iso_witness({y2 == ff(x2) : K},c2),
              same))),
        x => x2 => y => y2 => same => rel1 => rel2 =>
          with_iso_rel(Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),rcode,x,y,
            Key.Same(H,I,fi,x,x2),rel1,c1 => ends1 =>
          with_iso_rel(Unit,Unit,H,K,Embedding.point(H),Embedding.point(K),rcode,x2,y2,
            Key.Same(H,I,fi,x,x2),rel2,c2 => ends2 =>
            into_fn(x,x2,y,y2,
              unwrap_iso_witness({y == ff(x) : K},c1),
              unwrap_iso_witness({y2 == ff(x2) : K},c2),
              same)))
      }

# Copyable ambient-set membership witness (Data equivalent of Vertex.Contains).
type Member<-U: Data, -v: Vertex.Code<U>, -u: U> is Data:
  Member{
    +elem: Vertex.Carrier(U,v),
    +owned: Ambient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),elem,u)
  }

def member_elem(-U: Data, -v: Vertex.Code<U>, -u: U, mem: Member<U,v,u>) -> Vertex.Carrier(U,v):
  match mem:
    case Member{elem,owned}: elem

def member_owned(-U: Data, -v: Vertex.Code<U>, -u: U, +mem: Member<U,v,u>) ->
    Ambient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),member_elem(U,v,u,mem),u):
  match mem:
    case Member{elem,owned}: owned

def with_member(-U: Data, -v: Vertex.Code<U>, -u: U, -R: Type,
    mem: Member<U,v,u>,
    k: @+elem: Vertex.Carrier(U,v) ->
       Ambient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),elem,u) -> R) -> R:
  match mem:
    case Member{elem,owned}: k(elem,owned)

def member_to_contains(-U: Data, +v: Vertex.Code<U>, -u: U, +mem: Member<U,v,u>) ->
    Vertex.Contains(U,v,u):
  (member_elem(U,v,u,mem),member_owned(U,v,u,mem))

def contains_to_member(-U: Data, -v: Vertex.Code<U>, -u: U, c: Vertex.Contains(U,v,u)) ->
    Member<U,v,u>:
  match c:
    case (elem,owned): Member{elem,owned}

def member_cast_u(-U: Data, -v: Vertex.Code<U>, -u1: U, -u2: U,
    eq: {u1 == u2 : U}, mem: Member<U,v,u1>) -> Member<U,v,u2>:
  %eq : Member<U,v,_>
  mem

def member_same_ambient(-U: Data, +v: Vertex.Code<U>, -u1: U, -u2: U, -x: Vertex.Carrier(U,v),
    o1: Ambient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),x,u1),
    o2: Ambient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),x,u2)) ->
    {u1 == u2 : U}:
  Vertex.code_trans(U,Vertex.Carrier(U,v),U,U,
    Fn.identity(U),Vertex.embedding(U,v),Fn.identity(U),u1,x,u2,
    Vertex.code_sym(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),x,u1,o1),
    o2)

def member_same_carrier(-U: Data, +v: Vertex.Code<U>,
    inj: Ambient.Injective(Vertex.Carrier(U,v),U,Vertex.embedding(U,v)),
    -u: U, +x1: Vertex.Carrier(U,v), +x2: Vertex.Carrier(U,v),
    o1: Ambient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),x1,u),
    o2: Ambient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),x2,u)) ->
    {x1 == x2 : Vertex.Carrier(U,v)}:
  inj(x1,x2,
    Vertex.code_trans(Vertex.Carrier(U,v),U,Vertex.Carrier(U,v),U,
      Vertex.embedding(U,v),Fn.identity(U),Vertex.embedding(U,v),x1,u,x2,
      o1,Vertex.code_sym(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),x2,u,o2)))

def realize_to_ambient_use(-A: Data, -U: Data, -f: A -> U, +x: A,
    r: &u: U -> {u == f(x) : U}) ->
    (&u: U -> {f(x) == u : U}):
  match r:
    case (+u,hu):
      (u,Equal.sym(U,u,f(x),hu))

def realize_to_ambient(-A: Data, -U: Data, +emb: Fn.Code<A,U>, +x: A,
    r: Fn.RealizationAt(A,U,emb,x)) ->
    (&u: U -> Ambient.Equal(A,U,U,emb,Fn.identity(U),x,u)):
  match emb:
    case Fn.Code{f}: realize_to_ambient_use(A,U,f,x,r)

def carrier_to_member_use(-U: Data, +v: Vertex.Code<U>, +x: Vertex.Carrier(U,v),
    sub: &u: U -> Ambient.Equal(Vertex.Carrier(U,v),U,U,Vertex.embedding(U,v),Fn.identity(U),x,u)) ->
    (&u: U -> Member<U,v,u>):
  match sub:
    case (u,owned): (u,Member{x,owned})

def carrier_to_member(-U: Data, +v: Vertex.Code<U>, +x: Vertex.Carrier(U,v),
    live: Fn.Realizes(Vertex.Carrier(U,v),U,Vertex.embedding(U,v))) ->
    (&u: U -> Member<U,v,u>):
  carrier_to_member_use(U,v,x,realize_to_ambient(Vertex.Carrier(U,v),U,Vertex.embedding(U,v),x,live(x)))

# Finite-vector Configuration<n,U> and general RawConfiguration<C,U> (both pure Data).
type RawConfiguration<-C: Data, -U: Data> is Data:
  RawConfiguration{
    +root: U,
    +head_fn: Fn.Code<C,Vertex.Code<U>>,
    +contains_fn: Fn.Code<C,Vertex.Code<Pair.LinkPair<U,U>>>,
    +deref_fn: Fn.Code<C,Vertex.Code<Pair.LinkPair<U,U>>>
  }

# [impl->req~clafer-structural-satisfaction~1]
type Configuration<-n: Nat, -U: Data> is Data:
  Configuration{
    +root: U,
    +heads: Finite.Vec(Vertex.Code<U>,n),
    +contains: Finite.Vec(Vertex.Code<Pair.LinkPair<U,U>>,n),
    +deref: Finite.Vec(Vertex.Code<Pair.LinkPair<U,U>>,n)
  }

def config_root(-n: Nat, -U: Data, s: Configuration<n,U>) -> U:
  match s:
    case Configuration{r,h,c,dr}: r

def config_heads(-n: Nat, -U: Data, s: Configuration<n,U>) -> Finite.Vec(Vertex.Code<U>,n):
  match s:
    case Configuration{r,h,c,dr}: h

def config_contains(-n: Nat, -U: Data, s: Configuration<n,U>) -> Finite.Vec(Vertex.Code<Pair.LinkPair<U,U>>,n):
  match s:
    case Configuration{r,h,c,dr}: c

def config_deref(-n: Nat, -U: Data, s: Configuration<n,U>) -> Finite.Vec(Vertex.Code<Pair.LinkPair<U,U>>,n):
  match s:
    case Configuration{r,h,c,dr}: dr

def head_at(+n: Nat, -U: Data, +s: Configuration<n,U>, +d: Index.At(n)) -> Vertex.Code<U>:
  Finite.get(Vertex.Code<U>,n,config_heads(n,U,s),d)

def contains_at(+n: Nat, -U: Data, +s: Configuration<n,U>, +d: Index.At(n)) -> Vertex.Code<Pair.LinkPair<U,U>>:
  Finite.get(Vertex.Code<Pair.LinkPair<U,U>>,n,config_contains(n,U,s),d)

def deref_at(+n: Nat, -U: Data, +s: Configuration<n,U>, +d: Index.At(n)) -> Vertex.Code<Pair.LinkPair<U,U>>:
  Finite.get(Vertex.Code<Pair.LinkPair<U,U>>,n,config_deref(n,U,s),d)

def head_fn_at(+n: Nat, -U: Data, +s: Configuration<n,U>, d: Index.At(n)) -> Vertex.Code<U>:
  head_at(n,U,s,d)

def contains_fn_at(+n: Nat, -U: Data, +s: Configuration<n,U>, d: Index.At(n)) -> Vertex.Code<Pair.LinkPair<U,U>>:
  contains_at(n,U,s,d)

def deref_fn_at(+n: Nat, -U: Data, +s: Configuration<n,U>, d: Index.At(n)) -> Vertex.Code<Pair.LinkPair<U,U>>:
  deref_at(n,U,s,d)

def to_raw(+n: Nat, -U: Data, +s: Configuration<n,U>) -> RawConfiguration<Index.At(n),U>:
  RawConfiguration{
    config_root(n,U,s),
    Fn.Code{head_fn_at(n,U,s)},
    Fn.Code{contains_fn_at(n,U,s)},
    Fn.Code{deref_fn_at(n,U,s)}
  }

def reindex_vec(-A: Data, +n2: Nat, +table: Finite.Vec(A,n2), +k: Nat,
    +cs: Finite.Vec(Index.At(n2),k)) -> Finite.Vec(A,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          Finite.Cell{Finite.get(A,n2,table,c),reindex_vec(A,n2,table,p,rest)}

def get_reindex_vec(-A: Data, +n2: Nat, +table: Finite.Vec(A,n2), +k: Nat,
    +cs: Finite.Vec(Index.At(n2),k), +i: Index.At(k)) ->
    {Finite.get(A,k,reindex_vec(A,n2,table,k,cs),i) ==
      Finite.get(A,n2,table,Finite.get(Index.At(n2),k,cs,i)) : A}:
  match k:
    case 0n:
      Index.absurd({Finite.get(A,0n,reindex_vec(A,n2,table,0n,cs),i) ==
        Finite.get(A,n2,table,Finite.get(Index.At(n2),0n,cs,i)) : A},i)
    case 1n+p:
      match cs:
        case Finite.Cell{c,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_reindex_vec(A,n2,table,p,rest,j)

def pullback(+n1: Nat, +n2: Nat, -U: Data, +s: Configuration<n2,U>,
    +f_vec: Finite.Vec(Index.At(n2),n1)) -> Configuration<n1,U>:
  Configuration{
    config_root(n2,U,s),
    reindex_vec(Vertex.Code<U>,n2,config_heads(n2,U,s),n1,f_vec),
    reindex_vec(Vertex.Code<Pair.LinkPair<U,U>>,n2,config_contains(n2,U,s),n1,f_vec),
    reindex_vec(Vertex.Code<Pair.LinkPair<U,U>>,n2,config_deref(n2,U,s),n1,f_vec)
  }

def Admitted(+n: Nat, -U: Data, +s: Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> Vertex.Valid(U,head_at(n,U,s,d))

def InHead(+n: Nat, -U: Data, +s: Configuration<n,U>, +d: Index.At(n), -x: U) -> Data:
  Member<U,head_at(n,U,s,d),x>

def InContains(+n: Nat, -U: Data, +s: Configuration<n,U>, +d: Index.At(n), -p: U, -x: U) -> Data:
  Member<Pair.LinkPair<U,U>,contains_at(n,U,s,d),Pair.LinkPair{p,x}>

def InDeref(+n: Nat, -U: Data, +s: Configuration<n,U>, +d: Index.At(n), -x: U, -t: U) -> Data:
  Member<Pair.LinkPair<U,U>,deref_at(n,U,s,d),Pair.LinkPair{x,t}>

# Fibers for Multiplicities and Groups (both pure Data, keyed by ambient object in U).
type ContainsFiber<-n: Nat, -U: Data, -s: Configuration<n,U>, -d: Index.At(n), -p: U> is Data:
  ContainsFiber{
    +obj: U,
    +mem: InContains(n,U,s,d,p,obj)
  }

def contains_fiber_obj(-n: Nat, -U: Data, -s: Configuration<n,U>, -d: Index.At(n), -p: U,
    w: ContainsFiber<n,U,s,d,p>) -> U:
  match w:
    case ContainsFiber{obj,mem}: obj

def contains_fiber_key(-n: Nat, -U: Data, -s: Configuration<n,U>, -d: Index.At(n), -p: U) ->
    Fn.Code<ContainsFiber<n,U,s,d,p>,U>:
  Fn.Code{contains_fiber_obj(n,U,s,d,p)}

type ChildFiber<-n: Nat, -U: Data, -m: Core.Core<n>, -s: Configuration<n,U>, -d: Index.At(n), -p: U> is Data:
  ChildFiber{
    +child_decl: Index.At(n),
    +obj: U,
    +is_child: {Core.row_parent(n,m,child_decl) == Some{d} : Maybe<&2,Index.At(n)>},
    +mem: InContains(n,U,s,child_decl,p,obj)
  }

def child_fiber_obj(-n: Nat, -U: Data, -m: Core.Core<n>, -s: Configuration<n,U>, -d: Index.At(n), -p: U,
    w: ChildFiber<n,U,m,s,d,p>) -> U:
  match w:
    case ChildFiber{c,obj,is_c,mem}: obj

def child_fiber_key(-n: Nat, -U: Data, -m: Core.Core<n>, -s: Configuration<n,U>, -d: Index.At(n), -p: U) ->
    Fn.Code<ChildFiber<n,U,m,s,d,p>,U>:
  Fn.Code{child_fiber_obj(n,U,m,s,d,p)}

# All 10 structural clauses matching Clafer/Semantics/Structural.lean 1-to-1.
def ContainsTyped(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> @+p: U -> @+x: U -> InContains(n,U,s,d,p,x) ->
    (InHead(n,U,s,d,x) &
     (&c: Index.At(n) -> ({Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,p))))

def DerefTyped(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> @+x: U -> @+t: U -> InDeref(n,U,s,d,x,t) ->
    (InHead(n,U,s,d,x) &
     (&c: Index.At(n) -> ({Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,t))))

def Typed(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  ContainsTyped(n,U,m,s) & DerefTyped(n,U,m,s)

def Rooted(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  (InHead(n,U,s,Core.core_root(n,m),config_root(n,U,s)) &
   (@+x: U -> InHead(n,U,s,Core.core_root(n,m),x) -> {x == config_root(n,U,s) : U})) &
  ((@+d: Index.At(n) -> ({d == Core.core_root(n,m) : Index.At(n)} -> Empty) ->
      InHead(n,U,s,d,config_root(n,U,s)) -> Empty) &
   (@+x: U -> Either<&1,&1,{x == config_root(n,U,s) : U},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,U,s,d,x))>))

def InheritsAt(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>, +d: Index.At(n)) -> Type:
  @+c: Index.At(n) -> {Core.row_super(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} ->
    @+x: U -> InHead(n,U,s,d,x) -> InHead(n,U,s,c,x)

def Inherits(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> InheritsAt(n,U,m,s,d)

def DeclarationDisjoint(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> @+e: Index.At(n) -> @+x: U ->
    InHead(n,U,s,d,x) -> InHead(n,U,s,e,x) ->
    Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>

def PairwiseIncomparableDisjoint(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> @+e: Index.At(n) ->
    (Core.Ancestor<n,m,d,e> -> Empty) ->
    (Core.Ancestor<n,m,e,d> -> Empty) ->
    @+x: U -> InHead(n,U,s,d,x) -> InHead(n,U,s,e,x) -> Empty

def decl_disjoint_elim_use(+n: Nat, +m: Core.Core<n>, +d: Index.At(n), +e: Index.At(n),
    no_de: Core.Ancestor<n,m,d,e> -> Empty,
    no_ed: Core.Ancestor<n,m,e,d> -> Empty,
    cmp: Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>) -> Empty:
  match cmp:
    case Inl{hde}: no_de(hde)
    case Inr{hed}: no_ed(hed)

# [proof->req~clafer-structural-satisfaction~1]
def declaration_disjoint_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    dd: DeclarationDisjoint(n,U,m,s)) -> PairwiseIncomparableDisjoint(n,U,m,s):
  d => e => no_de => no_ed => x => hd => he =>
    decl_disjoint_elim_use(n,m,d,e,no_de,no_ed,dd(d,e,x,hd,he))

def decl_disjoint_of_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +d: Index.At(n), +e: Index.At(n),
    +fde: Bool, hfde: {Core.decide_ancestor(n,m,d,e) == fde : Bool},
    +fed: Bool, hfed: {Core.decide_ancestor(n,m,e,d) == fed : Bool},
    pw: (Core.Ancestor<n,m,d,e> -> Empty) -> (Core.Ancestor<n,m,e,d> -> Empty) -> Empty) ->
    Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>:
  match fde:
    case True{}: Inl{Core.ancestor_decide_sound(n,m,d,e,hfde)}
    case False{}:
      match fed:
        case True{}: Inr{Core.ancestor_decide_sound(n,m,e,d,hfed)}
        case False{}:
          Index.absurd(Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>,
            pw(anc_de => Logic.false_true(Equal.trans(Bool,False{},Core.decide_ancestor(n,m,d,e),True{},
                 Equal.sym(Bool,Core.decide_ancestor(n,m,d,e),False{},hfde),
                 Core.ancestor_decide_complete(n,m,d,e,anc_de))),
               anc_ed => Logic.false_true(Equal.trans(Bool,False{},Core.decide_ancestor(n,m,e,d),True{},
                 Equal.sym(Bool,Core.decide_ancestor(n,m,e,d),False{},hfed),
                 Core.ancestor_decide_complete(n,m,e,d,anc_ed)))))

# [proof->req~clafer-structural-satisfaction~1]
def declaration_disjoint_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    pw: PairwiseIncomparableDisjoint(n,U,m,s)) -> DeclarationDisjoint(n,U,m,s):
  d => e => x => hd => he =>
    decl_disjoint_of_step(n,U,m,s,d,e,
      Core.decide_ancestor(n,m,d,e),{==},
      Core.decide_ancestor(n,m,e,d),{==},
      no_de => no_ed => pw(d,e,no_de,no_ed,x,hd,he))

def AbstractCoverAt(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>, +d: Index.At(n)) -> Type:
  @+x: U -> InHead(n,U,s,d,x) ->
    (&c: Index.At(n) -> ({Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,x)))

def AbstractDisjointAt(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>, +d: Index.At(n)) -> Type:
  @+c: Index.At(n) -> @+e: Index.At(n) ->
    {Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} ->
    {Core.row_super(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>} ->
    ({c == e : Index.At(n)} -> Empty) ->
    @+x: U -> InHead(n,U,s,c,x) -> InHead(n,U,s,e,x) -> Empty

def Abstracts(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> {Core.row_abstract(n,m,d) == True{} : Bool} ->
    (AbstractCoverAt(n,U,m,s,d) & AbstractDisjointAt(n,U,m,s,d))

def UniqueParent(+n: Nat, -U: Data, +s: Configuration<n,U>, +d: Index.At(n), +x: U) -> Type:
  &p: U -> (InContains(n,U,s,d,p,x) &
    (@+p1: U -> @+p2: U -> InContains(n,U,s,d,p1,x) -> InContains(n,U,s,d,p2,x) -> {p1 == p2 : U}))

def unique_parent_eq_step(+n: Nat, -U: Data, +s: Configuration<n,U>, +d: Index.At(n), +x: U,
    +p: U, +hp: InContains(n,U,s,d,p,x),
    uniq: @+p1: U -> @+p2: U -> InContains(n,U,s,d,p1,x) -> InContains(n,U,s,d,p2,x) -> {p1 == p2 : U}) ->
    (&p0: U -> (InContains(n,U,s,d,p0,x) & (@+p2: U -> InContains(n,U,s,d,p2,x) -> {p2 == p0 : U}))):
  (p,(hp,p2 => hp2 => uniq(p2,p,hp2,hp)))

def unique_parent_eq(+n: Nat, -U: Data, +s: Configuration<n,U>, +d: Index.At(n), +x: U,
    up: UniqueParent(n,U,s,d,x)) ->
    (&p0: U -> (InContains(n,U,s,d,p0,x) & (@+p2: U -> InContains(n,U,s,d,p2,x) -> {p2 == p0 : U}))):
  match up:
    case (p,(hp,uniq)): unique_parent_eq_step(n,U,s,d,x,p,hp,uniq)

def Parents(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> @+c: Index.At(n) ->
    {Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} ->
    @+x: U -> InHead(n,U,s,d,x) -> UniqueParent(n,U,s,d,x)

def UniqueDeref(+n: Nat, -U: Data, +s: Configuration<n,U>, +d: Index.At(n), +x: U) -> Type:
  &t: U -> (InDeref(n,U,s,d,x,t) &
    (@+t1: U -> @+t2: U -> InDeref(n,U,s,d,x,t1) -> InDeref(n,U,s,d,x,t2) -> {t1 == t2 : U}))

def unique_deref_eq_step(+n: Nat, -U: Data, +s: Configuration<n,U>, +d: Index.At(n), +x: U,
    +t: U, +ht: InDeref(n,U,s,d,x,t),
    uniq: @+t1: U -> @+t2: U -> InDeref(n,U,s,d,x,t1) -> InDeref(n,U,s,d,x,t2) -> {t1 == t2 : U}) ->
    (&t0: U -> (InDeref(n,U,s,d,x,t0) & (@+t2: U -> InDeref(n,U,s,d,x,t2) -> {t2 == t0 : U}))):
  (t,(ht,t2 => ht2 => uniq(t2,t,ht2,ht)))

def unique_deref_eq(+n: Nat, -U: Data, +s: Configuration<n,U>, +d: Index.At(n), +x: U,
    ud: UniqueDeref(n,U,s,d,x)) ->
    (&t0: U -> (InDeref(n,U,s,d,x,t0) & (@+t2: U -> InDeref(n,U,s,d,x,t2) -> {t2 == t0 : U}))):
  match ud:
    case (t,(ht,uniq)): unique_deref_eq_step(n,U,s,d,x,t,ht,uniq)

def References(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> @+c: Index.At(n) ->
    {Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} ->
    @+x: U -> InHead(n,U,s,d,x) -> UniqueDeref(n,U,s,d,x)

type SameParent<-n: Nat, -U: Data, -s: Configuration<n,U>, -d: Index.At(n), -x: U, -y: U> is Data:
  SameParent{
    +parent: U,
    +left: InContains(n,U,s,d,parent,x),
    +right: InContains(n,U,s,d,parent,y)
  }

type SameDeref<-n: Nat, -U: Data, -s: Configuration<n,U>, -d: Index.At(n), -x: U, -y: U> is Data:
  SameDeref{
    +target: U,
    +left: InDeref(n,U,s,d,x,target),
    +right: InDeref(n,U,s,d,y,target)
  }

def KeyAntecedent(+n: Nat, -U: Data, +s: Configuration<n,U>, +d: Index.At(n), -x: U, -y: U) -> Type:
  InHead(n,U,s,d,x) &
  (InHead(n,U,s,d,y) &
   Choice.Select(SameParent<n,U,s,d,x,y>,SameDeref<n,U,s,d,x,y>))

def Keys(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  @+d: Index.At(n) ->
    {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind} ->
    @+x: U -> @+y: U ->
    KeyAntecedent(n,U,s,d,x,y) ->
    {x == y : U}

def keys_apply(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    keys: Keys(n,U,m,s),
    +d: Index.At(n),
    +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +p: U, +t: U, +x: U, +y: U,
    +hx: InHead(n,U,s,d,x), +hy: InHead(n,U,s,d,y),
    +hpx: InContains(n,U,s,d,p,x), +hxt: InDeref(n,U,s,d,x,t),
    +hpy: InContains(n,U,s,d,p,y), +hyt: InDeref(n,U,s,d,y,t)) -> {x == y : U}:
  keys(d,hk,x,y,(hx,(hy,Choice.of_pair(SameParent<n,U,s,d,x,y>,SameDeref<n,U,s,d,x,y>,
    SameParent{p,hpx,hpy},SameDeref{t,hxt,hyt}))))

def Multiplicities(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> @+c: Index.At(n) ->
    {Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} ->
    @+p: U -> InHead(n,U,s,c,p) ->
    Range.InRange(ContainsFiber<n,U,s,d,p>,U,contains_fiber_key(n,U,s,d,p),Core.row_mult(n,m,d))

def Groups(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  @+d: Index.At(n) -> {Core.row_abstract(n,m,d) == False{} : Bool} ->
    @+p: U -> InHead(n,U,s,d,p) ->
    Range.InRange(ChildFiber<n,U,m,s,d,p>,U,child_fiber_key(n,U,m,s,d,p),Core.group_at(n,m,d))

# [impl->req~clafer-structural-satisfaction~1]
type StructuralSatisfies<-n: Nat, -U: Data, -m: Core.Core<n>, -s: Configuration<n,U>> is Type:
  StructuralSatisfies{
    typed: Typed(n,U,m,s),
    rooted: Rooted(n,U,m,s),
    inherits: Inherits(n,U,m,s),
    abstracts: Abstracts(n,U,m,s),
    parents: Parents(n,U,m,s),
    references: References(n,U,m,s),
    keys: Keys(n,U,m,s),
    multiplicities: Multiplicities(n,U,m,s),
    groups: Groups(n,U,m,s),
    disjoint: DeclarationDisjoint(n,U,m,s)
  }

# Clafer/Semantics/Abstracts.lean: correspondence with DPGraph Coverage.Cover & Coverage.Disjoint.
type AbstractTarget<-n: Nat, -U: Data, -s: Configuration<n,U>, -d: Index.At(n)> is Data:
  AbstractTarget{
    +obj: U,
    +mem: InHead(n,U,s,d,obj)
  }

type SubtypeHead<-n: Nat, -U: Data, -m: Core.Core<n>, -s: Configuration<n,U>, -d: Index.At(n), -c: Index.At(n)> is Data:
  SubtypeHead{
    +obj: U,
    +mem: InHead(n,U,s,c,obj),
    +is_sub: {Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>}
  }

def subtype_src(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>, +d: Index.At(n),
    c: Index.At(n), h: SubtypeHead<n,U,m,s,d,c>) -> SubtypeHead<n,U,m,s,d,c>:
  h

def subtype_obj(-n: Nat, -U: Data, -m: Core.Core<n>, -s: Configuration<n,U>, -d: Index.At(n),
    c: Index.At(n), h: SubtypeHead<n,U,m,s,d,c>) -> U:
  match h:
    case SubtypeHead{obj,mem,is_sub}: obj

def abstract_fan(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>, +d: Index.At(n)) ->
    CovFamily.Code<Index.At(n),U,c => SubtypeHead<n,U,m,s,d,c>,c => SubtypeHead<n,U,m,s,d,c>,c => U>:
  CovFamily.Code{
    subtype_src(n,U,m,s,d),
    subtype_obj(n,U,m,s,d),
    subtype_obj(n,U,m,s,d)
  }

def abstract_cover_to_use(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +d: Index.At(n), +x: U,
    wit: &c: Index.At(n) -> ({Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,x))) ->
    Coverage.At(Index.At(n),U,c => SubtypeHead<n,U,m,s,d,c>,c => SubtypeHead<n,U,m,s,d,c>,c => U,
      abstract_fan(n,U,m,s,d),x):
  match wit:
    case (c,(hsup,hmem)):
      (c,(SubtypeHead{x,hmem,hsup},{==}))

def abstract_cover_of_use(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +d: Index.At(n), +x: U,
    at_x: Coverage.At(Index.At(n),U,c => SubtypeHead<n,U,m,s,d,c>,c => SubtypeHead<n,U,m,s,d,c>,c => U,
      abstract_fan(n,U,m,s,d),x)) ->
    (&c: Index.At(n) -> ({Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,x))):
  match at_x:
    case (+c,(SubtypeHead{obj,hmem,hsup},heq)):
      (c,(hsup,member_cast_u(U,head_at(n,U,s,c),obj,x,heq,hmem)))

# [proof->req~clafer-structural-satisfaction~1]
def abstract_cover_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +d: Index.At(n), cov: AbstractCoverAt(n,U,m,s,d),
    +x: U, hx: InHead(n,U,s,d,x)) ->
    Coverage.At(Index.At(n),U,c => SubtypeHead<n,U,m,s,d,c>,c => SubtypeHead<n,U,m,s,d,c>,c => U,
      abstract_fan(n,U,m,s,d),x):
  abstract_cover_to_use(n,U,m,s,d,x,cov(x,hx))

# [proof->req~clafer-structural-satisfaction~1]
def abstract_cover_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +d: Index.At(n),
    cov: @+x: U -> InHead(n,U,s,d,x) ->
      Coverage.At(Index.At(n),U,c => SubtypeHead<n,U,m,s,d,c>,c => SubtypeHead<n,U,m,s,d,c>,c => U,
        abstract_fan(n,U,m,s,d),x)) ->
    AbstractCoverAt(n,U,m,s,d):
  x => hx => abstract_cover_of_use(n,U,m,s,d,x,cov(x,hx))

def abstract_disjoint_to_step(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +d: Index.At(n), +c: Index.At(n), +e: Index.At(n),
    +flag: Bool, hflag: {Core.idx_eq(n,c,e) == flag : Bool},
    +h: SubtypeHead<n,U,m,s,d,c>, +k: SubtypeHead<n,U,m,s,d,e>,
    same: {subtype_obj(n,U,m,s,d,c,h) == subtype_obj(n,U,m,s,d,e,k) : U},
    disj: AbstractDisjointAt(n,U,m,s,d)) ->
    {c == e : Index.At(n)}:
  match flag:
    case True{}: Core.idx_eq_sound(n,c,e,hflag)
    case False{}:
      match h k:
        case SubtypeHead{+xh,mh,sh} SubtypeHead{xk,mk,sk}:
          Index.absurd({c == e : Index.At(n)},
            disj(c,e,sh,sk,
              hce => Logic.false_true(Equal.trans(Bool,False{},Core.idx_eq(n,c,e),True{},
                Equal.sym(Bool,Core.idx_eq(n,c,e),False{},hflag),
                Core.idx_eq_complete(n,c,e,hce))),
              xh,mh,member_cast_u(U,head_at(n,U,s,e),xk,xh,Equal.sym(U,xh,xk,same),mk)))

# [proof->req~clafer-structural-satisfaction~1]
def abstract_disjoint_to(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +d: Index.At(n), disj: AbstractDisjointAt(n,U,m,s,d)) ->
    Coverage.Disjoint(Index.At(n),U,c => SubtypeHead<n,U,m,s,d,c>,c => SubtypeHead<n,U,m,s,d,c>,c => U,
      abstract_fan(n,U,m,s,d)):
  c => e => h => k => same =>
    abstract_disjoint_to_step(n,U,m,s,d,c,e,Core.idx_eq(n,c,e),{==},h,k,same,disj)

# [proof->req~clafer-structural-satisfaction~1]
def abstract_disjoint_of(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +d: Index.At(n),
    disj: Coverage.Disjoint(Index.At(n),U,c => SubtypeHead<n,U,m,s,d,c>,c => SubtypeHead<n,U,m,s,d,c>,c => U,
      abstract_fan(n,U,m,s,d))) ->
    AbstractDisjointAt(n,U,m,s,d):
  c => e => hc => he => hne => x => mcx => mex =>
    hne(disj(c,e,SubtypeHead{x,mcx,hc},SubtypeHead{x,mex,he},{==}))

# Rank-guided AllIndex walk helpers (shared by inherits_ancestor and Reachability).
def skip_vec(+p: Nat, +n: Nat, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +k: Nat, +js: Finite.Vec(Index.At(p),k)) -> Finite.Vec(Index.At(n),k):
  match k:
    case 0n: Unit{}
    case 1n+q:
      match js:
        case Finite.Cell{j,rest}:
          Finite.Cell{Finite.get(Index.At(n),1n+p,emb,Finite.skip(p,piv,j)),skip_vec(p,n,emb,piv,q,rest)}

def get_skip_vec(+p: Nat, +n: Nat, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +k: Nat, +js: Finite.Vec(Index.At(p),k), +i: Index.At(k)) ->
    {Finite.get(Index.At(n),k,skip_vec(p,n,emb,piv,k,js),i) ==
      Finite.get(Index.At(n),1n+p,emb,Finite.skip(p,piv,Finite.get(Index.At(p),k,js,i))) : Index.At(n)}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Index.At(n),0n,skip_vec(p,n,emb,piv,0n,js),i) ==
        Finite.get(Index.At(n),1n+p,emb,Finite.skip(p,piv,Finite.get(Index.At(p),0n,js,i))) : Index.At(n)},i)
    case 1n+q:
      match js:
        case Finite.Cell{j,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{i2}: get_skip_vec(p,n,emb,piv,q,rest,i2)

def skip_subvec(+p: Nat, +n: Nat, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p)) ->
    Finite.Vec(Index.At(n),p):
  skip_vec(p,n,emb,piv,p,Core.indices_vec(p))

def get_skip_subvec(+p: Nat, +n: Nat, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +j: Index.At(p)) ->
    {Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j) ==
      Finite.get(Index.At(n),1n+p,emb,Finite.skip(p,piv,j)) : Index.At(n)}:
  Equal.trans(Index.At(n),
    Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j),
    Finite.get(Index.At(n),1n+p,emb,Finite.skip(p,piv,Finite.get(Index.At(p),p,Core.indices_vec(p),j))),
    Finite.get(Index.At(n),1n+p,emb,Finite.skip(p,piv,j)),
    get_skip_vec(p,n,emb,piv,p,Core.indices_vec(p),j),
    Equal.cong(Index.At(p),Index.At(n),z => Finite.get(Index.At(n),1n+p,emb,Finite.skip(p,piv,z)),
      Finite.get(Index.At(p),p,Core.indices_vec(p),j),j,Core.get_indices_vec(p,j)))

def transport_all_skip(+p: Nat, +n: Nat, -P: Index.At(n) -> Type,
    +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +k: Nat, +js: Finite.Vec(Index.At(p),k),
    tab: Core.AllIndex(k,i => P(Finite.get(Index.At(n),1n+p,emb,Finite.skip(p,piv,Finite.get(Index.At(p),k,js,i)))))) ->
    Core.AllIndex(k,i => P(Finite.get(Index.At(n),k,skip_vec(p,n,emb,piv,k,js),i))):
  match k:
    case 0n: Unit{}
    case 1n+q:
      match js:
        case Finite.Cell{j,rest}:
          match tab:
            case (hd,tl):
              (hd,transport_all_skip(p,n,P,emb,piv,q,rest,tl))

def transport_next_all(+m: Nat, -Q: Index.At(1n+m) -> Type,
    +k: Nat, +xs: Finite.Vec(Index.At(m),k),
    tab: Core.AllIndex(k,i => Q(Index.next(m,Finite.get(Index.At(m),k,xs,i))))) ->
    Core.AllIndex(k,i => Q(Finite.get(Index.At(1n+m),k,Core.next_all_vec(m,k,xs),i))):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{h,t}:
          match tab:
            case (hd,tl):
              (hd,transport_next_all(m,Q,p,t,tl))

def transport_indices_vec(+k: Nat, -Q: Index.At(k) -> Type,
    tab: Core.AllIndex(k,Q)) ->
    Core.AllIndex(k,i => Q(Finite.get(Index.At(k),k,Core.indices_vec(k),i))):
  match k:
    case 0n: Unit{}
    case 1n+q:
      match tab:
        case (hd,tl):
          (hd,transport_next_all(q,Q,q,Core.indices_vec(q),
            transport_indices_vec(q,i2 => Q(Index.NextIndex{i2}),tl)))

def split_emb_all_use(+p: Nat, +n: Nat, -P: Index.At(n) -> Type,
    +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    sp: P(Finite.get(Index.At(n),1n+p,emb,piv)) &
      Core.AllIndex(p,j => P(Finite.get(Index.At(n),1n+p,emb,Finite.skip(p,piv,j))))) ->
    P(Finite.get(Index.At(n),1n+p,emb,piv)) &
    Core.AllIndex(p,j => P(Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))):
  match sp:
    case (chosen,rest):
      (chosen,
       transport_all_skip(p,n,P,emb,piv,p,Core.indices_vec(p),
         transport_indices_vec(p,j => P(Finite.get(Index.At(n),1n+p,emb,Finite.skip(p,piv,j))),rest)))

def split_emb_all(+p: Nat, +n: Nat, -P: Index.At(n) -> Type,
    +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    tab: Core.AllIndex(1n+p,j => P(Finite.get(Index.At(n),1n+p,emb,j)))) ->
    P(Finite.get(Index.At(n),1n+p,emb,piv)) &
    Core.AllIndex(p,j => P(Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))):
  split_emb_all_use(p,n,P,emb,piv,
    Core.split_at(p,j => P(Finite.get(Index.At(n),1n+p,emb,j)),tab,piv))

def in_emb_flags(+rem: Nat, +n: Nat, +emb: Finite.Vec(Index.At(n),rem), +target: Index.At(n)) ->
    Finite.Vec(Bool,rem):
  match rem:
    case 0n: Unit{}
    case 1n+p:
      match emb:
        case Finite.Cell{h,t}: Finite.Cell{Core.idx_eq(n,h,target),in_emb_flags(p,n,t,target)}

def get_in_emb_flags(+rem: Nat, +n: Nat, +emb: Finite.Vec(Index.At(n),rem), +target: Index.At(n),
    +i: Index.At(rem)) ->
    {Finite.get(Bool,rem,in_emb_flags(rem,n,emb,target),i) ==
      Core.idx_eq(n,Finite.get(Index.At(n),rem,emb,i),target) : Bool}:
  match rem:
    case 0n:
      Index.absurd({Finite.get(Bool,0n,in_emb_flags(0n,n,emb,target),i) ==
        Core.idx_eq(n,Finite.get(Index.At(n),0n,emb,i),target) : Bool},i)
    case 1n+p:
      match emb:
        case Finite.Cell{h,t}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_in_emb_flags(p,n,t,target,j)

def in_emb_bool(+rem: Nat, +n: Nat, +emb: Finite.Vec(Index.At(n),rem), +target: Index.At(n)) -> Bool:
  Core.vec_any_true(rem,in_emb_flags(rem,n,emb,target))

def in_emb_witness_use(+rem: Nat, +n: Nat, +emb: Finite.Vec(Index.At(n),rem), +target: Index.At(n),
    wit: Core.VecGood<rem,in_emb_flags(rem,n,emb,target)>) ->
    (&piv: Index.At(rem) -> {Finite.get(Index.At(n),rem,emb,piv) == target : Index.At(n)}):
  match wit:
    case Core.VecGood{+piv,hpiv}:
      +heq_b: {Core.idx_eq(n,Finite.get(Index.At(n),rem,emb,piv),target) == True{} : Bool} =
        Equal.trans(Bool,
          Core.idx_eq(n,Finite.get(Index.At(n),rem,emb,piv),target),
          Finite.get(Bool,rem,in_emb_flags(rem,n,emb,target),piv),
          True{},
          Equal.sym(Bool,Finite.get(Bool,rem,in_emb_flags(rem,n,emb,target),piv),
            Core.idx_eq(n,Finite.get(Index.At(n),rem,emb,piv),target),
            get_in_emb_flags(rem,n,emb,target,piv)),
          hpiv)
      (piv,Core.idx_eq_sound(n,Finite.get(Index.At(n),rem,emb,piv),target,heq_b))

def in_emb_witness(+rem: Nat, +n: Nat, +emb: Finite.Vec(Index.At(n),rem), +target: Index.At(n),
    +hok: {in_emb_bool(rem,n,emb,target) == True{} : Bool}) ->
    (&piv: Index.At(rem) -> {Finite.get(Index.At(n),rem,emb,piv) == target : Index.At(n)}):
  in_emb_witness_use(rem,n,emb,target,Core.vec_any_witness(rem,in_emb_flags(rem,n,emb,target),hok))

def in_emb_complete(+rem: Nat, +n: Nat, +emb: Finite.Vec(Index.At(n),rem), +target: Index.At(n),
    +piv: Index.At(rem), hpiv: {Finite.get(Index.At(n),rem,emb,piv) == target : Index.At(n)}) ->
    {in_emb_bool(rem,n,emb,target) == True{} : Bool}:
  +hcell: {Finite.get(Bool,rem,in_emb_flags(rem,n,emb,target),piv) == True{} : Bool} =
    Equal.trans(Bool,
      Finite.get(Bool,rem,in_emb_flags(rem,n,emb,target),piv),
      Core.idx_eq(n,Finite.get(Index.At(n),rem,emb,piv),target),
      True{},
      get_in_emb_flags(rem,n,emb,target,piv),
      Core.idx_eq_complete(n,Finite.get(Index.At(n),rem,emb,piv),target,hpiv))
  Core.vec_any_complete(rem,in_emb_flags(rem,n,emb,target),piv,hcell)

def in_skip_or_eq_use(+p: Nat, +n: Nat, +emb: Finite.Vec(Index.At(n),1n+p),
    +piv: Index.At(1n+p), +v: Index.At(n), +q: Index.At(1n+p),
    +hq: {Finite.get(Index.At(n),1n+p,emb,q) == v : Index.At(n)},
    rem_q: Finite.Removed<p,piv,q>) ->
    Either<&2,&2,{Finite.get(Index.At(n),1n+p,emb,piv) == v : Index.At(n)},
      {in_emb_bool(p,n,skip_subvec(p,n,emb,piv),v) == True{} : Bool}>:
  match rem_q:
    case Finite.Hit{same}:
      Inl{Equal.trans(Index.At(n),
        Finite.get(Index.At(n),1n+p,emb,piv),
        Finite.get(Index.At(n),1n+p,emb,q),
        v,
        Equal.cong(Index.At(1n+p),Index.At(n),z => Finite.get(Index.At(n),1n+p,emb,z),
          piv,q,Equal.sym(Index.At(1n+p),q,piv,same)),
        hq)}
    case Finite.Miss{+j,hskip}:
      Inr{in_emb_complete(p,n,skip_subvec(p,n,emb,piv),v,j,
        Equal.trans(Index.At(n),
          Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j),
          Finite.get(Index.At(n),1n+p,emb,Finite.skip(p,piv,j)),
          v,
          get_skip_subvec(p,n,emb,piv,j),
          Equal.trans(Index.At(n),
            Finite.get(Index.At(n),1n+p,emb,Finite.skip(p,piv,j)),
            Finite.get(Index.At(n),1n+p,emb,q),
            v,
            Equal.cong(Index.At(1n+p),Index.At(n),z => Finite.get(Index.At(n),1n+p,emb,z),
              Finite.skip(p,piv,j),q,hskip),
            hq)))}

def in_skip_or_eq_step(+p: Nat, +n: Nat, +emb: Finite.Vec(Index.At(n),1n+p),
    +piv: Index.At(1n+p), +v: Index.At(n),
    wit: &q: Index.At(1n+p) -> {Finite.get(Index.At(n),1n+p,emb,q) == v : Index.At(n)}) ->
    Either<&2,&2,{Finite.get(Index.At(n),1n+p,emb,piv) == v : Index.At(n)},
      {in_emb_bool(p,n,skip_subvec(p,n,emb,piv),v) == True{} : Bool}>:
  match wit:
    case (+q,hq):
      in_skip_or_eq_use(p,n,emb,piv,v,q,hq,Finite.remove(p,piv,q))

def in_skip_or_eq(+p: Nat, +n: Nat, +emb: Finite.Vec(Index.At(n),1n+p),
    +piv: Index.At(1n+p), +v: Index.At(n),
    hin: {in_emb_bool(1n+p,n,emb,v) == True{} : Bool}) ->
    Either<&2,&2,{Finite.get(Index.At(n),1n+p,emb,piv) == v : Index.At(n)},
      {in_emb_bool(p,n,skip_subvec(p,n,emb,piv),v) == True{} : Bool}>:
  in_skip_or_eq_step(p,n,emb,piv,v,in_emb_witness(1n+p,n,emb,v,hin))

# Boolean rank invariants for descending (dir=False: 1 + r[cur] <= r[v])
# and ascending (dir=True: 1 + r[v] <= r[cur]) rank-guided walks.
def rank_cmp_dir(+dir: Bool, +rcur: Nat, +rv: Nat) -> Bool:
  match dir:
    case False{}: DecideWF.is_le_nat(1n+rcur,rv)
    case True{}: DecideWF.is_le_nat(1n+rv,rcur)

def inv_cell_bool(+dir: Bool, +n: Nat, +ranks: Finite.Vec(Nat,n),
    +rem: Nat, +emb: Finite.Vec(Index.At(n),rem), +cur: Index.At(n), +v: Index.At(n)) -> Bool:
  Bool.or(in_emb_bool(rem,n,emb,v),
    rank_cmp_dir(dir,Finite.get(Nat,n,ranks,cur),Finite.get(Nat,n,ranks,v)))

def inv_vec(+dir: Bool, +k: Nat, +n: Nat, +ranks: Finite.Vec(Nat,n),
    +rem: Nat, +emb: Finite.Vec(Index.At(n),rem), +cur: Index.At(n),
    +vs: Finite.Vec(Index.At(n),k)) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match vs:
        case Finite.Cell{v,rest}:
          Finite.Cell{inv_cell_bool(dir,n,ranks,rem,emb,cur,v),inv_vec(dir,p,n,ranks,rem,emb,cur,rest)}

def get_inv_vec(+dir: Bool, +k: Nat, +n: Nat, +ranks: Finite.Vec(Nat,n),
    +rem: Nat, +emb: Finite.Vec(Index.At(n),rem), +cur: Index.At(n),
    +vs: Finite.Vec(Index.At(n),k), +i: Index.At(k)) ->
    {Finite.get(Bool,k,inv_vec(dir,k,n,ranks,rem,emb,cur,vs),i) ==
      inv_cell_bool(dir,n,ranks,rem,emb,cur,Finite.get(Index.At(n),k,vs,i)) : Bool}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Bool,0n,inv_vec(dir,0n,n,ranks,rem,emb,cur,vs),i) ==
        inv_cell_bool(dir,n,ranks,rem,emb,cur,Finite.get(Index.At(n),0n,vs,i)) : Bool},i)
    case 1n+p:
      match vs:
        case Finite.Cell{v,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_inv_vec(dir,p,n,ranks,rem,emb,cur,rest,j)

def inv_bool(+dir: Bool, +n: Nat, +ranks: Finite.Vec(Nat,n),
    +rem: Nat, +emb: Finite.Vec(Index.At(n),rem), +cur: Index.At(n)) -> Bool:
  Core.vec_all_true(n,inv_vec(dir,n,n,ranks,rem,emb,cur,Core.indices_vec(n)))

def inv_at(+dir: Bool, +n: Nat, +ranks: Finite.Vec(Nat,n),
    +rem: Nat, +emb: Finite.Vec(Index.At(n),rem), +cur: Index.At(n),
    +hinv: {inv_bool(dir,n,ranks,rem,emb,cur) == True{} : Bool}, +v: Index.At(n)) ->
    {inv_cell_bool(dir,n,ranks,rem,emb,cur,v) == True{} : Bool}:
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  +hget: {inv_cell_bool(dir,n,ranks,rem,emb,cur,Finite.get(Index.At(n),n,ivs,v)) == True{} : Bool} =
    Equal.trans(Bool,
      inv_cell_bool(dir,n,ranks,rem,emb,cur,Finite.get(Index.At(n),n,ivs,v)),
      Finite.get(Bool,n,inv_vec(dir,n,n,ranks,rem,emb,cur,ivs),v),
      True{},
      Equal.sym(Bool,Finite.get(Bool,n,inv_vec(dir,n,n,ranks,rem,emb,cur,ivs),v),
        inv_cell_bool(dir,n,ranks,rem,emb,cur,Finite.get(Index.At(n),n,ivs,v)),
        get_inv_vec(dir,n,n,ranks,rem,emb,cur,ivs,v)),
      Core.vec_all_at(n,inv_vec(dir,n,n,ranks,rem,emb,cur,ivs),hinv,v))
  Equal.trans(Bool,
    inv_cell_bool(dir,n,ranks,rem,emb,cur,v),
    inv_cell_bool(dir,n,ranks,rem,emb,cur,Finite.get(Index.At(n),n,ivs,v)),
    True{},
    Equal.cong(Index.At(n),Bool,z => inv_cell_bool(dir,n,ranks,rem,emb,cur,z),
      v,Finite.get(Index.At(n),n,ivs,v),
      Equal.sym(Index.At(n),Finite.get(Index.At(n),n,ivs,v),v,Core.get_indices_vec(n,v))),
    hget)

def inv_init(+dir: Bool, +n: Nat, +ranks: Finite.Vec(Nat,n), +cur: Index.At(n)) ->
    {inv_bool(dir,n,ranks,n,Core.indices_vec(n),cur) == True{} : Bool}:
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  Core.vec_certify_all(n,inv_vec(dir,n,n,ranks,n,ivs,cur,ivs),i => hbad => (
    +v: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
    +hfalse: {inv_cell_bool(dir,n,ranks,n,ivs,cur,v) == False{} : Bool} =
      Equal.trans(Bool,inv_cell_bool(dir,n,ranks,n,ivs,cur,v),
        Finite.get(Bool,n,inv_vec(dir,n,n,ranks,n,ivs,cur,ivs),i),False{},
        Equal.sym(Bool,Finite.get(Bool,n,inv_vec(dir,n,n,ranks,n,ivs,cur,ivs),i),
          inv_cell_bool(dir,n,ranks,n,ivs,cur,v),
          get_inv_vec(dir,n,n,ranks,n,ivs,cur,ivs,i)),
        hbad)
    +hin: {in_emb_bool(n,n,ivs,v) == True{} : Bool} =
      in_emb_complete(n,n,ivs,v,v,Core.get_indices_vec(n,v))
    Logic.false_true(Equal.trans(Bool,False{},inv_cell_bool(dir,n,ranks,n,ivs,cur,v),True{},
      Equal.sym(Bool,inv_cell_bool(dir,n,ranks,n,ivs,cur,v),False{},hfalse),
      Core.or_left_true(in_emb_bool(n,n,ivs,v),
        rank_cmp_dir(dir,Finite.get(Nat,n,ranks,cur),Finite.get(Nat,n,ranks,v)),hin)))
  ))

def irrefl_rank_dir(+dir: Bool, +r: Nat, h: {rank_cmp_dir(dir,r,r) == True{} : Bool}) -> Empty:
  match dir:
    case False{}: FamRank.strict_irrefl(r,DecideWF.le_of_bool(1n+r,r,h))
    case True{}: FamRank.strict_irrefl(r,DecideWF.le_of_bool(1n+r,r,h))

def inv_find_cur_step(+dir: Bool, +n: Nat, +ranks: Finite.Vec(Nat,n),
    +rem: Nat, +emb: Finite.Vec(Index.At(n),rem), +cur: Index.At(n),
    +flag: Bool, hflag: {in_emb_bool(rem,n,emb,cur) == flag : Bool},
    hcell: {inv_cell_bool(dir,n,ranks,rem,emb,cur,cur) == True{} : Bool}) ->
    (&piv: Index.At(rem) -> {Finite.get(Index.At(n),rem,emb,piv) == cur : Index.At(n)}):
  match flag:
    case True{}: in_emb_witness(rem,n,emb,cur,hflag)
    case False{}:
      +hcmp: {rank_cmp_dir(dir,Finite.get(Nat,n,ranks,cur),Finite.get(Nat,n,ranks,cur)) == True{} : Bool} =
        Equal.trans(Bool,
          rank_cmp_dir(dir,Finite.get(Nat,n,ranks,cur),Finite.get(Nat,n,ranks,cur)),
          Bool.or(in_emb_bool(rem,n,emb,cur),rank_cmp_dir(dir,Finite.get(Nat,n,ranks,cur),Finite.get(Nat,n,ranks,cur))),
          True{},
          Equal.cong(Bool,Bool,b => Bool.or(b,rank_cmp_dir(dir,Finite.get(Nat,n,ranks,cur),Finite.get(Nat,n,ranks,cur))),
            False{},in_emb_bool(rem,n,emb,cur),Equal.sym(Bool,in_emb_bool(rem,n,emb,cur),False{},hflag)),
          hcell)
      Index.absurd(&piv: Index.At(rem) -> {Finite.get(Index.At(n),rem,emb,piv) == cur : Index.At(n)},
        irrefl_rank_dir(dir,Finite.get(Nat,n,ranks,cur),hcmp))

def inv_find_cur(+dir: Bool, +n: Nat, +ranks: Finite.Vec(Nat,n),
    +rem: Nat, +emb: Finite.Vec(Index.At(n),rem), +cur: Index.At(n),
    +hinv: {inv_bool(dir,n,ranks,rem,emb,cur) == True{} : Bool}) ->
    (&piv: Index.At(rem) -> {Finite.get(Index.At(n),rem,emb,piv) == cur : Index.At(n)}):
  inv_find_cur_step(dir,n,ranks,rem,emb,cur,in_emb_bool(rem,n,emb,cur),{==},
    inv_at(dir,n,ranks,rem,emb,cur,hinv,cur))

def rank_step_trans(+dir: Bool, +rcur: Nat, +rnxt: Nat, +rv: Nat,
    hstep: {rank_cmp_dir(dir,rnxt,rcur) == True{} : Bool},
    hold: {rank_cmp_dir(dir,rcur,rv) == True{} : Bool}) ->
    {rank_cmp_dir(dir,rnxt,rv) == True{} : Bool}:
  match dir:
    case False{}:
      Core.le_to_bool(1n+rnxt,rv,
        Core.le_trans(1n+rnxt,1n+rcur,rv,
          Core.le_step_right(1n+rnxt,rcur,DecideWF.le_of_bool(1n+rnxt,rcur,hstep)),
          DecideWF.le_of_bool(1n+rcur,rv,hold)))
    case True{}:
      Core.le_to_bool(1n+rv,rnxt,
        Core.le_trans(1n+rv,1n+rcur,rnxt,
          Core.le_step_right(1n+rv,rcur,DecideWF.le_of_bool(1n+rv,rcur,hold)),
          DecideWF.le_of_bool(1n+rcur,rnxt,hstep)))

def inv_step_cell_skip(+dir: Bool, +p: Nat, +n: Nat, +ranks: Finite.Vec(Nat,n),
    +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +nxt: Index.At(n), +v: Index.At(n),
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hstep: {rank_cmp_dir(dir,Finite.get(Nat,n,ranks,nxt),Finite.get(Nat,n,ranks,cur)) == True{} : Bool},
    sp_in: Either<&2,&2,{Finite.get(Index.At(n),1n+p,emb,piv) == v : Index.At(n)},
      {in_emb_bool(p,n,skip_subvec(p,n,emb,piv),v) == True{} : Bool}>) ->
    {inv_cell_bool(dir,n,ranks,p,skip_subvec(p,n,emb,piv),nxt,v) == True{} : Bool}:
  match sp_in:
    case Inr{hin_skip}:
      Core.or_left_true(in_emb_bool(p,n,skip_subvec(p,n,emb,piv),v),
        rank_cmp_dir(dir,Finite.get(Nat,n,ranks,nxt),Finite.get(Nat,n,ranks,v)),hin_skip)
    case Inl{hpiv_v}:
      +hcur_v: {cur == v : Index.At(n)} =
        Equal.trans(Index.At(n),cur,Finite.get(Index.At(n),1n+p,emb,piv),v,
          Equal.sym(Index.At(n),Finite.get(Index.At(n),1n+p,emb,piv),cur,hpiv),hpiv_v)
      Core.or_right_true(in_emb_bool(p,n,skip_subvec(p,n,emb,piv),v),
        rank_cmp_dir(dir,Finite.get(Nat,n,ranks,nxt),Finite.get(Nat,n,ranks,v)),
        Equal.trans(Bool,
          rank_cmp_dir(dir,Finite.get(Nat,n,ranks,nxt),Finite.get(Nat,n,ranks,v)),
          rank_cmp_dir(dir,Finite.get(Nat,n,ranks,nxt),Finite.get(Nat,n,ranks,cur)),
          True{},
          Equal.cong(Index.At(n),Bool,z => rank_cmp_dir(dir,Finite.get(Nat,n,ranks,nxt),Finite.get(Nat,n,ranks,z)),
            v,cur,Equal.sym(Index.At(n),cur,v,hcur_v)),
          hstep))

def inv_step_cell_or(+dir: Bool, +p: Nat, +n: Nat, +ranks: Finite.Vec(Nat,n),
    +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +nxt: Index.At(n), +v: Index.At(n),
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hstep: {rank_cmp_dir(dir,Finite.get(Nat,n,ranks,nxt),Finite.get(Nat,n,ranks,cur)) == True{} : Bool},
    sp_or: Either<&2,&2,{in_emb_bool(1n+p,n,emb,v) == True{} : Bool},
      {rank_cmp_dir(dir,Finite.get(Nat,n,ranks,cur),Finite.get(Nat,n,ranks,v)) == True{} : Bool}>) ->
    {inv_cell_bool(dir,n,ranks,p,skip_subvec(p,n,emb,piv),nxt,v) == True{} : Bool}:
  match sp_or:
    case Inl{hin}:
      inv_step_cell_skip(dir,p,n,ranks,emb,piv,cur,nxt,v,hpiv,hstep,in_skip_or_eq(p,n,emb,piv,v,hin))
    case Inr{hold}:
      Core.or_right_true(in_emb_bool(p,n,skip_subvec(p,n,emb,piv),v),
        rank_cmp_dir(dir,Finite.get(Nat,n,ranks,nxt),Finite.get(Nat,n,ranks,v)),
        rank_step_trans(dir,Finite.get(Nat,n,ranks,cur),Finite.get(Nat,n,ranks,nxt),Finite.get(Nat,n,ranks,v),hstep,hold))

def inv_step(+dir: Bool, +p: Nat, +n: Nat, +ranks: Finite.Vec(Nat,n),
    +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +nxt: Index.At(n),
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hinv: {inv_bool(dir,n,ranks,1n+p,emb,cur) == True{} : Bool},
    +hstep: {rank_cmp_dir(dir,Finite.get(Nat,n,ranks,nxt),Finite.get(Nat,n,ranks,cur)) == True{} : Bool}) ->
    {inv_bool(dir,n,ranks,p,skip_subvec(p,n,emb,piv),nxt) == True{} : Bool}:
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  +emb2: Finite.Vec(Index.At(n),p) = skip_subvec(p,n,emb,piv)
  Core.vec_certify_all(n,inv_vec(dir,n,n,ranks,p,emb2,nxt,ivs),i => hbad => (
    +v: Index.At(n) = Finite.get(Index.At(n),n,ivs,i)
    +hfalse: {inv_cell_bool(dir,n,ranks,p,emb2,nxt,v) == False{} : Bool} =
      Equal.trans(Bool,inv_cell_bool(dir,n,ranks,p,emb2,nxt,v),
        Finite.get(Bool,n,inv_vec(dir,n,n,ranks,p,emb2,nxt,ivs),i),False{},
        Equal.sym(Bool,Finite.get(Bool,n,inv_vec(dir,n,n,ranks,p,emb2,nxt,ivs),i),
          inv_cell_bool(dir,n,ranks,p,emb2,nxt,v),
          get_inv_vec(dir,n,n,ranks,p,emb2,nxt,ivs,i)),
        hbad)
    +htrue: {inv_cell_bool(dir,n,ranks,p,emb2,nxt,v) == True{} : Bool} =
      inv_step_cell_or(dir,p,n,ranks,emb,piv,cur,nxt,v,hpiv,hstep,
        Core.or_split(in_emb_bool(1n+p,n,emb,v),
          rank_cmp_dir(dir,Finite.get(Nat,n,ranks,cur),Finite.get(Nat,n,ranks,v)),
          inv_at(dir,n,ranks,1n+p,emb,cur,hinv,v)))
    Logic.false_true(Equal.trans(Bool,False{},inv_cell_bool(dir,n,ranks,p,emb2,nxt,v),True{},
      Equal.sym(Bool,inv_cell_bool(dir,n,ranks,p,emb2,nxt,v),False{},hfalse),htrue))
  ))

# Transitive inheritance along Ancestor using AllIndex(n, InheritsAt) (zero duplication).
def iterate_fixed(+n: Nat, +m: Core.Core<n>, +steps: Nat, +d: Index.At(n),
    +hnone: {Core.row_super(n,m,d) == None{} : Maybe<&2,Index.At(n)>}) ->
    {Core.iterate_next(n,m,steps,d) == d : Index.At(n)}:
  match steps:
    case 0n: {==}
    case 1n+k:
      +hnext: {Core.next(n,m,d) == d : Index.At(n)} =
        Equal.cong(Maybe<&2,Index.At(n)>,Index.At(n),o => FamilyRef.get(Index.At(n),o,d),
          Core.row_super(n,m,d),None{},hnone)
      Equal.trans(Index.At(n),Core.iterate_next(n,m,k,Core.next(n,m,d)),Core.iterate_next(n,m,k,d),d,
        Equal.cong(Index.At(n),Index.At(n),z => Core.iterate_next(n,m,k,z),Core.next(n,m,d),d,hnext),
        iterate_fixed(n,m,k,d,hnone))

def cast_in_head_decl(+n: Nat, -U: Data, +s: Configuration<n,U>,
    -c1: Index.At(n), -c2: Index.At(n), -x: U,
    eq: {c1 == c2 : Index.At(n)}, h: InHead(n,U,s,c1,x)) -> InHead(n,U,s,c2,x):
  %eq : InHead(n,U,s,_,x)
  h

def inherits_walk_sup(+p: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +d: Index.At(n), +x: U, +ks: Nat,
    +sup: Maybe<&2,Index.At(n)>, +hsup: {Core.row_super(n,m,cur) == sup : Maybe<&2,Index.At(n)>},
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hinv: {inv_bool(False{},n,Core.wf_super_ranks(n,m,wf),1n+p,emb,cur) == True{} : Bool},
    +hit: {Core.iterate_next(n,m,1n+ks,cur) == d : Index.At(n)},
    +hx: InHead(n,U,s,cur,x),
    inh_piv: InheritsAt(n,U,m,s,Finite.get(Index.At(n),1n+p,emb,piv)),
    inh_rest: Core.AllIndex(p,j => InheritsAt(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))),
    rec: @+nxt: Index.At(n) ->
      {inv_bool(False{},n,Core.wf_super_ranks(n,m,wf),p,skip_subvec(p,n,emb,piv),nxt) == True{} : Bool} ->
      {Core.iterate_next(n,m,ks,nxt) == d : Index.At(n)} ->
      InHead(n,U,s,nxt,x) ->
      Core.AllIndex(p,j => InheritsAt(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))) ->
      InHead(n,U,s,d,x)) ->
    InHead(n,U,s,d,x):
  match sup:
    case None{}:
      +hcur_d: {cur == d : Index.At(n)} =
        Equal.trans(Index.At(n),cur,Core.iterate_next(n,m,1n+ks,cur),d,
          Equal.sym(Index.At(n),Core.iterate_next(n,m,1n+ks,cur),cur,iterate_fixed(n,m,1n+ks,cur,hsup)),
          hit)
      cast_in_head_decl(n,U,s,cur,d,x,hcur_d,hx)
    case Some{+nxt}:
      inh_cur: InheritsAt(n,U,m,s,cur) =
        (%hpiv : InheritsAt(n,U,m,s,_)
         inh_piv)
      +hnext_eq: {Core.next(n,m,cur) == nxt : Index.At(n)} =
        Equal.cong(Maybe<&2,Index.At(n)>,Index.At(n),o => FamilyRef.get(Index.At(n),o,cur),
          Core.row_super(n,m,cur),Some{nxt},hsup)
      +hit_nxt: {Core.iterate_next(n,m,ks,nxt) == d : Index.At(n)} =
        Equal.trans(Index.At(n),Core.iterate_next(n,m,ks,nxt),Core.iterate_next(n,m,ks,Core.next(n,m,cur)),d,
          Equal.cong(Index.At(n),Index.At(n),z => Core.iterate_next(n,m,ks,z),
            nxt,Core.next(n,m,cur),Equal.sym(Index.At(n),Core.next(n,m,cur),nxt,hnext_eq)),
          hit)
      +hstep_sr: {DecideWF.is_le_nat(1n+Finite.get(Nat,n,Core.wf_super_ranks(n,m,wf),nxt),
        Finite.get(Nat,n,Core.wf_super_ranks(n,m,wf),cur)) == True{} : Bool} =
        Core.le_to_bool(1n+Finite.get(Nat,n,Core.wf_super_ranks(n,m,wf),nxt),
          Finite.get(Nat,n,Core.wf_super_ranks(n,m,wf),cur),
          Core.wf_super_strict(n,m,wf,cur,nxt,hsup))
      rec(nxt,
        inv_step(False{},p,n,Core.wf_super_ranks(n,m,wf),emb,piv,cur,nxt,hpiv,hinv,hstep_sr),
        hit_nxt,
        inh_cur(nxt,hsup,x,hx),
        inh_rest)

def inherits_walk_split(+p: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +d: Index.At(n), +x: U, +ks: Nat,
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hinv: {inv_bool(False{},n,Core.wf_super_ranks(n,m,wf),1n+p,emb,cur) == True{} : Bool},
    +hit: {Core.iterate_next(n,m,1n+ks,cur) == d : Index.At(n)},
    +hx: InHead(n,U,s,cur,x),
    sp: InheritsAt(n,U,m,s,Finite.get(Index.At(n),1n+p,emb,piv)) &
      Core.AllIndex(p,j => InheritsAt(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))),
    rec: @+nxt: Index.At(n) ->
      {inv_bool(False{},n,Core.wf_super_ranks(n,m,wf),p,skip_subvec(p,n,emb,piv),nxt) == True{} : Bool} ->
      {Core.iterate_next(n,m,ks,nxt) == d : Index.At(n)} ->
      InHead(n,U,s,nxt,x) ->
      Core.AllIndex(p,j => InheritsAt(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))) ->
      InHead(n,U,s,d,x)) ->
    InHead(n,U,s,d,x):
  match sp:
    case (inh_piv,inh_rest):
      inherits_walk_sup(p,n,U,m,wf,s,emb,piv,cur,d,x,ks,
        Core.row_super(n,m,cur),{==},hpiv,hinv,hit,hx,inh_piv,inh_rest,rec)

def inherits_walk_piv(+p: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p),
    +cur: Index.At(n), +d: Index.At(n), +x: U, +ks: Nat,
    +hinv: {inv_bool(False{},n,Core.wf_super_ranks(n,m,wf),1n+p,emb,cur) == True{} : Bool},
    +hit: {Core.iterate_next(n,m,1n+ks,cur) == d : Index.At(n)},
    +hx: InHead(n,U,s,cur,x),
    tab: Core.AllIndex(1n+p,j => InheritsAt(n,U,m,s,Finite.get(Index.At(n),1n+p,emb,j))),
    found: &piv: Index.At(1n+p) -> {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    rec: @+piv: Index.At(1n+p) -> @+nxt: Index.At(n) ->
      {inv_bool(False{},n,Core.wf_super_ranks(n,m,wf),p,skip_subvec(p,n,emb,piv),nxt) == True{} : Bool} ->
      {Core.iterate_next(n,m,ks,nxt) == d : Index.At(n)} ->
      InHead(n,U,s,nxt,x) ->
      Core.AllIndex(p,j => InheritsAt(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))) ->
      InHead(n,U,s,d,x)) ->
    InHead(n,U,s,d,x):
  match found:
    case (+piv,hpiv):
      inherits_walk_split(p,n,U,m,wf,s,emb,piv,cur,d,x,ks,hpiv,hinv,hit,hx,
        split_emb_all(p,n,v => InheritsAt(n,U,m,s,v),emb,piv,tab),
        nxt => hinv2 => hit2 => hx2 => rest2 => rec(piv,nxt,hinv2,hit2,hx2,rest2))

def inherits_empty_cur(+n: Nat, -U: Data, +s: Configuration<n,U>, +cur: Index.At(n), +d: Index.At(n), +x: U,
    found: &piv: Index.At(0n) -> {Finite.get(Index.At(n),0n,Unit{},piv) == cur : Index.At(n)}) ->
    InHead(n,U,s,d,x):
  match found:
    case (bad,hbad): Index.absurd(InHead(n,U,s,d,x),bad)

def unit_vec_eq(-A: Data, v: Finite.Vec(A,0n)) -> {Unit{} == v : Finite.Vec(A,0n)}:
  match v:
    case Unit{}: {==}

def inherits_walk_rem(+rem: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, +emb: Finite.Vec(Index.At(n),rem),
    +steps: Nat, +cur: Index.At(n), +d: Index.At(n), +x: U,
    +hinv: {inv_bool(False{},n,Core.wf_super_ranks(n,m,wf),rem,emb,cur) == True{} : Bool},
    +hit: {Core.iterate_next(n,m,steps,cur) == d : Index.At(n)},
    +hx: InHead(n,U,s,cur,x),
    tab: Core.AllIndex(rem,j => InheritsAt(n,U,m,s,Finite.get(Index.At(n),rem,emb,j)))) ->
    InHead(n,U,s,d,x):
  match rem:
    case 0n:
      inherits_empty_cur(n,U,s,cur,d,x,
        inv_find_cur(False{},n,Core.wf_super_ranks(n,m,wf),0n,Unit{},cur,
          (%Equal.sym(Finite.Vec(Index.At(n),0n),Unit{},emb,unit_vec_eq(Index.At(n),emb)) :
            {inv_bool(False{},n,Core.wf_super_ranks(n,m,wf),0n,_,cur) == True{} : Bool}
           hinv)))
    case 1n+p:
      match steps:
        case 0n: cast_in_head_decl(n,U,s,cur,d,x,hit,hx)
        case 1n+ks:
          inherits_walk_piv(p,n,U,m,wf,s,emb,cur,d,x,ks,hinv,hit,hx,tab,
            inv_find_cur(False{},n,Core.wf_super_ranks(n,m,wf),1n+p,emb,cur,hinv),
            piv => nxt => hinv2 => hit2 => hx2 => rest2 =>
              inherits_walk_rem(p,n,U,m,wf,s,skip_subvec(p,n,emb,piv),ks,nxt,d,x,hinv2,hit2,hx2,rest2))

def inherits_ancestor_use(+n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, +c: Index.At(n), +d: Index.At(n), +x: U,
    +hx: InHead(n,U,s,c,x),
    tab: Core.AllIndex(n,v => InheritsAt(n,U,m,s,v)),
    it: &k: Nat -> {Core.iterate_next(n,m,k,c) == d : Index.At(n)}) ->
    InHead(n,U,s,d,x):
  match it:
    case (+k,hk):
      +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
      inherits_walk_rem(n,n,U,m,wf,s,ivs,k,c,d,x,
        inv_init(False{},n,Core.wf_super_ranks(n,m,wf),c),hk,hx,
        transport_indices_vec(n,v => InheritsAt(n,U,m,s,v),tab))

def inherits_ancestor(+n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, +c: Index.At(n), +d: Index.At(n),
    +anc: Core.Ancestor<n,m,c,d>, +x: U, +hx: InHead(n,U,s,c,x),
    tab: Core.AllIndex(n,v => InheritsAt(n,U,m,s,v))) ->
    InHead(n,U,s,d,x):
  inherits_ancestor_use(n,U,m,wf,s,c,d,x,hx,tab,Core.ancestor_to_iterate(n,m,c,d,anc))

# Clafer/Semantics/Reachability.lean: concrete_descendant, concrete_member,
# unused_abstract_empty, concrete_reaches, structural_reaches.
type ReachWalk<-n: Nat, -U: Data, -s: Configuration<n,U>> is Data:
  ReachBase{+node: U}
  ReachSnoc{
    +prev: ReachWalk<n,U,s>,
    +decl: Index.At(n),
    +parent_obj: U,
    +child_obj: U,
    +link_prev: {reach_end(n,U,s,prev) == parent_obj : U},
    +mem: InContains(n,U,s,decl,parent_obj,child_obj)
  }

def reach_start(+n: Nat, -U: Data, -s: Configuration<n,U>, w: ReachWalk<n,U,s>) -> U:
  match w:
    case ReachBase{u}: u
    case ReachSnoc{prev,decl,p,x,lp,mem}: reach_start(n,U,s,prev)

def reach_end(-n: Nat, -U: Data, -s: Configuration<n,U>, w: ReachWalk<n,U,s>) -> U:
  match w:
    case ReachBase{u}: u
    case ReachSnoc{prev,decl,p,x,lp,mem}: x

type Reaches<-n: Nat, -U: Data, -s: Configuration<n,U>, -x: U> is Data:
  Reaches{
    +walk: ReachWalk<n,U,s>,
    +from_root: {reach_start(n,U,s,walk) == config_root(n,U,s) : U},
    +to_target: {reach_end(n,U,s,walk) == x : U}
  }

def reaches_refl(+n: Nat, -U: Data, +s: Configuration<n,U>) -> Reaches<n,U,s,config_root(n,U,s)>:
  Reaches{ReachBase{config_root(n,U,s)},{==},{==}}

def reaches_cast(+n: Nat, -U: Data, -s: Configuration<n,U>, -x: U, -y: U,
    eq: {x == y : U}, r: Reaches<n,U,s,x>) -> Reaches<n,U,s,y>:
  %eq : Reaches<n,U,s,_>
  r

def reaches_snoc(+n: Nat, -U: Data, -s: Configuration<n,U>, +d: Index.At(n), +p: U, +x: U,
    rp: Reaches<n,U,s,p>, mem: InContains(n,U,s,d,p,x)) -> Reaches<n,U,s,x>:
  match rp:
    case Reaches{w,hr,hp}:
      Reaches{ReachSnoc{w,d,p,x,hp,mem},hr,{==}}

def AbstractCoverSlot(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>, +d: Index.At(n)) -> Type:
  {Core.row_abstract(n,m,d) == True{} : Bool} -> AbstractCoverAt(n,U,m,s,d)

def AbstractCoverTable(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  Core.AllIndex(n,d => AbstractCoverSlot(n,U,m,s,d))

def desc_step_sub(+p: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +orig: Index.At(n), +x: U,
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hinv: {inv_bool(True{},n,Core.wf_super_ranks(n,m,wf),1n+p,emb,cur) == True{} : Bool},
    +hanc: Core.Ancestor<n,m,cur,orig>,
    wit: &sub: Index.At(n) -> ({Core.row_super(n,m,sub) == Some{cur} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,sub,x)),
    cov_rest: Core.AllIndex(p,j => AbstractCoverSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))),
    rec: @+sub: Index.At(n) ->
      {inv_bool(True{},n,Core.wf_super_ranks(n,m,wf),p,skip_subvec(p,n,emb,piv),sub) == True{} : Bool} ->
      InHead(n,U,s,sub,x) ->
      Core.Ancestor<n,m,sub,orig> ->
      Core.AllIndex(p,j => AbstractCoverSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))) ->
      (&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,orig>)))) ->
    (&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,orig>))):
  match wit:
    case (+sub,(+hsup,hsub_x)):
      +hstep_sr: {DecideWF.is_le_nat(1n+Finite.get(Nat,n,Core.wf_super_ranks(n,m,wf),cur),
        Finite.get(Nat,n,Core.wf_super_ranks(n,m,wf),sub)) == True{} : Bool} =
        Core.le_to_bool(1n+Finite.get(Nat,n,Core.wf_super_ranks(n,m,wf),cur),
          Finite.get(Nat,n,Core.wf_super_ranks(n,m,wf),sub),
          Core.wf_super_strict(n,m,wf,sub,cur,hsup))
      rec(sub,
        inv_step(True{},p,n,Core.wf_super_ranks(n,m,wf),emb,piv,cur,sub,hpiv,hinv,hstep_sr),
        hsub_x,
        Core.ancestor_step(n,m,sub,cur,orig,hsup,hanc),
        cov_rest)

def desc_step_split(+p: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +orig: Index.At(n), +x: U,
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +habs: {Core.row_abstract(n,m,cur) == True{} : Bool},
    +hinv: {inv_bool(True{},n,Core.wf_super_ranks(n,m,wf),1n+p,emb,cur) == True{} : Bool},
    +hx: InHead(n,U,s,cur,x),
    +hanc: Core.Ancestor<n,m,cur,orig>,
    sp: AbstractCoverSlot(n,U,m,s,Finite.get(Index.At(n),1n+p,emb,piv)) &
      Core.AllIndex(p,j => AbstractCoverSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))),
    rec: @+sub: Index.At(n) ->
      {inv_bool(True{},n,Core.wf_super_ranks(n,m,wf),p,skip_subvec(p,n,emb,piv),sub) == True{} : Bool} ->
      InHead(n,U,s,sub,x) ->
      Core.Ancestor<n,m,sub,orig> ->
      Core.AllIndex(p,j => AbstractCoverSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))) ->
      (&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,orig>)))) ->
    (&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,orig>))):
  match sp:
    case (cov_piv,cov_rest):
      cov_cur: AbstractCoverSlot(n,U,m,s,cur) =
        (%hpiv : AbstractCoverSlot(n,U,m,s,_)
         cov_piv)
      desc_step_sub(p,n,U,m,wf,s,emb,piv,cur,orig,x,hpiv,hinv,hanc,cov_cur(habs,x,hx),cov_rest,rec)

def desc_step_piv(+p: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p),
    +cur: Index.At(n), +orig: Index.At(n), +x: U,
    +habs: {Core.row_abstract(n,m,cur) == True{} : Bool},
    +hinv: {inv_bool(True{},n,Core.wf_super_ranks(n,m,wf),1n+p,emb,cur) == True{} : Bool},
    +hx: InHead(n,U,s,cur,x),
    +hanc: Core.Ancestor<n,m,cur,orig>,
    tab: Core.AllIndex(1n+p,j => AbstractCoverSlot(n,U,m,s,Finite.get(Index.At(n),1n+p,emb,j))),
    found: &piv: Index.At(1n+p) -> {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    rec: @+piv: Index.At(1n+p) -> @+sub: Index.At(n) ->
      {inv_bool(True{},n,Core.wf_super_ranks(n,m,wf),p,skip_subvec(p,n,emb,piv),sub) == True{} : Bool} ->
      InHead(n,U,s,sub,x) ->
      Core.Ancestor<n,m,sub,orig> ->
      Core.AllIndex(p,j => AbstractCoverSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))) ->
      (&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,orig>)))) ->
    (&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,orig>))):
  match found:
    case (+piv,hpiv):
      desc_step_split(p,n,U,m,wf,s,emb,piv,cur,orig,x,hpiv,habs,hinv,hx,hanc,
        split_emb_all(p,n,v => AbstractCoverSlot(n,U,m,s,v),emb,piv,tab),
        sub => hinv2 => hx2 => hanc2 => rest2 => rec(piv,sub,hinv2,hx2,hanc2,rest2))

def desc_step_abs(+p: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, +emb: Finite.Vec(Index.At(n),1n+p),
    +cur: Index.At(n), +orig: Index.At(n), +x: U,
    +abs_flag: Bool, habs: {Core.row_abstract(n,m,cur) == abs_flag : Bool},
    +hinv: {inv_bool(True{},n,Core.wf_super_ranks(n,m,wf),1n+p,emb,cur) == True{} : Bool},
    +hx: InHead(n,U,s,cur,x),
    +hanc: Core.Ancestor<n,m,cur,orig>,
    tab: Core.AllIndex(1n+p,j => AbstractCoverSlot(n,U,m,s,Finite.get(Index.At(n),1n+p,emb,j))),
    rec: @+piv: Index.At(1n+p) -> @+sub: Index.At(n) ->
      {inv_bool(True{},n,Core.wf_super_ranks(n,m,wf),p,skip_subvec(p,n,emb,piv),sub) == True{} : Bool} ->
      InHead(n,U,s,sub,x) ->
      Core.Ancestor<n,m,sub,orig> ->
      Core.AllIndex(p,j => AbstractCoverSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))) ->
      (&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,orig>)))) ->
    (&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,orig>))):
  match abs_flag:
    case False{}: (cur,(hx,(habs,hanc)))
    case True{}:
      desc_step_piv(p,n,U,m,wf,s,emb,cur,orig,x,habs,hinv,hx,hanc,tab,
        inv_find_cur(True{},n,Core.wf_super_ranks(n,m,wf),1n+p,emb,cur,hinv),rec)

def desc_empty_absurd(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +orig: Index.At(n), +x: U,
    found: &piv: Index.At(0n) -> {Finite.get(Index.At(n),0n,Unit{},piv) == orig : Index.At(n)}) ->
    (&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,orig>))):
  match found:
    case (bad,hbad):
      Index.absurd(&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,orig>)),bad)

def desc_empty_cur(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +cur: Index.At(n), +orig: Index.At(n), +x: U,
    found: &piv: Index.At(0n) -> {Finite.get(Index.At(n),0n,Unit{},piv) == cur : Index.At(n)}) ->
    (&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,orig>))):
  match found:
    case (bad,hbad):
      Index.absurd(&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,orig>)),bad)

def concrete_descendant_rem(+rem: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, +emb: Finite.Vec(Index.At(n),rem),
    +cur: Index.At(n), +orig: Index.At(n), +x: U,
    +hinv: {inv_bool(True{},n,Core.wf_super_ranks(n,m,wf),rem,emb,cur) == True{} : Bool},
    +hx: InHead(n,U,s,cur,x),
    +hanc: Core.Ancestor<n,m,cur,orig>,
    tab: Core.AllIndex(rem,j => AbstractCoverSlot(n,U,m,s,Finite.get(Index.At(n),rem,emb,j)))) ->
    (&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,orig>))):
  match rem:
    case 0n:
      desc_empty_cur(n,U,m,s,cur,orig,x,
        inv_find_cur(True{},n,Core.wf_super_ranks(n,m,wf),0n,Unit{},cur,
          (%Equal.sym(Finite.Vec(Index.At(n),0n),Unit{},emb,unit_vec_eq(Index.At(n),emb)) :
            {inv_bool(True{},n,Core.wf_super_ranks(n,m,wf),0n,_,cur) == True{} : Bool}
           hinv)))
    case 1n+p:
      desc_step_abs(p,n,U,m,wf,s,emb,cur,orig,x,Core.row_abstract(n,m,cur),{==},hinv,hx,hanc,tab,
        piv => sub => hinv2 => hx2 => hanc2 => rest2 =>
          concrete_descendant_rem(p,n,U,m,wf,s,skip_subvec(p,n,emb,piv),sub,orig,x,hinv2,hx2,hanc2,rest2))

def concrete_descendant(+n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, cov_tab: AbstractCoverTable(n,U,m,s),
    +d: Index.At(n), +x: U, +hx: InHead(n,U,s,d,x)) ->
    (&c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,d>))):
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  concrete_descendant_rem(n,n,U,m,wf,s,ivs,d,d,x,
    inv_init(True{},n,Core.wf_super_ranks(n,m,wf),d),hx,Core.ancestor_refl(n,m,d),
    transport_indices_vec(n,v => AbstractCoverSlot(n,U,m,s,v),cov_tab))

def concrete_member_use(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +d: Index.At(n), +x: U,
    res: &c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,d>))) ->
    (&c: Index.At(n) -> (InHead(n,U,s,c,x) & {Core.row_abstract(n,m,c) == False{} : Bool})):
  match res:
    case (c,(hcx,(hconc,hanc))): (c,(hcx,hconc))

def concrete_member(+n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, cov_tab: AbstractCoverTable(n,U,m,s),
    +d: Index.At(n), +x: U, +hx: InHead(n,U,s,d,x)) ->
    (&c: Index.At(n) -> (InHead(n,U,s,c,x) & {Core.row_abstract(n,m,c) == False{} : Bool})):
  concrete_member_use(n,U,m,s,d,x,concrete_descendant(n,U,m,wf,s,cov_tab,d,x,hx))

def anc_eq_or_super_plus_walk(+n: Nat, +m: Core.Core<n>, +w: Core.SuperWalk<n>, +d: Index.At(n),
    +hend: {Core.walk_end(n,w) == d : Index.At(n)},
    +hv: {Core.walk_valid_bool(n,m,w) == True{} : Bool}) ->
    Either<&2,&2,{Core.walk_start(n,w) == d : Index.At(n)},Core.SuperPlus<n,m,Core.walk_start(n,w),d>>:
  match w:
    case Core.WalkEnd{node}: Inl{hend}
    case Core.WalkStep{+node,+rest}:
      +hedge: {Core.row_super(n,m,node) == Some{Core.walk_start(n,rest)} : Maybe<&2,Index.At(n)>} =
        Core.opt_idx_eq_sound(n,Core.row_super(n,m,node),Some{Core.walk_start(n,rest)},
          Lookup.and_left(Core.opt_idx_eq(n,Core.row_super(n,m,node),Some{Core.walk_start(n,rest)}),
            Core.walk_valid_bool(n,m,rest),hv))
      +hvr: {Core.walk_valid_bool(n,m,rest) == True{} : Bool} =
        Lookup.and_right(Core.opt_idx_eq(n,Core.row_super(n,m,node),Some{Core.walk_start(n,rest)}),
          Core.walk_valid_bool(n,m,rest),hv)
      Inr{Core.SuperPlus{Core.walk_start(n,rest),hedge,Core.Ancestor{rest,{==},hend,hvr}}}

def anc_eq_or_super_plus(+n: Nat, +m: Core.Core<n>, +c: Index.At(n), +d: Index.At(n),
    anc: Core.Ancestor<n,m,c,d>) ->
    Either<&2,&2,{c == d : Index.At(n)},Core.SuperPlus<n,m,c,d>>:
  match anc:
    case Core.Ancestor{+w,+hs,he,hv}:
      (%hs : Either<&2,&2,{_ == d : Index.At(n)},Core.SuperPlus<n,m,_,d>>
       anc_eq_or_super_plus_walk(n,m,w,d,he,hv))

def unused_abstract_step(+n: Nat, +m: Core.Core<n>, +c: Index.At(n), +d: Index.At(n),
    +hd_abs: {Core.row_abstract(n,m,d) == True{} : Bool},
    +hc_conc: {Core.row_abstract(n,m,c) == False{} : Bool},
    sp: Either<&2,&2,{c == d : Index.At(n)},Core.SuperPlus<n,m,c,d>>,
    unused: @+c2: Index.At(n) -> {Core.row_abstract(n,m,c2) == False{} : Bool} -> Core.SuperPlus<n,m,c2,d> -> Empty) ->
    Empty:
  match sp:
    case Inl{hcd}:
      Logic.false_true(Equal.trans(Bool,False{},Core.row_abstract(n,m,d),True{},
        Equal.trans(Bool,False{},Core.row_abstract(n,m,c),Core.row_abstract(n,m,d),
          Equal.sym(Bool,Core.row_abstract(n,m,c),False{},hc_conc),
          Equal.cong(Index.At(n),Bool,z => Core.row_abstract(n,m,z),c,d,hcd)),
        hd_abs))
    case Inr{hsp}: unused(c,hc_conc,hsp)

def unused_abstract_use(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +d: Index.At(n), +x: U, +hd_abs: {Core.row_abstract(n,m,d) == True{} : Bool},
    res: &c: Index.At(n) -> (InHead(n,U,s,c,x) & ({Core.row_abstract(n,m,c) == False{} : Bool} & Core.Ancestor<n,m,c,d>)),
    unused: @+c: Index.At(n) -> {Core.row_abstract(n,m,c) == False{} : Bool} -> Core.SuperPlus<n,m,c,d> -> Empty) ->
    Empty:
  match res:
    case (+c,(hcx,(hc_conc,hanc))):
      unused_abstract_step(n,m,c,d,hd_abs,hc_conc,anc_eq_or_super_plus(n,m,c,d,hanc),unused)

def unused_abstract_empty(+n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +s: Configuration<n,U>, cov_tab: AbstractCoverTable(n,U,m,s),
    +d: Index.At(n), +hd_abs: {Core.row_abstract(n,m,d) == True{} : Bool},
    unused: @+c: Index.At(n) -> {Core.row_abstract(n,m,c) == False{} : Bool} -> Core.SuperPlus<n,m,c,d> -> Empty,
    +x: U, +hx: InHead(n,U,s,d,x)) -> Empty:
  unused_abstract_use(n,U,m,s,d,x,hd_abs,concrete_descendant(n,U,m,wf,s,cov_tab,d,x,hx),unused)

# concrete_reaches and structural_reaches via ascending parent-rank AllIndex walk.
def ParentStepSlot(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>, +d: Index.At(n)) -> Type:
  @+p: Index.At(n) -> {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>} ->
    @+x: U -> InHead(n,U,s,d,x) ->
    (&y: U -> (InContains(n,U,s,d,y,x) & InHead(n,U,s,p,y)))

def ParentStepTable(+n: Nat, -U: Data, +m: Core.Core<n>, +s: Configuration<n,U>) -> Type:
  Core.AllIndex(n,d => ParentStepSlot(n,U,m,s,d))

def parent_not_abstract_step(+n: Nat, +m: Core.Core<n>, +sup: Core.Supported<n,m>,
    +d: Index.At(n), +p: Index.At(n),
    +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    +pabs: Bool, hpabs: {Core.row_abstract(n,m,p) == pabs : Bool}) ->
    {Core.row_abstract(n,m,p) == False{} : Bool}:
  match pabs:
    case False{}: hpabs
    case True{}:
      Index.absurd({Core.row_abstract(n,m,p) == False{} : Bool},
        Core.supported_abstract_no_child(n,m,sup,p,hpabs,d,hp))

def parentless_concrete_absurd(+n: Nat, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +cur: Index.At(n),
    +hp_none: {Core.row_parent(n,m,cur) == None{} : Maybe<&2,Index.At(n)>},
    +heqr_f: {Core.idx_eq(n,cur,Core.core_root(n,m)) == False{} : Bool},
    +hconc: {Core.row_abstract(n,m,cur) == False{} : Bool}) -> Empty:
  Core.with_fam_wf(Index.At(n),Core.core_family(n,m),Empty,Core.wf_to_family_wf(n,m,wf),
    ro => rs => ps => up => pa => na => ik => ip => pr => sr => vb => (
      +habs: {Core.row_abstract(n,m,cur) == True{} : Bool} =
        pa(cur,hp_none,hcr => Logic.false_true(Equal.trans(Bool,False{},Core.idx_eq(n,cur,Core.core_root(n,m)),True{},
          Equal.sym(Bool,Core.idx_eq(n,cur,Core.core_root(n,m)),False{},heqr_f),
          Core.idx_eq_complete(n,cur,Core.core_root(n,m),hcr))))
      Logic.false_true(Equal.trans(Bool,False{},Core.row_abstract(n,m,cur),True{},
        Equal.sym(Bool,Core.row_abstract(n,m,cur),False{},hconc),habs))
    ))

def creach_step_y_go(+p: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +sup: Core.Supported<n,m>, +s: Configuration<n,U>,
    +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +par_d: Index.At(n), +x: U,
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hp: {Core.row_parent(n,m,cur) == Some{par_d} : Maybe<&2,Index.At(n)>},
    +hinv: {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),1n+p,emb,cur) == True{} : Bool},
    +y: U,
    hcont: InContains(n,U,s,cur,y,x),
    hy_head: InHead(n,U,s,par_d,y),
    ptab_rest: Core.AllIndex(p,j => ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))),
    rec: @+y2: U ->
      {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),p,skip_subvec(p,n,emb,piv),par_d) == True{} : Bool} ->
      InHead(n,U,s,par_d,y2) ->
      {Core.row_abstract(n,m,par_d) == False{} : Bool} ->
      Core.AllIndex(p,j => ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))) ->
      Reaches<n,U,s,y2>) ->
    Reaches<n,U,s,x>:
  +hstep_pr: {DecideWF.is_le_nat(1n+Finite.get(Nat,n,Core.wf_parent_ranks(n,m,wf),par_d),
    Finite.get(Nat,n,Core.wf_parent_ranks(n,m,wf),cur)) == True{} : Bool} =
    Core.le_to_bool(1n+Finite.get(Nat,n,Core.wf_parent_ranks(n,m,wf),par_d),
      Finite.get(Nat,n,Core.wf_parent_ranks(n,m,wf),cur),
      Core.wf_parent_strict(n,m,wf,cur,par_d,hp))
  +hpar_conc: {Core.row_abstract(n,m,par_d) == False{} : Bool} =
    parent_not_abstract_step(n,m,sup,cur,par_d,hp,Core.row_abstract(n,m,par_d),{==})
  reaches_snoc(n,U,s,cur,y,x,
    rec(y,
      inv_step(False{},p,n,Core.wf_parent_ranks(n,m,wf),emb,piv,cur,par_d,hpiv,hinv,hstep_pr),
      hy_head,hpar_conc,ptab_rest),
    hcont)

def creach_step_y(+p: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +sup: Core.Supported<n,m>, +s: Configuration<n,U>,
    +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +par_d: Index.At(n), +x: U,
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +hp: {Core.row_parent(n,m,cur) == Some{par_d} : Maybe<&2,Index.At(n)>},
    +hinv: {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),1n+p,emb,cur) == True{} : Bool},
    wit: &y: U -> (InContains(n,U,s,cur,y,x) & InHead(n,U,s,par_d,y)),
    ptab_rest: Core.AllIndex(p,j => ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))),
    rec: @+y: U ->
      {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),p,skip_subvec(p,n,emb,piv),par_d) == True{} : Bool} ->
      InHead(n,U,s,par_d,y) ->
      {Core.row_abstract(n,m,par_d) == False{} : Bool} ->
      Core.AllIndex(p,j => ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))) ->
      Reaches<n,U,s,y>) ->
    Reaches<n,U,s,x>:
  match wit:
    case (y,(hcont,hy_head)):
      creach_step_y_go(p,n,U,m,wf,sup,s,emb,piv,cur,par_d,x,hpiv,hp,hinv,y,hcont,hy_head,ptab_rest,rec)

def creach_step_par(+p: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +sup: Core.Supported<n,m>, +s: Configuration<n,U>,
    +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +x: U,
    +par_opt: Maybe<&2,Index.At(n)>, +hpar: {Core.row_parent(n,m,cur) == par_opt : Maybe<&2,Index.At(n)>},
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +heqr_f: {Core.idx_eq(n,cur,Core.core_root(n,m)) == False{} : Bool},
    +hconc: {Core.row_abstract(n,m,cur) == False{} : Bool},
    +hinv: {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),1n+p,emb,cur) == True{} : Bool},
    +hx: InHead(n,U,s,cur,x),
    pslot_piv: ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),1n+p,emb,piv)),
    ptab_rest: Core.AllIndex(p,j => ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))),
    rec: @+par_d: Index.At(n) -> @+y: U ->
      {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),p,skip_subvec(p,n,emb,piv),par_d) == True{} : Bool} ->
      InHead(n,U,s,par_d,y) ->
      {Core.row_abstract(n,m,par_d) == False{} : Bool} ->
      Core.AllIndex(p,j => ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))) ->
      Reaches<n,U,s,y>) ->
    Reaches<n,U,s,x>:
  match par_opt:
    case None{}:
      Index.absurd(Reaches<n,U,s,x>,parentless_concrete_absurd(n,m,wf,cur,hpar,heqr_f,hconc))
    case Some{+par_d}:
      pslot_cur: ParentStepSlot(n,U,m,s,cur) =
        (%hpiv : ParentStepSlot(n,U,m,s,_)
         pslot_piv)
      creach_step_y(p,n,U,m,wf,sup,s,emb,piv,cur,par_d,x,hpiv,hpar,hinv,
        pslot_cur(par_d,hpar,x,hx),ptab_rest,
        y => hinv2 => hy => hc2 => rest2 => rec(par_d,y,hinv2,hy,hc2,rest2))

def creach_step_split(+p: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +sup: Core.Supported<n,m>, +s: Configuration<n,U>,
    +emb: Finite.Vec(Index.At(n),1n+p), +piv: Index.At(1n+p),
    +cur: Index.At(n), +x: U,
    +hpiv: {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    +heqr_f: {Core.idx_eq(n,cur,Core.core_root(n,m)) == False{} : Bool},
    +hconc: {Core.row_abstract(n,m,cur) == False{} : Bool},
    +hinv: {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),1n+p,emb,cur) == True{} : Bool},
    +hx: InHead(n,U,s,cur,x),
    sp: ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),1n+p,emb,piv)) &
      Core.AllIndex(p,j => ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))),
    rec: @+par_d: Index.At(n) -> @+y: U ->
      {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),p,skip_subvec(p,n,emb,piv),par_d) == True{} : Bool} ->
      InHead(n,U,s,par_d,y) ->
      {Core.row_abstract(n,m,par_d) == False{} : Bool} ->
      Core.AllIndex(p,j => ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))) ->
      Reaches<n,U,s,y>) ->
    Reaches<n,U,s,x>:
  match sp:
    case (pslot_piv,ptab_rest):
      creach_step_par(p,n,U,m,wf,sup,s,emb,piv,cur,x,
        Core.row_parent(n,m,cur),{==},hpiv,heqr_f,hconc,hinv,hx,pslot_piv,ptab_rest,rec)

def creach_step_piv(+p: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +sup: Core.Supported<n,m>, +s: Configuration<n,U>,
    +emb: Finite.Vec(Index.At(n),1n+p), +cur: Index.At(n), +x: U,
    +heqr_f: {Core.idx_eq(n,cur,Core.core_root(n,m)) == False{} : Bool},
    +hconc: {Core.row_abstract(n,m,cur) == False{} : Bool},
    +hinv: {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),1n+p,emb,cur) == True{} : Bool},
    +hx: InHead(n,U,s,cur,x),
    ptab: Core.AllIndex(1n+p,j => ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),1n+p,emb,j))),
    found: &piv: Index.At(1n+p) -> {Finite.get(Index.At(n),1n+p,emb,piv) == cur : Index.At(n)},
    rec: @+piv: Index.At(1n+p) -> @+par_d: Index.At(n) -> @+y: U ->
      {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),p,skip_subvec(p,n,emb,piv),par_d) == True{} : Bool} ->
      InHead(n,U,s,par_d,y) ->
      {Core.row_abstract(n,m,par_d) == False{} : Bool} ->
      Core.AllIndex(p,j => ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))) ->
      Reaches<n,U,s,y>) ->
    Reaches<n,U,s,x>:
  match found:
    case (+piv,hpiv):
      creach_step_split(p,n,U,m,wf,sup,s,emb,piv,cur,x,hpiv,heqr_f,hconc,hinv,hx,
        split_emb_all(p,n,v => ParentStepSlot(n,U,m,s,v),emb,piv,ptab),
        par_d => y => hinv2 => hy => hc2 => rest2 => rec(piv,par_d,y,hinv2,hy,hc2,rest2))

def creach_step_root(+p: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +sup: Core.Supported<n,m>, +s: Configuration<n,U>,
    +emb: Finite.Vec(Index.At(n),1n+p), +cur: Index.At(n), +x: U,
    +eqr: Bool, heqr: {Core.idx_eq(n,cur,Core.core_root(n,m)) == eqr : Bool},
    +hconc: {Core.row_abstract(n,m,cur) == False{} : Bool},
    +hinv: {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),1n+p,emb,cur) == True{} : Bool},
    +hx: InHead(n,U,s,cur,x),
    root_only: @+z: U -> InHead(n,U,s,Core.core_root(n,m),z) -> {z == config_root(n,U,s) : U},
    ptab: Core.AllIndex(1n+p,j => ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),1n+p,emb,j))),
    rec: (@+z: U -> InHead(n,U,s,Core.core_root(n,m),z) -> {z == config_root(n,U,s) : U}) ->
      @+piv: Index.At(1n+p) -> @+par_d: Index.At(n) -> @+y: U ->
      {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),p,skip_subvec(p,n,emb,piv),par_d) == True{} : Bool} ->
      InHead(n,U,s,par_d,y) ->
      {Core.row_abstract(n,m,par_d) == False{} : Bool} ->
      Core.AllIndex(p,j => ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),p,skip_subvec(p,n,emb,piv),j))) ->
      Reaches<n,U,s,y>) ->
    Reaches<n,U,s,x>:
  match eqr:
    case True{}:
      +hcr: {cur == Core.core_root(n,m) : Index.At(n)} = Core.idx_eq_sound(n,cur,Core.core_root(n,m),heqr)
      +hx_eq: {x == config_root(n,U,s) : U} =
        root_only(x,cast_in_head_decl(n,U,s,cur,Core.core_root(n,m),x,hcr,hx))
      reaches_cast(n,U,s,config_root(n,U,s),x,Equal.sym(U,x,config_root(n,U,s),hx_eq),reaches_refl(n,U,s))
    case False{}:
      creach_step_piv(p,n,U,m,wf,sup,s,emb,cur,x,heqr,hconc,hinv,hx,ptab,
        inv_find_cur(False{},n,Core.wf_parent_ranks(n,m,wf),1n+p,emb,cur,hinv),
        rec(root_only))

def creach_empty_cur(+n: Nat, -U: Data, +s: Configuration<n,U>, +cur: Index.At(n), +x: U,
    found: &piv: Index.At(0n) -> {Finite.get(Index.At(n),0n,Unit{},piv) == cur : Index.At(n)}) ->
    Reaches<n,U,s,x>:
  match found:
    case (bad,hbad): Index.absurd(Reaches<n,U,s,x>,bad)

def concrete_reaches_rem(+rem: Nat, +n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +sup: Core.Supported<n,m>, +s: Configuration<n,U>, +emb: Finite.Vec(Index.At(n),rem),
    +cur: Index.At(n), +x: U,
    +hconc: {Core.row_abstract(n,m,cur) == False{} : Bool},
    +hinv: {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),rem,emb,cur) == True{} : Bool},
    +hx: InHead(n,U,s,cur,x),
    root_only: @+z: U -> InHead(n,U,s,Core.core_root(n,m),z) -> {z == config_root(n,U,s) : U},
    ptab: Core.AllIndex(rem,j => ParentStepSlot(n,U,m,s,Finite.get(Index.At(n),rem,emb,j)))) ->
    Reaches<n,U,s,x>:
  match rem:
    case 0n:
      creach_empty_cur(n,U,s,cur,x,
        inv_find_cur(False{},n,Core.wf_parent_ranks(n,m,wf),0n,Unit{},cur,
          (%Equal.sym(Finite.Vec(Index.At(n),0n),Unit{},emb,unit_vec_eq(Index.At(n),emb)) :
            {inv_bool(False{},n,Core.wf_parent_ranks(n,m,wf),0n,_,cur) == True{} : Bool}
           hinv)))
    case 1n+p:
      creach_step_root(p,n,U,m,wf,sup,s,emb,cur,x,Core.idx_eq(n,cur,Core.core_root(n,m)),{==},
        hconc,hinv,hx,root_only,ptab,
        ro2 => piv => par_d => y => hinv2 => hy => hc2 => rest2 =>
          concrete_reaches_rem(p,n,U,m,wf,sup,s,skip_subvec(p,n,emb,piv),par_d,y,hc2,hinv2,hy,ro2,rest2))

def concrete_reaches(+n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +sup: Core.Supported<n,m>, +s: Configuration<n,U>,
    root_only: @+z: U -> InHead(n,U,s,Core.core_root(n,m),z) -> {z == config_root(n,U,s) : U},
    ptab: ParentStepTable(n,U,m,s),
    +d: Index.At(n), +x: U, +hx: InHead(n,U,s,d,x),
    +hconc: {Core.row_abstract(n,m,d) == False{} : Bool}) ->
    Reaches<n,U,s,x>:
  +ivs: Finite.Vec(Index.At(n),n) = Core.indices_vec(n)
  concrete_reaches_rem(n,n,U,m,wf,sup,s,ivs,d,x,hconc,
    inv_init(False{},n,Core.wf_parent_ranks(n,m,wf),d),hx,root_only,
    transport_indices_vec(n,v => ParentStepSlot(n,U,m,s,v),ptab))

def structural_reaches_cmem(+n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +sup: Core.Supported<n,m>, +s: Configuration<n,U>, +x: U,
    cmem: &c: Index.At(n) -> (InHead(n,U,s,c,x) & {Core.row_abstract(n,m,c) == False{} : Bool}),
    root_only: @+z: U -> InHead(n,U,s,Core.core_root(n,m),z) -> {z == config_root(n,U,s) : U},
    ptab: ParentStepTable(n,U,m,s)) ->
    Reaches<n,U,s,x>:
  match cmem:
    case (+c,(hcx,hconc)):
      concrete_reaches(n,U,m,wf,sup,s,root_only,ptab,c,x,hcx,hconc)

def structural_reaches_split(+n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +sup: Core.Supported<n,m>, +s: Configuration<n,U>, +x: U,
    sp: Either<&1,&1,{x == config_root(n,U,s) : U},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,U,s,d,x))>,
    root_only: @+z: U -> InHead(n,U,s,Core.core_root(n,m),z) -> {z == config_root(n,U,s) : U},
    cov_tab: AbstractCoverTable(n,U,m,s),
    ptab: ParentStepTable(n,U,m,s)) ->
    Reaches<n,U,s,x>:
  match sp:
    case Inl{heq}:
      reaches_cast(n,U,s,config_root(n,U,s),x,Equal.sym(U,x,config_root(n,U,s),heq),reaches_refl(n,U,s))
    case Inr{(+d,(hne,hdx))}:
      structural_reaches_cmem(n,U,m,wf,sup,s,x,concrete_member(n,U,m,wf,s,cov_tab,d,x,hdx),root_only,ptab)

# [proof->req~clafer-structural-satisfaction~1]
def structural_reaches(+n: Nat, -U: Data, +m: Core.Core<n>, +wf: Core.WellFormed<n,m>,
    +sup: Core.Supported<n,m>, +s: Configuration<n,U>,
    rooted: Rooted(n,U,m,s),
    cov_tab: AbstractCoverTable(n,U,m,s),
    ptab: ParentStepTable(n,U,m,s),
    +x: U) -> Reaches<n,U,s,x>:
  match rooted:
    case ((hroot_in,root_only),(no_nonroot,cover_all)):
      structural_reaches_split(n,U,m,wf,sup,s,x,cover_all(x),root_only,cov_tab,ptab)


# Clafer/Semantics/Renaming.lean: AmbientBijection, Configuration.rename,
# in_range_renamed, structural_rename_forward & structural_rename_backward.
type AmbientBijection<-U: Data, -V: Data> is Data:
  AmbientBijection{
    +to_fn: Fn.Code<U,V>,
    +inv_fn: Fn.Code<V,U>
  }

def bij_to_code(-U: Data, -V: Data, bij: AmbientBijection<U,V>) -> Fn.Code<U,V>:
  match bij:
    case AmbientBijection{t,inv}: t

def bij_inv_code(-U: Data, -V: Data, bij: AmbientBijection<U,V>) -> Fn.Code<V,U>:
  match bij:
    case AmbientBijection{t,inv}: inv

def sym_bijection(-U: Data, -V: Data, bij: AmbientBijection<U,V>) -> AmbientBijection<V,U>:
  match bij:
    case AmbientBijection{t,inv}: AmbientBijection{inv,t}

def BijectionRelFn(-U: Data, -V: Data, -t: U -> V, -inv: V -> U, u: U, v: V) -> Data:
  Finite.Cell<{v == t(u) : V},{u == inv(v) : U}>

def BijectionRel(-U: Data, -V: Data, bij: AmbientBijection<U,V>, u: U, v: V) -> Data:
  match bij:
    case AmbientBijection{Fn.Code{t},Fn.Code{inv}}:
      BijectionRelFn(U,V,t,inv,u,v)

def VecBijectionRel(-U: Data, -V: Data, bij: AmbientBijection<U,V>,
    len: Nat, us: Finite.Vec(U,len), vs: Finite.Vec(V,len)) -> Data:
  match len:
    case 0n: Unit
    case 1n+p:
      match us vs:
        case Finite.Cell{u,ut} Finite.Cell{v,vt}:
          Finite.Cell<BijectionRel(U,V,bij,u,v),VecBijectionRel(U,V,bij,p,ut,vt)>

def BatchBijForth(-U: Data, -V: Data, +bij: AmbientBijection<U,V>) -> Type:
  @+len: Nat -> @+us: Finite.Vec(U,len) -> (&vs: Finite.Vec(V,len) -> VecBijectionRel(U,V,bij,len,us,vs))

def BatchBijBack(-U: Data, -V: Data, +bij: AmbientBijection<U,V>) -> Type:
  @+len: Nat -> @+vs: Finite.Vec(V,len) -> (&us: Finite.Vec(U,len) -> VecBijectionRel(U,V,bij,len,us,vs))

type BijectionValid<-U: Data, -V: Data, -bij: AmbientBijection<U,V>> is Type:
  BijectionValid{
    forth: BatchBijForth(U,V,bij),
    back: BatchBijBack(U,V,bij)
  }

def bij_forth_one_use(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -u: U,
    res: &vs: Finite.Vec(V,1n) -> VecBijectionRel(U,V,bij,1n,Finite.Cell{u,Unit{}},vs)) ->
    (&v: V -> BijectionRel(U,V,bij,u,v)):
  match res:
    case (Finite.Cell{v,Unit{}},Finite.Cell{rel,Unit{}}): (v,rel)

def bij_forth_one(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    forth: BatchBijForth(U,V,bij), +u: U) ->
    (&v: V -> BijectionRel(U,V,bij,u,v)):
  bij_forth_one_use(U,V,bij,u,forth(1n,Finite.Cell{u,Unit{}}))

def bij_back_one_use(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -v: V,
    res: &us: Finite.Vec(U,1n) -> VecBijectionRel(U,V,bij,1n,us,Finite.Cell{v,Unit{}})) ->
    (&u: U -> BijectionRel(U,V,bij,u,v)):
  match res:
    case (Finite.Cell{u,Unit{}},Finite.Cell{rel,Unit{}}): (u,rel)

def bij_back_one(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    back: BatchBijBack(U,V,bij), +v: V) ->
    (&u: U -> BijectionRel(U,V,bij,u,v)):
  bij_back_one_use(U,V,bij,v,back(1n,Finite.Cell{v,Unit{}}))

def bij_forth_two_use(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -u1: U, -u2: U,
    res: &vs: Finite.Vec(V,2n) -> VecBijectionRel(U,V,bij,2n,Finite.Cell{u1,Finite.Cell{u2,Unit{}}},vs)) ->
    (&v1: V -> (&v2: V -> (BijectionRel(U,V,bij,u1,v1) & BijectionRel(U,V,bij,u2,v2)))):
  match res:
    case (Finite.Cell{v1,Finite.Cell{v2,Unit{}}},Finite.Cell{r1,Finite.Cell{r2,Unit{}}}):
      (v1,(v2,(r1,r2)))

def bij_forth_two(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    forth: BatchBijForth(U,V,bij), +u1: U, +u2: U) ->
    (&v1: V -> (&v2: V -> (BijectionRel(U,V,bij,u1,v1) & BijectionRel(U,V,bij,u2,v2)))):
  bij_forth_two_use(U,V,bij,u1,u2,forth(2n,Finite.Cell{u1,Finite.Cell{u2,Unit{}}}))

def bij_back_two_use(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -v1: V, -v2: V,
    res: &us: Finite.Vec(U,2n) -> VecBijectionRel(U,V,bij,2n,us,Finite.Cell{v1,Finite.Cell{v2,Unit{}}})) ->
    (&u1: U -> (&u2: U -> (BijectionRel(U,V,bij,u1,v1) & BijectionRel(U,V,bij,u2,v2)))):
  match res:
    case (Finite.Cell{u1,Finite.Cell{u2,Unit{}}},Finite.Cell{r1,Finite.Cell{r2,Unit{}}}):
      (u1,(u2,(r1,r2)))

def bij_back_two(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    back: BatchBijBack(U,V,bij), +v1: V, +v2: V) ->
    (&u1: U -> (&u2: U -> (BijectionRel(U,V,bij,u1,v1) & BijectionRel(U,V,bij,u2,v2)))):
  bij_back_two_use(U,V,bij,v1,v2,back(2n,Finite.Cell{v1,Finite.Cell{v2,Unit{}}}))

def bij_forth_four_use(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    -u1: U, -u2: U, -u3: U, -u4: U,
    res: &vs: Finite.Vec(V,4n) ->
      VecBijectionRel(U,V,bij,4n,Finite.Cell{u1,Finite.Cell{u2,Finite.Cell{u3,Finite.Cell{u4,Unit{}}}}},vs)) ->
    (&v1: V -> (&v2: V -> (&v3: V -> (&v4: V ->
      ((BijectionRel(U,V,bij,u1,v1) & BijectionRel(U,V,bij,u2,v2)) &
       (BijectionRel(U,V,bij,u3,v3) & BijectionRel(U,V,bij,u4,v4))))))):
  match res:
    case (Finite.Cell{v1,Finite.Cell{v2,Finite.Cell{v3,Finite.Cell{v4,Unit{}}}}},
          Finite.Cell{r1,Finite.Cell{r2,Finite.Cell{r3,Finite.Cell{r4,Unit{}}}}}):
      (v1,(v2,(v3,(v4,((r1,r2),(r3,r4))))))

def bij_forth_four(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    forth: BatchBijForth(U,V,bij), +u1: U, +u2: U, +u3: U, +u4: U) ->
    (&v1: V -> (&v2: V -> (&v3: V -> (&v4: V ->
      ((BijectionRel(U,V,bij,u1,v1) & BijectionRel(U,V,bij,u2,v2)) &
       (BijectionRel(U,V,bij,u3,v3) & BijectionRel(U,V,bij,u4,v4))))))):
  bij_forth_four_use(U,V,bij,u1,u2,u3,u4,
    forth(4n,Finite.Cell{u1,Finite.Cell{u2,Finite.Cell{u3,Finite.Cell{u4,Unit{}}}}}))

def bij_back_four_use(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    -v1: V, -v2: V, -v3: V, -v4: V,
    res: &us: Finite.Vec(U,4n) ->
      VecBijectionRel(U,V,bij,4n,us,Finite.Cell{v1,Finite.Cell{v2,Finite.Cell{v3,Finite.Cell{v4,Unit{}}}}})) ->
    (&u1: U -> (&u2: U -> (&u3: U -> (&u4: U ->
      ((BijectionRel(U,V,bij,u1,v1) & BijectionRel(U,V,bij,u2,v2)) &
       (BijectionRel(U,V,bij,u3,v3) & BijectionRel(U,V,bij,u4,v4))))))):
  match res:
    case (Finite.Cell{u1,Finite.Cell{u2,Finite.Cell{u3,Finite.Cell{u4,Unit{}}}}},
          Finite.Cell{r1,Finite.Cell{r2,Finite.Cell{r3,Finite.Cell{r4,Unit{}}}}}):
      (u1,(u2,(u3,(u4,((r1,r2),(r3,r4))))))

def bij_back_four(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    back: BatchBijBack(U,V,bij), +v1: V, +v2: V, +v3: V, +v4: V) ->
    (&u1: U -> (&u2: U -> (&u3: U -> (&u4: U ->
      ((BijectionRel(U,V,bij,u1,v1) & BijectionRel(U,V,bij,u2,v2)) &
       (BijectionRel(U,V,bij,u3,v3) & BijectionRel(U,V,bij,u4,v4))))))):
  bij_back_four_use(U,V,bij,v1,v2,v3,v4,
    back(4n,Finite.Cell{v1,Finite.Cell{v2,Finite.Cell{v3,Finite.Cell{v4,Unit{}}}}}))

def rel_congr_to(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    -u1: U, -u2: U, -v1: V, -v2: V,
    r1: BijectionRel(U,V,bij,u1,v1), r2: BijectionRel(U,V,bij,u2,v2),
    hu: {u1 == u2 : U}) -> {v1 == v2 : V}:
  match bij:
    case AmbientBijection{Fn.Code{t},Fn.Code{inv}}:
      match r1:
        case Finite.Cell{hv1,hu1}:
          match r2:
            case Finite.Cell{hv2,hu2}:
              Equal.trans(V,v1,t(u1),v2,hv1,
                Equal.trans(V,t(u1),t(u2),v2,
                  Equal.cong(U,V,t,u1,u2,hu),
                  Equal.sym(V,v2,t(u2),hv2)))

def rel_congr_of(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    -u1: U, -u2: U, -v1: V, -v2: V,
    r1: BijectionRel(U,V,bij,u1,v1), r2: BijectionRel(U,V,bij,u2,v2),
    hv: {v1 == v2 : V}) -> {u1 == u2 : U}:
  match bij:
    case AmbientBijection{Fn.Code{t},Fn.Code{inv}}:
      match r1:
        case Finite.Cell{hv1,hu1}:
          match r2:
            case Finite.Cell{hv2,hu2}:
              Equal.trans(U,u1,inv(v1),u2,hu1,
                Equal.trans(U,inv(v1),inv(v2),u2,
                  Equal.cong(V,U,inv,v1,v2,hv),
                  Equal.sym(U,u2,inv(v2),hu2)))

# Preimage subset presentation matching Clafer/Semantics/Renaming.lean:
# head d := {y : V // e.symm y in s.head d}.
def PreimageMember(-X: Data, -Y: Data, inv: Fn.Code<Y,X>, ver: Vertex.Code<X>, y: Y) -> Data:
  match inv:
    case Fn.Code{inv_fn}:
      Member<X,ver,inv_fn(y)>

type PreimageElem<-X: Data, -Y: Data, -inv: Fn.Code<Y,X>, -ver: Vertex.Code<X>> is Data:
  PreimageElem{
    +val: Y,
    +mem: PreimageMember(X,Y,inv,ver,val)
  }

def preimage_val(-X: Data, -Y: Data, -inv: Fn.Code<Y,X>, -ver: Vertex.Code<X>,
    elem: PreimageElem<X,Y,inv,ver>) -> Y:
  match elem:
    case PreimageElem{y,mem}: y

def with_preimage_box(-X: Data, -Y: Data, -inv: Fn.Code<Y,X>, -ver: Vertex.Code<X>,
    -C: Vertex.Box<PreimageElem<X,Y,inv,ver>> -> Type,
    box: Vertex.Box<PreimageElem<X,Y,inv,ver>>,
    k: @+y: Y -> @pm: PreimageMember(X,Y,inv,ver,y) -> C(Vertex.Box{PreimageElem{y,pm}})) -> C(box):
  match box:
    case Vertex.Box{PreimageElem{y,pm}}: k(y,pm)

def rename_vertex(-X: Data, -Y: Data, +inv: Fn.Code<Y,X>, +ver: Vertex.Code<X>) -> Vertex.Code<Y>:
  Vertex.Code{PreimageElem<X,Y,inv,ver>,Fn.Code{preimage_val(X,Y,inv,ver)}}

def pair_fst(-A: Data, -B: Data, p: Pair.LinkPair<A,B>) -> A:
  match p:
    case Pair.LinkPair{a,b}: a

def pair_snd(-A: Data, -B: Data, p: Pair.LinkPair<A,B>) -> B:
  match p:
    case Pair.LinkPair{a,b}: b

def pair_inv_code(-U: Data, -V: Data, inv: Fn.Code<V,U>) ->
    Fn.Code<Pair.LinkPair<V,V>,Pair.LinkPair<U,U>>:
  match inv:
    case Fn.Code{inv_fn}:
      Fn.Code{p => Pair.LinkPair{inv_fn(pair_fst(V,V,p)),inv_fn(pair_snd(V,V,p))}}

def rename_vec(-X: Data, -Y: Data, +inv: Fn.Code<Y,X>, +k: Nat, +vs: Finite.Vec(Vertex.Code<X>,k)) ->
    Finite.Vec(Vertex.Code<Y>,k):
  match k:
    case 0n: Unit{}
    case 1n+p:
      match vs:
        case Finite.Cell{v,rest}:
          Finite.Cell{rename_vertex(X,Y,inv,v),rename_vec(X,Y,inv,p,rest)}

def get_rename_vec(-X: Data, -Y: Data, +inv: Fn.Code<Y,X>, +k: Nat, +vs: Finite.Vec(Vertex.Code<X>,k),
    +i: Index.At(k)) ->
    {Finite.get(Vertex.Code<Y>,k,rename_vec(X,Y,inv,k,vs),i) ==
      rename_vertex(X,Y,inv,Finite.get(Vertex.Code<X>,k,vs,i)) : Vertex.Code<Y>}:
  match k:
    case 0n:
      Index.absurd({Finite.get(Vertex.Code<Y>,0n,rename_vec(X,Y,inv,0n,vs),i) ==
        rename_vertex(X,Y,inv,Finite.get(Vertex.Code<X>,0n,vs,i)) : Vertex.Code<Y>},i)
    case 1n+p:
      match vs:
        case Finite.Cell{v,rest}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j}: get_rename_vec(X,Y,inv,p,rest,j)

def rename(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V) -> Configuration<n,V>:
  Configuration{
    root_v,
    rename_vec(U,V,bij_inv_code(U,V,bij),n,config_heads(n,U,s)),
    rename_vec(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),n,config_contains(n,U,s)),
    rename_vec(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),n,config_deref(n,U,s))
  }

def realize_renamed_root(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, bv: BijectionValid<U,V,bij>) ->
    (&root_v: V -> BijectionRel(U,V,bij,config_root(n,U,s),root_v)):
  match bv:
    case BijectionValid{forth,back}:
      bij_forth_one(U,V,bij,forth,config_root(n,U,s))

def member_cast_vertex(-Y: Data, -v1: Vertex.Code<Y>, -v2: Vertex.Code<Y>, -y: Y,
    eq: {v1 == v2 : Vertex.Code<Y>}, mem: Member<Y,v1,y>) -> Member<Y,v2,y>:
  %eq : Member<Y,_,y>
  mem

def member_rel_to(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    +ver: Vertex.Code<U>, -u: U, +v: V,
    rel: BijectionRel(U,V,bij,u,v), mem: Member<U,ver,u>) ->
    Member<V,rename_vertex(U,V,bij_inv_code(U,V,bij),ver),v>:
  match bij:
    case AmbientBijection{Fn.Code{t},Fn.Code{inv}}:
      match rel:
        case Finite.Cell{hv,hu}:
          Member{
            Vertex.Box{PreimageElem{v,member_cast_u(U,ver,u,inv(v),hu,mem)}},
            {==}
          }

def member_rel_of(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    +ver: Vertex.Code<U>, -u: U, -v: V,
    rel: BijectionRel(U,V,bij,u,v),
    mem: Member<V,rename_vertex(U,V,bij_inv_code(U,V,bij),ver),v>) ->
    Member<U,ver,u>:
  match bij:
    case AmbientBijection{Fn.Code{t},Fn.Code{inv}}:
      match rel:
        case Finite.Cell{hv,hu}:
          with_member(V,rename_vertex(U,V,Fn.Code{inv},ver),v,Member<U,ver,u>,mem,
            box => owned =>
              with_preimage_box(U,V,Fn.Code{inv},ver,
                b => Ambient.Equal(Vertex.Carrier(V,rename_vertex(U,V,Fn.Code{inv},ver)),V,V,
                  Vertex.embedding(V,rename_vertex(U,V,Fn.Code{inv},ver)),Fn.identity(V),b,v) ->
                  Member<U,ver,u>,
                box,
                y => pm => owned2 =>
                  member_cast_u(U,ver,inv(y),u,
                    Equal.trans(U,inv(y),inv(v),u,
                      Equal.cong(V,U,inv,y,v,owned2),
                      Equal.sym(U,u,inv(v),hu)),
                    pm))(owned))

def pair_rel_eq(-U: Data, -V: Data, -inv: V -> U,
    -u1: U, -u2: U, -v1: V, -v2: V,
    hu1: {u1 == inv(v1) : U}, hu2: {u2 == inv(v2) : U}) ->
    {Pair.LinkPair{u1,u2} == Pair.LinkPair{inv(v1),inv(v2)} : Pair.LinkPair<U,U>}:
  Equal.trans(Pair.LinkPair<U,U>,
    Pair.LinkPair{u1,u2},
    Pair.LinkPair{inv(v1),u2},
    Pair.LinkPair{inv(v1),inv(v2)},
    Equal.cong(U,Pair.LinkPair<U,U>,z => Pair.LinkPair{z,u2},u1,inv(v1),hu1),
    Equal.cong(U,Pair.LinkPair<U,U>,z => Pair.LinkPair{inv(v1),z},u2,inv(v2),hu2))

def pair_member_rel_to(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    +ver: Vertex.Code<Pair.LinkPair<U,U>>, -u1: U, -u2: U, +v1: V, +v2: V,
    r1: BijectionRel(U,V,bij,u1,v1), r2: BijectionRel(U,V,bij,u2,v2),
    mem: Member<Pair.LinkPair<U,U>,ver,Pair.LinkPair{u1,u2}>) ->
    Member<Pair.LinkPair<V,V>,
      rename_vertex(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),ver),
      Pair.LinkPair{v1,v2}>:
  match bij:
    case AmbientBijection{Fn.Code{t},Fn.Code{inv}}:
      match r1:
        case Finite.Cell{hv1,hu1}:
          match r2:
            case Finite.Cell{hv2,hu2}:
              Member{
                Vertex.Box{PreimageElem{
                  Pair.LinkPair{v1,v2},
                  member_cast_u(Pair.LinkPair<U,U>,ver,
                    Pair.LinkPair{u1,u2},Pair.LinkPair{inv(v1),inv(v2)},
                    pair_rel_eq(U,V,inv,u1,u2,v1,v2,hu1,hu2),mem)}},
                {==}
              }

def pair_member_rel_of(-U: Data, -V: Data, +bij: AmbientBijection<U,V>,
    +ver: Vertex.Code<Pair.LinkPair<U,U>>, -u1: U, -u2: U, -v1: V, -v2: V,
    r1: BijectionRel(U,V,bij,u1,v1), r2: BijectionRel(U,V,bij,u2,v2),
    mem: Member<Pair.LinkPair<V,V>,
      rename_vertex(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),ver),
      Pair.LinkPair{v1,v2}>) ->
    Member<Pair.LinkPair<U,U>,ver,Pair.LinkPair{u1,u2}>:
  match bij:
    case AmbientBijection{Fn.Code{t},Fn.Code{inv}}:
      match r1:
        case Finite.Cell{hv1,hu1}:
          match r2:
            case Finite.Cell{hv2,hu2}:
              with_member(Pair.LinkPair<V,V>,
                rename_vertex(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,Fn.Code{inv}),ver),
                Pair.LinkPair{v1,v2},
                Member<Pair.LinkPair<U,U>,ver,Pair.LinkPair{u1,u2}>,mem,
                box => owned =>
                  with_preimage_box(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,
                    pair_inv_code(U,V,Fn.Code{inv}),ver,
                    b => Ambient.Equal(
                      Vertex.Carrier(Pair.LinkPair<V,V>,rename_vertex(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,Fn.Code{inv}),ver)),
                      Pair.LinkPair<V,V>,Pair.LinkPair<V,V>,
                      Vertex.embedding(Pair.LinkPair<V,V>,rename_vertex(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,Fn.Code{inv}),ver)),
                      Fn.identity(Pair.LinkPair<V,V>),b,Pair.LinkPair{v1,v2}) ->
                      Member<Pair.LinkPair<U,U>,ver,Pair.LinkPair{u1,u2}>,
                    box,
                    pv => pm => owned2 =>
                      member_cast_u(Pair.LinkPair<U,U>,ver,
                        Pair.LinkPair{inv(pair_fst(V,V,pv)),inv(pair_snd(V,V,pv))},
                        Pair.LinkPair{u1,u2},
                        Equal.trans(Pair.LinkPair<U,U>,
                          Pair.LinkPair{inv(pair_fst(V,V,pv)),inv(pair_snd(V,V,pv))},
                          Pair.LinkPair{inv(v1),inv(v2)},
                          Pair.LinkPair{u1,u2},
                          Equal.cong(Pair.LinkPair<V,V>,Pair.LinkPair<U,U>,
                            q => Pair.LinkPair{inv(pair_fst(V,V,q)),inv(pair_snd(V,V,q))},
                            pv,Pair.LinkPair{v1,v2},owned2),
                          Equal.sym(Pair.LinkPair<U,U>,
                            Pair.LinkPair{u1,u2},Pair.LinkPair{inv(v1),inv(v2)},
                            pair_rel_eq(U,V,inv,u1,u2,v1,v2,hu1,hu2))),
                        pm))(owned))

def head_rel_to(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -u: U, +v: V,
    rel: BijectionRel(U,V,bij,u,v), mem: InHead(n,U,s,d,u)) ->
    InHead(n,V,rename(n,U,V,s,bij,root_v),d,v):
  member_cast_vertex(V,
    rename_vertex(U,V,bij_inv_code(U,V,bij),head_at(n,U,s,d)),
    head_at(n,V,rename(n,U,V,s,bij,root_v),d),
    v,
    Equal.sym(Vertex.Code<V>,
      head_at(n,V,rename(n,U,V,s,bij,root_v),d),
      rename_vertex(U,V,bij_inv_code(U,V,bij),head_at(n,U,s,d)),
      get_rename_vec(U,V,bij_inv_code(U,V,bij),n,config_heads(n,U,s),d)),
    member_rel_to(U,V,bij,head_at(n,U,s,d),u,v,rel,mem))

def head_rel_of(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -u: U, -v: V,
    rel: BijectionRel(U,V,bij,u,v),
    mem: InHead(n,V,rename(n,U,V,s,bij,root_v),d,v)) ->
    InHead(n,U,s,d,u):
  member_rel_of(U,V,bij,head_at(n,U,s,d),u,v,rel,
    member_cast_vertex(V,
      head_at(n,V,rename(n,U,V,s,bij,root_v),d),
      rename_vertex(U,V,bij_inv_code(U,V,bij),head_at(n,U,s,d)),
      v,
      get_rename_vec(U,V,bij_inv_code(U,V,bij),n,config_heads(n,U,s),d),
      mem))

def contains_rel_to(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -pu: U, -xu: U, +pv: V, +xv: V,
    rp: BijectionRel(U,V,bij,pu,pv), rx: BijectionRel(U,V,bij,xu,xv),
    mem: InContains(n,U,s,d,pu,xu)) ->
    InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv,xv):
  member_cast_vertex(Pair.LinkPair<V,V>,
    rename_vertex(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),contains_at(n,U,s,d)),
    contains_at(n,V,rename(n,U,V,s,bij,root_v),d),
    Pair.LinkPair{pv,xv},
    Equal.sym(Vertex.Code<Pair.LinkPair<V,V>>,
      contains_at(n,V,rename(n,U,V,s,bij,root_v),d),
      rename_vertex(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),contains_at(n,U,s,d)),
      get_rename_vec(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),n,config_contains(n,U,s),d)),
    pair_member_rel_to(U,V,bij,contains_at(n,U,s,d),pu,xu,pv,xv,rp,rx,mem))

def contains_rel_of(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -pu: U, -xu: U, -pv: V, -xv: V,
    rp: BijectionRel(U,V,bij,pu,pv), rx: BijectionRel(U,V,bij,xu,xv),
    mem: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv,xv)) ->
    InContains(n,U,s,d,pu,xu):
  pair_member_rel_of(U,V,bij,contains_at(n,U,s,d),pu,xu,pv,xv,rp,rx,
    member_cast_vertex(Pair.LinkPair<V,V>,
      contains_at(n,V,rename(n,U,V,s,bij,root_v),d),
      rename_vertex(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),contains_at(n,U,s,d)),
      Pair.LinkPair{pv,xv},
      get_rename_vec(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),n,config_contains(n,U,s),d),
      mem))

def deref_rel_to(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, -tu: U, +xv: V, +tv: V,
    rx: BijectionRel(U,V,bij,xu,xv), rt: BijectionRel(U,V,bij,tu,tv),
    mem: InDeref(n,U,s,d,xu,tu)) ->
    InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,tv):
  member_cast_vertex(Pair.LinkPair<V,V>,
    rename_vertex(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),deref_at(n,U,s,d)),
    deref_at(n,V,rename(n,U,V,s,bij,root_v),d),
    Pair.LinkPair{xv,tv},
    Equal.sym(Vertex.Code<Pair.LinkPair<V,V>>,
      deref_at(n,V,rename(n,U,V,s,bij,root_v),d),
      rename_vertex(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),deref_at(n,U,s,d)),
      get_rename_vec(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),n,config_deref(n,U,s),d)),
    pair_member_rel_to(U,V,bij,deref_at(n,U,s,d),xu,tu,xv,tv,rx,rt,mem))

def deref_rel_of(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, -tu: U, -xv: V, -tv: V,
    rx: BijectionRel(U,V,bij,xu,xv), rt: BijectionRel(U,V,bij,tu,tv),
    mem: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,tv)) ->
    InDeref(n,U,s,d,xu,tu):
  pair_member_rel_of(U,V,bij,deref_at(n,U,s,d),xu,tu,xv,tv,rx,rt,
    member_cast_vertex(Pair.LinkPair<V,V>,
      deref_at(n,V,rename(n,U,V,s,bij,root_v),d),
      rename_vertex(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),deref_at(n,U,s,d)),
      Pair.LinkPair{xv,tv},
      get_rename_vec(Pair.LinkPair<U,U>,Pair.LinkPair<V,V>,pair_inv_code(U,V,bij_inv_code(U,V,bij)),n,config_deref(n,U,s),d),
      mem))

# CPS unwrappers for fibers & satisfaction over concrete Configurations.
def with_contains_fiber(-n: Nat, -X: Data, -sx: Configuration<n,X>, -d: Index.At(n), -p: X,
    -C: ContainsFiber<n,X,sx,d,p> -> Type,
    w: ContainsFiber<n,X,sx,d,p>,
    k: @+obj: X -> @mem: InContains(n,X,sx,d,p,obj) -> C(ContainsFiber{obj,mem})) -> C(w):
  match w:
    case ContainsFiber{obj,mem}: k(obj,mem)

def with_child_fiber(-n: Nat, -X: Data, -m: Core.Core<n>, -sx: Configuration<n,X>,
    -d: Index.At(n), -p: X,
    -C: ChildFiber<n,X,m,sx,d,p> -> Type,
    w: ChildFiber<n,X,m,sx,d,p>,
    k: @+c: Index.At(n) -> @+obj: X ->
       @is_c: {Core.row_parent(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} ->
       @mem: InContains(n,X,sx,c,p,obj) -> C(ChildFiber{c,obj,is_c,mem})) -> C(w):
  match w:
    case ChildFiber{c,obj,is_c,mem}: k(c,obj,is_c,mem)

def with_structural_satisfies(-n: Nat, -X: Data, -m: Core.Core<n>, -sx: Configuration<n,X>, -R: Type,
    sat: StructuralSatisfies<n,X,m,sx>,
    k: Typed(n,X,m,sx) -> Rooted(n,X,m,sx) -> Inherits(n,X,m,sx) -> Abstracts(n,X,m,sx) ->
       Parents(n,X,m,sx) -> References(n,X,m,sx) -> Keys(n,X,m,sx) ->
       Multiplicities(n,X,m,sx) -> Groups(n,X,m,sx) -> DeclarationDisjoint(n,X,m,sx) -> R) -> R:
  match sat:
    case StructuralSatisfies{ty,ro,inh,abs_c,pa,re,ke,mu,gr,dd}:
      k(ty,ro,inh,abs_c,pa,re,ke,mu,gr,dd)

# Generic fiber renaming equivalence: in_range_renamed_to / in_range_renamed_of.
type PredFiber<-X: Data, -P: @-x: X -> Data> is Data:
  PredFiber{
    +val: X,
    +prop: P(val)
  }

def pred_fiber_val(-X: Data, -P: @-x: X -> Data, w: PredFiber<X,P>) -> X:
  match w:
    case PredFiber{v,p}: v

def with_pred_fiber(-X: Data, -P: @-x: X -> Data, -C: PredFiber<X,P> -> Type,
    w: PredFiber<X,P>, k: @+v: X -> @pv: P(v) -> C(PredFiber{v,pv})) -> C(w):
  match w:
    case PredFiber{v,pv}: k(v,pv)

def pred_fiber_key(-X: Data, -P: @-x: X -> Data) -> Fn.Code<PredFiber<X,P>,X>:
  Fn.Code{pred_fiber_val(X,P)}

def RenamedPred(-U: Data, -V: Data, bij: AmbientBijection<U,V>, P: @-u: U -> Data, -y: V) -> Data:
  match bij:
    case AmbientBijection{Fn.Code{t},Fn.Code{inv}}:
      P(inv(y))

def pred_fiber_vals(-X: Data, -Q: @-x: X -> Data, +len: Nat, +ws: Finite.Vec(PredFiber<X,Q>,len)) ->
    Finite.Vec(X,len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ws:
        case Finite.Cell{w,wt}:
          Finite.Cell{pred_fiber_val(X,Q,w),pred_fiber_vals(X,Q,p,wt)}

def pred_rel_forth(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    wv: PredFiber<V,RenamedPred(U,V,bij,P)>, wu: PredFiber<U,P>) -> Data:
  BijectionRel(U,V,bij,pred_fiber_val(U,P,wu),pred_fiber_val(V,RenamedPred(U,V,bij,P),wv))

def pred_rel_back(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    wu: PredFiber<U,P>, wv: PredFiber<V,RenamedPred(U,V,bij,P)>) -> Data:
  BijectionRel(U,V,bij,pred_fiber_val(U,P,wu),pred_fiber_val(V,RenamedPred(U,V,bij,P),wv))

def cast_renamed_to_p(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    -u: U, -y: V, rel: BijectionRel(U,V,bij,u,y), py: RenamedPred(U,V,bij,P,y)) -> P(u):
  match bij:
    case AmbientBijection{Fn.Code{t},Fn.Code{inv}}:
      match rel:
        case Finite.Cell{hv,hu}:
          %Equal.sym(U,u,inv(y),hu) : P(_)
          py

def cast_p_to_renamed(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    -u: U, -y: V, rel: BijectionRel(U,V,bij,u,y), pu: P(u)) -> RenamedPred(U,V,bij,P,y):
  match bij:
    case AmbientBijection{Fn.Code{t},Fn.Code{inv}}:
      match rel:
        case Finite.Cell{hv,hu}:
          %hu : P(_)
          pu

def pred_forth_zip_step(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    +p: Nat, +wv: PredFiber<V,RenamedPred(U,V,bij,P)>,
    +wvt: Finite.Vec(PredFiber<V,RenamedPred(U,V,bij,P)>,p),
    +u: U, +rel: BijectionRel(U,V,bij,u,pred_fiber_val(V,RenamedPred(U,V,bij,P),wv)),
    sub: Batch.ForwardAt(Unit,Unit,PredFiber<V,RenamedPred(U,V,bij,P)>,PredFiber<U,P>,
      Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),Embedding.point(PredFiber<U,P>),
      Iso.Code{pred_rel_forth(U,V,bij,P)},p,wvt)) ->
    Batch.ForwardAt(Unit,Unit,PredFiber<V,RenamedPred(U,V,bij,P)>,PredFiber<U,P>,
      Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),Embedding.point(PredFiber<U,P>),
      Iso.Code{pred_rel_forth(U,V,bij,P)},1n+p,Finite.Cell{wv,wvt}):
  match sub:
    case (wut,rels):
      with_pred_fiber(V,RenamedPred(U,V,bij,P),
        z => @+rel2: BijectionRel(U,V,bij,u,pred_fiber_val(V,RenamedPred(U,V,bij,P),z)) ->
          Batch.ForwardAt(Unit,Unit,PredFiber<V,RenamedPred(U,V,bij,P)>,PredFiber<U,P>,
            Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),Embedding.point(PredFiber<U,P>),
            Iso.Code{pred_rel_forth(U,V,bij,P)},1n+p,Finite.Cell{z,wvt}),
        wv,
        y => py => rel2 =>
          (Finite.Cell{PredFiber{u,cast_renamed_to_p(U,V,bij,P,u,y,rel2,py)},wut},
           Finite.Cell{Iso.Rel{Iso.Witness{rel2},Ends.Ends{{==},{==}}},rels}))(rel)

def pred_forth_zip(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    +len: Nat, +wvs: Finite.Vec(PredFiber<V,RenamedPred(U,V,bij,P)>,len),
    +us: Finite.Vec(U,len),
    vrel: VecBijectionRel(U,V,bij,len,us,pred_fiber_vals(V,RenamedPred(U,V,bij,P),len,wvs))) ->
    Batch.ForwardAt(Unit,Unit,PredFiber<V,RenamedPred(U,V,bij,P)>,PredFiber<U,P>,
      Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),Embedding.point(PredFiber<U,P>),
      Iso.Code{pred_rel_forth(U,V,bij,P)},len,wvs):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+p:
      match wvs:
        case Finite.Cell{wv,wvt}:
          match us:
            case Finite.Cell{u,ut}:
              match vrel:
                case Finite.Cell{rel,relt}:
                  pred_forth_zip_step(U,V,bij,P,p,wv,wvt,u,rel,
                    pred_forth_zip(U,V,bij,P,p,wvt,ut,relt))

def pred_forth_batch_use(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    +len: Nat, +wvs: Finite.Vec(PredFiber<V,RenamedPred(U,V,bij,P)>,len),
    res: &us: Finite.Vec(U,len) -> VecBijectionRel(U,V,bij,len,us,pred_fiber_vals(V,RenamedPred(U,V,bij,P),len,wvs))) ->
    Batch.ForwardAt(Unit,Unit,PredFiber<V,RenamedPred(U,V,bij,P)>,PredFiber<U,P>,
      Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),Embedding.point(PredFiber<U,P>),
      Iso.Code{pred_rel_forth(U,V,bij,P)},len,wvs):
  match res:
    case (us,vrel): pred_forth_zip(U,V,bij,P,len,wvs,us,vrel)

def pred_back_zip_step(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    +p: Nat, +wu: PredFiber<U,P>, +wut: Finite.Vec(PredFiber<U,P>,p),
    +v: V, +rel: BijectionRel(U,V,bij,pred_fiber_val(U,P,wu),v),
    sub: Batch.ForwardAt(Unit,Unit,PredFiber<U,P>,PredFiber<V,RenamedPred(U,V,bij,P)>,
      Embedding.point(PredFiber<U,P>),Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),
      Iso.Code{pred_rel_back(U,V,bij,P)},p,wut)) ->
    Batch.ForwardAt(Unit,Unit,PredFiber<U,P>,PredFiber<V,RenamedPred(U,V,bij,P)>,
      Embedding.point(PredFiber<U,P>),Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),
      Iso.Code{pred_rel_back(U,V,bij,P)},1n+p,Finite.Cell{wu,wut}):
  match sub:
    case (wvt,rels):
      with_pred_fiber(U,P,
        z => @+rel2: BijectionRel(U,V,bij,pred_fiber_val(U,P,z),v) ->
          Batch.ForwardAt(Unit,Unit,PredFiber<U,P>,PredFiber<V,RenamedPred(U,V,bij,P)>,
            Embedding.point(PredFiber<U,P>),Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),
            Iso.Code{pred_rel_back(U,V,bij,P)},1n+p,Finite.Cell{z,wut}),
        wu,
        u => pu => rel2 =>
          (Finite.Cell{PredFiber{v,cast_p_to_renamed(U,V,bij,P,u,v,rel2,pu)},wvt},
           Finite.Cell{Iso.Rel{Iso.Witness{rel2},Ends.Ends{{==},{==}}},rels}))(rel)

def pred_back_zip(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    +len: Nat, +wus: Finite.Vec(PredFiber<U,P>,len),
    +vs: Finite.Vec(V,len),
    vrel: VecBijectionRel(U,V,bij,len,pred_fiber_vals(U,P,len,wus),vs)) ->
    Batch.ForwardAt(Unit,Unit,PredFiber<U,P>,PredFiber<V,RenamedPred(U,V,bij,P)>,
      Embedding.point(PredFiber<U,P>),Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),
      Iso.Code{pred_rel_back(U,V,bij,P)},len,wus):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+p:
      match wus:
        case Finite.Cell{wu,wut}:
          match vs:
            case Finite.Cell{v,vt}:
              match vrel:
                case Finite.Cell{rel,relt}:
                  pred_back_zip_step(U,V,bij,P,p,wu,wut,v,rel,
                    pred_back_zip(U,V,bij,P,p,wut,vt,relt))

def pred_back_batch_use(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    +len: Nat, +wus: Finite.Vec(PredFiber<U,P>,len),
    res: &vs: Finite.Vec(V,len) -> VecBijectionRel(U,V,bij,len,pred_fiber_vals(U,P,len,wus),vs)) ->
    Batch.ForwardAt(Unit,Unit,PredFiber<U,P>,PredFiber<V,RenamedPred(U,V,bij,P)>,
      Embedding.point(PredFiber<U,P>),Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),
      Iso.Code{pred_rel_back(U,V,bij,P)},len,wus):
  match res:
    case (vs,vrel): pred_back_zip(U,V,bij,P,len,wus,vs,vrel)

def pred_fiber_emb_forth(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    back: BatchBijBack(U,V,bij)) ->
    Embedding.Embedding<PredFiber<V,RenamedPred(U,V,bij,P)>,PredFiber<U,P>,
      V,U,pred_fiber_key(V,RenamedPred(U,V,bij,P)),pred_fiber_key(U,P)>:
  +rcode: Iso.Code<PredFiber<V,RenamedPred(U,V,bij,P)>,PredFiber<U,P>> =
    Iso.Code{pred_rel_forth(U,V,bij,P)}
  Embedding.Embedding{
    rcode,
    len => wvs => pred_forth_batch_use(U,V,bij,P,len,wvs,back(len,pred_fiber_vals(V,RenamedPred(U,V,bij,P),len,wvs))),
    wv1 => wv2 => wu1 => wu2 => same => r1 => r2 =>
      with_iso_rel(Unit,Unit,PredFiber<V,RenamedPred(U,V,bij,P)>,PredFiber<U,P>,
        Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),Embedding.point(PredFiber<U,P>),
        rcode,wv1,wu1,{pred_fiber_val(U,P,wu1) == pred_fiber_val(U,P,wu2) : U},r1,c1 => e1 =>
      with_iso_rel(Unit,Unit,PredFiber<V,RenamedPred(U,V,bij,P)>,PredFiber<U,P>,
        Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),Embedding.point(PredFiber<U,P>),
        rcode,wv2,wu2,{pred_fiber_val(U,P,wu1) == pred_fiber_val(U,P,wu2) : U},r2,c2 => e2 =>
        rel_congr_of(U,V,bij,pred_fiber_val(U,P,wu1),pred_fiber_val(U,P,wu2),
          pred_fiber_val(V,RenamedPred(U,V,bij,P),wv1),pred_fiber_val(V,RenamedPred(U,V,bij,P),wv2),
          unwrap_iso_witness(pred_rel_forth(U,V,bij,P,wv1,wu1),c1),
          unwrap_iso_witness(pred_rel_forth(U,V,bij,P,wv2,wu2),c2),
          same))),
    wv1 => wv2 => wu1 => wu2 => same => r1 => r2 =>
      with_iso_rel(Unit,Unit,PredFiber<V,RenamedPred(U,V,bij,P)>,PredFiber<U,P>,
        Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),Embedding.point(PredFiber<U,P>),
        rcode,wv1,wu1,{pred_fiber_val(V,RenamedPred(U,V,bij,P),wv1) == pred_fiber_val(V,RenamedPred(U,V,bij,P),wv2) : V},r1,c1 => e1 =>
      with_iso_rel(Unit,Unit,PredFiber<V,RenamedPred(U,V,bij,P)>,PredFiber<U,P>,
        Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),Embedding.point(PredFiber<U,P>),
        rcode,wv2,wu2,{pred_fiber_val(V,RenamedPred(U,V,bij,P),wv1) == pred_fiber_val(V,RenamedPred(U,V,bij,P),wv2) : V},r2,c2 => e2 =>
        rel_congr_to(U,V,bij,pred_fiber_val(U,P,wu1),pred_fiber_val(U,P,wu2),
          pred_fiber_val(V,RenamedPred(U,V,bij,P),wv1),pred_fiber_val(V,RenamedPred(U,V,bij,P),wv2),
          unwrap_iso_witness(pred_rel_forth(U,V,bij,P,wv1,wu1),c1),
          unwrap_iso_witness(pred_rel_forth(U,V,bij,P,wv2,wu2),c2),
          same)))
  }

def pred_fiber_emb_back(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    forth: BatchBijForth(U,V,bij)) ->
    Embedding.Embedding<PredFiber<U,P>,PredFiber<V,RenamedPred(U,V,bij,P)>,
      U,V,pred_fiber_key(U,P),pred_fiber_key(V,RenamedPred(U,V,bij,P))>:
  +rcode: Iso.Code<PredFiber<U,P>,PredFiber<V,RenamedPred(U,V,bij,P)>> =
    Iso.Code{pred_rel_back(U,V,bij,P)}
  Embedding.Embedding{
    rcode,
    len => wus => pred_back_batch_use(U,V,bij,P,len,wus,forth(len,pred_fiber_vals(U,P,len,wus))),
    wu1 => wu2 => wv1 => wv2 => same => r1 => r2 =>
      with_iso_rel(Unit,Unit,PredFiber<U,P>,PredFiber<V,RenamedPred(U,V,bij,P)>,
        Embedding.point(PredFiber<U,P>),Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),
        rcode,wu1,wv1,{pred_fiber_val(V,RenamedPred(U,V,bij,P),wv1) == pred_fiber_val(V,RenamedPred(U,V,bij,P),wv2) : V},r1,c1 => e1 =>
      with_iso_rel(Unit,Unit,PredFiber<U,P>,PredFiber<V,RenamedPred(U,V,bij,P)>,
        Embedding.point(PredFiber<U,P>),Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),
        rcode,wu2,wv2,{pred_fiber_val(V,RenamedPred(U,V,bij,P),wv1) == pred_fiber_val(V,RenamedPred(U,V,bij,P),wv2) : V},r2,c2 => e2 =>
        rel_congr_to(U,V,bij,pred_fiber_val(U,P,wu1),pred_fiber_val(U,P,wu2),
          pred_fiber_val(V,RenamedPred(U,V,bij,P),wv1),pred_fiber_val(V,RenamedPred(U,V,bij,P),wv2),
          unwrap_iso_witness(pred_rel_back(U,V,bij,P,wu1,wv1),c1),
          unwrap_iso_witness(pred_rel_back(U,V,bij,P,wu2,wv2),c2),
          same))),
    wu1 => wu2 => wv1 => wv2 => same => r1 => r2 =>
      with_iso_rel(Unit,Unit,PredFiber<U,P>,PredFiber<V,RenamedPred(U,V,bij,P)>,
        Embedding.point(PredFiber<U,P>),Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),
        rcode,wu1,wv1,{pred_fiber_val(U,P,wu1) == pred_fiber_val(U,P,wu2) : U},r1,c1 => e1 =>
      with_iso_rel(Unit,Unit,PredFiber<U,P>,PredFiber<V,RenamedPred(U,V,bij,P)>,
        Embedding.point(PredFiber<U,P>),Embedding.point(PredFiber<V,RenamedPred(U,V,bij,P)>),
        rcode,wu2,wv2,{pred_fiber_val(U,P,wu1) == pred_fiber_val(U,P,wu2) : U},r2,c2 => e2 =>
        rel_congr_of(U,V,bij,pred_fiber_val(U,P,wu1),pred_fiber_val(U,P,wu2),
          pred_fiber_val(V,RenamedPred(U,V,bij,P),wv1),pred_fiber_val(V,RenamedPred(U,V,bij,P),wv2),
          unwrap_iso_witness(pred_rel_back(U,V,bij,P,wu1,wv1),c1),
          unwrap_iso_witness(pred_rel_back(U,V,bij,P,wu2,wv2),c2),
          same)))
  }

def in_range_renamed_to(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    +range: Builtin.Range, bv: BijectionValid<U,V,bij>,
    bounds: Range.InRange(PredFiber<V,RenamedPred(U,V,bij,P)>,V,
      pred_fiber_key(V,RenamedPred(U,V,bij,P)),range)) ->
    Range.InRange(PredFiber<U,P>,U,pred_fiber_key(U,P),range):
  match bv:
    case BijectionValid{forth,back}:
      Range.transport(
        PredFiber<V,RenamedPred(U,V,bij,P)>,PredFiber<U,P>,V,U,
        pred_fiber_key(V,RenamedPred(U,V,bij,P)),pred_fiber_key(U,P),range,
        pred_fiber_emb_forth(U,V,bij,P,back),
        pred_fiber_emb_back(U,V,bij,P,forth),
        bounds)

def in_range_renamed_of(-U: Data, -V: Data, +bij: AmbientBijection<U,V>, -P: @-u: U -> Data,
    +range: Builtin.Range, bv: BijectionValid<U,V,bij>,
    bounds: Range.InRange(PredFiber<U,P>,U,pred_fiber_key(U,P),range)) ->
    Range.InRange(PredFiber<V,RenamedPred(U,V,bij,P)>,V,
      pred_fiber_key(V,RenamedPred(U,V,bij,P)),range):
  match bv:
    case BijectionValid{forth,back}:
      Range.transport(
        PredFiber<U,P>,PredFiber<V,RenamedPred(U,V,bij,P)>,U,V,
        pred_fiber_key(U,P),pred_fiber_key(V,RenamedPred(U,V,bij,P)),range,
        pred_fiber_emb_back(U,V,bij,P,forth),
        pred_fiber_emb_forth(U,V,bij,P,back),
        bounds)

# Transport of ContainsFiber and ChildFiber along rename(s, bij, root_v).
def cfiber_objs(-n: Nat, -X: Data, -sx: Configuration<n,X>, -d: Index.At(n), -p: X,
    +len: Nat, +ws: Finite.Vec(ContainsFiber<n,X,sx,d,p>,len)) -> Finite.Vec(X,len):
  match len:
    case 0n: Unit{}
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          Finite.Cell{contains_fiber_obj(n,X,sx,d,p,w),cfiber_objs(n,X,sx,d,p,q,wt)}

def cfiber_rel_to(-n: Nat, -U: Data, -V: Data, -s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, -root_v: V, -d: Index.At(n), -pu: U, -pv: V,
    wu: ContainsFiber<n,U,s,d,pu>,
    wv: ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>) -> Data:
  BijectionRel(U,V,bij,
    contains_fiber_obj(n,U,s,d,pu,wu),
    contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv))

def cfiber_rel_of(-n: Nat, -U: Data, -V: Data, -s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, -root_v: V, -d: Index.At(n), -pu: U, -pv: V,
    wv: ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
    wu: ContainsFiber<n,U,s,d,pu>) -> Data:
  BijectionRel(U,V,bij,
    contains_fiber_obj(n,U,s,d,pu,wu),
    contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv))

def cfiber_to_zip_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, +pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +q: Nat, +wu: ContainsFiber<n,U,s,d,pu>, +wut: Finite.Vec(ContainsFiber<n,U,s,d,pu>,q),
    +xv: V, +rx: BijectionRel(U,V,bij,contains_fiber_obj(n,U,s,d,pu,wu),xv),
    sub: Batch.ForwardAt(Unit,Unit,ContainsFiber<n,U,s,d,pu>,
      ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
      Embedding.point(ContainsFiber<n,U,s,d,pu>),
      Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
      Iso.Code{cfiber_rel_to(n,U,V,s,bij,root_v,d,pu,pv)},q,wut)) ->
    Batch.ForwardAt(Unit,Unit,ContainsFiber<n,U,s,d,pu>,
      ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
      Embedding.point(ContainsFiber<n,U,s,d,pu>),
      Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
      Iso.Code{cfiber_rel_to(n,U,V,s,bij,root_v,d,pu,pv)},1n+q,Finite.Cell{wu,wut}):
  match sub:
    case (wvt,rels):
      with_contains_fiber(n,U,s,d,pu,
        z => @+rx2: BijectionRel(U,V,bij,contains_fiber_obj(n,U,s,d,pu,z),xv) ->
          Batch.ForwardAt(Unit,Unit,ContainsFiber<n,U,s,d,pu>,
            ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
            Embedding.point(ContainsFiber<n,U,s,d,pu>),
            Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
            Iso.Code{cfiber_rel_to(n,U,V,s,bij,root_v,d,pu,pv)},1n+q,Finite.Cell{z,wut}),
        wu,
        xu => mem_u => rx2 =>
          (Finite.Cell{ContainsFiber{xv,contains_rel_to(n,U,V,s,bij,root_v,d,pu,xu,pv,xv,rp,rx2,mem_u)},wvt},
           Finite.Cell{Iso.Rel{Iso.Witness{rx2},Ends.Ends{{==},{==}}},rels}))(rx)

def cfiber_to_zip(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, +pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +len: Nat, +wus: Finite.Vec(ContainsFiber<n,U,s,d,pu>,len),
    +vs: Finite.Vec(V,len),
    vrel: VecBijectionRel(U,V,bij,len,cfiber_objs(n,U,s,d,pu,len,wus),vs)) ->
    Batch.ForwardAt(Unit,Unit,ContainsFiber<n,U,s,d,pu>,
      ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
      Embedding.point(ContainsFiber<n,U,s,d,pu>),
      Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
      Iso.Code{cfiber_rel_to(n,U,V,s,bij,root_v,d,pu,pv)},len,wus):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match wus:
        case Finite.Cell{wu,wut}:
          match vs:
            case Finite.Cell{xv,xvt}:
              match vrel:
                case Finite.Cell{rx,rxt}:
                  cfiber_to_zip_step(n,U,V,s,bij,root_v,d,pu,pv,rp,q,wu,wut,xv,rx,
                    cfiber_to_zip(n,U,V,s,bij,root_v,d,pu,pv,rp,q,wut,xvt,rxt))

def cfiber_to_batch_use(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, +pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +len: Nat, +wus: Finite.Vec(ContainsFiber<n,U,s,d,pu>,len),
    res: &vs: Finite.Vec(V,len) -> VecBijectionRel(U,V,bij,len,cfiber_objs(n,U,s,d,pu,len,wus),vs)) ->
    Batch.ForwardAt(Unit,Unit,ContainsFiber<n,U,s,d,pu>,
      ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
      Embedding.point(ContainsFiber<n,U,s,d,pu>),
      Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
      Iso.Code{cfiber_rel_to(n,U,V,s,bij,root_v,d,pu,pv)},len,wus):
  match res:
    case (vs,vrel): cfiber_to_zip(n,U,V,s,bij,root_v,d,pu,pv,rp,len,wus,vs,vrel)

def cfiber_of_zip_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, -pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +q: Nat, +wv: ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
    +wvt: Finite.Vec(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,q),
    +xu: U, +rx: BijectionRel(U,V,bij,xu,contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv)),
    sub: Batch.ForwardAt(Unit,Unit,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
      ContainsFiber<n,U,s,d,pu>,
      Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
      Embedding.point(ContainsFiber<n,U,s,d,pu>),
      Iso.Code{cfiber_rel_of(n,U,V,s,bij,root_v,d,pu,pv)},q,wvt)) ->
    Batch.ForwardAt(Unit,Unit,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
      ContainsFiber<n,U,s,d,pu>,
      Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
      Embedding.point(ContainsFiber<n,U,s,d,pu>),
      Iso.Code{cfiber_rel_of(n,U,V,s,bij,root_v,d,pu,pv)},1n+q,Finite.Cell{wv,wvt}):
  match sub:
    case (wut,rels):
      with_contains_fiber(n,V,rename(n,U,V,s,bij,root_v),d,pv,
        z => @+rx2: BijectionRel(U,V,bij,xu,contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,z)) ->
          Batch.ForwardAt(Unit,Unit,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
            ContainsFiber<n,U,s,d,pu>,
            Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
            Embedding.point(ContainsFiber<n,U,s,d,pu>),
            Iso.Code{cfiber_rel_of(n,U,V,s,bij,root_v,d,pu,pv)},1n+q,Finite.Cell{z,wvt}),
        wv,
        xv => mem_v => rx2 =>
          (Finite.Cell{ContainsFiber{xu,contains_rel_of(n,U,V,s,bij,root_v,d,pu,xu,pv,xv,rp,rx2,mem_v)},wut},
           Finite.Cell{Iso.Rel{Iso.Witness{rx2},Ends.Ends{{==},{==}}},rels}))(rx)

def cfiber_of_zip(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, -pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +len: Nat, +wvs: Finite.Vec(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,len),
    +us: Finite.Vec(U,len),
    vrel: VecBijectionRel(U,V,bij,len,us,cfiber_objs(n,V,rename(n,U,V,s,bij,root_v),d,pv,len,wvs))) ->
    Batch.ForwardAt(Unit,Unit,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
      ContainsFiber<n,U,s,d,pu>,
      Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
      Embedding.point(ContainsFiber<n,U,s,d,pu>),
      Iso.Code{cfiber_rel_of(n,U,V,s,bij,root_v,d,pu,pv)},len,wvs):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match wvs:
        case Finite.Cell{wv,wvt}:
          match us:
            case Finite.Cell{xu,xut}:
              match vrel:
                case Finite.Cell{rx,rxt}:
                  cfiber_of_zip_step(n,U,V,s,bij,root_v,d,pu,pv,rp,q,wv,wvt,xu,rx,
                    cfiber_of_zip(n,U,V,s,bij,root_v,d,pu,pv,rp,q,wvt,xut,rxt))

def cfiber_of_batch_use(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, -pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +len: Nat, +wvs: Finite.Vec(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,len),
    res: &us: Finite.Vec(U,len) -> VecBijectionRel(U,V,bij,len,us,cfiber_objs(n,V,rename(n,U,V,s,bij,root_v),d,pv,len,wvs))) ->
    Batch.ForwardAt(Unit,Unit,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
      ContainsFiber<n,U,s,d,pu>,
      Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
      Embedding.point(ContainsFiber<n,U,s,d,pu>),
      Iso.Code{cfiber_rel_of(n,U,V,s,bij,root_v,d,pu,pv)},len,wvs):
  match res:
    case (us,vrel): cfiber_of_zip(n,U,V,s,bij,root_v,d,pu,pv,rp,len,wvs,us,vrel)

def cfiber_emb_to(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, +pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv), forth: BatchBijForth(U,V,bij)) ->
    Embedding.Embedding<ContainsFiber<n,U,s,d,pu>,
      ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
      U,V,
      contains_fiber_key(n,U,s,d,pu),
      contains_fiber_key(n,V,rename(n,U,V,s,bij,root_v),d,pv)>:
  +rcode: Iso.Code<ContainsFiber<n,U,s,d,pu>,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>> =
    Iso.Code{cfiber_rel_to(n,U,V,s,bij,root_v,d,pu,pv)}
  Embedding.Embedding{
    rcode,
    len => wus => cfiber_to_batch_use(n,U,V,s,bij,root_v,d,pu,pv,rp,len,wus,
      forth(len,cfiber_objs(n,U,s,d,pu,len,wus))),
    wu1 => wu2 => wv1 => wv2 => same => r1 => r2 =>
      with_iso_rel(Unit,Unit,ContainsFiber<n,U,s,d,pu>,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
        Embedding.point(ContainsFiber<n,U,s,d,pu>),Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
        rcode,wu1,wv1,{contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv1) == contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv2) : V},r1,c1 => e1 =>
      with_iso_rel(Unit,Unit,ContainsFiber<n,U,s,d,pu>,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
        Embedding.point(ContainsFiber<n,U,s,d,pu>),Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
        rcode,wu2,wv2,{contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv1) == contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv2) : V},r2,c2 => e2 =>
        rel_congr_to(U,V,bij,contains_fiber_obj(n,U,s,d,pu,wu1),contains_fiber_obj(n,U,s,d,pu,wu2),
          contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv1),contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv2),
          unwrap_iso_witness(cfiber_rel_to(n,U,V,s,bij,root_v,d,pu,pv,wu1,wv1),c1),
          unwrap_iso_witness(cfiber_rel_to(n,U,V,s,bij,root_v,d,pu,pv,wu2,wv2),c2),
          same))),
    wu1 => wu2 => wv1 => wv2 => same => r1 => r2 =>
      with_iso_rel(Unit,Unit,ContainsFiber<n,U,s,d,pu>,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
        Embedding.point(ContainsFiber<n,U,s,d,pu>),Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
        rcode,wu1,wv1,{contains_fiber_obj(n,U,s,d,pu,wu1) == contains_fiber_obj(n,U,s,d,pu,wu2) : U},r1,c1 => e1 =>
      with_iso_rel(Unit,Unit,ContainsFiber<n,U,s,d,pu>,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
        Embedding.point(ContainsFiber<n,U,s,d,pu>),Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),
        rcode,wu2,wv2,{contains_fiber_obj(n,U,s,d,pu,wu1) == contains_fiber_obj(n,U,s,d,pu,wu2) : U},r2,c2 => e2 =>
        rel_congr_of(U,V,bij,contains_fiber_obj(n,U,s,d,pu,wu1),contains_fiber_obj(n,U,s,d,pu,wu2),
          contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv1),contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv2),
          unwrap_iso_witness(cfiber_rel_to(n,U,V,s,bij,root_v,d,pu,pv,wu1,wv1),c1),
          unwrap_iso_witness(cfiber_rel_to(n,U,V,s,bij,root_v,d,pu,pv,wu2,wv2),c2),
          same)))
  }

def cfiber_emb_of(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, -pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv), back: BatchBijBack(U,V,bij)) ->
    Embedding.Embedding<ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,
      ContainsFiber<n,U,s,d,pu>,
      V,U,
      contains_fiber_key(n,V,rename(n,U,V,s,bij,root_v),d,pv),
      contains_fiber_key(n,U,s,d,pu)>:
  +rcode: Iso.Code<ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,ContainsFiber<n,U,s,d,pu>> =
    Iso.Code{cfiber_rel_of(n,U,V,s,bij,root_v,d,pu,pv)}
  Embedding.Embedding{
    rcode,
    len => wvs => cfiber_of_batch_use(n,U,V,s,bij,root_v,d,pu,pv,rp,len,wvs,
      back(len,cfiber_objs(n,V,rename(n,U,V,s,bij,root_v),d,pv,len,wvs))),
    wv1 => wv2 => wu1 => wu2 => same => r1 => r2 =>
      with_iso_rel(Unit,Unit,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,ContainsFiber<n,U,s,d,pu>,
        Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),Embedding.point(ContainsFiber<n,U,s,d,pu>),
        rcode,wv1,wu1,{contains_fiber_obj(n,U,s,d,pu,wu1) == contains_fiber_obj(n,U,s,d,pu,wu2) : U},r1,c1 => e1 =>
      with_iso_rel(Unit,Unit,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,ContainsFiber<n,U,s,d,pu>,
        Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),Embedding.point(ContainsFiber<n,U,s,d,pu>),
        rcode,wv2,wu2,{contains_fiber_obj(n,U,s,d,pu,wu1) == contains_fiber_obj(n,U,s,d,pu,wu2) : U},r2,c2 => e2 =>
        rel_congr_of(U,V,bij,contains_fiber_obj(n,U,s,d,pu,wu1),contains_fiber_obj(n,U,s,d,pu,wu2),
          contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv1),contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv2),
          unwrap_iso_witness(cfiber_rel_of(n,U,V,s,bij,root_v,d,pu,pv,wv1,wu1),c1),
          unwrap_iso_witness(cfiber_rel_of(n,U,V,s,bij,root_v,d,pu,pv,wv2,wu2),c2),
          same))),
    wv1 => wv2 => wu1 => wu2 => same => r1 => r2 =>
      with_iso_rel(Unit,Unit,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,ContainsFiber<n,U,s,d,pu>,
        Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),Embedding.point(ContainsFiber<n,U,s,d,pu>),
        rcode,wv1,wu1,{contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv1) == contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv2) : V},r1,c1 => e1 =>
      with_iso_rel(Unit,Unit,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,ContainsFiber<n,U,s,d,pu>,
        Embedding.point(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>),Embedding.point(ContainsFiber<n,U,s,d,pu>),
        rcode,wv2,wu2,{contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv1) == contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv2) : V},r2,c2 => e2 =>
        rel_congr_to(U,V,bij,contains_fiber_obj(n,U,s,d,pu,wu1),contains_fiber_obj(n,U,s,d,pu,wu2),
          contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv1),contains_fiber_obj(n,V,rename(n,U,V,s,bij,root_v),d,pv,wv2),
          unwrap_iso_witness(cfiber_rel_of(n,U,V,s,bij,root_v,d,pu,pv,wv1,wu1),c1),
          unwrap_iso_witness(cfiber_rel_of(n,U,V,s,bij,root_v,d,pu,pv,wv2,wu2),c2),
          same)))
  }

def chfiber_objs(-n: Nat, -X: Data, -m: Core.Core<n>, -sx: Configuration<n,X>, -d: Index.At(n), -p: X,
    +len: Nat, +ws: Finite.Vec(ChildFiber<n,X,m,sx,d,p>,len)) -> Finite.Vec(X,len):
  match len:
    case 0n: Unit{}
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          Finite.Cell{child_fiber_obj(n,X,m,sx,d,p,w),chfiber_objs(n,X,m,sx,d,p,q,wt)}

def chfiber_rel_to(-n: Nat, -U: Data, -V: Data, -m: Core.Core<n>, -s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, -root_v: V, -d: Index.At(n), -pu: U, -pv: V,
    wu: ChildFiber<n,U,m,s,d,pu>,
    wv: ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>) -> Data:
  BijectionRel(U,V,bij,
    child_fiber_obj(n,U,m,s,d,pu,wu),
    child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv))

def chfiber_rel_of(-n: Nat, -U: Data, -V: Data, -m: Core.Core<n>, -s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, -root_v: V, -d: Index.At(n), -pu: U, -pv: V,
    wv: ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
    wu: ChildFiber<n,U,m,s,d,pu>) -> Data:
  BijectionRel(U,V,bij,
    child_fiber_obj(n,U,m,s,d,pu,wu),
    child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv))

def chfiber_to_zip_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, +pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +q: Nat, +wu: ChildFiber<n,U,m,s,d,pu>, +wut: Finite.Vec(ChildFiber<n,U,m,s,d,pu>,q),
    +xv: V, +rx: BijectionRel(U,V,bij,child_fiber_obj(n,U,m,s,d,pu,wu),xv),
    sub: Batch.ForwardAt(Unit,Unit,ChildFiber<n,U,m,s,d,pu>,
      ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
      Embedding.point(ChildFiber<n,U,m,s,d,pu>),
      Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
      Iso.Code{chfiber_rel_to(n,U,V,m,s,bij,root_v,d,pu,pv)},q,wut)) ->
    Batch.ForwardAt(Unit,Unit,ChildFiber<n,U,m,s,d,pu>,
      ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
      Embedding.point(ChildFiber<n,U,m,s,d,pu>),
      Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
      Iso.Code{chfiber_rel_to(n,U,V,m,s,bij,root_v,d,pu,pv)},1n+q,Finite.Cell{wu,wut}):
  match sub:
    case (wvt,rels):
      with_child_fiber(n,U,m,s,d,pu,
        z => @+rx2: BijectionRel(U,V,bij,child_fiber_obj(n,U,m,s,d,pu,z),xv) ->
          Batch.ForwardAt(Unit,Unit,ChildFiber<n,U,m,s,d,pu>,
            ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
            Embedding.point(ChildFiber<n,U,m,s,d,pu>),
            Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
            Iso.Code{chfiber_rel_to(n,U,V,m,s,bij,root_v,d,pu,pv)},1n+q,Finite.Cell{z,wut}),
        wu,
        c => xu => is_c => mem_u => rx2 =>
          (Finite.Cell{ChildFiber{c,xv,is_c,contains_rel_to(n,U,V,s,bij,root_v,c,pu,xu,pv,xv,rp,rx2,mem_u)},wvt},
           Finite.Cell{Iso.Rel{Iso.Witness{rx2},Ends.Ends{{==},{==}}},rels}))(rx)

def chfiber_to_zip(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, +pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +len: Nat, +wus: Finite.Vec(ChildFiber<n,U,m,s,d,pu>,len),
    +vs: Finite.Vec(V,len),
    vrel: VecBijectionRel(U,V,bij,len,chfiber_objs(n,U,m,s,d,pu,len,wus),vs)) ->
    Batch.ForwardAt(Unit,Unit,ChildFiber<n,U,m,s,d,pu>,
      ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
      Embedding.point(ChildFiber<n,U,m,s,d,pu>),
      Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
      Iso.Code{chfiber_rel_to(n,U,V,m,s,bij,root_v,d,pu,pv)},len,wus):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match wus:
        case Finite.Cell{wu,wut}:
          match vs:
            case Finite.Cell{xv,xvt}:
              match vrel:
                case Finite.Cell{rx,rxt}:
                  chfiber_to_zip_step(n,U,V,m,s,bij,root_v,d,pu,pv,rp,q,wu,wut,xv,rx,
                    chfiber_to_zip(n,U,V,m,s,bij,root_v,d,pu,pv,rp,q,wut,xvt,rxt))

def chfiber_to_batch_use(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, +pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +len: Nat, +wus: Finite.Vec(ChildFiber<n,U,m,s,d,pu>,len),
    res: &vs: Finite.Vec(V,len) -> VecBijectionRel(U,V,bij,len,chfiber_objs(n,U,m,s,d,pu,len,wus),vs)) ->
    Batch.ForwardAt(Unit,Unit,ChildFiber<n,U,m,s,d,pu>,
      ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
      Embedding.point(ChildFiber<n,U,m,s,d,pu>),
      Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
      Iso.Code{chfiber_rel_to(n,U,V,m,s,bij,root_v,d,pu,pv)},len,wus):
  match res:
    case (vs,vrel): chfiber_to_zip(n,U,V,m,s,bij,root_v,d,pu,pv,rp,len,wus,vs,vrel)

def chfiber_of_zip_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, -pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +q: Nat, +wv: ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
    +wvt: Finite.Vec(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,q),
    +xu: U, +rx: BijectionRel(U,V,bij,xu,child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv)),
    sub: Batch.ForwardAt(Unit,Unit,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
      ChildFiber<n,U,m,s,d,pu>,
      Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
      Embedding.point(ChildFiber<n,U,m,s,d,pu>),
      Iso.Code{chfiber_rel_of(n,U,V,m,s,bij,root_v,d,pu,pv)},q,wvt)) ->
    Batch.ForwardAt(Unit,Unit,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
      ChildFiber<n,U,m,s,d,pu>,
      Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
      Embedding.point(ChildFiber<n,U,m,s,d,pu>),
      Iso.Code{chfiber_rel_of(n,U,V,m,s,bij,root_v,d,pu,pv)},1n+q,Finite.Cell{wv,wvt}):
  match sub:
    case (wut,rels):
      with_child_fiber(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,
        z => @+rx2: BijectionRel(U,V,bij,xu,child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,z)) ->
          Batch.ForwardAt(Unit,Unit,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
            ChildFiber<n,U,m,s,d,pu>,
            Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
            Embedding.point(ChildFiber<n,U,m,s,d,pu>),
            Iso.Code{chfiber_rel_of(n,U,V,m,s,bij,root_v,d,pu,pv)},1n+q,Finite.Cell{z,wvt}),
        wv,
        c => xv => is_c => mem_v => rx2 =>
          (Finite.Cell{ChildFiber{c,xu,is_c,contains_rel_of(n,U,V,s,bij,root_v,c,pu,xu,pv,xv,rp,rx2,mem_v)},wut},
           Finite.Cell{Iso.Rel{Iso.Witness{rx2},Ends.Ends{{==},{==}}},rels}))(rx)

def chfiber_of_zip(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, -pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +len: Nat, +wvs: Finite.Vec(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,len),
    +us: Finite.Vec(U,len),
    vrel: VecBijectionRel(U,V,bij,len,us,chfiber_objs(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,len,wvs))) ->
    Batch.ForwardAt(Unit,Unit,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
      ChildFiber<n,U,m,s,d,pu>,
      Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
      Embedding.point(ChildFiber<n,U,m,s,d,pu>),
      Iso.Code{chfiber_rel_of(n,U,V,m,s,bij,root_v,d,pu,pv)},len,wvs):
  match len:
    case 0n: (Unit{},Unit{})
    case 1n+q:
      match wvs:
        case Finite.Cell{wv,wvt}:
          match us:
            case Finite.Cell{xu,xut}:
              match vrel:
                case Finite.Cell{rx,rxt}:
                  chfiber_of_zip_step(n,U,V,m,s,bij,root_v,d,pu,pv,rp,q,wv,wvt,xu,rx,
                    chfiber_of_zip(n,U,V,m,s,bij,root_v,d,pu,pv,rp,q,wvt,xut,rxt))

def chfiber_of_batch_use(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, -pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +len: Nat, +wvs: Finite.Vec(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,len),
    res: &us: Finite.Vec(U,len) -> VecBijectionRel(U,V,bij,len,us,chfiber_objs(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,len,wvs))) ->
    Batch.ForwardAt(Unit,Unit,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
      ChildFiber<n,U,m,s,d,pu>,
      Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
      Embedding.point(ChildFiber<n,U,m,s,d,pu>),
      Iso.Code{chfiber_rel_of(n,U,V,m,s,bij,root_v,d,pu,pv)},len,wvs):
  match res:
    case (us,vrel): chfiber_of_zip(n,U,V,m,s,bij,root_v,d,pu,pv,rp,len,wvs,us,vrel)

def chfiber_emb_to(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, +pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv), forth: BatchBijForth(U,V,bij)) ->
    Embedding.Embedding<ChildFiber<n,U,m,s,d,pu>,
      ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
      U,V,
      child_fiber_key(n,U,m,s,d,pu),
      child_fiber_key(n,V,m,rename(n,U,V,s,bij,root_v),d,pv)>:
  +rcode: Iso.Code<ChildFiber<n,U,m,s,d,pu>,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>> =
    Iso.Code{chfiber_rel_to(n,U,V,m,s,bij,root_v,d,pu,pv)}
  Embedding.Embedding{
    rcode,
    len => wus => chfiber_to_batch_use(n,U,V,m,s,bij,root_v,d,pu,pv,rp,len,wus,
      forth(len,chfiber_objs(n,U,m,s,d,pu,len,wus))),
    wu1 => wu2 => wv1 => wv2 => same => r1 => r2 =>
      with_iso_rel(Unit,Unit,ChildFiber<n,U,m,s,d,pu>,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
        Embedding.point(ChildFiber<n,U,m,s,d,pu>),Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
        rcode,wu1,wv1,{child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv1) == child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv2) : V},r1,c1 => e1 =>
      with_iso_rel(Unit,Unit,ChildFiber<n,U,m,s,d,pu>,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
        Embedding.point(ChildFiber<n,U,m,s,d,pu>),Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
        rcode,wu2,wv2,{child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv1) == child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv2) : V},r2,c2 => e2 =>
        rel_congr_to(U,V,bij,child_fiber_obj(n,U,m,s,d,pu,wu1),child_fiber_obj(n,U,m,s,d,pu,wu2),
          child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv1),child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv2),
          unwrap_iso_witness(chfiber_rel_to(n,U,V,m,s,bij,root_v,d,pu,pv,wu1,wv1),c1),
          unwrap_iso_witness(chfiber_rel_to(n,U,V,m,s,bij,root_v,d,pu,pv,wu2,wv2),c2),
          same))),
    wu1 => wu2 => wv1 => wv2 => same => r1 => r2 =>
      with_iso_rel(Unit,Unit,ChildFiber<n,U,m,s,d,pu>,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
        Embedding.point(ChildFiber<n,U,m,s,d,pu>),Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
        rcode,wu1,wv1,{child_fiber_obj(n,U,m,s,d,pu,wu1) == child_fiber_obj(n,U,m,s,d,pu,wu2) : U},r1,c1 => e1 =>
      with_iso_rel(Unit,Unit,ChildFiber<n,U,m,s,d,pu>,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
        Embedding.point(ChildFiber<n,U,m,s,d,pu>),Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),
        rcode,wu2,wv2,{child_fiber_obj(n,U,m,s,d,pu,wu1) == child_fiber_obj(n,U,m,s,d,pu,wu2) : U},r2,c2 => e2 =>
        rel_congr_of(U,V,bij,child_fiber_obj(n,U,m,s,d,pu,wu1),child_fiber_obj(n,U,m,s,d,pu,wu2),
          child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv1),child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv2),
          unwrap_iso_witness(chfiber_rel_to(n,U,V,m,s,bij,root_v,d,pu,pv,wu1,wv1),c1),
          unwrap_iso_witness(chfiber_rel_to(n,U,V,m,s,bij,root_v,d,pu,pv,wu2,wv2),c2),
          same)))
  }

def chfiber_emb_of(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -pu: U, -pv: V,
    +rp: BijectionRel(U,V,bij,pu,pv), back: BatchBijBack(U,V,bij)) ->
    Embedding.Embedding<ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,
      ChildFiber<n,U,m,s,d,pu>,
      V,U,
      child_fiber_key(n,V,m,rename(n,U,V,s,bij,root_v),d,pv),
      child_fiber_key(n,U,m,s,d,pu)>:
  +rcode: Iso.Code<ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,ChildFiber<n,U,m,s,d,pu>> =
    Iso.Code{chfiber_rel_of(n,U,V,m,s,bij,root_v,d,pu,pv)}
  Embedding.Embedding{
    rcode,
    len => wvs => chfiber_of_batch_use(n,U,V,m,s,bij,root_v,d,pu,pv,rp,len,wvs,
      back(len,chfiber_objs(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,len,wvs))),
    wv1 => wv2 => wu1 => wu2 => same => r1 => r2 =>
      with_iso_rel(Unit,Unit,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,ChildFiber<n,U,m,s,d,pu>,
        Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),Embedding.point(ChildFiber<n,U,m,s,d,pu>),
        rcode,wv1,wu1,{child_fiber_obj(n,U,m,s,d,pu,wu1) == child_fiber_obj(n,U,m,s,d,pu,wu2) : U},r1,c1 => e1 =>
      with_iso_rel(Unit,Unit,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,ChildFiber<n,U,m,s,d,pu>,
        Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),Embedding.point(ChildFiber<n,U,m,s,d,pu>),
        rcode,wv2,wu2,{child_fiber_obj(n,U,m,s,d,pu,wu1) == child_fiber_obj(n,U,m,s,d,pu,wu2) : U},r2,c2 => e2 =>
        rel_congr_of(U,V,bij,child_fiber_obj(n,U,m,s,d,pu,wu1),child_fiber_obj(n,U,m,s,d,pu,wu2),
          child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv1),child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv2),
          unwrap_iso_witness(chfiber_rel_of(n,U,V,m,s,bij,root_v,d,pu,pv,wv1,wu1),c1),
          unwrap_iso_witness(chfiber_rel_of(n,U,V,m,s,bij,root_v,d,pu,pv,wv2,wu2),c2),
          same))),
    wv1 => wv2 => wu1 => wu2 => same => r1 => r2 =>
      with_iso_rel(Unit,Unit,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,ChildFiber<n,U,m,s,d,pu>,
        Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),Embedding.point(ChildFiber<n,U,m,s,d,pu>),
        rcode,wv1,wu1,{child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv1) == child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv2) : V},r1,c1 => e1 =>
      with_iso_rel(Unit,Unit,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,ChildFiber<n,U,m,s,d,pu>,
        Embedding.point(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>),Embedding.point(ChildFiber<n,U,m,s,d,pu>),
        rcode,wv2,wu2,{child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv1) == child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv2) : V},r2,c2 => e2 =>
        rel_congr_to(U,V,bij,child_fiber_obj(n,U,m,s,d,pu,wu1),child_fiber_obj(n,U,m,s,d,pu,wu2),
          child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv1),child_fiber_obj(n,V,m,rename(n,U,V,s,bij,root_v),d,pv,wv2),
          unwrap_iso_witness(chfiber_rel_of(n,U,V,m,s,bij,root_v,d,pu,pv,wv1,wu1),c1),
          unwrap_iso_witness(chfiber_rel_of(n,U,V,m,s,bij,root_v,d,pu,pv,wv2,wu2),c2),
          same)))
  }

# Clause-by-clause forward & backward structural_rename equivalence.
def ctyped_to_res(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -pu: U, -xu: U, +pv: V, +xv: V,
    +rp: BijectionRel(U,V,bij,pu,pv), +rx: BijectionRel(U,V,bij,xu,xv),
    res: InHead(n,U,s,d,xu) & (&c: Index.At(n) -> ({Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,pu)))) ->
    (InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv) &
     (&c: Index.At(n) -> ({Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,V,rename(n,U,V,s,bij,root_v),c,pv)))):
  match res:
    case (hdx,(+c,(hpar,hcp))):
      (head_rel_to(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx),
       (c,(hpar,head_rel_to(n,U,V,s,bij,root_v,c,pu,pv,rp,hcp))))

def ctyped_to_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +pu: U, +xu: U, +pv: V, +xv: V,
    +rp: BijectionRel(U,V,bij,pu,pv), +rx: BijectionRel(U,V,bij,xu,xv),
    mc: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv,xv),
    ct: ContainsTyped(n,U,m,s)) ->
    (InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv) &
     (&c: Index.At(n) -> ({Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,V,rename(n,U,V,s,bij,root_v),c,pv)))):
  ctyped_to_res(n,U,V,m,s,bij,root_v,d,pu,xu,pv,xv,rp,rx,
    ct(d,pu,xu,contains_rel_of(n,U,V,s,bij,root_v,d,pu,xu,pv,xv,rp,rx,mc)))

def ctyped_to_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +pv: V, +xv: V,
    mc: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv,xv),
    ct: ContainsTyped(n,U,m,s),
    back_pair: &pu: U -> (&xu: U -> (BijectionRel(U,V,bij,pu,pv) & BijectionRel(U,V,bij,xu,xv)))) ->
    (InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv) &
     (&c: Index.At(n) -> ({Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,V,rename(n,U,V,s,bij,root_v),c,pv)))):
  match back_pair:
    case (pu,(xu,(rp,rx))):
      ctyped_to_go(n,U,V,m,s,bij,root_v,d,pu,xu,pv,xv,rp,rx,mc,ct)

def dtyped_to_res(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, -tu: U, +xv: V, +tv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +rt: BijectionRel(U,V,bij,tu,tv),
    res: InHead(n,U,s,d,xu) & (&c: Index.At(n) -> ({Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,tu)))) ->
    (InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv) &
     (&c: Index.At(n) -> ({Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,V,rename(n,U,V,s,bij,root_v),c,tv)))):
  match res:
    case (hdx,(+c,(htgt,hct))):
      (head_rel_to(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx),
       (c,(htgt,head_rel_to(n,U,V,s,bij,root_v,c,tu,tv,rt,hct))))

def dtyped_to_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +xu: U, +tu: U, +xv: V, +tv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +rt: BijectionRel(U,V,bij,tu,tv),
    md: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,tv),
    dt: DerefTyped(n,U,m,s)) ->
    (InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv) &
     (&c: Index.At(n) -> ({Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,V,rename(n,U,V,s,bij,root_v),c,tv)))):
  dtyped_to_res(n,U,V,m,s,bij,root_v,d,xu,tu,xv,tv,rx,rt,
    dt(d,xu,tu,deref_rel_of(n,U,V,s,bij,root_v,d,xu,tu,xv,tv,rx,rt,md)))

def dtyped_to_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +xv: V, +tv: V,
    md: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,tv),
    dt: DerefTyped(n,U,m,s),
    back_pair: &xu: U -> (&tu: U -> (BijectionRel(U,V,bij,xu,xv) & BijectionRel(U,V,bij,tu,tv)))) ->
    (InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv) &
     (&c: Index.At(n) -> ({Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,V,rename(n,U,V,s,bij,root_v),c,tv)))):
  match back_pair:
    case (xu,(tu,(rx,rt))):
      dtyped_to_go(n,U,V,m,s,bij,root_v,d,xu,tu,xv,tv,rx,rt,md,dt)

def rename_typed_to(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    b1: BatchBijBack(U,V,bij), b2: BatchBijBack(U,V,bij),
    typed: Typed(n,U,m,s)) -> Typed(n,V,m,rename(n,U,V,s,bij,root_v)):
  match typed:
    case (ct,dt):
      (d => pv => xv => mc => ctyped_to_step(n,U,V,m,s,bij,root_v,d,pv,xv,mc,ct,bij_back_two(U,V,bij,b1,pv,xv)),
       d => xv => tv => md => dtyped_to_step(n,U,V,m,s,bij,root_v,d,xv,tv,md,dt,bij_back_two(U,V,bij,b2,xv,tv)))

def ctyped_of_res(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -pu: U, -xu: U, -pv: V, -xv: V,
    +rp: BijectionRel(U,V,bij,pu,pv), +rx: BijectionRel(U,V,bij,xu,xv),
    res: InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv) &
      (&c: Index.At(n) -> ({Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,V,rename(n,U,V,s,bij,root_v),c,pv)))) ->
    (InHead(n,U,s,d,xu) &
     (&c: Index.At(n) -> ({Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,pu)))):
  match res:
    case (hdx,(+c,(hpar,hcp))):
      (head_rel_of(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx),
       (c,(hpar,head_rel_of(n,U,V,s,bij,root_v,c,pu,pv,rp,hcp))))

def ctyped_of_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +pu: U, +xu: U, +pv: V, +xv: V,
    +rp: BijectionRel(U,V,bij,pu,pv), +rx: BijectionRel(U,V,bij,xu,xv),
    mc: InContains(n,U,s,d,pu,xu),
    ct: ContainsTyped(n,V,m,rename(n,U,V,s,bij,root_v))) ->
    (InHead(n,U,s,d,xu) &
     (&c: Index.At(n) -> ({Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,pu)))):
  ctyped_of_res(n,U,V,m,s,bij,root_v,d,pu,xu,pv,xv,rp,rx,
    ct(d,pv,xv,contains_rel_to(n,U,V,s,bij,root_v,d,pu,xu,pv,xv,rp,rx,mc)))

def ctyped_of_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +pu: U, +xu: U,
    mc: InContains(n,U,s,d,pu,xu),
    ct: ContainsTyped(n,V,m,rename(n,U,V,s,bij,root_v)),
    forth_pair: &pv: V -> (&xv: V -> (BijectionRel(U,V,bij,pu,pv) & BijectionRel(U,V,bij,xu,xv)))) ->
    (InHead(n,U,s,d,xu) &
     (&c: Index.At(n) -> ({Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,pu)))):
  match forth_pair:
    case (pv,(xv,(rp,rx))):
      ctyped_of_go(n,U,V,m,s,bij,root_v,d,pu,xu,pv,xv,rp,rx,mc,ct)

def dtyped_of_res(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, -tu: U, -xv: V, -tv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +rt: BijectionRel(U,V,bij,tu,tv),
    res: InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv) &
      (&c: Index.At(n) -> ({Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,V,rename(n,U,V,s,bij,root_v),c,tv)))) ->
    (InHead(n,U,s,d,xu) &
     (&c: Index.At(n) -> ({Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,tu)))):
  match res:
    case (hdx,(+c,(htgt,hct))):
      (head_rel_of(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx),
       (c,(htgt,head_rel_of(n,U,V,s,bij,root_v,c,tu,tv,rt,hct))))

def dtyped_of_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +xu: U, +tu: U, +xv: V, +tv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +rt: BijectionRel(U,V,bij,tu,tv),
    md: InDeref(n,U,s,d,xu,tu),
    dt: DerefTyped(n,V,m,rename(n,U,V,s,bij,root_v))) ->
    (InHead(n,U,s,d,xu) &
     (&c: Index.At(n) -> ({Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,tu)))):
  dtyped_of_res(n,U,V,m,s,bij,root_v,d,xu,tu,xv,tv,rx,rt,
    dt(d,xv,tv,deref_rel_to(n,U,V,s,bij,root_v,d,xu,tu,xv,tv,rx,rt,md)))

def dtyped_of_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +xu: U, +tu: U,
    md: InDeref(n,U,s,d,xu,tu),
    dt: DerefTyped(n,V,m,rename(n,U,V,s,bij,root_v)),
    forth_pair: &xv: V -> (&tv: V -> (BijectionRel(U,V,bij,xu,xv) & BijectionRel(U,V,bij,tu,tv)))) ->
    (InHead(n,U,s,d,xu) &
     (&c: Index.At(n) -> ({Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,tu)))):
  match forth_pair:
    case (xv,(tv,(rx,rt))):
      dtyped_of_go(n,U,V,m,s,bij,root_v,d,xu,tu,xv,tv,rx,rt,md,dt)

def rename_typed_of(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    f1: BatchBijForth(U,V,bij), f2: BatchBijForth(U,V,bij),
    typed_v: Typed(n,V,m,rename(n,U,V,s,bij,root_v))) -> Typed(n,U,m,s):
  match typed_v:
    case (ct,dt):
      (d => pu => xu => mc => ctyped_of_step(n,U,V,m,s,bij,root_v,d,pu,xu,mc,ct,bij_forth_two(U,V,bij,f1,pu,xu)),
       d => xu => tu => md => dtyped_of_step(n,U,V,m,s,bij,root_v,d,xu,tu,md,dt,bij_forth_two(U,V,bij,f2,xu,tu)))

def ronly_to_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    +xu: U, -xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hxv_in: InHead(n,V,rename(n,U,V,s,bij,root_v),Core.core_root(n,m),xv),
    hr_only: @+z: U -> InHead(n,U,s,Core.core_root(n,m),z) -> {z == config_root(n,U,s) : U}) ->
    {xv == root_v : V}:
  rel_congr_to(U,V,bij,xu,config_root(n,U,s),xv,root_v,rx,hroot,
    hr_only(xu,head_rel_of(n,U,V,s,bij,root_v,Core.core_root(n,m),xu,xv,rx,hxv_in)))

def ronly_to_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    -xv: V, hxv_in: InHead(n,V,rename(n,U,V,s,bij,root_v),Core.core_root(n,m),xv),
    hr_only: @+z: U -> InHead(n,U,s,Core.core_root(n,m),z) -> {z == config_root(n,U,s) : U},
    back_x: &xu: U -> BijectionRel(U,V,bij,xu,xv)) -> {xv == root_v : V}:
  match back_x:
    case (xu,rx): ronly_to_go(n,U,V,m,s,bij,root_v,hroot,xu,xv,rx,hxv_in,hr_only)

def rcover_to_res(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    sp: Either<&1,&1,{xu == config_root(n,U,s) : U},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,U,s,d,xu))>) ->
    Either<&1,&1,{xv == root_v : V},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv))>:
  match sp:
    case Inl{heq}:
      Inl{rel_congr_to(U,V,bij,xu,config_root(n,U,s),xv,root_v,rx,hroot,heq)}
    case Inr{(+d,(hne,hdx))}:
      Inr{(d,(hne,head_rel_to(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx)))}

def rcover_to_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    +xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    cover: @+z: U -> Either<&1,&1,{z == config_root(n,U,s) : U},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,U,s,d,z))>) ->
    Either<&1,&1,{xv == root_v : V},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv))>:
  rcover_to_res(n,U,V,m,s,bij,root_v,hroot,xu,xv,rx,cover(xu))

def rcover_to_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    +xv: V,
    cover: @+z: U -> Either<&1,&1,{z == config_root(n,U,s) : U},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,U,s,d,z))>,
    back_x: &xu: U -> BijectionRel(U,V,bij,xu,xv)) ->
    Either<&1,&1,{xv == root_v : V},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv))>:
  match back_x:
    case (xu,rx): rcover_to_go(n,U,V,m,s,bij,root_v,hroot,xu,xv,rx,cover)

def rename_rooted_to(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    b1: BatchBijBack(U,V,bij), b2: BatchBijBack(U,V,bij),
    rooted: Rooted(n,U,m,s)) -> Rooted(n,V,m,rename(n,U,V,s,bij,root_v)):
  match rooted:
    case ((hr_in,hr_only),(no_nonroot,cover)):
      ((head_rel_to(n,U,V,s,bij,root_v,Core.core_root(n,m),config_root(n,U,s),root_v,hroot,hr_in),
        xv => hxv_in => ronly_to_step(n,U,V,m,s,bij,root_v,hroot,xv,hxv_in,hr_only,bij_back_one(U,V,bij,b1,xv))),
       (d => hne => hrv_in => no_nonroot(d,hne,head_rel_of(n,U,V,s,bij,root_v,d,config_root(n,U,s),root_v,hroot,hrv_in)),
        xv => rcover_to_step(n,U,V,m,s,bij,root_v,hroot,xv,cover,bij_back_one(U,V,bij,b2,xv))))

def ronly_of_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hxu_in: InHead(n,U,s,Core.core_root(n,m),xu),
    hr_only: @+z: V -> InHead(n,V,rename(n,U,V,s,bij,root_v),Core.core_root(n,m),z) -> {z == root_v : V}) ->
    {xu == config_root(n,U,s) : U}:
  rel_congr_of(U,V,bij,xu,config_root(n,U,s),xv,root_v,rx,hroot,
    hr_only(xv,head_rel_to(n,U,V,s,bij,root_v,Core.core_root(n,m),xu,xv,rx,hxu_in)))

def ronly_of_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    -xu: U, hxu_in: InHead(n,U,s,Core.core_root(n,m),xu),
    hr_only: @+z: V -> InHead(n,V,rename(n,U,V,s,bij,root_v),Core.core_root(n,m),z) -> {z == root_v : V},
    forth_x: &xv: V -> BijectionRel(U,V,bij,xu,xv)) -> {xu == config_root(n,U,s) : U}:
  match forth_x:
    case (xv,rx): ronly_of_go(n,U,V,m,s,bij,root_v,hroot,xu,xv,rx,hxu_in,hr_only)

def rcover_of_res(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    -xu: U, -xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    sp: Either<&1,&1,{xv == root_v : V},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv))>) ->
    Either<&1,&1,{xu == config_root(n,U,s) : U},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,U,s,d,xu))>:
  match sp:
    case Inl{heq}:
      Inl{rel_congr_of(U,V,bij,xu,config_root(n,U,s),xv,root_v,rx,hroot,heq)}
    case Inr{(+d,(hne,hdx))}:
      Inr{(d,(hne,head_rel_of(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx)))}

def rcover_of_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    cover: @+z: V -> Either<&1,&1,{z == root_v : V},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,V,rename(n,U,V,s,bij,root_v),d,z))>) ->
    Either<&1,&1,{xu == config_root(n,U,s) : U},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,U,s,d,xu))>:
  rcover_of_res(n,U,V,m,s,bij,root_v,hroot,xu,xv,rx,cover(xv))

def rcover_of_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    -xu: U,
    cover: @+z: V -> Either<&1,&1,{z == root_v : V},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,V,rename(n,U,V,s,bij,root_v),d,z))>,
    forth_x: &xv: V -> BijectionRel(U,V,bij,xu,xv)) ->
    Either<&1,&1,{xu == config_root(n,U,s) : U},
      &d: Index.At(n) -> (({d == Core.core_root(n,m) : Index.At(n)} -> Empty) & InHead(n,U,s,d,xu))>:
  match forth_x:
    case (xv,rx): rcover_of_go(n,U,V,m,s,bij,root_v,hroot,xu,xv,rx,cover)

def rename_rooted_of(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    f1: BatchBijForth(U,V,bij), f2: BatchBijForth(U,V,bij),
    rooted_v: Rooted(n,V,m,rename(n,U,V,s,bij,root_v))) -> Rooted(n,U,m,s):
  match rooted_v:
    case ((hr_in,hr_only),(no_nonroot,cover)):
      ((head_rel_of(n,U,V,s,bij,root_v,Core.core_root(n,m),config_root(n,U,s),root_v,hroot,hr_in),
        xu => hxu_in => ronly_of_step(n,U,V,m,s,bij,root_v,hroot,xu,hxu_in,hr_only,bij_forth_one(U,V,bij,f1,xu))),
       (d => hne => hru_in => no_nonroot(d,hne,head_rel_to(n,U,V,s,bij,root_v,d,config_root(n,U,s),root_v,hroot,hru_in)),
        xu => rcover_of_step(n,U,V,m,s,bij,root_v,hroot,xu,cover,bij_forth_one(U,V,bij,f2,xu))))

def inh_to_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    hsup: {Core.row_super(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    +xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hdx: InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv),
    inh: Inherits(n,U,m,s)) -> InHead(n,V,rename(n,U,V,s,bij,root_v),c,xv):
  head_rel_to(n,U,V,s,bij,root_v,c,xu,xv,rx,
    inh(d,c,hsup,xu,head_rel_of(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx)))

def inh_to_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    hsup: {Core.row_super(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    +xv: V, hdx: InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv),
    inh: Inherits(n,U,m,s),
    back_x: &xu: U -> BijectionRel(U,V,bij,xu,xv)) -> InHead(n,V,rename(n,U,V,s,bij,root_v),c,xv):
  match back_x:
    case (xu,rx): inh_to_go(n,U,V,m,s,bij,root_v,d,c,hsup,xu,xv,rx,hdx,inh)

def rename_inherits_to(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, b: BatchBijBack(U,V,bij),
    inh: Inherits(n,U,m,s)) -> Inherits(n,V,m,rename(n,U,V,s,bij,root_v)):
  d => c => hsup => xv => hdx => inh_to_step(n,U,V,m,s,bij,root_v,d,c,hsup,xv,hdx,inh,bij_back_one(U,V,bij,b,xv))

def inh_of_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    hsup: {Core.row_super(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hdx: InHead(n,U,s,d,xu),
    inh_v: Inherits(n,V,m,rename(n,U,V,s,bij,root_v))) -> InHead(n,U,s,c,xu):
  head_rel_of(n,U,V,s,bij,root_v,c,xu,xv,rx,
    inh_v(d,c,hsup,xv,head_rel_to(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx)))

def inh_of_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    hsup: {Core.row_super(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    -xu: U, hdx: InHead(n,U,s,d,xu),
    inh_v: Inherits(n,V,m,rename(n,U,V,s,bij,root_v)),
    forth_x: &xv: V -> BijectionRel(U,V,bij,xu,xv)) -> InHead(n,U,s,c,xu):
  match forth_x:
    case (xv,rx): inh_of_go(n,U,V,m,s,bij,root_v,d,c,hsup,xu,xv,rx,hdx,inh_v)

def rename_inherits_of(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, f: BatchBijForth(U,V,bij),
    inh_v: Inherits(n,V,m,rename(n,U,V,s,bij,root_v))) -> Inherits(n,U,m,s):
  d => c => hsup => xu => hdx => inh_of_step(n,U,V,m,s,bij,root_v,d,c,hsup,xu,hdx,inh_v,bij_forth_one(U,V,bij,f,xu))

def abscov_to_res(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    wit: &c: Index.At(n) -> ({Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,xu))) ->
    (&c: Index.At(n) -> ({Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} & InHead(n,V,rename(n,U,V,s,bij,root_v),c,xv))):
  match wit:
    case (+c,(hsup,hcx)):
      (c,(hsup,head_rel_to(n,U,V,s,bij,root_v,c,xu,xv,rx,hcx)))

def abscov_to_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hdx: InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv),
    cov: AbstractCoverAt(n,U,m,s,d)) ->
    (&c: Index.At(n) -> ({Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} & InHead(n,V,rename(n,U,V,s,bij,root_v),c,xv))):
  abscov_to_res(n,U,V,m,s,bij,root_v,d,xu,xv,rx,
    cov(xu,head_rel_of(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx)))

def abscov_to_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +xv: V,
    hdx: InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv),
    cov: AbstractCoverAt(n,U,m,s,d),
    back_x: &xu: U -> BijectionRel(U,V,bij,xu,xv)) ->
    (&c: Index.At(n) -> ({Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} & InHead(n,V,rename(n,U,V,s,bij,root_v),c,xv))):
  match back_x:
    case (xu,rx): abscov_to_go(n,U,V,m,s,bij,root_v,d,xu,xv,rx,hdx,cov)

def absdisj_to_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n), +e: Index.At(n),
    hc: {Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>},
    he: {Core.row_super(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>},
    hne: {c == e : Index.At(n)} -> Empty,
    +xu: U, -xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hcx: InHead(n,V,rename(n,U,V,s,bij,root_v),c,xv),
    hex: InHead(n,V,rename(n,U,V,s,bij,root_v),e,xv),
    disj: AbstractDisjointAt(n,U,m,s,d)) -> Empty:
  disj(c,e,hc,he,hne,xu,
    head_rel_of(n,U,V,s,bij,root_v,c,xu,xv,rx,hcx),
    head_rel_of(n,U,V,s,bij,root_v,e,xu,xv,rx,hex))

def absdisj_to_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n), +e: Index.At(n),
    hc: {Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>},
    he: {Core.row_super(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>},
    hne: {c == e : Index.At(n)} -> Empty,
    -xv: V,
    hcx: InHead(n,V,rename(n,U,V,s,bij,root_v),c,xv),
    hex: InHead(n,V,rename(n,U,V,s,bij,root_v),e,xv),
    disj: AbstractDisjointAt(n,U,m,s,d),
    back_x: &xu: U -> BijectionRel(U,V,bij,xu,xv)) -> Empty:
  match back_x:
    case (xu,rx): absdisj_to_go(n,U,V,m,s,bij,root_v,d,c,e,hc,he,hne,xu,xv,rx,hcx,hex,disj)

def rename_abstracts_to_part(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    b1: BatchBijBack(U,V,bij), b2: BatchBijBack(U,V,bij),
    pair: AbstractCoverAt(n,U,m,s,d) & AbstractDisjointAt(n,U,m,s,d)) ->
    (AbstractCoverAt(n,V,m,rename(n,U,V,s,bij,root_v),d) & AbstractDisjointAt(n,V,m,rename(n,U,V,s,bij,root_v),d)):
  match pair:
    case (cov,disj):
      (xv => hdx => abscov_to_step(n,U,V,m,s,bij,root_v,d,xv,hdx,cov,bij_back_one(U,V,bij,b1,xv)),
       c => e => hc => he => hne => xv => hcx => hex =>
         absdisj_to_step(n,U,V,m,s,bij,root_v,d,c,e,hc,he,hne,xv,hcx,hex,disj,bij_back_one(U,V,bij,b2,xv)))

def rename_abstracts_to(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    b1: BatchBijBack(U,V,bij), b2: BatchBijBack(U,V,bij),
    abs_u: Abstracts(n,U,m,s)) -> Abstracts(n,V,m,rename(n,U,V,s,bij,root_v)):
  d => habs => rename_abstracts_to_part(n,U,V,m,s,bij,root_v,d,b1,b2,abs_u(d,habs))

def abscov_of_res(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, -xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    wit: &c: Index.At(n) -> ({Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} & InHead(n,V,rename(n,U,V,s,bij,root_v),c,xv))) ->
    (&c: Index.At(n) -> ({Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,xu))):
  match wit:
    case (+c,(hsup,hcx)):
      (c,(hsup,head_rel_of(n,U,V,s,bij,root_v,c,xu,xv,rx,hcx)))

def abscov_of_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hdx: InHead(n,U,s,d,xu),
    cov: AbstractCoverAt(n,V,m,rename(n,U,V,s,bij,root_v),d)) ->
    (&c: Index.At(n) -> ({Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,xu))):
  abscov_of_res(n,U,V,m,s,bij,root_v,d,xu,xv,rx,
    cov(xv,head_rel_to(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx)))

def abscov_of_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), -xu: U,
    hdx: InHead(n,U,s,d,xu),
    cov: AbstractCoverAt(n,V,m,rename(n,U,V,s,bij,root_v),d),
    forth_x: &xv: V -> BijectionRel(U,V,bij,xu,xv)) ->
    (&c: Index.At(n) -> ({Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>} & InHead(n,U,s,c,xu))):
  match forth_x:
    case (xv,rx): abscov_of_go(n,U,V,m,s,bij,root_v,d,xu,xv,rx,hdx,cov)

def absdisj_of_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n), +e: Index.At(n),
    hc: {Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>},
    he: {Core.row_super(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>},
    hne: {c == e : Index.At(n)} -> Empty,
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hcx: InHead(n,U,s,c,xu),
    hex: InHead(n,U,s,e,xu),
    disj: AbstractDisjointAt(n,V,m,rename(n,U,V,s,bij,root_v),d)) -> Empty:
  disj(c,e,hc,he,hne,xv,
    head_rel_to(n,U,V,s,bij,root_v,c,xu,xv,rx,hcx),
    head_rel_to(n,U,V,s,bij,root_v,e,xu,xv,rx,hex))

def absdisj_of_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n), +e: Index.At(n),
    hc: {Core.row_super(n,m,c) == Some{d} : Maybe<&2,Index.At(n)>},
    he: {Core.row_super(n,m,e) == Some{d} : Maybe<&2,Index.At(n)>},
    hne: {c == e : Index.At(n)} -> Empty,
    -xu: U,
    hcx: InHead(n,U,s,c,xu),
    hex: InHead(n,U,s,e,xu),
    disj: AbstractDisjointAt(n,V,m,rename(n,U,V,s,bij,root_v),d),
    forth_x: &xv: V -> BijectionRel(U,V,bij,xu,xv)) -> Empty:
  match forth_x:
    case (xv,rx): absdisj_of_go(n,U,V,m,s,bij,root_v,d,c,e,hc,he,hne,xu,xv,rx,hcx,hex,disj)

def rename_abstracts_of_part(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    f1: BatchBijForth(U,V,bij), f2: BatchBijForth(U,V,bij),
    pair: AbstractCoverAt(n,V,m,rename(n,U,V,s,bij,root_v),d) & AbstractDisjointAt(n,V,m,rename(n,U,V,s,bij,root_v),d)) ->
    (AbstractCoverAt(n,U,m,s,d) & AbstractDisjointAt(n,U,m,s,d)):
  match pair:
    case (cov,disj):
      (xu => hdx => abscov_of_step(n,U,V,m,s,bij,root_v,d,xu,hdx,cov,bij_forth_one(U,V,bij,f1,xu)),
       c => e => hc => he => hne => xu => hcx => hex =>
         absdisj_of_step(n,U,V,m,s,bij,root_v,d,c,e,hc,he,hne,xu,hcx,hex,disj,bij_forth_one(U,V,bij,f2,xu)))

def rename_abstracts_of(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    f1: BatchBijForth(U,V,bij), f2: BatchBijForth(U,V,bij),
    abs_v: Abstracts(n,V,m,rename(n,U,V,s,bij,root_v))) -> Abstracts(n,U,m,s):
  d => habs => rename_abstracts_of_part(n,U,V,m,s,bij,root_v,d,f1,f2,abs_v(d,habs))

def uparent_uniq_to_go(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, -xv: V, +pu1: U, +pu2: U, -pv1: V, -pv2: V,
    +rx: BijectionRel(U,V,bij,xu,xv),
    +rp1: BijectionRel(U,V,bij,pu1,pv1), +rp2: BijectionRel(U,V,bij,pu2,pv2),
    hcont1: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv1,xv),
    hcont2: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv2,xv),
    uniq: @+p1: U -> @+p2: U -> InContains(n,U,s,d,p1,xu) -> InContains(n,U,s,d,p2,xu) -> {p1 == p2 : U}) ->
    {pv1 == pv2 : V}:
  rel_congr_to(U,V,bij,pu1,pu2,pv1,pv2,rp1,rp2,
    uniq(pu1,pu2,
      contains_rel_of(n,U,V,s,bij,root_v,d,pu1,xu,pv1,xv,rp1,rx,hcont1),
      contains_rel_of(n,U,V,s,bij,root_v,d,pu2,xu,pv2,xv,rp2,rx,hcont2)))

def uparent_uniq_to_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, -xv: V, -pv1: V, -pv2: V,
    +rx: BijectionRel(U,V,bij,xu,xv),
    hcont1: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv1,xv),
    hcont2: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv2,xv),
    uniq: @+p1: U -> @+p2: U -> InContains(n,U,s,d,p1,xu) -> InContains(n,U,s,d,p2,xu) -> {p1 == p2 : U},
    back2: &pu1: U -> (&pu2: U -> (BijectionRel(U,V,bij,pu1,pv1) & BijectionRel(U,V,bij,pu2,pv2)))) ->
    {pv1 == pv2 : V}:
  match back2:
    case (pu1,(pu2,(rp1,rp2))):
      uparent_uniq_to_go(n,U,V,s,bij,root_v,d,xu,xv,pu1,pu2,pv1,pv2,rx,rp1,rp2,hcont1,hcont2,uniq)

def uparent_to_pv_go(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -pu: U, +pv: V, -xu: U, +xv: V,
    +rp: BijectionRel(U,V,bij,pu,pv), +rx: BijectionRel(U,V,bij,xu,xv),
    hcont: InContains(n,U,s,d,pu,xu),
    uniq: @+p1: U -> @+p2: U -> InContains(n,U,s,d,p1,xu) -> InContains(n,U,s,d,p2,xu) -> {p1 == p2 : U},
    b_uniq: BatchBijBack(U,V,bij)) -> UniqueParent(n,V,rename(n,U,V,s,bij,root_v),d,xv):
  (pv,
   (contains_rel_to(n,U,V,s,bij,root_v,d,pu,xu,pv,xv,rp,rx,hcont),
    pv1 => pv2 => hcont1 => hcont2 =>
      uparent_uniq_to_step(n,U,V,s,bij,root_v,d,xu,xv,pv1,pv2,rx,hcont1,hcont2,uniq,
        bij_back_two(U,V,bij,b_uniq,pv1,pv2))))

def uparent_to_pv_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -pu: U, -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hcont: InContains(n,U,s,d,pu,xu),
    uniq: @+p1: U -> @+p2: U -> InContains(n,U,s,d,p1,xu) -> InContains(n,U,s,d,p2,xu) -> {p1 == p2 : U},
    b_uniq: BatchBijBack(U,V,bij),
    forth_p: &pv: V -> BijectionRel(U,V,bij,pu,pv)) -> UniqueParent(n,V,rename(n,U,V,s,bij,root_v),d,xv):
  match forth_p:
    case (pv,rp): uparent_to_pv_go(n,U,V,s,bij,root_v,d,pu,pv,xu,xv,rp,rx,hcont,uniq,b_uniq)

def uparent_to_res(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    f_p: BatchBijForth(U,V,bij), b_uniq: BatchBijBack(U,V,bij),
    up: UniqueParent(n,U,s,d,xu)) -> UniqueParent(n,V,rename(n,U,V,s,bij,root_v),d,xv):
  match up:
    case (pu,(hcont,uniq)):
      uparent_to_pv_step(n,U,V,s,bij,root_v,d,pu,xu,xv,rx,hcont,uniq,b_uniq,bij_forth_one(U,V,bij,f_p,pu))

def uparent_to_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    hpar: {Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    +xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hdx: InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv),
    f_p: BatchBijForth(U,V,bij), b_uniq: BatchBijBack(U,V,bij),
    pars: Parents(n,U,m,s)) -> UniqueParent(n,V,rename(n,U,V,s,bij,root_v),d,xv):
  uparent_to_res(n,U,V,s,bij,root_v,d,xu,xv,rx,f_p,b_uniq,
    pars(d,c,hpar,xu,head_rel_of(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx)))

def uparent_to_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    hpar: {Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    +xv: V, hdx: InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv),
    f_p: BatchBijForth(U,V,bij), b_uniq: BatchBijBack(U,V,bij),
    pars: Parents(n,U,m,s),
    back_x: &xu: U -> BijectionRel(U,V,bij,xu,xv)) -> UniqueParent(n,V,rename(n,U,V,s,bij,root_v),d,xv):
  match back_x:
    case (xu,rx): uparent_to_go(n,U,V,m,s,bij,root_v,d,c,hpar,xu,xv,rx,hdx,f_p,b_uniq,pars)

def rename_parents_to(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    b_x: BatchBijBack(U,V,bij), f_p: BatchBijForth(U,V,bij), b_uniq: BatchBijBack(U,V,bij),
    pars: Parents(n,U,m,s)) -> Parents(n,V,m,rename(n,U,V,s,bij,root_v)):
  d => c => hpar => xv => hdx =>
    uparent_to_step(n,U,V,m,s,bij,root_v,d,c,hpar,xv,hdx,f_p,b_uniq,pars,bij_back_one(U,V,bij,b_x,xv))

def uparent_uniq_of_go(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, +xv: V, -pu1: U, -pu2: U, +pv1: V, +pv2: V,
    +rx: BijectionRel(U,V,bij,xu,xv),
    +rp1: BijectionRel(U,V,bij,pu1,pv1), +rp2: BijectionRel(U,V,bij,pu2,pv2),
    hcont1: InContains(n,U,s,d,pu1,xu),
    hcont2: InContains(n,U,s,d,pu2,xu),
    uniq: @+p1: V -> @+p2: V -> InContains(n,V,rename(n,U,V,s,bij,root_v),d,p1,xv) ->
      InContains(n,V,rename(n,U,V,s,bij,root_v),d,p2,xv) -> {p1 == p2 : V}) ->
    {pu1 == pu2 : U}:
  rel_congr_of(U,V,bij,pu1,pu2,pv1,pv2,rp1,rp2,
    uniq(pv1,pv2,
      contains_rel_to(n,U,V,s,bij,root_v,d,pu1,xu,pv1,xv,rp1,rx,hcont1),
      contains_rel_to(n,U,V,s,bij,root_v,d,pu2,xu,pv2,xv,rp2,rx,hcont2)))

def uparent_uniq_of_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, +xv: V, -pu1: U, -pu2: U,
    +rx: BijectionRel(U,V,bij,xu,xv),
    hcont1: InContains(n,U,s,d,pu1,xu),
    hcont2: InContains(n,U,s,d,pu2,xu),
    uniq: @+p1: V -> @+p2: V -> InContains(n,V,rename(n,U,V,s,bij,root_v),d,p1,xv) ->
      InContains(n,V,rename(n,U,V,s,bij,root_v),d,p2,xv) -> {p1 == p2 : V},
    forth2: &pv1: V -> (&pv2: V -> (BijectionRel(U,V,bij,pu1,pv1) & BijectionRel(U,V,bij,pu2,pv2)))) ->
    {pu1 == pu2 : U}:
  match forth2:
    case (pv1,(pv2,(rp1,rp2))):
      uparent_uniq_of_go(n,U,V,s,bij,root_v,d,xu,xv,pu1,pu2,pv1,pv2,rx,rp1,rp2,hcont1,hcont2,uniq)

def uparent_of_pu_go(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +pu: U, -pv: V, -xu: U, +xv: V,
    +rp: BijectionRel(U,V,bij,pu,pv), +rx: BijectionRel(U,V,bij,xu,xv),
    hcont: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv,xv),
    uniq: @+p1: V -> @+p2: V -> InContains(n,V,rename(n,U,V,s,bij,root_v),d,p1,xv) ->
      InContains(n,V,rename(n,U,V,s,bij,root_v),d,p2,xv) -> {p1 == p2 : V},
    f_uniq: BatchBijForth(U,V,bij)) -> UniqueParent(n,U,s,d,xu):
  (pu,
   (contains_rel_of(n,U,V,s,bij,root_v,d,pu,xu,pv,xv,rp,rx,hcont),
    pu1 => pu2 => hcont1 => hcont2 =>
      uparent_uniq_of_step(n,U,V,s,bij,root_v,d,xu,xv,pu1,pu2,rx,hcont1,hcont2,uniq,
        bij_forth_two(U,V,bij,f_uniq,pu1,pu2))))

def uparent_of_pu_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -pv: V, -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hcont: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv,xv),
    uniq: @+p1: V -> @+p2: V -> InContains(n,V,rename(n,U,V,s,bij,root_v),d,p1,xv) ->
      InContains(n,V,rename(n,U,V,s,bij,root_v),d,p2,xv) -> {p1 == p2 : V},
    f_uniq: BatchBijForth(U,V,bij),
    back_p: &pu: U -> BijectionRel(U,V,bij,pu,pv)) -> UniqueParent(n,U,s,d,xu):
  match back_p:
    case (pu,rp): uparent_of_pu_go(n,U,V,s,bij,root_v,d,pu,pv,xu,xv,rp,rx,hcont,uniq,f_uniq)

def uparent_of_res(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    b_p: BatchBijBack(U,V,bij), f_uniq: BatchBijForth(U,V,bij),
    up: UniqueParent(n,V,rename(n,U,V,s,bij,root_v),d,xv)) -> UniqueParent(n,U,s,d,xu):
  match up:
    case (pv,(hcont,uniq)):
      uparent_of_pu_step(n,U,V,s,bij,root_v,d,pv,xu,xv,rx,hcont,uniq,f_uniq,bij_back_one(U,V,bij,b_p,pv))

def uparent_of_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    hpar: {Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hdx: InHead(n,U,s,d,xu),
    b_p: BatchBijBack(U,V,bij), f_uniq: BatchBijForth(U,V,bij),
    pars_v: Parents(n,V,m,rename(n,U,V,s,bij,root_v))) -> UniqueParent(n,U,s,d,xu):
  uparent_of_res(n,U,V,s,bij,root_v,d,xu,xv,rx,b_p,f_uniq,
    pars_v(d,c,hpar,xv,head_rel_to(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx)))

def uparent_of_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    hpar: {Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    -xu: U, hdx: InHead(n,U,s,d,xu),
    b_p: BatchBijBack(U,V,bij), f_uniq: BatchBijForth(U,V,bij),
    pars_v: Parents(n,V,m,rename(n,U,V,s,bij,root_v)),
    forth_x: &xv: V -> BijectionRel(U,V,bij,xu,xv)) -> UniqueParent(n,U,s,d,xu):
  match forth_x:
    case (xv,rx): uparent_of_go(n,U,V,m,s,bij,root_v,d,c,hpar,xu,xv,rx,hdx,b_p,f_uniq,pars_v)

def rename_parents_of(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    f_x: BatchBijForth(U,V,bij), b_p: BatchBijBack(U,V,bij), f_uniq: BatchBijForth(U,V,bij),
    pars_v: Parents(n,V,m,rename(n,U,V,s,bij,root_v))) -> Parents(n,U,m,s):
  d => c => hpar => xu => hdx =>
    uparent_of_step(n,U,V,m,s,bij,root_v,d,c,hpar,xu,hdx,b_p,f_uniq,pars_v,bij_forth_one(U,V,bij,f_x,xu))

def uderef_uniq_to_go(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, -xv: V, +tu1: U, +tu2: U, -tv1: V, -tv2: V,
    +rx: BijectionRel(U,V,bij,xu,xv),
    +rt1: BijectionRel(U,V,bij,tu1,tv1), +rt2: BijectionRel(U,V,bij,tu2,tv2),
    hder1: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,tv1),
    hder2: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,tv2),
    uniq: @+t1: U -> @+t2: U -> InDeref(n,U,s,d,xu,t1) -> InDeref(n,U,s,d,xu,t2) -> {t1 == t2 : U}) ->
    {tv1 == tv2 : V}:
  rel_congr_to(U,V,bij,tu1,tu2,tv1,tv2,rt1,rt2,
    uniq(tu1,tu2,
      deref_rel_of(n,U,V,s,bij,root_v,d,xu,tu1,xv,tv1,rx,rt1,hder1),
      deref_rel_of(n,U,V,s,bij,root_v,d,xu,tu2,xv,tv2,rx,rt2,hder2)))

def uderef_uniq_to_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, -xv: V, -tv1: V, -tv2: V,
    +rx: BijectionRel(U,V,bij,xu,xv),
    hder1: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,tv1),
    hder2: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,tv2),
    uniq: @+t1: U -> @+t2: U -> InDeref(n,U,s,d,xu,t1) -> InDeref(n,U,s,d,xu,t2) -> {t1 == t2 : U},
    back2: &tu1: U -> (&tu2: U -> (BijectionRel(U,V,bij,tu1,tv1) & BijectionRel(U,V,bij,tu2,tv2)))) ->
    {tv1 == tv2 : V}:
  match back2:
    case (tu1,(tu2,(rt1,rt2))):
      uderef_uniq_to_go(n,U,V,s,bij,root_v,d,xu,xv,tu1,tu2,tv1,tv2,rx,rt1,rt2,hder1,hder2,uniq)

def uderef_to_tv_go(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -tu: U, +tv: V, -xu: U, +xv: V,
    +rt: BijectionRel(U,V,bij,tu,tv), +rx: BijectionRel(U,V,bij,xu,xv),
    hder: InDeref(n,U,s,d,xu,tu),
    uniq: @+t1: U -> @+t2: U -> InDeref(n,U,s,d,xu,t1) -> InDeref(n,U,s,d,xu,t2) -> {t1 == t2 : U},
    b_uniq: BatchBijBack(U,V,bij)) -> UniqueDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv):
  (tv,
   (deref_rel_to(n,U,V,s,bij,root_v,d,xu,tu,xv,tv,rx,rt,hder),
    tv1 => tv2 => hder1 => hder2 =>
      uderef_uniq_to_step(n,U,V,s,bij,root_v,d,xu,xv,tv1,tv2,rx,hder1,hder2,uniq,
        bij_back_two(U,V,bij,b_uniq,tv1,tv2))))

def uderef_to_tv_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -tu: U, -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hder: InDeref(n,U,s,d,xu,tu),
    uniq: @+t1: U -> @+t2: U -> InDeref(n,U,s,d,xu,t1) -> InDeref(n,U,s,d,xu,t2) -> {t1 == t2 : U},
    b_uniq: BatchBijBack(U,V,bij),
    forth_t: &tv: V -> BijectionRel(U,V,bij,tu,tv)) -> UniqueDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv):
  match forth_t:
    case (tv,rt): uderef_to_tv_go(n,U,V,s,bij,root_v,d,tu,tv,xu,xv,rt,rx,hder,uniq,b_uniq)

def uderef_to_res(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    f_t: BatchBijForth(U,V,bij), b_uniq: BatchBijBack(U,V,bij),
    ud: UniqueDeref(n,U,s,d,xu)) -> UniqueDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv):
  match ud:
    case (tu,(hder,uniq)):
      uderef_to_tv_step(n,U,V,s,bij,root_v,d,tu,xu,xv,rx,hder,uniq,b_uniq,bij_forth_one(U,V,bij,f_t,tu))

def uderef_to_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    htgt: {Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    +xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hdx: InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv),
    f_t: BatchBijForth(U,V,bij), b_uniq: BatchBijBack(U,V,bij),
    refs: References(n,U,m,s)) -> UniqueDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv):
  uderef_to_res(n,U,V,s,bij,root_v,d,xu,xv,rx,f_t,b_uniq,
    refs(d,c,htgt,xu,head_rel_of(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx)))

def uderef_to_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    htgt: {Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    +xv: V, hdx: InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv),
    f_t: BatchBijForth(U,V,bij), b_uniq: BatchBijBack(U,V,bij),
    refs: References(n,U,m,s),
    back_x: &xu: U -> BijectionRel(U,V,bij,xu,xv)) -> UniqueDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv):
  match back_x:
    case (xu,rx): uderef_to_go(n,U,V,m,s,bij,root_v,d,c,htgt,xu,xv,rx,hdx,f_t,b_uniq,refs)

def rename_references_to(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    b_x: BatchBijBack(U,V,bij), f_t: BatchBijForth(U,V,bij), b_uniq: BatchBijBack(U,V,bij),
    refs: References(n,U,m,s)) -> References(n,V,m,rename(n,U,V,s,bij,root_v)):
  d => c => htgt => xv => hdx =>
    uderef_to_step(n,U,V,m,s,bij,root_v,d,c,htgt,xv,hdx,f_t,b_uniq,refs,bij_back_one(U,V,bij,b_x,xv))

def uderef_uniq_of_go(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, +xv: V, -tu1: U, -tu2: U, +tv1: V, +tv2: V,
    +rx: BijectionRel(U,V,bij,xu,xv),
    +rt1: BijectionRel(U,V,bij,tu1,tv1), +rt2: BijectionRel(U,V,bij,tu2,tv2),
    hder1: InDeref(n,U,s,d,xu,tu1),
    hder2: InDeref(n,U,s,d,xu,tu2),
    uniq: @+t1: V -> @+t2: V -> InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,t1) ->
      InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,t2) -> {t1 == t2 : V}) ->
    {tu1 == tu2 : U}:
  rel_congr_of(U,V,bij,tu1,tu2,tv1,tv2,rt1,rt2,
    uniq(tv1,tv2,
      deref_rel_to(n,U,V,s,bij,root_v,d,xu,tu1,xv,tv1,rx,rt1,hder1),
      deref_rel_to(n,U,V,s,bij,root_v,d,xu,tu2,xv,tv2,rx,rt2,hder2)))

def uderef_uniq_of_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, +xv: V, -tu1: U, -tu2: U,
    +rx: BijectionRel(U,V,bij,xu,xv),
    hder1: InDeref(n,U,s,d,xu,tu1),
    hder2: InDeref(n,U,s,d,xu,tu2),
    uniq: @+t1: V -> @+t2: V -> InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,t1) ->
      InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,t2) -> {t1 == t2 : V},
    forth2: &tv1: V -> (&tv2: V -> (BijectionRel(U,V,bij,tu1,tv1) & BijectionRel(U,V,bij,tu2,tv2)))) ->
    {tu1 == tu2 : U}:
  match forth2:
    case (tv1,(tv2,(rt1,rt2))):
      uderef_uniq_of_go(n,U,V,s,bij,root_v,d,xu,xv,tu1,tu2,tv1,tv2,rx,rt1,rt2,hder1,hder2,uniq)

def uderef_of_tu_go(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +tu: U, -tv: V, -xu: U, +xv: V,
    +rt: BijectionRel(U,V,bij,tu,tv), +rx: BijectionRel(U,V,bij,xu,xv),
    hder: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,tv),
    uniq: @+t1: V -> @+t2: V -> InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,t1) ->
      InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,t2) -> {t1 == t2 : V},
    f_uniq: BatchBijForth(U,V,bij)) -> UniqueDeref(n,U,s,d,xu):
  (tu,
   (deref_rel_of(n,U,V,s,bij,root_v,d,xu,tu,xv,tv,rx,rt,hder),
    tu1 => tu2 => hder1 => hder2 =>
      uderef_uniq_of_step(n,U,V,s,bij,root_v,d,xu,xv,tu1,tu2,rx,hder1,hder2,uniq,
        bij_forth_two(U,V,bij,f_uniq,tu1,tu2))))

def uderef_of_tu_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -tv: V, -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hder: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,tv),
    uniq: @+t1: V -> @+t2: V -> InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,t1) ->
      InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,t2) -> {t1 == t2 : V},
    f_uniq: BatchBijForth(U,V,bij),
    back_t: &tu: U -> BijectionRel(U,V,bij,tu,tv)) -> UniqueDeref(n,U,s,d,xu):
  match back_t:
    case (tu,rt): uderef_of_tu_go(n,U,V,s,bij,root_v,d,tu,tv,xu,xv,rt,rx,hder,uniq,f_uniq)

def uderef_of_res(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    b_t: BatchBijBack(U,V,bij), f_uniq: BatchBijForth(U,V,bij),
    ud: UniqueDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv)) -> UniqueDeref(n,U,s,d,xu):
  match ud:
    case (tv,(hder,uniq)):
      uderef_of_tu_step(n,U,V,s,bij,root_v,d,tv,xu,xv,rx,hder,uniq,f_uniq,bij_back_one(U,V,bij,b_t,tv))

def uderef_of_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    htgt: {Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hdx: InHead(n,U,s,d,xu),
    b_t: BatchBijBack(U,V,bij), f_uniq: BatchBijForth(U,V,bij),
    refs_v: References(n,V,m,rename(n,U,V,s,bij,root_v))) -> UniqueDeref(n,U,s,d,xu):
  uderef_of_res(n,U,V,s,bij,root_v,d,xu,xv,rx,b_t,f_uniq,
    refs_v(d,c,htgt,xv,head_rel_to(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx)))

def uderef_of_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    htgt: {Core.row_target(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    -xu: U, hdx: InHead(n,U,s,d,xu),
    b_t: BatchBijBack(U,V,bij), f_uniq: BatchBijForth(U,V,bij),
    refs_v: References(n,V,m,rename(n,U,V,s,bij,root_v)),
    forth_x: &xv: V -> BijectionRel(U,V,bij,xu,xv)) -> UniqueDeref(n,U,s,d,xu):
  match forth_x:
    case (xv,rx): uderef_of_go(n,U,V,m,s,bij,root_v,d,c,htgt,xu,xv,rx,hdx,b_t,f_uniq,refs_v)

def rename_references_of(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    f_x: BatchBijForth(U,V,bij), b_t: BatchBijBack(U,V,bij), f_uniq: BatchBijForth(U,V,bij),
    refs_v: References(n,V,m,rename(n,U,V,s,bij,root_v))) -> References(n,U,m,s):
  d => c => htgt => xu => hdx =>
    uderef_of_step(n,U,V,m,s,bij,root_v,d,c,htgt,xu,hdx,b_t,f_uniq,refs_v,bij_forth_one(U,V,bij,f_x,xu))

def keys_to_par_res(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +pu: U, -pv: V, +xu: U, +yu: U, -xv: V, -yv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    cpx: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv,xv),
    cpy: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv,yv)) ->
    SameParent<n,U,s,d,xu,yu>:
  SameParent{pu,
    contains_rel_of(n,U,V,s,bij,root_v,d,pu,xu,pv,xv,rp,rx,cpx),
    contains_rel_of(n,U,V,s,bij,root_v,d,pu,yu,pv,yv,rp,ry,cpy)}

def keys_to_par_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -pv: V, +xu: U, +yu: U, -xv: V, -yv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    cpx: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv,xv),
    cpy: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv,yv),
    back_p: &pu: U -> BijectionRel(U,V,bij,pu,pv)) ->
    SameParent<n,U,s,d,xu,yu>:
  match back_p:
    case (pu,rp):
      keys_to_par_res(n,U,V,s,bij,root_v,d,pu,pv,xu,yu,xv,yv,rp,rx,ry,cpx,cpy)

def keys_to_par_go(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +pv: V, +xu: U, +yu: U, -xv: V, -yv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    cpx: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv,xv),
    cpy: InContains(n,V,rename(n,U,V,s,bij,root_v),d,pv,yv),
    b_pt: BatchBijBack(U,V,bij)) -> SameParent<n,U,s,d,xu,yu>:
  keys_to_par_step(n,U,V,s,bij,root_v,d,pv,xu,yu,xv,yv,rx,ry,cpx,cpy,bij_back_one(U,V,bij,b_pt,pv))

def keys_to_der_res(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +tu: U, -tv: V, +xu: U, +yu: U, -xv: V, -yv: V,
    +rt: BijectionRel(U,V,bij,tu,tv),
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    dxt: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,tv),
    dyt: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,yv,tv)) ->
    SameDeref<n,U,s,d,xu,yu>:
  SameDeref{tu,
    deref_rel_of(n,U,V,s,bij,root_v,d,xu,tu,xv,tv,rx,rt,dxt),
    deref_rel_of(n,U,V,s,bij,root_v,d,yu,tu,yv,tv,ry,rt,dyt)}

def keys_to_der_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -tv: V, +xu: U, +yu: U, -xv: V, -yv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    dxt: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,tv),
    dyt: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,yv,tv),
    back_t: &tu: U -> BijectionRel(U,V,bij,tu,tv)) ->
    SameDeref<n,U,s,d,xu,yu>:
  match back_t:
    case (tu,rt):
      keys_to_der_res(n,U,V,s,bij,root_v,d,tu,tv,xu,yu,xv,yv,rt,rx,ry,dxt,dyt)

def keys_to_der_go(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +tv: V, +xu: U, +yu: U, -xv: V, -yv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    dxt: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,xv,tv),
    dyt: InDeref(n,V,rename(n,U,V,s,bij,root_v),d,yv,tv),
    b_pt: BatchBijBack(U,V,bij)) -> SameDeref<n,U,s,d,xu,yu>:
  keys_to_der_step(n,U,V,s,bij,root_v,d,tv,xu,yu,xv,yv,rx,ry,dxt,dyt,bij_back_one(U,V,bij,b_pt,tv))

def keys_to_branch(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +xu: U, +yu: U, -xv: V, -yv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    b_pt: BatchBijBack(U,V,bij),
    +i: Index.At(2n),
    br: Choice.Branch(
      SameParent<n,V,rename(n,U,V,s,bij,root_v),d,xv,yv>,
      SameDeref<n,V,rename(n,U,V,s,bij,root_v),d,xv,yv>,i)) ->
    Choice.Branch(SameParent<n,U,s,d,xu,yu>,SameDeref<n,U,s,d,xu,yu>,i):
  match i:
    case Index.ZeroIndex{}:
      match br:
        case SameParent{pv,cpx,cpy}:
          keys_to_par_go(n,U,V,s,bij,root_v,d,pv,xu,yu,xv,yv,rx,ry,cpx,cpy,b_pt)
    case Index.NextIndex{j}:
      match br:
        case SameDeref{tv,dxt,dyt}:
          keys_to_der_go(n,U,V,s,bij,root_v,d,tv,xu,yu,xv,yv,rx,ry,dxt,dyt,b_pt)

def keys_to_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    +xu: U, +yu: U, -xv: V, -yv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    b_pt: BatchBijBack(U,V,bij),
    ant_v: KeyAntecedent(n,V,rename(n,U,V,s,bij,root_v),d,xv,yv),
    keys_u: Keys(n,U,m,s)) -> {xv == yv : V}:
  match ant_v:
    case (hxv,(hyv,sel_v)):
      rel_congr_to(U,V,bij,xu,yu,xv,yv,rx,ry,
        keys_u(d,hk,xu,yu,
          (head_rel_of(n,U,V,s,bij,root_v,d,xu,xv,rx,hxv),
           (head_rel_of(n,U,V,s,bij,root_v,d,yu,yv,ry,hyv),
            i => keys_to_branch(n,U,V,s,bij,root_v,d,xu,yu,xv,yv,rx,ry,b_pt,i,sel_v(i))))))

def keys_to_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    -xv: V, -yv: V,
    b_pt: BatchBijBack(U,V,bij),
    ant_v: KeyAntecedent(n,V,rename(n,U,V,s,bij,root_v),d,xv,yv),
    keys_u: Keys(n,U,m,s),
    back2: &xu: U -> (&yu: U ->
      (BijectionRel(U,V,bij,xu,xv) & BijectionRel(U,V,bij,yu,yv)))) -> {xv == yv : V}:
  match back2:
    case (xu,(yu,(rx,ry))):
      keys_to_go(n,U,V,m,s,bij,root_v,d,hk,xu,yu,xv,yv,rx,ry,b_pt,ant_v,keys_u)

def rename_keys_to(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    b_xy: BatchBijBack(U,V,bij), b_pt: BatchBijBack(U,V,bij),
    keys_u: Keys(n,U,m,s)) -> Keys(n,V,m,rename(n,U,V,s,bij,root_v)):
  d => hk => xv => yv => ant_v =>
    keys_to_step(n,U,V,m,s,bij,root_v,d,hk,xv,yv,b_pt,ant_v,keys_u,
      bij_back_two(U,V,bij,b_xy,xv,yv))

def keys_of_par_res(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -pu: U, +pv: V, -xu: U, -yu: U, +xv: V, +yv: V,
    +rp: BijectionRel(U,V,bij,pu,pv),
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    cpx: InContains(n,U,s,d,pu,xu),
    cpy: InContains(n,U,s,d,pu,yu)) ->
    SameParent<n,V,rename(n,U,V,s,bij,root_v),d,xv,yv>:
  SameParent{pv,
    contains_rel_to(n,U,V,s,bij,root_v,d,pu,xu,pv,xv,rp,rx,cpx),
    contains_rel_to(n,U,V,s,bij,root_v,d,pu,yu,pv,yv,rp,ry,cpy)}

def keys_of_par_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -pu: U, -xu: U, -yu: U, +xv: V, +yv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    cpx: InContains(n,U,s,d,pu,xu),
    cpy: InContains(n,U,s,d,pu,yu),
    forth_p: &pv: V -> BijectionRel(U,V,bij,pu,pv)) ->
    SameParent<n,V,rename(n,U,V,s,bij,root_v),d,xv,yv>:
  match forth_p:
    case (pv,rp):
      keys_of_par_res(n,U,V,s,bij,root_v,d,pu,pv,xu,yu,xv,yv,rp,rx,ry,cpx,cpy)

def keys_of_par_go(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +pu: U, -xu: U, -yu: U, +xv: V, +yv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    cpx: InContains(n,U,s,d,pu,xu),
    cpy: InContains(n,U,s,d,pu,yu),
    f_pt: BatchBijForth(U,V,bij)) -> SameParent<n,V,rename(n,U,V,s,bij,root_v),d,xv,yv>:
  keys_of_par_step(n,U,V,s,bij,root_v,d,pu,xu,yu,xv,yv,rx,ry,cpx,cpy,bij_forth_one(U,V,bij,f_pt,pu))

def keys_of_der_res(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -tu: U, +tv: V, -xu: U, -yu: U, +xv: V, +yv: V,
    +rt: BijectionRel(U,V,bij,tu,tv),
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    dxt: InDeref(n,U,s,d,xu,tu),
    dyt: InDeref(n,U,s,d,yu,tu)) ->
    SameDeref<n,V,rename(n,U,V,s,bij,root_v),d,xv,yv>:
  SameDeref{tv,
    deref_rel_to(n,U,V,s,bij,root_v,d,xu,tu,xv,tv,rx,rt,dxt),
    deref_rel_to(n,U,V,s,bij,root_v,d,yu,tu,yv,tv,ry,rt,dyt)}

def keys_of_der_step(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -tu: U, -xu: U, -yu: U, +xv: V, +yv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    dxt: InDeref(n,U,s,d,xu,tu),
    dyt: InDeref(n,U,s,d,yu,tu),
    forth_t: &tv: V -> BijectionRel(U,V,bij,tu,tv)) ->
    SameDeref<n,V,rename(n,U,V,s,bij,root_v),d,xv,yv>:
  match forth_t:
    case (tv,rt):
      keys_of_der_res(n,U,V,s,bij,root_v,d,tu,tv,xu,yu,xv,yv,rt,rx,ry,dxt,dyt)

def keys_of_der_go(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    +tu: U, -xu: U, -yu: U, +xv: V, +yv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    dxt: InDeref(n,U,s,d,xu,tu),
    dyt: InDeref(n,U,s,d,yu,tu),
    f_pt: BatchBijForth(U,V,bij)) -> SameDeref<n,V,rename(n,U,V,s,bij,root_v),d,xv,yv>:
  keys_of_der_step(n,U,V,s,bij,root_v,d,tu,xu,yu,xv,yv,rx,ry,dxt,dyt,bij_forth_one(U,V,bij,f_pt,tu))

def keys_of_branch(+n: Nat, -U: Data, -V: Data, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    -xu: U, -yu: U, +xv: V, +yv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    f_pt: BatchBijForth(U,V,bij),
    +i: Index.At(2n),
    br: Choice.Branch(SameParent<n,U,s,d,xu,yu>,SameDeref<n,U,s,d,xu,yu>,i)) ->
    Choice.Branch(
      SameParent<n,V,rename(n,U,V,s,bij,root_v),d,xv,yv>,
      SameDeref<n,V,rename(n,U,V,s,bij,root_v),d,xv,yv>,i):
  match i:
    case Index.ZeroIndex{}:
      match br:
        case SameParent{pu,cpx,cpy}:
          keys_of_par_go(n,U,V,s,bij,root_v,d,pu,xu,yu,xv,yv,rx,ry,cpx,cpy,f_pt)
    case Index.NextIndex{j}:
      match br:
        case SameDeref{tu,dxt,dyt}:
          keys_of_der_go(n,U,V,s,bij,root_v,d,tu,xu,yu,xv,yv,rx,ry,dxt,dyt,f_pt)

def keys_of_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    -xu: U, -yu: U, +xv: V, +yv: V,
    +rx: BijectionRel(U,V,bij,xu,xv), +ry: BijectionRel(U,V,bij,yu,yv),
    f_pt: BatchBijForth(U,V,bij),
    ant_u: KeyAntecedent(n,U,s,d,xu,yu),
    keys_v: Keys(n,V,m,rename(n,U,V,s,bij,root_v))) -> {xu == yu : U}:
  match ant_u:
    case (hxu,(hyu,sel_u)):
      rel_congr_of(U,V,bij,xu,yu,xv,yv,rx,ry,
        keys_v(d,hk,xv,yv,
          (head_rel_to(n,U,V,s,bij,root_v,d,xu,xv,rx,hxu),
           (head_rel_to(n,U,V,s,bij,root_v,d,yu,yv,ry,hyu),
            i => keys_of_branch(n,U,V,s,bij,root_v,d,xu,yu,xv,yv,rx,ry,f_pt,i,sel_u(i))))))

def keys_of_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    -xu: U, -yu: U,
    f_pt: BatchBijForth(U,V,bij),
    ant_u: KeyAntecedent(n,U,s,d,xu,yu),
    keys_v: Keys(n,V,m,rename(n,U,V,s,bij,root_v)),
    forth2: &xv: V -> (&yv: V ->
      (BijectionRel(U,V,bij,xu,xv) & BijectionRel(U,V,bij,yu,yv)))) -> {xu == yu : U}:
  match forth2:
    case (xv,(yv,(rx,ry))):
      keys_of_go(n,U,V,m,s,bij,root_v,d,hk,xu,yu,xv,yv,rx,ry,f_pt,ant_u,keys_v)

def rename_keys_of(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    f_xy: BatchBijForth(U,V,bij), f_pt: BatchBijForth(U,V,bij),
    keys_v: Keys(n,V,m,rename(n,U,V,s,bij,root_v))) -> Keys(n,U,m,s):
  d => hk => xu => yu => ant_u =>
    keys_of_step(n,U,V,m,s,bij,root_v,d,hk,xu,yu,f_pt,ant_u,keys_v,
      bij_forth_two(U,V,bij,f_xy,xu,yu))

def mults_to_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    hpar: {Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    +pu: U, +pv: V, +rp: BijectionRel(U,V,bij,pu,pv),
    hcp: InHead(n,V,rename(n,U,V,s,bij,root_v),c,pv),
    f_emb: BatchBijForth(U,V,bij), b_emb: BatchBijBack(U,V,bij),
    mults: Multiplicities(n,U,m,s)) ->
    Range.InRange(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,V,
      contains_fiber_key(n,V,rename(n,U,V,s,bij,root_v),d,pv),Core.row_mult(n,m,d)):
  Range.transport(
    ContainsFiber<n,U,s,d,pu>,ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,U,V,
    contains_fiber_key(n,U,s,d,pu),contains_fiber_key(n,V,rename(n,U,V,s,bij,root_v),d,pv),
    Core.row_mult(n,m,d),
    cfiber_emb_to(n,U,V,s,bij,root_v,d,pu,pv,rp,f_emb),
    cfiber_emb_of(n,U,V,s,bij,root_v,d,pu,pv,rp,b_emb),
    mults(d,c,hpar,pu,head_rel_of(n,U,V,s,bij,root_v,c,pu,pv,rp,hcp)))

def mults_to_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    hpar: {Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    +pv: V, hcp: InHead(n,V,rename(n,U,V,s,bij,root_v),c,pv),
    f_emb: BatchBijForth(U,V,bij), b_emb: BatchBijBack(U,V,bij),
    mults: Multiplicities(n,U,m,s),
    back_p: &pu: U -> BijectionRel(U,V,bij,pu,pv)) ->
    Range.InRange(ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,V,
      contains_fiber_key(n,V,rename(n,U,V,s,bij,root_v),d,pv),Core.row_mult(n,m,d)):
  match back_p:
    case (pu,rp): mults_to_go(n,U,V,m,s,bij,root_v,d,c,hpar,pu,pv,rp,hcp,f_emb,b_emb,mults)

def rename_multiplicities_to(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    b_p: BatchBijBack(U,V,bij), f_emb: BatchBijForth(U,V,bij), b_emb: BatchBijBack(U,V,bij),
    mults: Multiplicities(n,U,m,s)) -> Multiplicities(n,V,m,rename(n,U,V,s,bij,root_v)):
  d => c => hpar => pv => hcp =>
    mults_to_step(n,U,V,m,s,bij,root_v,d,c,hpar,pv,hcp,f_emb,b_emb,mults,bij_back_one(U,V,bij,b_p,pv))

def mults_of_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    hpar: {Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    -pu: U, +pv: V, +rp: BijectionRel(U,V,bij,pu,pv),
    hcp: InHead(n,U,s,c,pu),
    f_emb: BatchBijForth(U,V,bij), b_emb: BatchBijBack(U,V,bij),
    mults_v: Multiplicities(n,V,m,rename(n,U,V,s,bij,root_v))) ->
    Range.InRange(ContainsFiber<n,U,s,d,pu>,U,contains_fiber_key(n,U,s,d,pu),Core.row_mult(n,m,d)):
  Range.transport(
    ContainsFiber<n,V,rename(n,U,V,s,bij,root_v),d,pv>,ContainsFiber<n,U,s,d,pu>,V,U,
    contains_fiber_key(n,V,rename(n,U,V,s,bij,root_v),d,pv),contains_fiber_key(n,U,s,d,pu),
    Core.row_mult(n,m,d),
    cfiber_emb_of(n,U,V,s,bij,root_v,d,pu,pv,rp,b_emb),
    cfiber_emb_to(n,U,V,s,bij,root_v,d,pu,pv,rp,f_emb),
    mults_v(d,c,hpar,pv,head_rel_to(n,U,V,s,bij,root_v,c,pu,pv,rp,hcp)))

def mults_of_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +c: Index.At(n),
    hpar: {Core.row_parent(n,m,d) == Some{c} : Maybe<&2,Index.At(n)>},
    -pu: U, hcp: InHead(n,U,s,c,pu),
    f_emb: BatchBijForth(U,V,bij), b_emb: BatchBijBack(U,V,bij),
    mults_v: Multiplicities(n,V,m,rename(n,U,V,s,bij,root_v)),
    forth_p: &pv: V -> BijectionRel(U,V,bij,pu,pv)) ->
    Range.InRange(ContainsFiber<n,U,s,d,pu>,U,contains_fiber_key(n,U,s,d,pu),Core.row_mult(n,m,d)):
  match forth_p:
    case (pv,rp): mults_of_go(n,U,V,m,s,bij,root_v,d,c,hpar,pu,pv,rp,hcp,f_emb,b_emb,mults_v)

def rename_multiplicities_of(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    f_p: BatchBijForth(U,V,bij), f_emb: BatchBijForth(U,V,bij), b_emb: BatchBijBack(U,V,bij),
    mults_v: Multiplicities(n,V,m,rename(n,U,V,s,bij,root_v))) -> Multiplicities(n,U,m,s):
  d => c => hpar => pu => hcp =>
    mults_of_step(n,U,V,m,s,bij,root_v,d,c,hpar,pu,hcp,f_emb,b_emb,mults_v,bij_forth_one(U,V,bij,f_p,pu))

def grps_to_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    hconc: {Core.row_abstract(n,m,d) == False{} : Bool},
    +pu: U, +pv: V, +rp: BijectionRel(U,V,bij,pu,pv),
    hdp: InHead(n,V,rename(n,U,V,s,bij,root_v),d,pv),
    f_emb: BatchBijForth(U,V,bij), b_emb: BatchBijBack(U,V,bij),
    grps: Groups(n,U,m,s)) ->
    Range.InRange(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,V,
      child_fiber_key(n,V,m,rename(n,U,V,s,bij,root_v),d,pv),Core.group_at(n,m,d)):
  Range.transport(
    ChildFiber<n,U,m,s,d,pu>,ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,U,V,
    child_fiber_key(n,U,m,s,d,pu),child_fiber_key(n,V,m,rename(n,U,V,s,bij,root_v),d,pv),
    Core.group_at(n,m,d),
    chfiber_emb_to(n,U,V,m,s,bij,root_v,d,pu,pv,rp,f_emb),
    chfiber_emb_of(n,U,V,m,s,bij,root_v,d,pu,pv,rp,b_emb),
    grps(d,hconc,pu,head_rel_of(n,U,V,s,bij,root_v,d,pu,pv,rp,hdp)))

def grps_to_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    hconc: {Core.row_abstract(n,m,d) == False{} : Bool},
    +pv: V, hdp: InHead(n,V,rename(n,U,V,s,bij,root_v),d,pv),
    f_emb: BatchBijForth(U,V,bij), b_emb: BatchBijBack(U,V,bij),
    grps: Groups(n,U,m,s),
    back_p: &pu: U -> BijectionRel(U,V,bij,pu,pv)) ->
    Range.InRange(ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,V,
      child_fiber_key(n,V,m,rename(n,U,V,s,bij,root_v),d,pv),Core.group_at(n,m,d)):
  match back_p:
    case (pu,rp): grps_to_go(n,U,V,m,s,bij,root_v,d,hconc,pu,pv,rp,hdp,f_emb,b_emb,grps)

def rename_groups_to(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    b_p: BatchBijBack(U,V,bij), f_emb: BatchBijForth(U,V,bij), b_emb: BatchBijBack(U,V,bij),
    grps: Groups(n,U,m,s)) -> Groups(n,V,m,rename(n,U,V,s,bij,root_v)):
  d => hconc => pv => hdp =>
    grps_to_step(n,U,V,m,s,bij,root_v,d,hconc,pv,hdp,f_emb,b_emb,grps,bij_back_one(U,V,bij,b_p,pv))

def grps_of_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    hconc: {Core.row_abstract(n,m,d) == False{} : Bool},
    -pu: U, +pv: V, +rp: BijectionRel(U,V,bij,pu,pv),
    hdp: InHead(n,U,s,d,pu),
    f_emb: BatchBijForth(U,V,bij), b_emb: BatchBijBack(U,V,bij),
    grps_v: Groups(n,V,m,rename(n,U,V,s,bij,root_v))) ->
    Range.InRange(ChildFiber<n,U,m,s,d,pu>,U,child_fiber_key(n,U,m,s,d,pu),Core.group_at(n,m,d)):
  Range.transport(
    ChildFiber<n,V,m,rename(n,U,V,s,bij,root_v),d,pv>,ChildFiber<n,U,m,s,d,pu>,V,U,
    child_fiber_key(n,V,m,rename(n,U,V,s,bij,root_v),d,pv),child_fiber_key(n,U,m,s,d,pu),
    Core.group_at(n,m,d),
    chfiber_emb_of(n,U,V,m,s,bij,root_v,d,pu,pv,rp,b_emb),
    chfiber_emb_to(n,U,V,m,s,bij,root_v,d,pu,pv,rp,f_emb),
    grps_v(d,hconc,pv,head_rel_to(n,U,V,s,bij,root_v,d,pu,pv,rp,hdp)))

def grps_of_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n),
    hconc: {Core.row_abstract(n,m,d) == False{} : Bool},
    -pu: U, hdp: InHead(n,U,s,d,pu),
    f_emb: BatchBijForth(U,V,bij), b_emb: BatchBijBack(U,V,bij),
    grps_v: Groups(n,V,m,rename(n,U,V,s,bij,root_v)),
    forth_p: &pv: V -> BijectionRel(U,V,bij,pu,pv)) ->
    Range.InRange(ChildFiber<n,U,m,s,d,pu>,U,child_fiber_key(n,U,m,s,d,pu),Core.group_at(n,m,d)):
  match forth_p:
    case (pv,rp): grps_of_go(n,U,V,m,s,bij,root_v,d,hconc,pu,pv,rp,hdp,f_emb,b_emb,grps_v)

def rename_groups_of(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V,
    f_p: BatchBijForth(U,V,bij), f_emb: BatchBijForth(U,V,bij), b_emb: BatchBijBack(U,V,bij),
    grps_v: Groups(n,V,m,rename(n,U,V,s,bij,root_v))) -> Groups(n,U,m,s):
  d => hconc => pu => hdp =>
    grps_of_step(n,U,V,m,s,bij,root_v,d,hconc,pu,hdp,f_emb,b_emb,grps_v,bij_forth_one(U,V,bij,f_p,pu))

def disj_to_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +e: Index.At(n),
    +xu: U, -xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hdx: InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv),
    hex: InHead(n,V,rename(n,U,V,s,bij,root_v),e,xv),
    dd: DeclarationDisjoint(n,U,m,s)) -> Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>:
  dd(d,e,xu,head_rel_of(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx),head_rel_of(n,U,V,s,bij,root_v,e,xu,xv,rx,hex))

def disj_to_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +e: Index.At(n),
    -xv: V,
    hdx: InHead(n,V,rename(n,U,V,s,bij,root_v),d,xv),
    hex: InHead(n,V,rename(n,U,V,s,bij,root_v),e,xv),
    dd: DeclarationDisjoint(n,U,m,s),
    back_x: &xu: U -> BijectionRel(U,V,bij,xu,xv)) -> Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>:
  match back_x:
    case (xu,rx): disj_to_go(n,U,V,m,s,bij,root_v,d,e,xu,xv,rx,hdx,hex,dd)

def rename_disjoint_to(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, b: BatchBijBack(U,V,bij),
    dd: DeclarationDisjoint(n,U,m,s)) -> DeclarationDisjoint(n,V,m,rename(n,U,V,s,bij,root_v)):
  d => e => xv => hdx => hex => disj_to_step(n,U,V,m,s,bij,root_v,d,e,xv,hdx,hex,dd,bij_back_one(U,V,bij,b,xv))

def disj_of_go(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +e: Index.At(n),
    -xu: U, +xv: V, +rx: BijectionRel(U,V,bij,xu,xv),
    hdx: InHead(n,U,s,d,xu),
    hex: InHead(n,U,s,e,xu),
    dd_v: DeclarationDisjoint(n,V,m,rename(n,U,V,s,bij,root_v))) -> Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>:
  dd_v(d,e,xv,head_rel_to(n,U,V,s,bij,root_v,d,xu,xv,rx,hdx),head_rel_to(n,U,V,s,bij,root_v,e,xu,xv,rx,hex))

def disj_of_step(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +d: Index.At(n), +e: Index.At(n),
    -xu: U,
    hdx: InHead(n,U,s,d,xu),
    hex: InHead(n,U,s,e,xu),
    dd_v: DeclarationDisjoint(n,V,m,rename(n,U,V,s,bij,root_v)),
    forth_x: &xv: V -> BijectionRel(U,V,bij,xu,xv)) -> Either<&2,&2,Core.Ancestor<n,m,d,e>,Core.Ancestor<n,m,e,d>>:
  match forth_x:
    case (xv,rx): disj_of_go(n,U,V,m,s,bij,root_v,d,e,xu,xv,rx,hdx,hex,dd_v)

def rename_disjoint_of(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, f: BatchBijForth(U,V,bij),
    dd_v: DeclarationDisjoint(n,V,m,rename(n,U,V,s,bij,root_v))) -> DeclarationDisjoint(n,U,m,s):
  d => e => xu => hdx => hex => disj_of_step(n,U,V,m,s,bij,root_v,d,e,xu,hdx,hex,dd_v,bij_forth_one(U,V,bij,f,xu))

# [proof->req~clafer-structural-satisfaction~1]
def structural_rename_forward(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    bvs: Copies(18n,BijectionValid<U,V,bij>),
    sat: StructuralSatisfies<n,U,m,s>) ->
    StructuralSatisfies<n,V,m,rename(n,U,V,s,bij,root_v)>:
  match bvs:
    case (BijectionValid{f1,b1},(BijectionValid{f2,b2},(BijectionValid{f3,b3},(BijectionValid{f4,b4},
         (BijectionValid{f5,b5},(BijectionValid{f6,b6},(BijectionValid{f7,b7},(BijectionValid{f8,b8},
         (BijectionValid{f9,b9},(BijectionValid{f10,b10},(BijectionValid{f11,b11},(BijectionValid{f12,b12},
         (BijectionValid{f13,b13},(BijectionValid{f14,b14},(BijectionValid{f15,b15},(BijectionValid{f16,b16},
         (BijectionValid{f17,b17},(BijectionValid{f18,b18},rest)))))))))))))))))):
      with_structural_satisfies(n,U,m,s,StructuralSatisfies<n,V,m,rename(n,U,V,s,bij,root_v)>,sat,
        ty => ro => inh => abs_c => pa => re => ke => mu => gr => dd =>
          StructuralSatisfies{
            rename_typed_to(n,U,V,m,s,bij,root_v,b1,b2,ty),
            rename_rooted_to(n,U,V,m,s,bij,root_v,hroot,b3,b4,ro),
            rename_inherits_to(n,U,V,m,s,bij,root_v,b5,inh),
            rename_abstracts_to(n,U,V,m,s,bij,root_v,b6,b7,abs_c),
            rename_parents_to(n,U,V,m,s,bij,root_v,b8,f1,b9,pa),
            rename_references_to(n,U,V,m,s,bij,root_v,b10,f2,b11,re),
            rename_keys_to(n,U,V,m,s,bij,root_v,b12,b18,ke),
            rename_multiplicities_to(n,U,V,m,s,bij,root_v,b13,f3,b14,mu),
            rename_groups_to(n,U,V,m,s,bij,root_v,b15,f4,b16,gr),
            rename_disjoint_to(n,U,V,m,s,bij,root_v,b17,dd)
          })

# [proof->req~clafer-structural-satisfaction~1]
def structural_rename_backward(+n: Nat, -U: Data, -V: Data, +m: Core.Core<n>, +s: Configuration<n,U>,
    +bij: AmbientBijection<U,V>, +root_v: V, +hroot: BijectionRel(U,V,bij,config_root(n,U,s),root_v),
    bvs: Copies(18n,BijectionValid<U,V,bij>),
    sat_v: StructuralSatisfies<n,V,m,rename(n,U,V,s,bij,root_v)>) ->
    StructuralSatisfies<n,U,m,s>:
  match bvs:
    case (BijectionValid{f1,b1},(BijectionValid{f2,b2},(BijectionValid{f3,b3},(BijectionValid{f4,b4},
         (BijectionValid{f5,b5},(BijectionValid{f6,b6},(BijectionValid{f7,b7},(BijectionValid{f8,b8},
         (BijectionValid{f9,b9},(BijectionValid{f10,b10},(BijectionValid{f11,b11},(BijectionValid{f12,b12},
         (BijectionValid{f13,b13},(BijectionValid{f14,b14},(BijectionValid{f15,b15},(BijectionValid{f16,b16},
         (BijectionValid{f17,b17},(BijectionValid{f18,b18},rest)))))))))))))))))):
      with_structural_satisfies(n,V,m,rename(n,U,V,s,bij,root_v),StructuralSatisfies<n,U,m,s>,sat_v,
        ty => ro => inh => abs_c => pa => re => ke => mu => gr => dd =>
          StructuralSatisfies{
            rename_typed_of(n,U,V,m,s,bij,root_v,f1,f2,ty),
            rename_rooted_of(n,U,V,m,s,bij,root_v,hroot,f3,f4,ro),
            rename_inherits_of(n,U,V,m,s,bij,root_v,f5,inh),
            rename_abstracts_of(n,U,V,m,s,bij,root_v,f6,f7,abs_c),
            rename_parents_of(n,U,V,m,s,bij,root_v,f8,b1,f9,pa),
            rename_references_of(n,U,V,m,s,bij,root_v,f10,b2,f11,re),
            rename_keys_of(n,U,V,m,s,bij,root_v,f12,f18,ke),
            rename_multiplicities_of(n,U,V,m,s,bij,root_v,f13,f14,b3,mu),
            rename_groups_of(n,U,V,m,s,bij,root_v,f15,f16,b4,gr),
            rename_disjoint_of(n,U,V,m,s,bij,root_v,f17,dd)
          })
