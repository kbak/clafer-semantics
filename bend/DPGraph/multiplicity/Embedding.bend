import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../isomorphism/Iso.bend as Iso
import ./Finite.bend as Finite
import ./Batch.bend as Batch
import ./BatchedIso.bend as BatchedIso

# Cardinal embeddings ignore endpoints but retain semantic link identities.
def point(-H: Data) -> Raw.Code<Unit,Unit,H>:
  Raw.Code{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

# A fixed total relation preserves and reflects keys. Surjectivity is absent.
# SoSyM Table 3 and the accepted cardinal-bound contract.
# [impl->req~predicate-multiplicity~1]
type Embedding<-H: Data, -K: Data, -I: Data, -J: Data, -fi: Fn.Code<H,I>, -gi: Fn.Code<K,J>> is Type:
  Embedding{+code: Iso.Code<H,K>,
    forth: Batch.Forth(Unit,Unit,H,K,point(H),point(K),code),
    out: Iso.Out(Unit,Unit,H,K,I,J,point(H),point(K),fi,gi,code),
    into: Iso.Into(Unit,Unit,H,K,I,J,point(H),point(K),fi,gi,code)}

def code(-H: Data, -K: Data, -I: Data, -J: Data, -fi: Fn.Code<H,I>, -gi: Fn.Code<K,J>, e: Embedding<H,K,I,J,fi,gi>) -> Iso.Code<H,K>:
  match e:
    case Embedding{relation,forth,out,into}:
      relation

def relation(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -original: Iso.Code<H,K>) -> Iso.Code<H,K>:
  Iso.Code{x => y => Iso.Rel<A,B,H,K,q,r,original,x,y>}

def wrap(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -original: Iso.Code<H,K>, -x: H, -y: K,
           rel: Iso.Rel<A,B,H,K,q,r,original,x,y>) -> Iso.Rel<Unit,Unit,H,K,point(H),point(K),relation(A,B,H,K,q,r,original),x,y>:
  Iso.Rel{Iso.Witness{rel},Ends.Ends{{==},{==}}}

def unwrap(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -original: Iso.Code<H,K>, -x: H, -y: K,
             rel: Iso.Rel<Unit,Unit,H,K,point(H),point(K),relation(A,B,H,K,q,r,original),x,y>) -> Iso.Rel<A,B,H,K,q,r,original,x,y>:
  match rel:
    case Iso.Rel{Iso.Witness{original_rel},ends}:
      original_rel

def related(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -original: Iso.Code<H,K>,
              +n: Nat, +xs: Finite.Vec(H,n), +ys: Finite.Vec(K,n), rels: Batch.Related(A,B,H,K,q,r,original,n,xs,ys)) ->
    Batch.Related(Unit,Unit,H,K,point(H),point(K),relation(A,B,H,K,q,r,original),n,xs,ys):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          match rels:
            case Finite.Cell{rel,rest}:
              Finite.Cell{wrap(A,B,H,K,q,r,original,x,y,rel),related(A,B,H,K,q,r,original,p,xt,yt,rest)}

def result(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -original: Iso.Code<H,K>,
             +n: Nat, +xs: Finite.Vec(H,n), result: Batch.ForwardAt(A,B,H,K,q,r,original,n,xs)) ->
    Batch.ForwardAt(Unit,Unit,H,K,point(H),point(K),relation(A,B,H,K,q,r,original),n,xs):
  match result:
    case (+ys,rels):
      (ys,related(A,B,H,K,q,r,original,n,xs,ys,rels))

# [proof->req~predicate-multiplicity~1]
def of_iso(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
             +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, e: BatchedIso.Iso<A,B,H,K,I,J,q,r,fi,gi>) -> Embedding<H,K,I,J,fi,gi>:
  match e:
    case BatchedIso.Iso{original,forth,back,out,into}:
      Embedding{relation(A,B,H,K,q,r,original),
        n => xs => result(A,B,H,K,q,r,original,n,xs,forth(n,xs)),
        x => x2 => y => y2 => same => first => second => out(x,x2,y,y2,same,unwrap(A,B,H,K,q,r,original,x,y,first),unwrap(A,B,H,K,q,r,original,x2,y2,second)),
        x => x2 => y => y2 => same => first => second => into(x,x2,y,y2,same,unwrap(A,B,H,K,q,r,original,x,y,first),unwrap(A,B,H,K,q,r,original,x2,y2,second))}

# [proof->req~predicate-multiplicity~1]
def refl(-H: Data, -I: Data, +fi: Fn.Code<H,I>) -> Embedding<H,H,I,I,fi,fi>:
  of_iso(Unit,Unit,H,H,I,I,point(H),point(H),fi,fi,BatchedIso.refl(Unit,Unit,H,I,point(H),fi))

# [proof->req~predicate-multiplicity~1]
def trans(-H: Data, -K: Data, -M: Data, -I: Data, -J: Data, -N: Data,
            +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +hi: Fn.Code<M,N>, e: Embedding<H,K,I,J,fi,gi>, f: Embedding<K,M,J,N,gi,hi>) -> Embedding<H,M,I,N,fi,hi>:
  match e f:
    case Embedding{r,ef,eo,ei} Embedding{s,ff,fo,fi2}:
      Embedding{Iso.compose_code(Unit,Unit,H,K,M,point(H),point(K),point(M),r,s),
        n => xs => Batch.compose_forth(Unit,Unit,H,K,M,point(H),point(K),point(M),r,s,n,xs,ff,ef(n,xs)),
        x => x2 => z => z2 => same => first => second => Iso.compose_out(Unit,Unit,H,K,M,I,J,N,point(H),point(K),point(M),fi,gi,hi,r,s,eo,fo,x,x2,z,z2,same,first,second),
        x => x2 => z => z2 => same => first => second => Iso.compose_in(Unit,Unit,H,K,M,I,J,N,point(H),point(K),point(M),fi,gi,hi,r,s,ei,fi2,x,x2,z,z2,same,first,second)}

# The returned support and relation witness belong to the actual embedding.
# [proof->req~predicate-multiplicity~1]
def forward(-H: Data, -K: Data, -I: Data, -J: Data, -fi: Fn.Code<H,I>, -gi: Fn.Code<K,J>, e: Embedding<H,K,I,J,fi,gi>, +x: H) ->
    Iso.ForwardAt(Unit,Unit,H,K,point(H),point(K),code(H,K,I,J,fi,gi,e),x):
  match e:
    case Embedding{relation,forth,out,into}:
      Iso.forward_result(Unit,Unit,H,K,point(H),point(K),relation,x,Batch.forth_pair(Unit,Unit,H,K,point(H),point(K),relation,forth,x,x))

def empty_batch(-K: Data, -code: Iso.Code<Empty,K>, +n: Nat, +xs: Finite.Vec(Empty,n)) -> Batch.ForwardAt(Unit,Unit,Empty,K,point(Empty),point(K),code,n,xs):
  match n:
    case 0n:
      (Unit{},Unit{})
    case 1n+p:
      match xs:
        case Finite.Cell{x,xt}:
          match x:

def empty_out(-K: Data, -J: Data, +gi: Fn.Code<K,J>, impossible: Empty, -x2: Empty, -y: K, -y2: K) -> Key.Same(K,J,gi,y,y2):
  match impossible:

def empty_into(impossible: Empty, -other: Empty) -> {impossible == other : Empty}:
  match impossible:

# Every represented carrier admits the zero lower bound.
# [proof->req~predicate-multiplicity~1]
def empty(-K: Data, -J: Data, +gi: Fn.Code<K,J>) -> Embedding<Empty,K,Empty,J,Fn.identity(Empty),gi>:
  Embedding{Iso.Code{x => y => Unit},
    n => xs => empty_batch(K,Iso.Code{x => y => Unit},n,xs),
    x => x2 => y => y2 => same => first => second => empty_out(K,J,gi,x,x2,y,y2),
    x => x2 => y => y2 => same => first => second => empty_into(x,x2)}


# [proof->req~predicate-multiplicity~1]
def forward_batch(-H: Data, -K: Data, -I: Data, -J: Data, -fi: Fn.Code<H,I>, -gi: Fn.Code<K,J>,
                    e: Embedding<H,K,I,J,fi,gi>, +n: Nat, +xs: Finite.Vec(H,n)) ->
    Batch.ForwardAt(Unit,Unit,H,K,point(H),point(K),code(H,K,I,J,fi,gi,e),n,xs):
  match e:
    case Embedding{relation,forth,out,into}:
      forth(n,xs)
