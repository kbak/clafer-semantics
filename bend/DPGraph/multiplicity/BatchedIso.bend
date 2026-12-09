import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../isomorphism/Iso.bend as PairIso
import ../pathpredicates/Inverse.bend as Inverse
import ./Finite.bend as Finite
import ./Batch.bend as Batch

# Finite batches share one relation and its global semantic-key laws.
# This interface projects to paired isomorphisms; no converse conversion of
# an opaque affine paired action is assumed.
# [impl->req~span-representation~1]
type Iso<-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
         -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -fi: Fn.Code<H,I>, -gi: Fn.Code<K,J>> is Type:
  Iso{+code: PairIso.Code<H,K>, forth: Batch.Forth(A,B,H,K,q,r,code), back: Batch.Back(A,B,H,K,q,r,code),
      out: PairIso.Out(A,B,H,K,I,J,q,r,fi,gi,code), into: PairIso.Into(A,B,H,K,I,J,q,r,fi,gi,code)}

# [proof->req~span-representation~1]
def to_paired(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
                -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -fi: Fn.Code<H,I>, -gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>) -> PairIso.Iso<A,B,H,K,I,J,q,r,fi,gi>:
  match e:
    case Iso{code,forth,back,out,into}:
      PairIso.Iso{code,x => x2 => Batch.forth_pair(A,B,H,K,q,r,code,forth,x,x2),y => y2 => Batch.back_pair(A,B,H,K,q,r,code,back,y,y2),out,into}

# [proof->req~span-representation~1]
def refl(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>) -> Iso<A,B,H,H,I,I,q,q,key,key>:
  Iso{PairIso.identity_code(H,I,key),
    n => xs => (xs,Batch.identity(A,B,H,I,q,key,n,xs)),
    n => xs => (xs,Batch.identity(A,B,H,I,q,key,n,xs)),
    x => x2 => y => y2 => same => first => second => PairIso.identity_out(A,B,H,I,q,key,x,x2,y,y2,same,first,second),
    x => x2 => y => y2 => same => first => second => PairIso.identity_in(A,B,H,I,q,key,x,x2,y,y2,same,first,second)}

# [proof->req~span-representation~1]
def symm(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
           +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>) -> Iso<A,B,K,H,J,I,r,q,gi,fi>:
  match e:
    case Iso{code,forth,back,out,into}:
      Iso{PairIso.flip(A,B,H,K,q,r,code),
        n => ys => Batch.flip_forth(A,B,H,K,q,r,code,n,ys,back(n,ys)),
        n => xs => Batch.flip_back(A,B,H,K,q,r,code,n,xs,forth(n,xs)),
        y => y2 => x => x2 => same => first => second => into(x,x2,y,y2,same,PairIso.unflip(A,B,H,K,q,r,code,x,y,first),PairIso.unflip(A,B,H,K,q,r,code,x2,y2,second)),
        y => y2 => x => x2 => same => first => second => out(x,x2,y,y2,same,PairIso.unflip(A,B,H,K,q,r,code,x,y,first),PairIso.unflip(A,B,H,K,q,r,code,x2,y2,second))}

def inverse_related(-A: Data, -B: Data, -H: Data, -K: Data,
                      +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +code: PairIso.Code<H,K>,
                      +n: Nat, +xs: Finite.Vec(H,n), +ys: Finite.Vec(K,n), rels: Batch.Related(A,B,H,K,q,r,code,n,xs,ys)) ->
    Batch.Related(B,A,H,K,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),code,n,xs,ys):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          match rels:
            case Finite.Cell{rel,rest}:
              Finite.Cell{Inverse.swap_rel(A,B,H,K,q,r,code,x,y,rel),inverse_related(A,B,H,K,q,r,code,p,xt,yt,rest)}

def inverse_forth(-A: Data, -B: Data, -H: Data, -K: Data,
                    +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +code: PairIso.Code<H,K>, +n: Nat, +xs: Finite.Vec(H,n),
                    result: Batch.ForwardAt(A,B,H,K,q,r,code,n,xs)) -> Batch.ForwardAt(B,A,H,K,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),code,n,xs):
  match result:
    case (+ys,rels):
      (ys,inverse_related(A,B,H,K,q,r,code,n,xs,ys,rels))

def inverse_back(-A: Data, -B: Data, -H: Data, -K: Data,
                   +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +code: PairIso.Code<H,K>, +n: Nat, +ys: Finite.Vec(K,n),
                   result: Batch.BackwardAt(A,B,H,K,q,r,code,n,ys)) -> Batch.BackwardAt(B,A,H,K,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),code,n,ys):
  match result:
    case (+xs,rels):
      (xs,inverse_related(A,B,H,K,q,r,code,n,xs,ys,rels))

# [proof->req~span-representation~1]
def inverse(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>) ->
    Iso<B,A,H,K,I,J,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),fi,gi>:
  match e:
    case Iso{code,forth,back,out,into}:
      Iso{code,
        n => xs => inverse_forth(A,B,H,K,q,r,code,n,xs,forth(n,xs)),
        n => ys => inverse_back(A,B,H,K,q,r,code,n,ys,back(n,ys)),
        x => x2 => y => y2 => same => first => second => out(x,x2,y,y2,same,Inverse.unswap_rel(A,B,H,K,q,r,code,x,y,first),Inverse.unswap_rel(A,B,H,K,q,r,code,x2,y2,second)),
        x => x2 => y => y2 => same => first => second => into(x,x2,y,y2,same,Inverse.unswap_rel(A,B,H,K,q,r,code,x,y,first),Inverse.unswap_rel(A,B,H,K,q,r,code,x2,y2,second))}

def code(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
           -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -fi: Fn.Code<H,I>, -gi: Fn.Code<K,J>, e: Iso<A,B,H,K,I,J,q,r,fi,gi>) -> PairIso.Code<H,K>:
  match e:
    case Iso{relation,forth,back,out,into}:
      relation

# The batch action retains every actual output and relation witness.
# [proof->req~span-representation~1]
def forward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
              -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -fi: Fn.Code<H,I>, -gi: Fn.Code<K,J>,
              e: Iso<A,B,H,K,I,J,q,r,fi,gi>, +n: Nat, +xs: Finite.Vec(H,n)) ->
    Batch.ForwardAt(A,B,H,K,q,r,code(A,B,H,K,I,J,q,r,fi,gi,e),n,xs):
  match e:
    case Iso{relation,forth,back,out,into}:
      forth(n,xs)

# [proof->req~span-representation~1]
def backward(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
               -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -fi: Fn.Code<H,I>, -gi: Fn.Code<K,J>,
               e: Iso<A,B,H,K,I,J,q,r,fi,gi>, +n: Nat, +ys: Finite.Vec(K,n)) ->
    Batch.BackwardAt(A,B,H,K,q,r,code(A,B,H,K,I,J,q,r,fi,gi,e),n,ys):
  match e:
    case Iso{relation,forth,back,out,into}:
      back(n,ys)
