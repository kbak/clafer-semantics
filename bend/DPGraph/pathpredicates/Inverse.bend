import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../isomorphism/Iso.bend as Iso

# SoSyM B.1 Definition 2: inversion swaps legs and retains original link keys.
def swap_ends(-A: Data, -B: Data, -H: Data, -K: Data,
               +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, -x: H, -y: K,
               ends: Ends.Ends<A,B,H,K,q,r,x,y>) -> Ends.Ends<B,A,H,K,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),x,y>:
  match q r:
    case Raw.Code{s,t} Raw.Code{u,v}:
      match ends:
        case Ends.Ends{es,et}:
          Ends.Ends{et,es}

def swap_rel(-A: Data, -B: Data, -H: Data, -K: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +relation: Iso.Code<H,K>, -x: H, -y: K,
              rel: Iso.Rel<A,B,H,K,q,r,relation,x,y>) -> Iso.Rel<B,A,H,K,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),relation,x,y>:
  match rel:
    case Iso.Rel{core,ends}:
      Iso.Rel{core,swap_ends(A,B,H,K,q,r,x,y,ends)}

def unswap_rel(-A: Data, -B: Data, -H: Data, -K: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +relation: Iso.Code<H,K>, -x: H, -y: K,
                rel: Iso.Rel<B,A,H,K,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),relation,x,y>) -> Iso.Rel<A,B,H,K,q,r,relation,x,y>:
  match q r:
    case Raw.Code{s,t} Raw.Code{u,v}:
      swap_rel(B,A,H,K,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),relation,x,y,rel)

def swap_forth(-A: Data, -B: Data, -H: Data, -K: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +relation: Iso.Code<H,K>, -x: H, -x2: H,
                result: Iso.PairAt(A,B,H,K,q,r,relation,x,x2)) ->
    Iso.PairAt(B,A,H,K,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),relation,x,x2):
  match result:
    case (y,(y2,(first,second))):
      (y,(y2,(swap_rel(A,B,H,K,q,r,relation,x,y,first),swap_rel(A,B,H,K,q,r,relation,x2,y2,second))))

def swap_back(-A: Data, -B: Data, -H: Data, -K: Data,
               +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +relation: Iso.Code<H,K>, -y: K, -y2: K,
               result: Iso.BackAt(A,B,H,K,q,r,relation,y,y2)) ->
    Iso.BackAt(B,A,H,K,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),relation,y,y2):
  match result:
    case (x,(x2,(first,second))):
      (x,(x2,(swap_rel(A,B,H,K,q,r,relation,x,y,first),swap_rel(A,B,H,K,q,r,relation,x2,y2,second))))

# [proof->req~span-inversion~1]
# [proof->req~span-representation~1]
def lift(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
          +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>) ->
    Iso.Iso<B,A,H,K,I,J,Raw.inverse(A,B,H,q),Raw.inverse(A,B,K,r),fi,gi>:
  match e:
    case Iso.Iso{relation,forth,back,out,into}:
      Iso.Iso{relation,
        x => x2 => swap_forth(A,B,H,K,q,r,relation,x,x2,forth(x,x2)),
        y => y2 => swap_back(A,B,H,K,q,r,relation,y,y2,back(y,y2)),
        x => x2 => y => y2 => same => first => second => out(x,x2,y,y2,same,unswap_rel(A,B,H,K,q,r,relation,x,y,first),unswap_rel(A,B,H,K,q,r,relation,x2,y2,second)),
        x => x2 => y => y2 => same => first => second => into(x,x2,y,y2,same,unswap_rel(A,B,H,K,q,r,relation,x,y,first),unswap_rel(A,B,H,K,q,r,relation,x2,y2,second))}

# [proof->req~span-inversion~1]
def valid(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +key: Fn.Code<H,I>, validity: Key.Valid(A,B,H,I,q,key)) ->
    Key.Valid(B,A,H,I,Raw.inverse(A,B,H,q),key):
  match q:
    case Raw.Code{s,t}:
      match validity:
        case ((source,target),(key_live,respect)):
          ((target,source),(key_live,x => y => same => swap_ends(A,B,H,H,q,q,x,y,respect(x,y,same))))
