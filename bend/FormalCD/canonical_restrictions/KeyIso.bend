import Base
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/support/Core.bend as Key

# A correspondence that keeps the identical original key in a shared carrier.
def relation(-H: Data, -K: Data, -I: Data, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,I>) -> Iso.Code<H,K>:
  Iso.Code{x => y => Ends.EqAt(H,K,I,fi,gi,x,y)}

def out(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data,
    -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,I>,
    -x: H, -x2: H, -y: K, -y2: K, same: Key.Same(H,I,fi,x,x2),
    first: Iso.Rel<A,B,H,K,q,r,relation(H,K,I,fi,gi),x,y>,
    second: Iso.Rel<A,B,H,K,q,r,relation(H,K,I,fi,gi),x2,y2>) -> Key.Same(K,I,gi,y,y2):
  match fi gi:
    case Fn.Code{f} Fn.Code{g}:
      match first second:
        case Iso.Rel{Iso.Witness{xy},ends} Iso.Rel{Iso.Witness{x2y2},ends2}:
          Equal.trans(I,g(y),f(x),g(y2),Equal.sym(I,f(x),g(y),xy),Equal.trans(I,f(x),f(x2),g(y2),same,x2y2))

def into(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data,
    -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,I>,
    -x: H, -x2: H, -y: K, -y2: K, same: Key.Same(K,I,gi,y,y2),
    first: Iso.Rel<A,B,H,K,q,r,relation(H,K,I,fi,gi),x,y>,
    second: Iso.Rel<A,B,H,K,q,r,relation(H,K,I,fi,gi),x2,y2>) -> Key.Same(H,I,fi,x,x2):
  match fi gi:
    case Fn.Code{f} Fn.Code{g}:
      match first second:
        case Iso.Rel{Iso.Witness{xy},ends} Iso.Rel{Iso.Witness{x2y2},ends2}:
          Equal.trans(I,f(x),g(y),f(x2),xy,Equal.trans(I,g(y),g(y2),f(x2),same,Equal.sym(I,f(x2),g(y2),x2y2)))

# [proof->req~span-representation~1]
def iso(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data,
    +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,I>,
    forth: Iso.Forth(A,B,H,K,q,r,relation(H,K,I,fi,gi)),
    back: Iso.Back(A,B,H,K,q,r,relation(H,K,I,fi,gi))) -> Iso.Iso<A,B,H,K,I,I,q,r,fi,gi>:
  Iso.Iso{relation(H,K,I,fi,gi),forth,back,
    x => x2 => y => y2 => same => first => second => out(A,B,H,K,I,q,r,fi,gi,x,x2,y,y2,same,first,second),
    x => x2 => y => y2 => same => first => second => into(A,B,H,K,I,q,r,fi,gi,x,x2,y,y2,same,first,second)}
