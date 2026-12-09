import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../support/Core.bend as Key
import ../isomorphism/Iso.bend as Iso

# SoSyM B.2.1: every composable pair retains both original semantic link keys.
def Head(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>) -> Data:
  Key.Pullback<A,B,C,H,K,q,r>

type Related<-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
             -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, -q2: Raw.Code<A,B,H2>, -r2: Raw.Code<B,C,K2>,
             -e: Iso.Code<H,H2>, -f: Iso.Code<K,K2>, -p: Head(A,B,C,H,K,q,r), -z: Head(A,B,C,H2,K2,q2,r2)> is Data:
  Related{+left: Iso.Rel<A,B,H,H2,q,q2,e,Key.first(A,B,C,H,K,q,r,p),Key.first(A,B,C,H2,K2,q2,r2,z)>,
          +right: Iso.Rel<B,C,K,K2,r,r2,f,Key.second(A,B,C,H,K,q,r,p),Key.second(A,B,C,H2,K2,q2,r2,z)>}

def relation(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
              -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, -q2: Raw.Code<A,B,H2>, -r2: Raw.Code<B,C,K2>,
              -e: Iso.Code<H,H2>, -f: Iso.Code<K,K2>) -> Iso.Code<Head(A,B,C,H,K,q,r),Head(A,B,C,H2,K2,q2,r2)>:
  Iso.Code{p => z => Related<A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,z>}

def Rel(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
         -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, -q2: Raw.Code<A,B,H2>, -r2: Raw.Code<B,C,K2>,
         -e: Iso.Code<H,H2>, -f: Iso.Code<K,K2>, -p: Head(A,B,C,H,K,q,r), -z: Head(A,B,C,H2,K2,q2,r2)) -> Data:
  Iso.Rel<A,C,Head(A,B,C,H,K,q,r),Head(A,B,C,H2,K2,q2,r2),Key.composition(A,B,C,H,K,q,r),Key.composition(A,B,C,H2,K2,q2,r2),relation(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f),p,z>

def ForthAt(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
             -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, -q2: Raw.Code<A,B,H2>, -r2: Raw.Code<B,C,K2>,
             -e: Iso.Code<H,H2>, -f: Iso.Code<K,K2>, -p: Head(A,B,C,H,K,q,r), -p2: Head(A,B,C,H,K,q,r)) -> Type:
  &z: Head(A,B,C,H2,K2,q2,r2) -> (&z2: Head(A,B,C,H2,K2,q2,r2) -> (Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,z) & Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p2,z2)))

def BackAt(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
            -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, -q2: Raw.Code<A,B,H2>, -r2: Raw.Code<B,C,K2>,
            -e: Iso.Code<H,H2>, -f: Iso.Code<K,K2>, -z: Head(A,B,C,H2,K2,q2,r2), -z2: Head(A,B,C,H2,K2,q2,r2)) -> Type:
  &p: Head(A,B,C,H,K,q,r) -> (&p2: Head(A,B,C,H,K,q,r) -> (Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,z) & Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p2,z2)))

def outer_ends(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>,
                -p: Head(A,B,C,H,K,q,r), -z: Head(A,B,C,H2,K2,q2,r2),
                left: Ends.Ends<A,B,H,H2,q,q2,Key.first(A,B,C,H,K,q,r,p),Key.first(A,B,C,H2,K2,q2,r2,z)>,
                right: Ends.Ends<B,C,K,K2,r,r2,Key.second(A,B,C,H,K,q,r,p),Key.second(A,B,C,H2,K2,q2,r2,z)>) ->
    Ends.Ends<A,C,Head(A,B,C,H,K,q,r),Head(A,B,C,H2,K2,q2,r2),Key.composition(A,B,C,H,K,q,r),Key.composition(A,B,C,H2,K2,q2,r2),p,z>:
  match q r q2 r2:
    case Raw.Code{Fn.Code{qs},qt} Raw.Code{rs,Fn.Code{rt}} Raw.Code{Fn.Code{qs2},qt2} Raw.Code{rs2,Fn.Code{rt2}}:
      match left right:
        case Ends.Ends{es,et} Ends.Ends{es2,et2}:
          Ends.Ends{es,et2}

# [proof->req~span-composition~1]
def make_rel(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
              +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
              +p: Head(A,B,C,H,K,q,r), +z: Head(A,B,C,H2,K2,q2,r2),
              +left: Iso.Rel<A,B,H,H2,q,q2,e,Key.first(A,B,C,H,K,q,r,p),Key.first(A,B,C,H2,K2,q2,r2,z)>,
              +right: Iso.Rel<B,C,K,K2,r,r2,f,Key.second(A,B,C,H,K,q,r,p),Key.second(A,B,C,H2,K2,q2,r2,z)>) -> Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,z):
  Iso.Rel{Iso.Witness{Related{left,right}},outer_ends(A,B,C,H,K,H2,K2,q,r,q2,r2,p,z,
    Iso.endpoints(A,B,H,H2,q,q2,e,Key.first(A,B,C,H,K,q,r,p),Key.first(A,B,C,H2,K2,q2,r2,z),left),
    Iso.endpoints(B,C,K,K2,r,r2,f,Key.second(A,B,C,H,K,q,r,p),Key.second(A,B,C,H2,K2,q2,r2,z),right))}

def matching_forward(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
                      +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>,
                      -h: H, -k: K, -x: H2, -y: K2, m: Key.Matching(A,B,C,H,K,q,r,h,k),
                      left: Ends.Ends<A,B,H,H2,q,q2,h,x>, right: Ends.Ends<B,C,K,K2,r,r2,k,y>) -> Key.Matching(A,B,C,H2,K2,q2,r2,x,y):
  match q r q2 r2:
    case Raw.Code{qs,Fn.Code{qt}} Raw.Code{Fn.Code{rs},rt} Raw.Code{qs2,Fn.Code{qt2}} Raw.Code{Fn.Code{rs2},rt2}:
      match left right:
        case Ends.Ends{es,et} Ends.Ends{es2,et2}:
          Equal.trans(B,qt2(x),qt(h),rs2(y),Equal.sym(B,qt(h),qt2(x),et),Equal.trans(B,qt(h),rs(k),rs2(y),m,es2))

def matching_backward(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
                       +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>,
                       -h: H, -k: K, -x: H2, -y: K2, m: Key.Matching(A,B,C,H2,K2,q2,r2,x,y),
                       left: Ends.Ends<A,B,H,H2,q,q2,h,x>, right: Ends.Ends<B,C,K,K2,r,r2,k,y>) -> Key.Matching(A,B,C,H,K,q,r,h,k):
  match q r q2 r2:
    case Raw.Code{qs,Fn.Code{qt}} Raw.Code{Fn.Code{rs},rt} Raw.Code{qs2,Fn.Code{qt2}} Raw.Code{Fn.Code{rs2},rt2}:
      match left right:
        case Ends.Ends{es,et} Ends.Ends{es2,et2}:
          Equal.trans(B,qt(h),qt2(x),rs(k),et,Equal.trans(B,qt2(x),rs2(y),rs(k),m,Equal.sym(B,rs(k),rs2(y),es2)))

def ForwardAt(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
               -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, -q2: Raw.Code<A,B,H2>, -r2: Raw.Code<B,C,K2>,
               -e: Iso.Code<H,H2>, -f: Iso.Code<K,K2>, -p: Head(A,B,C,H,K,q,r)) -> Type:
  &z: Head(A,B,C,H2,K2,q2,r2) -> Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,z)

def BackwardAt(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
                -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, -q2: Raw.Code<A,B,H2>, -r2: Raw.Code<B,C,K2>,
                -e: Iso.Code<H,H2>, -f: Iso.Code<K,K2>, -z: Head(A,B,C,H2,K2,q2,r2)) -> Type:
  &p: Head(A,B,C,H,K,q,r) -> Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,z)

def forward_at(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
                +p: Head(A,B,C,H,K,q,r), +x: H2, +y: K2,
                left: Iso.Rel<A,B,H,H2,q,q2,e,Key.first(A,B,C,H,K,q,r,p),x>,
                right: Iso.Rel<B,C,K,K2,r,r2,f,Key.second(A,B,C,H,K,q,r,p),y>, +m: Key.Matching(A,B,C,H2,K2,q2,r2,x,y)) ->
    ForwardAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p):
  (Key.Pullback{x,y,m},make_rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,Key.Pullback{x,y,m},left,right))

def forward_link(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
                  +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
                  +p: Head(A,B,C,H,K,q,r), +x: H2, +y: K2,
                  +left: Iso.Rel<A,B,H,H2,q,q2,e,Key.first(A,B,C,H,K,q,r,p),x>,
                  +right: Iso.Rel<B,C,K,K2,r,r2,f,Key.second(A,B,C,H,K,q,r,p),y>) -> ForwardAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p):
  match p:
    case Key.Pullback{h,k,m}:
      forward_at(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,x,y,left,right,
        matching_forward(A,B,C,H,K,H2,K2,q,r,q2,r2,h,k,x,y,m,Iso.endpoints(A,B,H,H2,q,q2,e,h,x,left),Iso.endpoints(B,C,K,K2,r,r2,f,k,y,right)))

def backward_at(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
                 +z: Head(A,B,C,H2,K2,q2,r2), +h: H, +k: K,
                 left: Iso.Rel<A,B,H,H2,q,q2,e,h,Key.first(A,B,C,H2,K2,q2,r2,z)>,
                 right: Iso.Rel<B,C,K,K2,r,r2,f,k,Key.second(A,B,C,H2,K2,q2,r2,z)>, +m: Key.Matching(A,B,C,H,K,q,r,h,k)) ->
    BackwardAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z):
  (Key.Pullback{h,k,m},make_rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,Key.Pullback{h,k,m},z,left,right))

def backward_link(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
                   +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
                   +z: Head(A,B,C,H2,K2,q2,r2), +h: H, +k: K,
                   +left: Iso.Rel<A,B,H,H2,q,q2,e,h,Key.first(A,B,C,H2,K2,q2,r2,z)>,
                   +right: Iso.Rel<B,C,K,K2,r,r2,f,k,Key.second(A,B,C,H2,K2,q2,r2,z)>) -> BackwardAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z):
  match z:
    case Key.Pullback{x,y,m}:
      backward_at(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z,h,k,left,right,
        matching_backward(A,B,C,H,K,H2,K2,q,r,q2,r2,h,k,x,y,m,Iso.endpoints(A,B,H,H2,q,q2,e,h,x,left),Iso.endpoints(B,C,K,K2,r,r2,f,k,y,right)))

def forth_results(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
                   -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, -q2: Raw.Code<A,B,H2>, -r2: Raw.Code<B,C,K2>, -e: Iso.Code<H,H2>, -f: Iso.Code<K,K2>,
                   -p: Head(A,B,C,H,K,q,r), -p2: Head(A,B,C,H,K,q,r),
                   first: ForwardAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p), second: ForwardAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p2)) ->
    ForthAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,p2):
  match first:
    case (z,rel):
      match second:
        case (z2,rel2):
          (z,(z2,(rel,rel2)))

def back_results(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
                  -q: Raw.Code<A,B,H>, -r: Raw.Code<B,C,K>, -q2: Raw.Code<A,B,H2>, -r2: Raw.Code<B,C,K2>, -e: Iso.Code<H,H2>, -f: Iso.Code<K,K2>,
                  -z: Head(A,B,C,H2,K2,q2,r2), -z2: Head(A,B,C,H2,K2,q2,r2),
                  first: BackwardAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z), second: BackwardAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z2)) ->
    BackAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z,z2):
  match first:
    case (p,rel):
      match second:
        case (p2,rel2):
          (p,(p2,(rel,rel2)))

def forth_right(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
                 +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
                 +p: Head(A,B,C,H,K,q,r), +p2: Head(A,B,C,H,K,q,r), +x: H2, +x2: H2,
                 left: Iso.Rel<A,B,H,H2,q,q2,e,Key.first(A,B,C,H,K,q,r,p),x>, left2: Iso.Rel<A,B,H,H2,q,q2,e,Key.first(A,B,C,H,K,q,r,p2),x2>,
                 result: Iso.PairAt(B,C,K,K2,r,r2,f,Key.second(A,B,C,H,K,q,r,p),Key.second(A,B,C,H,K,q,r,p2))) ->
    ForthAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,p2):
  match result:
    case (y,(y2,(right,right2))):
      forth_results(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,p2,
        forward_link(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,x,y,left,right),forward_link(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p2,x2,y2,left2,right2))

def forth_left(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
                +p: Head(A,B,C,H,K,q,r), +p2: Head(A,B,C,H,K,q,r), next: Iso.Forth(B,C,K,K2,r,r2,f),
                result: Iso.PairAt(A,B,H,H2,q,q2,e,Key.first(A,B,C,H,K,q,r,p),Key.first(A,B,C,H,K,q,r,p2))) ->
    ForthAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,p2):
  match result:
    case (x,(x2,(left,left2))):
      forth_right(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,p2,x,x2,left,left2,next(Key.second(A,B,C,H,K,q,r,p),Key.second(A,B,C,H,K,q,r,p2)))

def forth(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
           +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
           ef: Iso.Forth(A,B,H,H2,q,q2,e), ff: Iso.Forth(B,C,K,K2,r,r2,f), +p: Head(A,B,C,H,K,q,r), +p2: Head(A,B,C,H,K,q,r)) ->
    ForthAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,p2):
  forth_left(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,p2,ff,ef(Key.first(A,B,C,H,K,q,r,p),Key.first(A,B,C,H,K,q,r,p2)))

def back_right(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
                +z: Head(A,B,C,H2,K2,q2,r2), +z2: Head(A,B,C,H2,K2,q2,r2), +h: H, +h2: H,
                left: Iso.Rel<A,B,H,H2,q,q2,e,h,Key.first(A,B,C,H2,K2,q2,r2,z)>, left2: Iso.Rel<A,B,H,H2,q,q2,e,h2,Key.first(A,B,C,H2,K2,q2,r2,z2)>,
                result: Iso.BackAt(B,C,K,K2,r,r2,f,Key.second(A,B,C,H2,K2,q2,r2,z),Key.second(A,B,C,H2,K2,q2,r2,z2))) ->
    BackAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z,z2):
  match result:
    case (k,(k2,(right,right2))):
      back_results(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z,z2,
        backward_link(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z,h,k,left,right),backward_link(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z2,h2,k2,left2,right2))

def back_left(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
               +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
               +z: Head(A,B,C,H2,K2,q2,r2), +z2: Head(A,B,C,H2,K2,q2,r2), next: Iso.Back(B,C,K,K2,r,r2,f),
               result: Iso.BackAt(A,B,H,H2,q,q2,e,Key.first(A,B,C,H2,K2,q2,r2,z),Key.first(A,B,C,H2,K2,q2,r2,z2))) ->
    BackAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z,z2):
  match result:
    case (h,(h2,(left,left2))):
      back_right(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z,z2,h,h2,left,left2,next(Key.second(A,B,C,H2,K2,q2,r2,z),Key.second(A,B,C,H2,K2,q2,r2,z2)))

def back(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data,
          +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
          eb: Iso.Back(A,B,H,H2,q,q2,e), fb: Iso.Back(B,C,K,K2,r,r2,f), +z: Head(A,B,C,H2,K2,q2,r2), +z2: Head(A,B,C,H2,K2,q2,r2)) ->
    BackAt(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z,z2):
  back_left(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,z,z2,fb,eb(Key.first(A,B,C,H2,K2,q2,r2,z),Key.first(A,B,C,H2,K2,q2,r2,z2)))

def Lifted(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data, -I: Data, -J: Data, -I2: Data, -J2: Data,
            +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>,
            +qi: Fn.Code<H,I>, +ri: Fn.Code<K,J>, +qi2: Fn.Code<H2,I2>, +ri2: Fn.Code<K2,J2>) -> Type:
  Iso.Iso<A,C,Head(A,B,C,H,K,q,r),Head(A,B,C,H2,K2,q2,r2),Pair.LinkPair<I,J>,Pair.LinkPair<I2,J2>,
    Key.composition(A,B,C,H,K,q,r),Key.composition(A,B,C,H2,K2,q2,r2),
    Key.pullback_key(A,B,C,H,K,I,J,q,r,qi,ri),Key.pullback_key(A,B,C,H2,K2,I2,J2,q2,r2,qi2,ri2)>

def out_parts(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data, -I: Data, -J: Data, -I2: Data, -J2: Data,
               +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>,
               +qi: Fn.Code<H,I>, +ri: Fn.Code<K,J>, +qi2: Fn.Code<H2,I2>, +ri2: Fn.Code<K2,J2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
               eo: Iso.Out(A,B,H,H2,I,I2,q,q2,qi,qi2,e), fo: Iso.Out(B,C,K,K2,J,J2,r,r2,ri,ri2,f),
               +p: Head(A,B,C,H,K,q,r), +p2: Head(A,B,C,H,K,q,r), +z: Head(A,B,C,H2,K2,q2,r2), +z2: Head(A,B,C,H2,K2,q2,r2),
               first: Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,z), second: Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p2,z2),
               parts: (Key.Same(H,I,qi,Key.first(A,B,C,H,K,q,r,p),Key.first(A,B,C,H,K,q,r,p2)) &
                       Key.Same(K,J,ri,Key.second(A,B,C,H,K,q,r,p),Key.second(A,B,C,H,K,q,r,p2)))) ->
    Key.Same(Head(A,B,C,H2,K2,q2,r2),Pair.LinkPair<I2,J2>,Key.pullback_key(A,B,C,H2,K2,I2,J2,q2,r2,qi2,ri2),z,z2):
  match first second:
    case Iso.Rel{Iso.Witness{Related{left,right}},ends} Iso.Rel{Iso.Witness{Related{left2,right2}},ends2}:
      match parts:
        case (ls,rs):
          Key.keys_backward(A,B,C,H2,K2,I2,J2,q2,r2,qi2,ri2,z,z2,
            eo(Key.first(A,B,C,H,K,q,r,p),Key.first(A,B,C,H,K,q,r,p2),Key.first(A,B,C,H2,K2,q2,r2,z),Key.first(A,B,C,H2,K2,q2,r2,z2),ls,left,left2),
            fo(Key.second(A,B,C,H,K,q,r,p),Key.second(A,B,C,H,K,q,r,p2),Key.second(A,B,C,H2,K2,q2,r2,z),Key.second(A,B,C,H2,K2,q2,r2,z2),rs,right,right2))

def out(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data, -I: Data, -J: Data, -I2: Data, -J2: Data,
         +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>,
         +qi: Fn.Code<H,I>, +ri: Fn.Code<K,J>, +qi2: Fn.Code<H2,I2>, +ri2: Fn.Code<K2,J2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
         eo: Iso.Out(A,B,H,H2,I,I2,q,q2,qi,qi2,e), fo: Iso.Out(B,C,K,K2,J,J2,r,r2,ri,ri2,f),
         +p: Head(A,B,C,H,K,q,r), +p2: Head(A,B,C,H,K,q,r), +z: Head(A,B,C,H2,K2,q2,r2), +z2: Head(A,B,C,H2,K2,q2,r2),
         same: Key.Same(Head(A,B,C,H,K,q,r),Pair.LinkPair<I,J>,Key.pullback_key(A,B,C,H,K,I,J,q,r,qi,ri),p,p2),
         first: Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,z), second: Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p2,z2)) ->
    Key.Same(Head(A,B,C,H2,K2,q2,r2),Pair.LinkPair<I2,J2>,Key.pullback_key(A,B,C,H2,K2,I2,J2,q2,r2,qi2,ri2),z,z2):
  out_parts(A,B,C,H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,qi,ri,qi2,ri2,e,f,eo,fo,p,p2,z,z2,first,second,
    Key.keys_forward(A,B,C,H,K,I,J,q,r,qi,ri,p,p2,same))

def into_parts(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data, -I: Data, -J: Data, -I2: Data, -J2: Data,
                +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>,
                +qi: Fn.Code<H,I>, +ri: Fn.Code<K,J>, +qi2: Fn.Code<H2,I2>, +ri2: Fn.Code<K2,J2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
                ei: Iso.Into(A,B,H,H2,I,I2,q,q2,qi,qi2,e), fi: Iso.Into(B,C,K,K2,J,J2,r,r2,ri,ri2,f),
                +p: Head(A,B,C,H,K,q,r), +p2: Head(A,B,C,H,K,q,r), +z: Head(A,B,C,H2,K2,q2,r2), +z2: Head(A,B,C,H2,K2,q2,r2),
                first: Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,z), second: Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p2,z2),
                parts: (Key.Same(H2,I2,qi2,Key.first(A,B,C,H2,K2,q2,r2,z),Key.first(A,B,C,H2,K2,q2,r2,z2)) &
                        Key.Same(K2,J2,ri2,Key.second(A,B,C,H2,K2,q2,r2,z),Key.second(A,B,C,H2,K2,q2,r2,z2)))) ->
    Key.Same(Head(A,B,C,H,K,q,r),Pair.LinkPair<I,J>,Key.pullback_key(A,B,C,H,K,I,J,q,r,qi,ri),p,p2):
  match first second:
    case Iso.Rel{Iso.Witness{Related{left,right}},ends} Iso.Rel{Iso.Witness{Related{left2,right2}},ends2}:
      match parts:
        case (ls,rs):
          Key.keys_backward(A,B,C,H,K,I,J,q,r,qi,ri,p,p2,
            ei(Key.first(A,B,C,H,K,q,r,p),Key.first(A,B,C,H,K,q,r,p2),Key.first(A,B,C,H2,K2,q2,r2,z),Key.first(A,B,C,H2,K2,q2,r2,z2),ls,left,left2),
            fi(Key.second(A,B,C,H,K,q,r,p),Key.second(A,B,C,H,K,q,r,p2),Key.second(A,B,C,H2,K2,q2,r2,z),Key.second(A,B,C,H2,K2,q2,r2,z2),rs,right,right2))

def into(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data, -I: Data, -J: Data, -I2: Data, -J2: Data,
          +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>,
          +qi: Fn.Code<H,I>, +ri: Fn.Code<K,J>, +qi2: Fn.Code<H2,I2>, +ri2: Fn.Code<K2,J2>, +e: Iso.Code<H,H2>, +f: Iso.Code<K,K2>,
          ei: Iso.Into(A,B,H,H2,I,I2,q,q2,qi,qi2,e), fi: Iso.Into(B,C,K,K2,J,J2,r,r2,ri,ri2,f),
          +p: Head(A,B,C,H,K,q,r), +p2: Head(A,B,C,H,K,q,r), +z: Head(A,B,C,H2,K2,q2,r2), +z2: Head(A,B,C,H2,K2,q2,r2),
          same: Key.Same(Head(A,B,C,H2,K2,q2,r2),Pair.LinkPair<I2,J2>,Key.pullback_key(A,B,C,H2,K2,I2,J2,q2,r2,qi2,ri2),z,z2),
          first: Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p,z), second: Rel(A,B,C,H,K,H2,K2,q,r,q2,r2,e,f,p2,z2)) ->
    Key.Same(Head(A,B,C,H,K,q,r),Pair.LinkPair<I,J>,Key.pullback_key(A,B,C,H,K,I,J,q,r,qi,ri),p,p2):
  into_parts(A,B,C,H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,qi,ri,qi2,ri2,e,f,ei,fi,p,p2,z,z2,first,second,
    Key.keys_forward(A,B,C,H2,K2,I2,J2,q2,r2,qi2,ri2,z,z2,same))

# The lifted action relates each original component; matching proofs add no keys.
# [proof->req~span-composition~1]
# [proof->req~span-representation~1]
def lift(-A: Data, -B: Data, -C: Data, -H: Data, -K: Data, -H2: Data, -K2: Data, -I: Data, -J: Data, -I2: Data, -J2: Data,
          +q: Raw.Code<A,B,H>, +r: Raw.Code<B,C,K>, +q2: Raw.Code<A,B,H2>, +r2: Raw.Code<B,C,K2>,
          +qi: Fn.Code<H,I>, +ri: Fn.Code<K,J>, +qi2: Fn.Code<H2,I2>, +ri2: Fn.Code<K2,J2>,
          e: Iso.Iso<A,B,H,H2,I,I2,q,q2,qi,qi2>, f: Iso.Iso<B,C,K,K2,J,J2,r,r2,ri,ri2>) -> Lifted(A,B,C,H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,qi,ri,qi2,ri2):
  match e f:
    case Iso.Iso{ec,ef,eb,eo,ei} Iso.Iso{fc,ff,fb,fo,fi}:
      Iso.Iso{relation(A,B,C,H,K,H2,K2,q,r,q2,r2,ec,fc),
        p => p2 => forth(A,B,C,H,K,H2,K2,q,r,q2,r2,ec,fc,ef,ff,p,p2),
        z => z2 => back(A,B,C,H,K,H2,K2,q,r,q2,r2,ec,fc,eb,fb,z,z2),
        p => p2 => z => z2 => same => first => second => out(A,B,C,H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,qi,ri,qi2,ri2,ec,fc,eo,fo,p,p2,z,z2,same,first,second),
        p => p2 => z => z2 => same => first => second => into(A,B,C,H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,qi,ri,qi2,ri2,ec,fc,ei,fi,p,p2,z,z2,same,first,second)}
