import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../family/Family.bend as Family
import ../support/Core.bend as Key
import ../isomorphism/Iso.bend as Iso
import ./Fiber.bend as Fiber

# The fiber relation retains the original isomorphism witness and link keys.
def relation(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>,
               -original: Iso.Code<H,K>, -a: A) -> Iso.Code<Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>>:
  Iso.Code{x => y => Iso.Rel<A,B,H,K,q,r,original,Family.index(A,B,H,q,a,x),Family.index(A,B,K,r,a,y)>}

def unrel(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -original: Iso.Code<H,K>, -a: A,
            -x: Family.Fiber<A,B,H,q,a>, -y: Family.Fiber<A,B,K,r,a>,
            rel: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),x,y>) ->
    Iso.Rel<A,B,H,K,q,r,original,Family.index(A,B,H,q,a,x),Family.index(A,B,K,r,a,y)>:
  match rel:
    case Iso.Rel{Iso.Witness{original_rel},ends}:
      original_rel

def forward_at(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +original: Iso.Code<H,K>, -a: A,
                 +x: Family.Fiber<A,B,H,q,a>, +y: K,
                 +rel: Iso.Rel<A,B,H,K,q,r,original,Family.index(A,B,H,q,a,x),y>) ->
    Iso.ForwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),x):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match x:
        case Family.Fiber{h,owned}:
          match rel:
            case Iso.Rel{core,Ends.Ends{es,et}}:
              (Family.Fiber{y,Equal.trans(A,rs(y),qs(h),a,Equal.sym(A,qs(h),rs(y),es),owned)},
                Iso.Rel{Iso.Witness{rel},Ends.Ends{{==},et}})

def backward_at(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +original: Iso.Code<H,K>, -a: A,
                  +x: H, +y: Family.Fiber<A,B,K,r,a>,
                  +rel: Iso.Rel<A,B,H,K,q,r,original,x,Family.index(A,B,K,r,a,y)>) ->
    Iso.BackwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),y):
  match q r:
    case Raw.Code{Fn.Code{qs},Fn.Code{qt}} Raw.Code{Fn.Code{rs},Fn.Code{rt}}:
      match y:
        case Family.Fiber{k,owned}:
          match rel:
            case Iso.Rel{core,Ends.Ends{es,et}}:
              (Family.Fiber{x,Equal.trans(A,qs(x),rs(k),a,es,owned)},
                Iso.Rel{Iso.Witness{rel},Ends.Ends{{==},et}})

def forward_pair(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -original: Iso.Code<H,K>, -a: A,
                   -x: Family.Fiber<A,B,H,q,a>, -x2: Family.Fiber<A,B,H,q,a>,
                   first: Iso.ForwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),x),
                   second: Iso.ForwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),x2)) ->
    Iso.PairAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),x,x2):
  match first:
    case (y,rel):
      match second:
        case (y2,rel2):
          (y,(y2,(rel,rel2)))

def backward_pair(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -original: Iso.Code<H,K>, -a: A,
                    -y: Family.Fiber<A,B,K,r,a>, -y2: Family.Fiber<A,B,K,r,a>,
                    first: Iso.BackwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),y),
                    second: Iso.BackwardAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),y2)) ->
    Iso.BackAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),y,y2):
  match first:
    case (x,rel):
      match second:
        case (x2,rel2):
          (x,(x2,(rel,rel2)))

def forth_finish(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +original: Iso.Code<H,K>, -a: A,
                   +x: Family.Fiber<A,B,H,q,a>, +x2: Family.Fiber<A,B,H,q,a>,
                   result: Iso.PairAt(A,B,H,K,q,r,original,Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,x2))) ->
    Iso.PairAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),x,x2):
  match result:
    case (y,(y2,(rel,rel2))):
      forward_pair(A,B,H,K,q,r,original,a,x,x2,forward_at(A,B,H,K,q,r,original,a,x,y,rel),forward_at(A,B,H,K,q,r,original,a,x2,y2,rel2))

def back_finish(-A: Data, -B: Data, -H: Data, -K: Data, +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +original: Iso.Code<H,K>, -a: A,
                  +y: Family.Fiber<A,B,K,r,a>, +y2: Family.Fiber<A,B,K,r,a>,
                  result: Iso.BackAt(A,B,H,K,q,r,original,Family.index(A,B,K,r,a,y),Family.index(A,B,K,r,a,y2))) ->
    Iso.BackAt(Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),y,y2):
  match result:
    case (x,(x2,(rel,rel2))):
      backward_pair(A,B,H,K,q,r,original,a,y,y2,backward_at(A,B,H,K,q,r,original,a,x,y,rel),backward_at(A,B,H,K,q,r,original,a,x2,y2,rel2))

def out(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
          +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +original: Iso.Code<H,K>, -a: A,
          preserves: Iso.Out(A,B,H,K,I,J,q,r,fi,gi,original),
          +x: Family.Fiber<A,B,H,q,a>, +x2: Family.Fiber<A,B,H,q,a>, +y: Family.Fiber<A,B,K,r,a>, +y2: Family.Fiber<A,B,K,r,a>,
          same: Key.Same(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,fi,a),x,x2),
          first: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),x,y>,
          second: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),x2,y2>) ->
    Key.Same(Family.Fiber<A,B,K,r,a>,J,Fiber.key(A,B,K,J,r,gi,a),y,y2):
  Fiber.same_backward(A,B,K,J,r,gi,a,y,y2,
    preserves(Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,x2),Family.index(A,B,K,r,a,y),Family.index(A,B,K,r,a,y2),
      Fiber.same_forward(A,B,H,I,q,fi,a,x,x2,same),unrel(A,B,H,K,q,r,original,a,x,y,first),unrel(A,B,H,K,q,r,original,a,x2,y2,second)))

def into(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
           +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, +original: Iso.Code<H,K>, -a: A,
           reflects: Iso.Into(A,B,H,K,I,J,q,r,fi,gi,original),
           +x: Family.Fiber<A,B,H,q,a>, +x2: Family.Fiber<A,B,H,q,a>, +y: Family.Fiber<A,B,K,r,a>, +y2: Family.Fiber<A,B,K,r,a>,
           same: Key.Same(Family.Fiber<A,B,K,r,a>,J,Fiber.key(A,B,K,J,r,gi,a),y,y2),
           first: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),x,y>,
           second: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),x2,y2>) ->
    Key.Same(Family.Fiber<A,B,H,q,a>,I,Fiber.key(A,B,H,I,q,fi,a),x,x2):
  Fiber.same_backward(A,B,H,I,q,fi,a,x,x2,
    reflects(Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,x2),Family.index(A,B,K,r,a,y),Family.index(A,B,K,r,a,y2),
      Fiber.same_forward(A,B,K,J,r,gi,a,y,y2,same),unrel(A,B,H,K,q,r,original,a,x,y,first),unrel(A,B,H,K,q,r,original,a,x2,y2,second)))

# SoSyM B.1 Theorem 2: isomorphisms act on owned source fibers.
# [proof->req~span-family-correspondence~1]
# [proof->req~span-representation~1]
def lift(-A: Data, -B: Data, -H: Data, -K: Data, -I: Data, -J: Data,
           +q: Raw.Code<A,B,H>, +r: Raw.Code<A,B,K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -a: A,
           e: Iso.Iso<A,B,H,K,I,J,q,r,fi,gi>) ->
    Iso.Iso<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,I,J,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),Fiber.key(A,B,H,I,q,fi,a),Fiber.key(A,B,K,J,r,gi,a)>:
  match e:
    case Iso.Iso{original,forth,back,preserves,reflects}:
      Iso.Iso{relation(A,B,H,K,q,r,original,a),
        x => x2 => forth_finish(A,B,H,K,q,r,original,a,x,x2,forth(Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,x2))),
        y => y2 => back_finish(A,B,H,K,q,r,original,a,y,y2,back(Family.index(A,B,K,r,a,y),Family.index(A,B,K,r,a,y2))),
        x => x2 => y => y2 => same => first => second => out(A,B,H,K,I,J,q,r,fi,gi,original,a,preserves,x,x2,y,y2,same,first,second),
        x => x2 => y => y2 => same => first => second => into(A,B,H,K,I,J,q,r,fi,gi,original,a,reflects,x,x2,y,y2,same,first,second)}

def target_ends(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -x: H, -y: K,
                 ends: Ends.Ends<A,B,H,K,q,r,x,y>) -> Ends.EqAt(H,K,B,Raw.target(A,B,H,q),Raw.target(A,B,K,r),x,y):
  match ends:
    case Ends.Ends{source,target}:
      target

# Every related owned output evaluates to the original target value.
# [proof->req~span-family-correspondence~1]
def target_action(-A: Data, -B: Data, -H: Data, -K: Data, -q: Raw.Code<A,B,H>, -r: Raw.Code<A,B,K>, -original: Iso.Code<H,K>, -a: A,
                    -x: Family.Fiber<A,B,H,q,a>, -y: Family.Fiber<A,B,K,r,a>,
                    rel: Iso.Rel<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,K,r,a>,Fiber.span(A,B,H,q,a),Fiber.span(A,B,K,r,a),relation(A,B,H,K,q,r,original,a),x,y>) ->
    Ends.EqAt(H,K,B,Raw.target(A,B,H,q),Raw.target(A,B,K,r),Family.index(A,B,H,q,a,x),Family.index(A,B,K,r,a,y)):
  target_ends(A,B,H,K,q,r,Family.index(A,B,H,q,a,x),Family.index(A,B,K,r,a,y),
    Iso.endpoints(A,B,H,K,q,r,original,Family.index(A,B,H,q,a,x),Family.index(A,B,K,r,a,y),unrel(A,B,H,K,q,r,original,a,x,y,rel)))
