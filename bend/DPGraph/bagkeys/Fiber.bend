import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../family/Family.bend as Family
import ../support/Core.bend as Key

# SoSyM B.1 Definitions 3–5: source fibers retain actual owned links.
# Their semantic identities are original link keys, not target values.
# [impl->req~span-family-correspondence~1]
def span(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A) -> Raw.Code<Unit,B,Family.Fiber<A,B,H,q,a>>:
  match q:
    case Raw.Code{s,Fn.Code{t}}:
      Raw.Code{Fn.Code{x => Unit{}},Fn.Code{x => t(Family.index(A,B,H,q,a,x))}}

# [impl->req~span-family-correspondence~1]
def key(-A: Data, -B: Data, -H: Data, -I: Data, -q: Raw.Code<A,B,H>, fi: Fn.Code<H,I>, -a: A) -> Fn.Code<Family.Fiber<A,B,H,q,a>,I>:
  match fi:
    case Fn.Code{f}:
      Fn.Code{x => f(Family.index(A,B,H,q,a,x))}

# [proof->req~span-family-correspondence~1]
def same_forward(-A: Data, -B: Data, -H: Data, -I: Data, -q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, -a: A,
                   -x: Family.Fiber<A,B,H,q,a>, -y: Family.Fiber<A,B,H,q,a>,
                   same: Key.Same(Family.Fiber<A,B,H,q,a>,I,key(A,B,H,I,q,fi,a),x,y)) ->
    Key.Same(H,I,fi,Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,y)):
  match fi:
    case Fn.Code{f}:
      same

# [proof->req~span-family-correspondence~1]
def same_backward(-A: Data, -B: Data, -H: Data, -I: Data, -q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, -a: A,
                    -x: Family.Fiber<A,B,H,q,a>, -y: Family.Fiber<A,B,H,q,a>,
                    same: Key.Same(H,I,fi,Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,y))) ->
    Key.Same(Family.Fiber<A,B,H,q,a>,I,key(A,B,H,I,q,fi,a),x,y):
  match fi:
    case Fn.Code{f}:
      same

def respect_ends(-A: Data, -B: Data, -H: Data, +q: Raw.Code<A,B,H>, -a: A,
                   -x: Family.Fiber<A,B,H,q,a>, -y: Family.Fiber<A,B,H,q,a>,
                   ends: Ends.Ends<A,B,H,H,q,q,Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,y)>) ->
    Ends.Ends<Unit,B,Family.Fiber<A,B,H,q,a>,Family.Fiber<A,B,H,q,a>,span(A,B,H,q,a),span(A,B,H,q,a),x,y>:
  match q:
    case Raw.Code{s,Fn.Code{t}}:
      match ends:
        case Ends.Ends{source,target}:
          Ends.Ends{{==},target}

# [proof->req~span-representation~1]
def valid(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, -a: A,
            validity: Key.Valid(A,B,H,I,q,fi)) -> Key.Valid(Unit,B,Family.Fiber<A,B,H,q,a>,I,span(A,B,H,q,a),key(A,B,H,I,q,fi,a)):
  match q fi:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Fn.Code{f}:
      match validity:
        case ((source,target),(identity,respect)):
          ((x => (Unit{},{==}),x => target(Family.index(A,B,H,q,a,x))),
           (x => identity(Family.index(A,B,H,q,a,x)),
            x => y => same => respect_ends(A,B,H,q,a,x,y,
              respect(Family.index(A,B,H,q,a,x),Family.index(A,B,H,q,a,y),same))))
