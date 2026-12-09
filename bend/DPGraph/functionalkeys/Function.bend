import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../family/Family.bend as Family
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Unary
import ../isomorphism/Iso.bend as Iso
import ../bagkeys/Fiber.bend as Fiber
import ../bagkeys/Lift.bend as Lift
import ../bagkeys/Bag.bend as Bag

# SoSyM B.1 and Table 3: exactly one original link per source.
# [impl->req~predicate-key-functional~1]
def span(-A: Data, -B: Data, f: Fn.Code<A,B>) -> Raw.Code<A,B,A>:
  Raw.Code{Fn.identity(A),f}

def total(-A: Data, -B: Data, +f: Fn.Code<A,B>) -> Unary.Total(A,B,A,span(A,B,f)):
  a => (a,{==})

def single(-A: Data, -B: Data, +f: Fn.Code<A,B>) -> Unary.SingleValued(A,B,A,A,span(A,B,f),Fn.identity(A)):
  x => y => same => same

def respect(-A: Data, -B: Data, +f: Fn.Code<A,B>, +x: A, +y: A, +same: {x == y : A}) -> Ends.Ends<A,B,A,A,span(A,B,f),span(A,B,f),x,y>:
  match f:
    case Fn.Code{ff}:
      Ends.Ends{same,Equal.cong(A,B,ff,x,y,same)}

def valid(-A: Data, -B: Data, +f: Fn.Code<A,B>, live: Fn.Realizes(A,B,f)) -> Key.Valid(A,B,A,A,span(A,B,f),Fn.identity(A)):
  ((Fn.realize_identity(A),live),(Fn.realize_identity(A),x => y => same => respect(A,B,f,x,y,same)))

def Owned(-A: Data, -B: Data, -f: Fn.Code<A,B>, -a: A) -> Data:
  Family.Fiber<A,B,A,span(A,B,f),a>

def index(-A: Data, -B: Data, -f: Fn.Code<A,B>, -a: A, x: Owned(A,B,f,a)) -> A:
  Family.index(A,B,A,span(A,B,f),a,x)

def ownership(-A: Data, -B: Data, -H: Data, -q: Raw.Code<A,B,H>, -a: A,
    x: Family.Fiber<A,B,H,q,a>) -> Family.Member(A,B,H,q,a,Family.index(A,B,H,q,a,x)):
  match x:
    case Family.Fiber{h,owned}:
      owned

def owned_same(-A: Data, -B: Data, -f: Fn.Code<A,B>, -a: A, +x: Owned(A,B,f,a), +y: Owned(A,B,f,a)) -> {index(A,B,f,a,x) == index(A,B,f,a,y) : A}:
  Equal.trans(A,index(A,B,f,a,x),a,index(A,B,f,a,y),ownership(A,B,A,span(A,B,f),a,x),
    Equal.sym(A,index(A,B,f,a,y),a,ownership(A,B,A,span(A,B,f),a,y)))

def ValueSame(-A: Data, -B: Data, f: Fn.Code<A,B>, -a: A, -b: A) -> Data:
  match f:
    case Fn.Code{ff}:
      {ff(a) == ff(b) : B}

def value_finish(-A: Data, -B: Data, +f: Fn.Code<A,B>, +a: A, +b: A,
    +relation: Iso.Code<Owned(A,B,f,a),Owned(A,B,f,b)>, +y: Owned(A,B,f,b),
    related: Iso.Rel<Unit,B,Owned(A,B,f,a),Owned(A,B,f,b),Fiber.span(A,B,A,span(A,B,f),a),Fiber.span(A,B,A,span(A,B,f),b),relation,Family.Fiber{a,{==}},y>) -> ValueSame(A,B,f,a,b):
  match f:
    case Fn.Code{ff}:
      Equal.trans(B,ff(a),ff(index(A,B,f,b,y)),ff(b),
        Lift.target_ends(Unit,B,Owned(A,B,f,a),Owned(A,B,f,b),Fiber.span(A,B,A,span(A,B,f),a),Fiber.span(A,B,A,span(A,B,f),b),Family.Fiber{a,{==}},y,
          Iso.endpoints(Unit,B,Owned(A,B,f,a),Owned(A,B,f,b),Fiber.span(A,B,A,span(A,B,f),a),Fiber.span(A,B,A,span(A,B,f),b),relation,Family.Fiber{a,{==}},y,related)),
        Equal.cong(A,B,ff,index(A,B,f,b,y),b,ownership(A,B,A,span(A,B,f),b,y)))

def value_result(-A: Data, -B: Data, +f: Fn.Code<A,B>, +a: A, +b: A,
    +relation: Iso.Code<Owned(A,B,f,a),Owned(A,B,f,b)>,
    result: Iso.ForwardAt(Unit,B,Owned(A,B,f,a),Owned(A,B,f,b),Fiber.span(A,B,A,span(A,B,f),a),Fiber.span(A,B,A,span(A,B,f),b),relation,Family.Fiber{a,{==}})) -> ValueSame(A,B,f,a,b):
  match result:
    case (y,related):
      value_finish(A,B,f,a,b,relation,y,related)

# [proof->req~predicate-key-functional~1]
def bag_to_value(-A: Data, -B: Data, +f: Fn.Code<A,B>, +a: A, +b: A,
    e: Bag.BagEquiv(A,B,A,A,A,A,span(A,B,f),span(A,B,f),Fn.identity(A),Fn.identity(A),a,b)) -> ValueSame(A,B,f,a,b):
  match e:
    case Iso.Iso{relation,forth,back,out,into}:
      value_result(A,B,f,a,b,relation,Iso.lift_forward(Unit,B,Owned(A,B,f,a),Owned(A,B,f,b),Fiber.span(A,B,A,span(A,B,f),a),Fiber.span(A,B,A,span(A,B,f),b),relation,forth,Family.Fiber{a,{==}}))

def relation(-A: Data, -B: Data, -f: Fn.Code<A,B>, -a: A, -b: A) -> Iso.Code<Owned(A,B,f,a),Owned(A,B,f,b)>:
  Iso.Code{x => y => Unit}

def related(-A: Data, -B: Data, +f: Fn.Code<A,B>, -a: A, -b: A, +same: ValueSame(A,B,f,a,b),
    +x: Owned(A,B,f,a), +y: Owned(A,B,f,b)) -> Iso.Rel<Unit,B,Owned(A,B,f,a),Owned(A,B,f,b),Fiber.span(A,B,A,span(A,B,f),a),Fiber.span(A,B,A,span(A,B,f),b),relation(A,B,f,a,b),x,y>:
  match f:
    case Fn.Code{ff}:
      Iso.Rel{Iso.Witness{Unit{}},Ends.Ends{{==},
        Equal.trans(B,ff(index(A,B,f,a,x)),ff(a),ff(index(A,B,f,b,y)),
          Equal.cong(A,B,ff,index(A,B,f,a,x),a,ownership(A,B,A,span(A,B,f),a,x)),
          Equal.trans(B,ff(a),ff(b),ff(index(A,B,f,b,y)),same,
            Equal.cong(A,B,ff,b,index(A,B,f,b,y),Equal.sym(A,index(A,B,f,b,y),b,ownership(A,B,A,span(A,B,f),b,y)))))}}

# [proof->req~predicate-key-functional~1]
def bag_of_value(-A: Data, -B: Data, +f: Fn.Code<A,B>, +a: A, +b: A, +same: ValueSame(A,B,f,a,b)) ->
    Bag.BagEquiv(A,B,A,A,A,A,span(A,B,f),span(A,B,f),Fn.identity(A),Fn.identity(A),a,b):
  Iso.Iso{relation(A,B,f,a,b),
    x => y => (Family.Fiber{b,{==}},(Family.Fiber{b,{==}},
      (related(A,B,f,a,b,same,x,Family.Fiber{b,{==}}),related(A,B,f,a,b,same,y,Family.Fiber{b,{==}})))),
    x => y => (Family.Fiber{a,{==}},(Family.Fiber{a,{==}},
      (related(A,B,f,a,b,same,Family.Fiber{a,{==}},x),related(A,B,f,a,b,same,Family.Fiber{a,{==}},y)))),
    x => x2 => y => y2 => eq => first => second => owned_same(A,B,f,b,y,y2),
    x => x2 => y => y2 => eq => first => second => owned_same(A,B,f,a,x,x2)}
