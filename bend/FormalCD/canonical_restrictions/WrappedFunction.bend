import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/support/Core.bend as Key
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/functionalkeys/Function.bend as Function
import ../../DPGraph/functionalkeys/Normalize.bend as Normalize
import ../../DPGraph/bagkeys/Bag.bend as Bag

# SoSyM Figure 21c/Table 3: the actual ambient function span retains one
# original identity per source. Wrapping changes neither the bag nor its value.
def span(-A: Data, -B: Data, +f: Fn.Code<A,B>) -> Raw.Code<A,B,Vertex.Box<A>>:
  Arrow.wrap_span(A,B,A,Function.span(A,B,f))

def key(-A: Data) -> Fn.Code<Vertex.Box<A>,Vertex.Box<A>>:
  Arrow.wrap_key(A,A,Fn.identity(A))

def certificate(-A: Data, -B: Data, +f: Fn.Code<A,B>) -> Normalize.Certificate<A,B,Vertex.Box<A>,span(A,B,f),f>:
  match f:
    case Fn.Code{action}:
      Normalize.Certificate{
        x => y => ((Vertex.unbox(A,x),Ends.Ends{{==},{==}}),(Vertex.unbox(A,y),Ends.Ends{{==},{==}})),
        a => b => ((Vertex.Box{a},Ends.Ends{{==},{==}}),(Vertex.Box{b},Ends.Ends{{==},{==}}))}

def single(-A: Data, -B: Data, +f: Fn.Code<A,B>) -> Unary.SingleValued(A,B,Vertex.Box<A>,Vertex.Box<A>,span(A,B,f),key(A)):
  match f:
    case Fn.Code{action}: x => y => same => Arrow.same_backward(A,A,Fn.identity(A),x,y,same)

def respect(-A: Data, -B: Data, +f: Fn.Code<A,B>) -> Key.Respect(A,B,Vertex.Box<A>,Vertex.Box<A>,span(A,B,f),key(A)):
  x => y => same => Arrow.wrap_respect(A,B,A,A,Function.span(A,B,f),Fn.identity(A),a => b => eq => Function.respect(A,B,f,a,b,eq),x,y,same)

# Both the forward action and its inverse preserve original represented keys.
# [proof->req~span-representation~1]
def iso(-A: Data, -B: Data, +f: Fn.Code<A,B>) ->
    Iso.Iso<A,B,Vertex.Box<A>,A,Vertex.Box<A>,A,span(A,B,f),Function.span(A,B,f),key(A),Fn.identity(A)>:
  Normalize.iso(A,B,Vertex.Box<A>,Vertex.Box<A>,span(A,B,f),key(A),f,certificate(A,B,f),respect(A,B,f),single(A,B,f))

def Bags(-A: Data, -B: Data, +f: Fn.Code<A,B>, -a: A, -b: A) -> Type:
  Bag.BagEquiv(A,B,Vertex.Box<A>,Vertex.Box<A>,Vertex.Box<A>,Vertex.Box<A>,span(A,B,f),span(A,B,f),key(A),key(A),a,b)

# No live evaluation of f is needed: the only chosen supports are the supplied
# sources themselves. The conclusion compares values of that same fixed f.
# [proof->req~formalcd-realization-boundaries~1]
# [proof->req~predicate-key-functional~1]
def to_value(-A: Data, -B: Data, +f: Fn.Code<A,B>, +a: A, +b: A, bags: Bags(A,B,f,a,b)) -> Function.ValueSame(A,B,f,a,b):
  Function.bag_to_value(A,B,f,a,b,
    Bag.forward(A,B,Vertex.Box<A>,A,Vertex.Box<A>,A,span(A,B,f),Function.span(A,B,f),key(A),Fn.identity(A),a,b,iso(A,B,f),iso(A,B,f),bags))

# [proof->req~formalcd-realization-boundaries~1]
# [proof->req~predicate-key-functional~1]
def of_value(-A: Data, -B: Data, +f: Fn.Code<A,B>, +a: A, +b: A, +same: Function.ValueSame(A,B,f,a,b)) -> Bags(A,B,f,a,b):
  Bag.backward(A,B,Vertex.Box<A>,A,Vertex.Box<A>,A,span(A,B,f),Function.span(A,B,f),key(A),Fn.identity(A),a,b,iso(A,B,f),iso(A,B,f),Function.bag_of_value(A,B,f,a,b,same))
