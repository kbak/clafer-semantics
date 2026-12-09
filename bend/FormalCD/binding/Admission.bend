import Base
import ./Transport.bend as Transport
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# One symbol path and three independent full-map comparisons at that path.
# Their ordinary meaning is exactly Formula.Same; no path uniqueness is assumed.
# [impl->req~formalcd-formula-identity~1]
def Agreement(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              +f: Formula.Code<S,A,R,V,E>, +g: Formula.Code<S,A,R,V,E>) -> Type:
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      &same: {p == q : S} -> Transport.Comparisons(A(q),R(q),V,E,Formula.cast(S,A,R,V,E,p,q,same,b),c)

def reflexive(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              +f: Formula.Code<S,A,R,V,E>) -> Agreement(S,A,R,V,E,f,f):
  match f:
    case Formula.Formula{p,b}: ({==},Transport.refl(A(p),R(p),V,E,b))

# [proof->req~formalcd-formula-identity~1]
def same(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
         +f: Formula.Code<S,A,R,V,E>, +g: Formula.Code<S,A,R,V,E>, agreement: Agreement(S,A,R,V,E,f,g)) ->
    Formula.Same(S,A,R,V,E,f,g):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match agreement:
        case (path,(first,others)): (path,first)

def shape_transport(-A: Data, -R: Data, -V: Data, -E: Data,
                    +observed: Graph.Shape<A,R>, -expected: Graph.Shape<A,R>, +target: Graph.Shape<V,E>,
                    +path: {observed == expected : Graph.Shape<A,R>},
                    +f: Graph.Code<A,R,V,E>, +g: Graph.Code<A,R,V,E>,
                    endpoints: Graph.ShapeValid(A,R,observed), comparisons: Transport.Comparisons(A,R,V,E,f,g)) ->
    Graph.Valid(A,R,V,E,expected,target,f) -> Graph.Valid(A,R,V,E,expected,target,g):
  %path : Graph.Valid(A,R,V,E,_,target,f) -> Graph.Valid(A,R,V,E,_,target,g)
  old => Transport.valid(A,R,V,E,observed,target,f,g,endpoints,comparisons,old)

def observed_transport(-A: Data, -R: Data, -V: Data, -E: Data,
                       -expected: Graph.Shape<A,R>, +target: Graph.Shape<V,E>,
                       +f: Graph.Code<A,R,V,E>, +g: Graph.Code<A,R,V,E>,
                       observed: &shape: Graph.Shape<A,R> -> ({shape == expected : Graph.Shape<A,R>} & Graph.ShapeValid(A,R,shape)),
                       comparisons: Transport.Comparisons(A,R,V,E,f,g), old: Graph.Valid(A,R,V,E,expected,target,f)) ->
    Graph.Valid(A,R,V,E,expected,target,g):
  match observed:
    case (shape,(path,endpoints)):
      +shape: Graph.Shape<A,R> = shape
      +path: {shape == expected : Graph.Shape<A,R>} = path
      shape_transport(A,R,V,E,shape,expected,target,path,f,g,endpoints,comparisons,old)

# Admission can be transported from any semantically equal certified formula.
# The fixed signature provides live endpoint observations, not extra incidence
# assumptions about the raw candidate.
# [proof->req~formalcd-metamodel-disciplines~1]
# [proof->req~formalcd-formula-identity~1]
def transport(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
              -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, +target: Graph.Shape<V,E>,
              +f: Formula.Code<S,A,R,V,E>, +g: Formula.Code<S,A,R,V,E>,
              signature: Diagram.Signature<S,A,R,arity>, agreement: Agreement(S,A,R,V,E,f,g),
              old: Formula.Valid(S,A,R,arity,V,E,target,f)) -> Formula.Valid(S,A,R,arity,V,E,target,g):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match signature:
        case Diagram.Signature{arities}:
          match agreement:
            case (path,comparisons):
              +path: {p == q : S} = path
              observed_transport(A(q),R(q),V,E,arity(q),target,Formula.cast(S,A,R,V,E,p,q,path,b),c,
                arities(q),comparisons,Formula.cast_valid(S,A,R,arity,V,E,target,p,q,path,b,old))

# Raw code remains inspectable without admission. A representation retains an
# actual certified code and full semantic agreement with the supplied candidate.
# [impl->req~formalcd-metamodel-disciplines~1]
type Represents<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data,
                -target: Graph.Shape<V,E>, -candidate: Formula.Code<S,A,R,V,E>> is Type:
  Represents{+formula: Formula.Code<S,A,R,V,E>, valid: Formula.Valid(S,A,R,arity,V,E,target,formula),
             agreement: Agreement(S,A,R,V,E,formula,candidate)}

# [proof->req~formalcd-metamodel-disciplines~1]
def represents(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
               -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, +target: Graph.Shape<V,E>,
               +candidate: Formula.Code<S,A,R,V,E>, valid: Formula.Valid(S,A,R,arity,V,E,target,candidate)) ->
    Represents<S,A,R,arity,V,E,target,candidate>:
  Represents{candidate,valid,reflexive(S,A,R,V,E,candidate)}

# [proof->req~formalcd-metamodel-disciplines~1]
def admitted(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, +target: Graph.Shape<V,E>,
             +candidate: Formula.Code<S,A,R,V,E>, signature: Diagram.Signature<S,A,R,arity>,
             represented: Represents<S,A,R,arity,V,E,target,candidate>) -> Formula.Valid(S,A,R,arity,V,E,target,candidate):
  match represented:
    case Represents{formula,valid,agreement}:
      transport(S,A,R,arity,V,E,target,formula,candidate,signature,agreement,valid)
