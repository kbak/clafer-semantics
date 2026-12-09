import Base
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# Typed effective membership ignores arbitrary markings on malformed raw inputs.
def Member(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type, candidate: Formula.Code<S,A,R,V,E>) -> Type:
  match candidate:
    case Formula.Formula{p,b}: P(p,b)

def cast(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type, -p: S, -q: S, +path: {p == q : S}, +b: Graph.Code<A(p),R(p),V,E>, proof: P(p,b)) ->
    P(q,Formula.cast(S,A,R,V,E,p,q,path,b)):
  %h@path : P(_,Formula.cast(S,A,R,V,E,p,_,h,b))
  proof

# [proof->req~formalcd-formula-identity~1]
def transport(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type, +first: Formula.Code<S,A,R,V,E>, +second: Formula.Code<S,A,R,V,E>,
    ext: Diagram.Extensional(S,A,R,V,E,P), same: Formula.Same(S,A,R,V,E,first,second), proof: Member(S,A,R,V,E,P,first)) -> Member(S,A,R,V,E,P,second):
  match first second:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (path,maps):
          +path: {p == q : S} = path
          ext(q,Formula.cast(S,A,R,V,E,p,q,path,b),c,maps,cast(S,A,R,V,E,P,p,q,path,b,proof))

def equal(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type, -first: Formula.Code<S,A,R,V,E>, -second: Formula.Code<S,A,R,V,E>,
    same: {first == second : Formula.Code<S,A,R,V,E>}, proof: Member(S,A,R,V,E,P,first)) -> Member(S,A,R,V,E,P,second):
  %same : Member(S,A,R,V,E,P,_)
  proof
