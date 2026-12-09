import Base
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Semantics.bend as Semantics

# Whole formula equality transports every part of the satisfaction query.
def At(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -U: Data, -G: Data,
       meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
       +model: Graph.Code<V,E,U,G>, f: Formula.Code<S,A,R,V,E>) -> Type:
  match f:
    case Formula.Formula{p,b}: Semantics.CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b,model)

def Live(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
         f: Formula.Code<S,A,R,V,E>) -> Type:
  match f:
    case Formula.Formula{p,b}: Graph.Realizes(A(p),R(p),V,E,b)

def cast_live(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              -p: S, -q: S, +path: {p == q : S}, +b: Graph.Code<A(p),R(p),V,E>,
              live: Graph.Realizes(A(p),R(p),V,E,b)) ->
    Graph.Realizes(A(q),R(q),V,E,Formula.cast(S,A,R,V,E,p,q,path,b)):
  %h@path : Graph.Realizes(A(_),R(_),V,E,Formula.cast(S,A,R,V,E,p,_,h,b))
  live

def cast_sat(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -U: Data, -G: Data,
             -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
             +model: Graph.Code<V,E,U,G>, -p: S, -q: S, +path: {p == q : S}, +b: Graph.Code<A(p),R(p),V,E>,
             sat: Semantics.CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b,model)) ->
    Semantics.CodeSatisfies(S,A,R,V,E,U,G,meaning,q,Formula.cast(S,A,R,V,E,p,q,path,b),model):
  %h@path : Semantics.CodeSatisfies(S,A,R,V,E,U,G,meaning,_,Formula.cast(S,A,R,V,E,p,_,h,b),model)
  sat

# [proof->req~formalcd-formula-identity~1]
def transport(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -U: Data, -G: Data,
              -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
              ext: Diagram.Extensional(S,A,R,U,G,meaning), +model: Graph.Code<V,E,U,G>,
              +f: Formula.Code<S,A,R,V,E>, +g: Formula.Code<S,A,R,V,E>,
              live: Live(S,A,R,V,E,f), same: Formula.Same(S,A,R,V,E,f,g), sat: At(S,A,R,V,E,U,G,meaning,model,f)) ->
    At(S,A,R,V,E,U,G,meaning,model,g):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (path,equal):
          +path: {p == q : S} = path
          Semantics.respects(S,A,R,V,E,U,G,meaning,ext,q,Formula.cast(S,A,R,V,E,p,q,path,b),c,model,model,
            cast_live(S,A,R,V,E,p,q,path,b,live),equal,Graph.refl(V,E,U,G,model),cast_sat(S,A,R,V,E,U,G,meaning,model,p,q,path,b,sat))
