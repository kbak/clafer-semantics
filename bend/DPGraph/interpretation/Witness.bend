import Base
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics

# Meaning witnesses retain one complete diagram and equality to the supplied
# binding. Equality changes the presentation, not its symbol or semantic meaning.
# The primitive witness owns all required admission and predicate evidence.
# [impl->req~predicate-interpretation~1]
type Evidence<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
              -p: S, -binding: Graph.Code<A(p),R(p),V,E>> is Type:
  Evidence{+diagram: Graph.Code<A(p),R(p),V,E>, primitive: P(p,diagram),
           equal: Graph.Same(A(p),R(p),V,E,diagram,binding)}

def meaning(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
            -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
            p: S, binding: Graph.Code<A(p),R(p),V,E>) -> Type:
  Evidence<S,A,R,V,E,P,p,binding>

# [proof->req~predicate-interpretation~1]
def introduce(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
              +p: S, +binding: Graph.Code<A(p),R(p),V,E>, primitive: P(p,binding)) ->
    Evidence<S,A,R,V,E,P,p,binding>:
  Evidence{binding,primitive,Graph.refl(A(p),R(p),V,E,binding)}

# One affine equality callback is composed, never copied to inspect several edges.
# [proof->req~predicate-interpretation~1]
def transport(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
              +p: S, +binding: Graph.Code<A(p),R(p),V,E>, +next: Graph.Code<A(p),R(p),V,E>,
              equal: Graph.Same(A(p),R(p),V,E,binding,next),
              evidence: Evidence<S,A,R,V,E,P,p,binding>) -> Evidence<S,A,R,V,E,P,p,next>:
  match evidence:
    case Evidence{diagram,primitive,same}:
      Evidence{diagram,primitive,Graph.trans(A(p),R(p),V,E,diagram,binding,next,same,equal)}

# [proof->req~dpgraph-interpretation~1]
def respects(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
             -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type) ->
    Diagram.Extensional(S,A,R,V,E,meaning(S,A,R,V,E,P)):
  p => binding => next => same => evidence => transport(S,A,R,V,E,P,p,binding,next,same,evidence)

# For an already extensional primitive, the witness presentation is exact.
# [proof->req~dpgraph-interpretation~1]
def eliminate(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
              -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
              ext: Diagram.Extensional(S,A,R,V,E,P),
              +p: S, +binding: Graph.Code<A(p),R(p),V,E>, evidence: Evidence<S,A,R,V,E,P,p,binding>) -> P(p,binding):
  match evidence:
    case Evidence{diagram,primitive,same}:
      ext(p,diagram,binding,same,primitive)

# This is the existing generic interpretation interface, with full-map equality.
# [impl->req~predicate-interpretation~1]
def interpretation(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                   +shape: Graph.Shape<V,E>, endpoints: Graph.ShapeValid(V,E,shape),
                   -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type) -> Semantics.Interpretation<S,A,R,V,E>:
  Semantics.Interpretation{shape,endpoints,meaning(S,A,R,V,E,P),respects(S,A,R,V,E,P)}
