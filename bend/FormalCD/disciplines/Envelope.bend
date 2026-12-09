import Base
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/interpretation/Witness.bend as Witness

# Eliminate the envelope without replacing its actual diagram or primitive.
def fold(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type, -T: Type, +p: S,
         +binding: Graph.Code<A(p),R(p),V,E>,
         finish: @+diagram: Graph.Code<A(p),R(p),V,E> -> P(p,diagram) -> Graph.Same(A(p),R(p),V,E,diagram,binding) -> T,
         evidence: Witness.Evidence<S,A,R,V,E,P,p,binding>) -> T:
  match evidence:
    case Witness.Evidence{diagram,primitive,same}: finish(diagram,primitive,same)
