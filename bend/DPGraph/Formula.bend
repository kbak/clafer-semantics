import Base
import ./Graph.bend as Graph

# SoSyM Appendix 2 Definitions 7–8: signature (S,A,R), full binding.
# [impl->req~bend-graph-foundation~1]
# [impl->req~dpgraph-core~1]
type Formula<-S: Type, -A: @-p: S -> Type,
             -R: @-p: S -> @-x: A(p) -> @-y: A(p) -> Type,
             -V: Type, -E: @-x: V -> @-y: V -> Type> is Type:
  Formula{symbol: S, binding: Graph.GraphMap<A(symbol), R(symbol), V, E>}

# SoSyM Appendix 2 Definition 10, fixed signature.
# [impl->req~formula-translation~1]
def translate(-S: Type, -A: @-p: S -> Type,
              -R: @-p: S -> @-x: A(p) -> @-y: A(p) -> Type,
              -V: Type, -E: @-x: V -> @-y: V -> Type,
              -W: Type, -F: @-x: W -> @-y: W -> Type,
              phi: Formula<S,A,R,V,E>, f: Graph.GraphMap<V,E,W,F>) -> Formula<S,A,R,W,F>:
  match phi:
    case Formula{p,b}:
      Formula{p, Graph.compose(A(p),R(p),V,E,W,F,b,f)}
