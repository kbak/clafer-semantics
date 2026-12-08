import Base
import ./Graph.bend as Graph
import ./Formula.bend as Formula

# SoSyM Appendix 2, satisfaction preceding Theorem 3 (legacy B.5).
# An arbitrary predicate on full arity diagrams; no invariance premise.
# [impl->req~bend-graph-foundation~1]
# [impl->req~dpgraph-interpretation~1]
def Satisfies(-S: Type, -A: @-p: S -> Type,
              -R: @-p: S -> @-x: A(p) -> @-y: A(p) -> Type,
              -V: Type, -E: @-x: V -> @-y: V -> Type,
              -U: Type, -G: @-x: U -> @-y: U -> Type,
              meaning: @-p: S -> @-b: Graph.GraphMap<A(p),R(p),U,G> -> Type,
              phi: Formula.Formula<S,A,R,V,E>, -m: Graph.GraphMap<V,E,U,G>) -> Type:
  match phi:
    case Formula.Formula{p,b}:
      meaning(p, Graph.compose(A(p),R(p),V,E,U,G,b,m))
