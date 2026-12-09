import Base
import ../realization/Bank.bend as Bank
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic

def decode(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, x: Empty) -> Formula.Code<S,A,R,V,E>:
  match x:

def member(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, p: S, b: Graph.Code<A(p),R(p),V,E>) -> Type:
  Empty

# [proof->req~formalcd-realization-boundaries~1]
def exact(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -shape: Graph.Shape<V,E>) ->
    Bank.Exact<Empty,S,A,R,arity,V,E,shape,decode(S,A,R,V,E),member(S,A,R,V,E)>:
  Bank.Exact{x => Logic.absurd(&c: Formula.Code<S,A,R,V,E> -> {c == decode(S,A,R,V,E,x) : Formula.Code<S,A,R,V,E>},x),
    x => Logic.absurd(Formula.Valid(S,A,R,arity,V,E,shape,decode(S,A,R,V,E,x)) & Empty,x),
    c => valid => absent => Logic.absurd(&x: Empty -> Formula.Same(S,A,R,V,E,decode(S,A,R,V,E,x),c),absent),
    x => y => same => Logic.absurd({x == y : Empty},x)}
