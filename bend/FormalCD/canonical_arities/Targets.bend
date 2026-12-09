import Base
import ../reification/Tags.bend as Tags
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/inclusion/Ambient.bend as Ambient

# Equality changes an observed result, never the fixed source function.
def result(-X: Data, -Y: Data, -code: Fn.Code<X,Y>, -x: X, -a: Y, -b: Y,
    same: {a == b : Y}, proof: Fn.At(X,Y,code,x,a)) -> Fn.At(X,Y,code,x,b):
  %same : Fn.At(X,Y,code,x,_)
  proof

def lift(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    -L: Data, -action: L -> E, +c: Formula.Code<S,A,R,V,E>, -i: R(Formula.symbol(S,A,R,V,E,c)), -l: L,
    proof: Fn.At(R(Formula.symbol(S,A,R,V,E,c)),E,Graph.edge_code(A(Formula.symbol(S,A,R,V,E,c)),R(Formula.symbol(S,A,R,V,E,c)),V,E,Formula.binding(S,A,R,V,E,c)),i,action(l))) ->
    Ambient.Equal(L,R(Formula.symbol(S,A,R,V,E,c)),Tags.Object<V,E,F,S>,Fn.Code{x => Tags.arrow(V,E,F,S,action(x))},
      Fn.compose(R(Formula.symbol(S,A,R,V,E,c)),E,Tags.Object<V,E,F,S>,Graph.edge_code(A(Formula.symbol(S,A,R,V,E,c)),R(Formula.symbol(S,A,R,V,E,c)),V,E,Formula.binding(S,A,R,V,E,c)),Fn.Code{Tags.arrow(V,E,F,S)}),l,i):
  match c:
    case Formula.Formula{p,Graph.Code{vs,Fn.Code{es}}}:
      Equal.cong(E,Tags.Object<V,E,F,S>,Tags.arrow(V,E,F,S),action(l),es(i),proof)

# A live observation of the full candidate makes its erased binding usable.
def observed(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    -L: Data, -action: L -> E, +c: Formula.Code<S,A,R,V,E>, -d: Formula.Code<S,A,R,V,E>, same: {c == d : Formula.Code<S,A,R,V,E>}) ->
    @-i: R(Formula.symbol(S,A,R,V,E,d)) -> @-l: L ->
    Fn.At(R(Formula.symbol(S,A,R,V,E,d)),E,Graph.edge_code(A(Formula.symbol(S,A,R,V,E,d)),R(Formula.symbol(S,A,R,V,E,d)),V,E,Formula.binding(S,A,R,V,E,d)),i,action(l)) ->
    Ambient.Equal(L,R(Formula.symbol(S,A,R,V,E,d)),Tags.Object<V,E,F,S>,Fn.Code{x => Tags.arrow(V,E,F,S,action(x))},
      Fn.compose(R(Formula.symbol(S,A,R,V,E,d)),E,Tags.Object<V,E,F,S>,Graph.edge_code(A(Formula.symbol(S,A,R,V,E,d)),R(Formula.symbol(S,A,R,V,E,d)),V,E,Formula.binding(S,A,R,V,E,d)),Fn.Code{Tags.arrow(V,E,F,S)}),l,i):
  %same : @-i: R(Formula.symbol(S,A,R,V,E,_)) -> @-l: L ->
    Fn.At(R(Formula.symbol(S,A,R,V,E,_)),E,Graph.edge_code(A(Formula.symbol(S,A,R,V,E,_)),R(Formula.symbol(S,A,R,V,E,_)),V,E,Formula.binding(S,A,R,V,E,_)),i,action(l)) ->
    Ambient.Equal(L,R(Formula.symbol(S,A,R,V,E,_)),Tags.Object<V,E,F,S>,Fn.Code{x => Tags.arrow(V,E,F,S,action(x))},
      Fn.compose(R(Formula.symbol(S,A,R,V,E,_)),E,Tags.Object<V,E,F,S>,Graph.edge_code(A(Formula.symbol(S,A,R,V,E,_)),R(Formula.symbol(S,A,R,V,E,_)),V,E,Formula.binding(S,A,R,V,E,_)),Fn.Code{Tags.arrow(V,E,F,S)}),l,i)
  i => l => proof => lift(V,E,F,S,A,R,L,action,c,i,l,proof)
