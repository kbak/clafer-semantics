import Base
import ./Code.bend as Vocabulary
import ./Formula.bend as Formula
import ./Cancel.bend as Cancel
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/pushout/Bank.bend as Bank

# The projection acts on the whole arity. Its direction is target arity to
# built-in arity, so embedding precomposes a built-in binding with project.
# [impl->req~formalcd-signature-extension~1]
def binding(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -include: Builtin.Symbol -> S,
            -V: Data, -E: Data, code: Vocabulary.Code<S,A,R,include>, +p: Builtin.Symbol,
            b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>) -> Graph.Code<A(include(p)),R(include(p)),V,E>:
  Graph.compose(A(include(p)),R(include(p)),Arity.vertices(p),Arity.edges(p),V,E,Vocabulary.project(S,A,R,include,code,p),b)

# [proof->req~formalcd-signature-extension~1]
def valid_at(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
             -V: Data, -E: Data, +target: Graph.Shape<V,E>, +code: Vocabulary.Code<S,A,R,include>, +p: Builtin.Symbol,
             +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>,
             at: Vocabulary.At<S,A,R,arity,include,code,p>, bv: Graph.Valid(Arity.vertices(p),Arity.edges(p),V,E,Arity.shape(p),target,b)) ->
    Graph.Valid(A(include(p)),R(include(p)),V,E,arity(include(p)),target,binding(S,A,R,include,V,E,code,p,b)):
  match at:
    case Vocabulary.At{shape,pv,lv,lp,pl}:
      Bank.compose_at(A(include(p)),R(include(p)),Arity.vertices(p),Arity.edges(p),V,E,
        arity(include(p)),Arity.shape(p),target,Vocabulary.project(S,A,R,include,code,p),b,shape,pv,bv)

# [proof->req~formula-translation~1]
def translate(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -include: Builtin.Symbol -> S,
              -V: Data, -E: Data, -W: Data, -F: Data, +code: Vocabulary.Code<S,A,R,include>, +p: Builtin.Symbol,
              +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>, +map: Graph.Code<V,E,W,F>) ->
    Graph.Same(A(include(p)),R(include(p)),W,F,
      binding(S,A,R,include,W,F,code,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,W,F,b,map)),
      Graph.compose(A(include(p)),R(include(p)),V,E,W,F,binding(S,A,R,include,V,E,code,p,b),map)):
  Graph.sym(A(include(p)),R(include(p)),W,F,
    Graph.compose(A(include(p)),R(include(p)),V,E,W,F,binding(S,A,R,include,V,E,code,p,b),map),
    binding(S,A,R,include,W,F,code,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,W,F,b,map)),
    Graph.associative(A(include(p)),R(include(p)),Arity.vertices(p),Arity.edges(p),V,E,W,F,Vocabulary.project(S,A,R,include,code,p),b,map))

# [proof->req~formalcd-signature-extension~1]
def injective_at(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
                 -V: Data, -E: Data, +code: Vocabulary.Code<S,A,R,include>, +p: Builtin.Symbol,
                 +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>, +c: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>,
                 at: Vocabulary.At<S,A,R,arity,include,code,p>,
                 same: Graph.Same(A(include(p)),R(include(p)),V,E,binding(S,A,R,include,V,E,code,p,b),binding(S,A,R,include,V,E,code,p,c))) ->
    Graph.Same(Arity.vertices(p),Arity.edges(p),V,E,b,c):
  match at:
    case Vocabulary.At{shape,pv,lv,lp,pl}:
      Cancel.maps(Arity.vertices(p),Arity.edges(p),A(include(p)),R(include(p)),V,E,
        Vocabulary.lift(S,A,R,include,code,p),Vocabulary.project(S,A,R,include,code,p),b,c,
        Graph.realizes(Arity.vertices(p),Arity.edges(p),A(include(p)),R(include(p)),Arity.shape(p),arity(include(p)),Vocabulary.lift(S,A,R,include,code,p),lv),lp,same)

# The canonical included symbol occurs only in the specification. The actual
# output below obtains its symbol from live evaluation and retains full equality.
# [impl->req~formalcd-signature-extension~1]
type Embedded<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
            -V: Data, -E: Data, -target: Graph.Shape<V,E>, -code: Vocabulary.Code<S,A,R,include>,
            -p: Builtin.Symbol, -b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>> is Type:
  Embedded{+formula: Formula.Code<S,A,R,V,E>, valid: Formula.Valid(S,A,R,arity,V,E,target,formula),
    agrees: Formula.Same(S,A,R,V,E,Formula.Formula{include(p),binding(S,A,R,include,V,E,code,p,b)},formula)}

def from_symbol(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
                -V: Data, -E: Data, +target: Graph.Shape<V,E>, +code: Vocabulary.Code<S,A,R,include>, +p: Builtin.Symbol,
                +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>,
                valid: Graph.Valid(A(include(p)),R(include(p)),V,E,arity(include(p)),target,binding(S,A,R,include,V,E,code,p,b)),
                symbol: Fn.RealizationAt(Builtin.Symbol,S,Fn.Code{include},p)) -> Embedded<S,A,R,arity,include,V,E,target,code,p,b>:
  match symbol:
    case (q,eq):
      +q: S = q
      +eq: {q == include(p) : S} = eq
      +reverse: {include(p) == q : S} = Equal.sym(S,q,include(p),eq)
      +mapped: Graph.Code<A(q),R(q),V,E> = Formula.cast(S,A,R,V,E,include(p),q,reverse,binding(S,A,R,include,V,E,code,p,b))
      Embedded{Formula.Formula{q,mapped},Formula.cast_valid(S,A,R,arity,V,E,target,include(p),q,reverse,binding(S,A,R,include,V,E,code,p,b),valid),
        (reverse,Graph.refl(A(q),R(q),V,E,mapped))}

# [impl->req~formalcd-signature-extension~1]
def formula(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
            -V: Data, -E: Data, +target: Graph.Shape<V,E>, +code: Vocabulary.Code<S,A,R,include>, +p: Builtin.Symbol,
            +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>,
            symbols: Fn.Realizes(Builtin.Symbol,S,Fn.Code{include}), at: Vocabulary.At<S,A,R,arity,include,code,p>,
            bv: Graph.Valid(Arity.vertices(p),Arity.edges(p),V,E,Arity.shape(p),target,b)) -> Embedded<S,A,R,arity,include,V,E,target,code,p,b>:
  from_symbol(S,A,R,arity,include,V,E,target,code,p,b,valid_at(S,A,R,arity,include,V,E,target,code,p,b,at,bv),symbols(p))
