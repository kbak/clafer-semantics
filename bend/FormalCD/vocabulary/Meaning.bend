import Base
import ./Code.bend as Vocabulary
import ./Embed.bend as Embed
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Semantics.bend as Semantics

# A one-field wrapper forms the meaning without evaluating an erased included
# symbol. The field is exactly membership after the fixed arity projection.
# [impl->req~formalcd-signature-extension~1]
type Restricted<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -include: Builtin.Symbol -> S,
                -U: Data, -G: Data, -code: Vocabulary.Code<S,A,R,include>,
                -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                -p: Builtin.Symbol, -b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G>> is Type:
  Restricted{proof: meaning(include(p),Embed.binding(S,A,R,include,U,G,code,p,b))}

def restrict(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -include: Builtin.Symbol -> S,
             -U: Data, -G: Data, -code: Vocabulary.Code<S,A,R,include>,
             -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
             p: Builtin.Symbol, b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G>) -> Type:
  Restricted<S,A,R,include,U,G,code,meaning,p,b>

# [proof->req~formalcd-signature-extension~1]
def satisfies_forward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -include: Builtin.Symbol -> S,
                      -V: Data, -E: Data, -U: Data, -G: Data,
                      +code: Vocabulary.Code<S,A,R,include>,
                      -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                      +p: Builtin.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>, +map: Graph.Code<V,E,U,G>,
                      sat: meaning(include(p),Graph.compose(A(include(p)),R(include(p)),V,E,U,G,Embed.binding(S,A,R,include,V,E,code,p,b),map))) ->
    Restricted<S,A,R,include,U,G,code,meaning,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,U,G,b,map)>:
  match code b map:
    case Vocabulary.Code{pv,pe,lv,le} Graph.Code{Fn.Code{bv},Fn.Code{be}} Graph.Code{Fn.Code{mv},Fn.Code{me}}:
      Restricted{sat}

# [proof->req~formalcd-signature-extension~1]
def satisfies_backward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -include: Builtin.Symbol -> S,
                       -V: Data, -E: Data, -U: Data, -G: Data,
                       +code: Vocabulary.Code<S,A,R,include>,
                       -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                       +p: Builtin.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>, +map: Graph.Code<V,E,U,G>,
                       sat: Restricted<S,A,R,include,U,G,code,meaning,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,U,G,b,map)>) ->
    meaning(include(p),Graph.compose(A(include(p)),R(include(p)),V,E,U,G,Embed.binding(S,A,R,include,V,E,code,p,b),map)):
  match code b map:
    case Vocabulary.Code{pv,pe,lv,le} Graph.Code{Fn.Code{bv},Fn.Code{be}} Graph.Code{Fn.Code{mv},Fn.Code{me}}:
      match sat:
        case Restricted{proof}:
          proof

# Equality induction moves the complete meaning query to an actually returned
# symbol; no erased symbol description is promoted to a live value.
def respect_lift(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -U: Data, -G: Data,
                 -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                 +actual: S, -expected: S, eq: {actual == expected : S}, ext: Diagram.Extensional(S,A,R,U,G,meaning)) ->
    (@+b: Graph.Code<A(expected),R(expected),U,G> -> @+c: Graph.Code<A(expected),R(expected),U,G> ->
      Graph.Same(A(expected),R(expected),U,G,b,c) -> meaning(expected,b) -> meaning(expected,c)):
  %h@eq : (@+b: Graph.Code<A(_),R(_),U,G> -> @+c: Graph.Code<A(_),R(_),U,G> -> Graph.Same(A(_),R(_),U,G,b,c) -> meaning(_,b) -> meaning(_,c))
  b => c => same => proof => ext(actual,b,c,same,proof)

def respect_symbol(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -U: Data, -G: Data,
                   -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                   -expected: S, +b: Graph.Code<A(expected),R(expected),U,G>, +c: Graph.Code<A(expected),R(expected),U,G>,
                   ext: Diagram.Extensional(S,A,R,U,G,meaning), same: Graph.Same(A(expected),R(expected),U,G,b,c),
                   proof: meaning(expected,b), result: &actual: S -> {actual == expected : S}) -> meaning(expected,c):
  match result:
    case (actual,eq):
      respect_lift(S,A,R,U,G,meaning,actual,expected,eq,ext,b,c,same,proof)

# [proof->req~formalcd-signature-extension~1]
def respects(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
             -U: Data, -G: Data, +code: Vocabulary.Code<S,A,R,include>,
             -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
             symbols: Fn.Realizes(Builtin.Symbol,S,Fn.Code{include}), ext: Diagram.Extensional(S,A,R,U,G,meaning),
             +p: Builtin.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G>, +c: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G>,
             at: Vocabulary.At<S,A,R,arity,include,code,p>,
             same: Graph.Same(Arity.vertices(p),Arity.edges(p),U,G,b,c), sat: Restricted<S,A,R,include,U,G,code,meaning,p,b>) ->
    Restricted<S,A,R,include,U,G,code,meaning,p,c>:
  match at:
    case Vocabulary.At{shape,pv,lv,lp,pl}:
      match sat:
        case Restricted{proof}:
          Restricted{respect_symbol(S,A,R,U,G,meaning,include(p),Embed.binding(S,A,R,include,U,G,code,p,b),Embed.binding(S,A,R,include,U,G,code,p,c),ext,
            Graph.compose_cong(A(include(p)),R(include(p)),Arity.vertices(p),Arity.edges(p),U,G,
              Vocabulary.project(S,A,R,include,code,p),Vocabulary.project(S,A,R,include,code,p),b,c,
              Graph.realizes(A(include(p)),R(include(p)),Arity.vertices(p),Arity.edges(p),arity(include(p)),Arity.shape(p),Vocabulary.project(S,A,R,include,code,p),pv),
              Graph.refl(A(include(p)),R(include(p)),Arity.vertices(p),Arity.edges(p),Vocabulary.project(S,A,R,include,code,p)),same),proof,symbols(p))}

# [impl->req~formalcd-signature-extension~1]
def interpretation(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
                   -U: Data, -G: Data, +code: Vocabulary.Code<S,A,R,include>,
                   vocabulary: Vocabulary.Valid<S,A,R,arity,include,code>, interpretation: Semantics.Interpretation<S,A,R,U,G>) ->
    Semantics.Interpretation<Builtin.Symbol,Arity.vertices,Arity.edges,U,G>:
  match vocabulary interpretation:
    case Vocabulary.Valid{symbols,injective,arities} Semantics.Interpretation{shape,endpoints,meaning,ext}:
      Semantics.Interpretation{shape,endpoints,restrict(S,A,R,include,U,G,code,meaning),
        p => b => c => same => sat => respects(S,A,R,arity,include,U,G,code,meaning,symbols,ext,p,b,c,arities(p),same,sat)}
