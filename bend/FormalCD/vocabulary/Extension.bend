import Base
import ./Code.bend as Vocabulary
import ./Coherence.bend as Coherence
import ./Embed.bend as Embed
import ./Meaning.bend as Meaning
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Semantics.bend as Semantics

# The additional signature remains arbitrary: these are fixed endpoint
# descriptions, with its live signature certificate supplied separately.
# [impl->req~formalcd-signature-extension~1]
type Extra<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data> is Data:
  Extra{-source: @p: S -> R(p) -> A(p), -target: @p: S -> R(p) -> A(p)}

def extra_shape(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, extra: Extra<S,A,R>, p: S) -> Graph.Shape<A(p),R(p)>:
  match extra:
    case Extra{s,t}:
      Graph.Shape{Fn.Code{x => s(p,x)},Fn.Code{x => t(p,x)}}

def Symbols(-S: Data) -> Data:
  Either<&2,&2,Builtin.Symbol,S>

def vertices(-S: Data, A: @p: S -> Data, p: Symbols(S)) -> Data:
  match p:
    case Inl{p}:
      Arity.vertices(p)
    case Inr{p}:
      A(p)

def edges(-S: Data, R: @p: S -> Data, p: Symbols(S)) -> Data:
  match p:
    case Inl{p}:
      Arity.edges(p)
    case Inr{p}:
      R(p)

def shape(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, +extra: Extra<S,A,R>, p: Symbols(S)) ->
    Graph.Shape<vertices(S,A,p),edges(S,R,p)>:
  match p:
    case Inl{p}:
      Arity.shape(p)
    case Inr{p}:
      extra_shape(S,A,R,extra,p)

def include(-S: Data, p: Builtin.Symbol) -> Symbols(S):
  Inl{p}

# [impl->req~formalcd-signature-extension~1]
def code(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data) ->
    Vocabulary.Code<Symbols(S),vertices(S,A),edges(S,R),include(S)>:
  Vocabulary.Code{p => x => x,p => x => x,p => x => x,p => x => x}

# [proof->req~formalcd-signature-extension~1]
def at(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, +extra: Extra<S,A,R>, +p: Builtin.Symbol) ->
    Vocabulary.At<Symbols(S),vertices(S,A),edges(S,R),shape(S,A,R,extra),include(S),code(S,A,R),p>:
  Vocabulary.At{(Arity.shape(p),({==},Arity.shape_valid(p))),
    Graph.valid_identity(Arity.vertices(p),Arity.edges(p),Arity.shape(p)),
    Graph.valid_identity(Arity.vertices(p),Arity.edges(p),Arity.shape(p)),
    Graph.identity_left(Arity.vertices(p),Arity.edges(p),Arity.vertices(p),Arity.edges(p),Graph.identity(Arity.vertices(p),Arity.edges(p))),
    Graph.identity_left(Arity.vertices(p),Arity.edges(p),Arity.vertices(p),Arity.edges(p),Graph.identity(Arity.vertices(p),Arity.edges(p)))}

# [proof->req~formalcd-signature-extension~1]
def valid(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, +extra: Extra<S,A,R>) ->
    Vocabulary.Valid<Symbols(S),vertices(S,A),edges(S,R),shape(S,A,R,extra),include(S),code(S,A,R)>:
  Vocabulary.Valid{p => (Inl{p},{==}),Coherence.left_reflect(Builtin.Symbol,S),p => at(S,A,R,extra,p)}

def arity_at(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, +extra: Extra<S,A,R>,
             signature: Diagram.Signature<S,A,R,extra_shape(S,A,R,extra)>, +p: Symbols(S)) ->
    (&actual: Graph.Shape<vertices(S,A,p),edges(S,R,p)> ->
      ({actual == shape(S,A,R,extra,p) : Graph.Shape<vertices(S,A,p),edges(S,R,p)>} & Graph.ShapeValid(vertices(S,A,p),edges(S,R,p),actual))):
  match signature p:
    case Diagram.Signature{arities} Inl{p}:
      (Arity.shape(p),({==},Arity.shape_valid(p)))
    case Diagram.Signature{arities} Inr{p}:
      arities(p)

# [proof->req~formalcd-signature-extension~1]
def signature(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, +extra: Extra<S,A,R>,
              signature: Diagram.Signature<S,A,R,extra_shape(S,A,R,extra)>) ->
    Diagram.Signature<Symbols(S),vertices(S,A),edges(S,R),shape(S,A,R,extra)>:
  Diagram.Signature{p => arity_at(S,A,R,extra,signature,p)}

# The original and extra meanings share the same semantic graph; no inference
# closure, finiteness or relationship between these two meanings is required.
# [impl->req~formalcd-signature-extension~1]
def meaning(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -U: Data, -G: Data,
            original: @p: Builtin.Symbol -> @b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G> -> Type,
            extra: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
            p: Symbols(S), b: Graph.Code<vertices(S,A,p),edges(S,R,p),U,G>) -> Type:
  match p:
    case Inl{p}:
      original(p,b)
    case Inr{p}:
      extra(p,b)

def meaning_respects(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -U: Data, -G: Data,
                     -original: @p: Builtin.Symbol -> @b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G> -> Type,
                     -extra: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                     oi: Diagram.Extensional(Builtin.Symbol,Arity.vertices,Arity.edges,U,G,original),
                     ei: Diagram.Extensional(S,A,R,U,G,extra), +p: Symbols(S),
                     +b: Graph.Code<vertices(S,A,p),edges(S,R,p),U,G>, +c: Graph.Code<vertices(S,A,p),edges(S,R,p),U,G>,
                     same: Graph.Same(vertices(S,A,p),edges(S,R,p),U,G,b,c), sat: meaning(S,A,R,U,G,original,extra,p,b)) ->
    meaning(S,A,R,U,G,original,extra,p,c):
  match p:
    case Inl{p}:
      oi(p,b,c,same,sat)
    case Inr{p}:
      ei(p,b,c,same,sat)

# [impl->req~formalcd-signature-extension~1]
def interpretation(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -U: Data, -G: Data,
                   +omega: Graph.Shape<U,G>, endpoints: Graph.ShapeValid(U,G,omega),
                   -original: @p: Builtin.Symbol -> @b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G> -> Type,
                   -extra: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                   oi: Diagram.Extensional(Builtin.Symbol,Arity.vertices,Arity.edges,U,G,original),
                   ei: Diagram.Extensional(S,A,R,U,G,extra)) -> Semantics.Interpretation<Symbols(S),vertices(S,A),edges(S,R),U,G>:
  Semantics.Interpretation{omega,endpoints,meaning(S,A,R,U,G,original,extra),
    p => b => c => same => sat => meaning_respects(S,A,R,U,G,original,extra,oi,ei,p,b,c,same,sat)}

# [proof->req~formalcd-signature-extension~1]
def recover_forward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -U: Data, -G: Data,
                    -original: @p: Builtin.Symbol -> @b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G> -> Type,
                    -extra: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                    respects: Diagram.Extensional(Builtin.Symbol,Arity.vertices,Arity.edges,U,G,original),
                    +p: Builtin.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G>,
                    sat: Meaning.Restricted<Symbols(S),vertices(S,A),edges(S,R),include(S),U,G,code(S,A,R),meaning(S,A,R,U,G,original,extra),p,b>) -> original(p,b):
  match sat:
    case Meaning.Restricted{proof}:
      respects(p,Embed.binding(Symbols(S),vertices(S,A),edges(S,R),include(S),U,G,code(S,A,R),p,b),b,
        Graph.identity_left(Arity.vertices(p),Arity.edges(p),U,G,b),proof)

# [proof->req~formalcd-signature-extension~1]
def recover_backward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -U: Data, -G: Data,
                     -original: @p: Builtin.Symbol -> @b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G> -> Type,
                     -extra: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                     respects: Diagram.Extensional(Builtin.Symbol,Arity.vertices,Arity.edges,U,G,original),
                     +p: Builtin.Symbol, +b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G>, sat: original(p,b)) ->
    Meaning.Restricted<Symbols(S),vertices(S,A),edges(S,R),include(S),U,G,code(S,A,R),meaning(S,A,R,U,G,original,extra),p,b>:
  Meaning.Restricted{respects(p,b,Embed.binding(Symbols(S),vertices(S,A),edges(S,R),include(S),U,G,code(S,A,R),p,b),
    Graph.sym(Arity.vertices(p),Arity.edges(p),U,G,
      Graph.compose(Arity.vertices(p),Arity.edges(p),Arity.vertices(p),Arity.edges(p),U,G,Graph.identity(Arity.vertices(p),Arity.edges(p)),b),b,
      Graph.identity_left(Arity.vertices(p),Arity.edges(p),U,G,b)),sat)}
