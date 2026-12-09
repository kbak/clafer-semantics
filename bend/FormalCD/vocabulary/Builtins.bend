import Base
import ./Code.bend as Vocabulary
import ./Coherence.bend as Coherence
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# [impl->req~formalcd-signature-extension~1]
def include(p: Builtin.Symbol) -> Builtin.Symbol:
  p

def code() -> Vocabulary.Code<Builtin.Symbol,Arity.vertices,Arity.edges,include>:
  Vocabulary.Code{p => x => x,p => x => x,p => x => x,p => x => x}

# [proof->req~formalcd-signature-extension~1]
def at(+p: Builtin.Symbol) -> Vocabulary.At<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,include,code(),p>:
  Vocabulary.At{(Arity.shape(p),({==},Arity.shape_valid(p))),
    Graph.valid_identity(Arity.vertices(p),Arity.edges(p),Arity.shape(p)),
    Graph.valid_identity(Arity.vertices(p),Arity.edges(p),Arity.shape(p)),
    Graph.identity_left(Arity.vertices(p),Arity.edges(p),Arity.vertices(p),Arity.edges(p),Graph.identity(Arity.vertices(p),Arity.edges(p))),
    Graph.identity_left(Arity.vertices(p),Arity.edges(p),Arity.vertices(p),Arity.edges(p),Graph.identity(Arity.vertices(p),Arity.edges(p)))}

# [proof->req~formalcd-signature-extension~1]
def valid() -> Vocabulary.Valid<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,include,code()>:
  Vocabulary.Valid{Fn.realize_identity(Builtin.Symbol),Coherence.identity_reflect(Builtin.Symbol),at}
