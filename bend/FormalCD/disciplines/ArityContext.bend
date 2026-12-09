import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/ambient/Vertex.bend as Vertex

# SoSyM Figure 21c uses explicitly bounded encodings, not an all-types carrier.
# Context data never assumes candidate incidence or discipline validity.
# [impl->req~formalcd-metamodel-disciplines~1]
type Code<-U: Data, -S: Data, -V: Data, -E: Data> is Data:
  Code{+symbol: Fn.Code<S,U>, +vertex: Fn.Code<V,U>, +arrow: Fn.Code<E,U>}

def symbols(-U: Data, -S: Data, -V: Data, -E: Data, c: Code<U,S,V,E>) -> Fn.Code<S,U>:
  match c:
    case Code{s,v,e}: s

def vertices(-U: Data, -S: Data, -V: Data, -E: Data, c: Code<U,S,V,E>) -> Fn.Code<V,U>:
  match c:
    case Code{s,v,e}: v

def arrows(-U: Data, -S: Data, -V: Data, -E: Data, c: Code<U,S,V,E>) -> Fn.Code<E,U>:
  match c:
    case Code{s,v,e}: e

# Exactly the three ordinary embeddings, with live realizers for their code.
def Valid(-U: Data, -S: Data, -V: Data, -E: Data, +c: Code<U,S,V,E>) -> Type:
  Ambient.Valid(S,U,symbols(U,S,V,E,c)) & (Ambient.Valid(V,U,vertices(U,S,V,E,c)) & Ambient.Valid(E,U,arrows(U,S,V,E,c)))

def symbol_extent(-U: Data, -S: Data, -V: Data, -E: Data, c: Code<U,S,V,E>) -> Vertex.Code<U>:
  Vertex.Code{S,symbols(U,S,V,E,c)}

def vertex_extent(-U: Data, -S: Data, -V: Data, -E: Data, c: Code<U,S,V,E>) -> Vertex.Code<U>:
  Vertex.Code{V,vertices(U,S,V,E,c)}

def arrow_extent(-U: Data, -S: Data, -V: Data, -E: Data, c: Code<U,S,V,E>) -> Vertex.Code<U>:
  Vertex.Code{E,arrows(U,S,V,E,c)}

# [proof->req~formalcd-metamodel-disciplines~1]
def extent_valid(-U: Data, -S: Data, -V: Data, -E: Data, +c: Code<U,S,V,E>, valid: Valid(U,S,V,E,c)) ->
    Vertex.Valid(U,symbol_extent(U,S,V,E,c)) & (Vertex.Valid(U,vertex_extent(U,S,V,E,c)) & Vertex.Valid(U,arrow_extent(U,S,V,E,c))):
  match valid:
    case (s,(v,e)): (Vertex.valid(S,U,symbols(U,S,V,E,c),s),(Vertex.valid(V,U,vertices(U,S,V,E,c),v),Vertex.valid(E,U,arrows(U,S,V,E,c),e)))
