import Base
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/semantic/Function.bend as Fn

# Admission observations are the original primitive's certificates.
def vertex_injective(-U: Data, -v: Vertex.Code<U>, valid: Vertex.Valid(U,v)) -> Ambient.Injective(Vertex.Carrier(U,v),U,Vertex.embedding(U,v)):
  match valid:
    case (live,injective): injective

def arrow_source(-U: Data, -a: Arrow.Code<U>, valid: Arrow.Valid(U,a)) -> Ambient.Injective(Vertex.Carrier(U,Arrow.source(U,a)),U,Vertex.embedding(U,Arrow.source(U,a))):
  match valid:
    case ((source,target),links): vertex_injective(U,Arrow.source(U,a),source)

def vertex_transport(-U: Data, -v: Vertex.Code<U>, -w: Vertex.Code<U>, same: {v == w : Vertex.Code<U>}, valid: Vertex.Valid(U,v)) -> Vertex.Valid(U,w):
  %same : Vertex.Valid(U,_)
  valid

def arrow_transport(-U: Data, -a: Arrow.Code<U>, -b: Arrow.Code<U>, same: {a == b : Arrow.Code<U>}, valid: Arrow.Valid(U,a)) -> Arrow.Valid(U,b):
  %same : Arrow.Valid(U,_)
  valid

def vertex_at(-U: Data, -V: Data, -f: V -> Vertex.Code<U>, +x: V, result: Binding.VertexAt(U,V,Fn.Code{f},x)) -> Ambient.Injective(Vertex.Carrier(U,f(x)),U,Vertex.embedding(U,f(x))):
  match result:
    case (v,(same,valid)): vertex_injective(U,f(x),vertex_transport(U,v,f(x),same,valid))

def arrow_at(-U: Data, -E: Data, -f: E -> Arrow.Code<U>, +x: E, result: Binding.ArrowAt(U,E,Fn.Code{f},x)) -> Ambient.Injective(Vertex.Carrier(U,Arrow.source(U,f(x))),U,Vertex.embedding(U,Arrow.source(U,f(x)))):
  match result:
    case (a,(same,valid)): arrow_source(U,f(x),arrow_transport(U,a,f(x),same,valid))
