import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/ambient/Binding.bend as RawBinding
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Binding

# The old support presentation is a fixed projection of the semantic-view data.
# It is never selected by an interpretation witness.
def code(-U: Data) -> Graph.Code<Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,RawArrow.Code<U>>:
  Graph.Code{Fn.identity(Vertex.Code<U>),Fn.Code{Arrow.raw(U)}}

# [proof->req~dpgraph-morphisms~1]
def valid(-U: Data) -> Graph.Valid(Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,RawArrow.Code<U>,Binding.shape(U),RawBinding.shape(U),code(U)):
  (Fn.realize_identity(Vertex.Code<U>),e => (Arrow.raw(U,e),({==},({==},{==}))))

def binding(-U: Data,-V: Data,-E: Data,+view: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>) -> Graph.Code<V,E,Vertex.Code<U>,RawArrow.Code<U>>:
  Graph.compose(V,E,Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,RawArrow.Code<U>,view,code(U))

def vertex_at(-U: Data,-V: Data,+description: Fn.Code<V,Vertex.Code<U>>,-x: V,observed: Binding.VertexAt(U,V,description,x)) ->
    RawBinding.VertexAt(U,V,Fn.compose(V,Vertex.Code<U>,Vertex.Code<U>,description,Fn.identity(Vertex.Code<U>)),x):
  match description:
    case Fn.Code{f}: observed

def arrow_at(-U: Data,-E: Data,+description: Fn.Code<E,Arrow.Code<U>>,-x: E,observed: Binding.ArrowAt(U,E,description,x)) ->
    RawBinding.ArrowAt(U,E,Fn.compose(E,Arrow.Code<U>,RawArrow.Code<U>,description,Fn.Code{Arrow.raw(U)}),x):
  match description:
    case Fn.Code{f}:
      match observed:
        case (a,(same,(raw,realized))):
          (Arrow.raw(U,a),(Equal.cong(Arrow.Code<U>,RawArrow.Code<U>,Arrow.raw(U),a,f(x),same),raw))

# [proof->req~setmap-semantic-graph~1]
def forget_admission(-U: Data,-V: Data,-E: Data,+view: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
    admitted: Binding.Admission(U,V,E,view)) -> RawBinding.Admission(U,V,E,binding(U,V,E,view)):
  match view:
    case Graph.Code{vertices,edges}:
      match admitted:
        case (v,e): (x => vertex_at(U,V,vertices,x,v(x)),x => arrow_at(U,E,edges,x,e(x)))

# [proof->req~setmap-semantic-graph~1]
def forget_valid(-U: Data,-V: Data,-E: Data,+source: Graph.Shape<V,E>,+view: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
    admitted: Binding.Valid(U,V,E,source,view)) -> RawBinding.Valid(U,V,E,source,binding(U,V,E,view)):
  match admitted:
    case (map,admission):
      (Graph.valid_compose(V,E,Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,RawArrow.Code<U>,source,Binding.shape(U),RawBinding.shape(U),view,code(U),map,valid(U)),
       forget_admission(U,V,E,view,admission))

# This is raw equality of the actual projected full maps, not an assertion that
# semantically equal views have equal support descriptions.
# [proof->req~dpgraph-morphisms~1]
def same(-U: Data,-V: Data,-E: Data,+first: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,+second: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
    equal: Graph.Same(V,E,Vertex.Code<U>,Arrow.Code<U>,first,second)) -> Graph.Same(V,E,Vertex.Code<U>,RawArrow.Code<U>,binding(U,V,E,first),binding(U,V,E,second)):
  match first second:
    case Graph.Code{fv,fe} Graph.Code{gv,ge}:
      match equal:
        case (vertices,edges):
          (Fn.post_cong(V,Vertex.Code<U>,Vertex.Code<U>,fv,gv,Fn.identity(Vertex.Code<U>),vertices),
           Fn.post_cong(E,Arrow.Code<U>,RawArrow.Code<U>,fe,ge,Fn.Code{Arrow.raw(U)},edges))

# Complete restriction agreement uses an actual observation of the fixed source
# binding. No erased action is evaluated to obtain a live index.
# [proof->req~dpgraph-morphisms~1]
def restrict_exact(-U: Data,-V: Data,-E: Data,-W: Data,-F: Data,+f: Graph.Code<V,E,W,F>,
    +view: Graph.Code<W,F,Vertex.Code<U>,Arrow.Code<U>>,+raw: Graph.Code<W,F,Vertex.Code<U>,RawArrow.Code<U>>,
    live: Graph.Realizes(V,E,W,F,f),exact: Graph.Same(W,F,Vertex.Code<U>,RawArrow.Code<U>,binding(U,W,F,view),raw)) ->
    Graph.Same(V,E,Vertex.Code<U>,RawArrow.Code<U>,binding(U,V,E,Graph.compose(V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,f,view)),Graph.compose(V,E,W,F,Vertex.Code<U>,RawArrow.Code<U>,f,raw)):
  Graph.trans(V,E,Vertex.Code<U>,RawArrow.Code<U>,
    binding(U,V,E,Graph.compose(V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,f,view)),
    Graph.compose(V,E,W,F,Vertex.Code<U>,RawArrow.Code<U>,f,binding(U,W,F,view)),
    Graph.compose(V,E,W,F,Vertex.Code<U>,RawArrow.Code<U>,f,raw),
    Graph.associative(V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,Vertex.Code<U>,RawArrow.Code<U>,f,view,code(U)),
    Graph.compose_cong(V,E,W,F,Vertex.Code<U>,RawArrow.Code<U>,f,f,binding(U,W,F,view),raw,live,Graph.refl(V,E,W,F,f),exact))
