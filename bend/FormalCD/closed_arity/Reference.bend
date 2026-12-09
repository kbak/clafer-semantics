import Base
import ./Projection.bend as Projection
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Binding

# A reference is fixed graph data. These independent resources concern that same
# code; they do not select a head or assume a target discipline/model.
# [impl->req~formalcd-realization-boundaries~1]
type Inputs<-U: Data,-V: Data,-E: Data,-source: Graph.Shape<V,E>,
    -raw: Graph.Code<V,E,Vertex.Code<U>,RawArrow.Code<U>>,-view: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>> is Type:
  Inputs{admitted: Binding.Valid(U,V,E,source,view),
    context: Binding.Valid(U,V,E,source,view),
    observed: Binding.Valid(U,V,E,source,view),
    exact: Graph.Same(V,E,Vertex.Code<U>,RawArrow.Code<U>,Projection.binding(U,V,E,view),raw)}

# [proof->req~setmap-semantic-graph~1]
def restrict_valid(-U: Data,-V: Data,-E: Data,-W: Data,-F: Data,+source: Graph.Shape<V,E>,+middle: Graph.Shape<W,F>,
    +f: Graph.Code<V,E,W,F>,+view: Graph.Code<W,F,Vertex.Code<U>,Arrow.Code<U>>,
    valid: Graph.Valid(V,E,W,F,source,middle,f),live: Graph.Realizes(V,E,W,F,f),
    admitted: Binding.Valid(U,W,F,middle,view)) -> Binding.Valid(U,V,E,source,Graph.compose(V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,f,view)):
  match admitted:
    case (map,admission):
      (Graph.valid_compose(V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,source,middle,Binding.shape(U),f,view,valid,map),Binding.restrict_admission(U,V,E,W,F,f,view,live,admission))

# [proof->req~setmap-semantic-graph~1]
def observed_refl(-U: Data,-V: Data,-E: Data,+source: Graph.Shape<V,E>,+view: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
    admitted: Binding.Valid(U,V,E,source,view)) -> Binding.Same(U,V,E,view,view):
  match admitted:
    case (map,admission): Binding.same_refl(U,V,E,view,Binding.realizes(U,V,E,view,admission))
