import Base
import ../disciplines/NamePacket.bend as Packet
import ../encoding/Construct.bend as Construct
import ../encoding/Actions.bend as Actions
import ../encoding/Functions.bend as Functions
import ../encoding/Predefined.bend as Predefined
import ../reification/Extents.bend as Extents
import ../reification/Tags.bend as Tags
import ../reification/Basic.bend as Basic
import ../reification/Classification.bend as Classification
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/referent/Image.bend as Image

# Same original-key function span, in the existing typed name-packet container.
def function(-U: Data, +source: Vertex.Code<U>, +target: Vertex.Code<U>,
    action: Fn.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target)>) -> Edge.Edge<U,source,target>:
  Edge.Edge{Vertex.Carrier(U,source),Vertex.Carrier(U,source),Raw.Code{Fn.identity(Vertex.Carrier(U,source)),action},Fn.identity(Vertex.Carrier(U,source))}

# [impl->req~formalcd-metamodel-realization~1]
def packet(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>) -> Packet.Code<Tags.Object<V,E,F,S>>:
  Packet.Code{Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),
    Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),
    Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),
    Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Incl{}),
    Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),
    Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Sing{}),
    Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Dom{}),
    Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),
    Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),
    function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(H,Name.Name,Image.referent(Id,Name.Name,H,image))),
    function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Fn.Code{Actions.class_in(V,E)}),
    function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Fn.Code{Actions.map_in(V,E)}),
    function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Fn.Code{Actions.subset_in(V,Classification.predefined(V,E,Id,metadata))}),
    function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Sing{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Actions.singles_in(V,E,Id,registry,metadata)),
    function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Dom{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Actions.domains_in(V,E,Id,registry,metadata)),
    function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Incl{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Fn.Code{Actions.subset_in(E,Classification.inclusions(V,E,Id,metadata))}),
    function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata))),
    function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Predefined.action(V,E,Id,H,metadata,image))}

# [proof->req~formalcd-metamodel-realization~1]
def vertex_exact(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +n: Shape.NameNode) ->
    {Packet.vertex(Tags.Object<V,E,F,S>,packet(V,E,F,S,Id,H,registry,metadata,image),n) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.name_vertex(n)) : Vertex.Code<Tags.Object<V,E,F,S>>}:
  match n:
    case Shape.NClassifier{}: {==}
    case Shape.NClass{}: {==}
    case Shape.NMap{}: {==}
    case Shape.NIncl{}: {==}
    case Shape.NPredef{}: {==}
    case Shape.NSing{}: {==}
    case Shape.NDom{}: {==}
    case Shape.NStringClass{}: {==}
    case Shape.NPredefStr{}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def edge_exact(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +e: Shape.NameEdge) ->
    {Packet.edge(Tags.Object<V,E,F,S>,packet(V,E,F,S,Id,H,registry,metadata,image),e) == Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.name_edge(e)) : Arrow.Code<Tags.Object<V,E,F,S>>}:
  match e:
    case Shape.NPredefStrIn{}: {==}
    case Shape.NClassIn{}: {==}
    case Shape.NMapIn{}: {==}
    case Shape.NPredefIn{}: {==}
    case Shape.NSingIn{}: {==}
    case Shape.NDomIn{}: {==}
    case Shape.NInclIn{}: {==}
    case Shape.NName{}: {==}
    case Shape.NPredefName{}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def full_map_same(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) ->
    Graph.Same(Shape.NameNode,Shape.NameEdge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.code(Tags.Object<V,E,F,S>,packet(V,E,F,S,Id,H,registry,metadata,image)),
      Graph.compose(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.name_binding(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))):
  (n => vertex_exact(V,E,F,S,Id,H,registry,metadata,image,n),e => edge_exact(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,e))
