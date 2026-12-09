import Base
import ./Spans.bend as Spans
import ./Actions.bend as Actions
import ./Functions.bend as Functions
import ./Predefined.bend as Predefined
import ./Arguments.bend as Arguments
import ../reification/Tags.bend as Tags
import ../reification/Extents.bend as Extents
import ../reification/Basic.bend as Basic
import ../reification/Classification.bend as Classification
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding

# The actual Figure 21c arrow identities, including the two distinct name arrows.
# [impl->req~formalcd-metamodel-realization~1]
def arrow(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, edge: Shape.Edge) -> Arrow.Code<Tags.Object<V,E,F,S>>:
  match edge:
    case Shape.ClassIn{}: Spans.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Fn.Code{Actions.class_in(V,E)})
    case Shape.MapIn{}: Spans.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Fn.Code{Actions.map_in(V,E)})
    case Shape.InclIn{}: Spans.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Incl{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Fn.Code{Actions.subset_in(E,Classification.inclusions(V,E,Id,metadata))})
    case Shape.PredefIn{}: Spans.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Fn.Code{Actions.subset_in(V,Classification.predefined(V,E,Id,metadata))})
    case Shape.SingIn{}: Spans.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Sing{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Actions.singles_in(V,E,Id,registry,metadata))
    case Shape.DomIn{}: Spans.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Dom{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Actions.domains_in(V,E,Id,registry,metadata))
    case Shape.PredefStrIn{}: Spans.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(H,Name.Name,Image.referent(Id,Name.Name,H,image)))
    case Shape.Name{}: Spans.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata)))
    case Shape.PredefName{}: Spans.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Predefined.action(V,E,Id,H,metadata,image))
    case Shape.So{}: Spans.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.source(V,E,shape)))
    case Shape.Ta{}: Spans.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.target(V,E,shape)))
    case Shape.Pred{}: Spans.function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Formula{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Signature{}),Functions.boxed(F,S,Functions.predicate(F,S,A,R,V,E,decode)))
    case Shape.Args{}: Arguments.arrow(V,E,F,S,f => R(Formula.symbol(S,A,R,V,E,decode(f))),evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def source_exact(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +edge: Shape.Edge) ->
    {Arrow.source(Tags.Object<V,E,F,S>,arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.source(edge)) : Vertex.Code<Tags.Object<V,E,F,S>>}:
  match edge:
    case Shape.ClassIn{}: {==}
    case Shape.MapIn{}: {==}
    case Shape.InclIn{}: {==}
    case Shape.PredefIn{}: {==}
    case Shape.SingIn{}: {==}
    case Shape.DomIn{}: {==}
    case Shape.PredefStrIn{}: {==}
    case Shape.Name{}: {==}
    case Shape.PredefName{}: {==}
    case Shape.So{}: {==}
    case Shape.Ta{}: {==}
    case Shape.Pred{}: {==}
    case Shape.Args{}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def target_exact(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +edge: Shape.Edge) ->
    {Arrow.target(Tags.Object<V,E,F,S>,arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.target(edge)) : Vertex.Code<Tags.Object<V,E,F,S>>}:
  match edge:
    case Shape.ClassIn{}: {==}
    case Shape.MapIn{}: {==}
    case Shape.InclIn{}: {==}
    case Shape.PredefIn{}: {==}
    case Shape.SingIn{}: {==}
    case Shape.DomIn{}: {==}
    case Shape.PredefStrIn{}: {==}
    case Shape.Name{}: {==}
    case Shape.PredefName{}: {==}
    case Shape.So{}: {==}
    case Shape.Ta{}: {==}
    case Shape.Pred{}: {==}
    case Shape.Args{}: {==}

# [impl->req~formalcd-metamodel-realization~1]
def code(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>:
  Graph.Code{Fn.Code{Extents.vertex(V,E,F,S,Id,H,registry,metadata,image)},Fn.Code{arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)}}

# [proof->req~dpgraph-core~1]
def incidence(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) ->
    Graph.Valid(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.shape(),Binding.shape(Tags.Object<V,E,F,S>),code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)):
  (n => (Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,n),{==}),
   e => (arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,e),({==},(source_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,e),target_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,e)))))
