import Base
import ../encoding/Spans.bend as Spans
import ../encoding/Actions.bend as Actions
import ../encoding/Functions.bend as Functions
import ../encoding/Predefined.bend as Predefined
import ../encoding/Arguments.bend as Arguments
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
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/semantic_views/Binding.bend as Binding

import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Original.bend as Original
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/family/Dependent.bend as Dependent
import ../encoding/Admission.bend as Admission
import ../encoding/Construct.bend as Encoding
import ../reification/Reserved.bend as Reserved
import ./Projection.bend as Projection

# This default fixes original native support carriers as semantic heads. Other
# fixed references may retain an ordinary encoding's literally original heads.
# It is not a generic normalization of an arbitrary support presentation.
def function(-U: Data,+s: Vertex.Code<U>,+t: Vertex.Code<U>,+f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>) -> Arrow.Code<U>:
  Original.code(U,s,t,Vertex.Carrier(U,s),Raw.Code{Fn.identity(Vertex.Carrier(U,s)),f})

def original_valid(-U: Data,+s: Vertex.Code<U>,+t: Vertex.Code<U>,-H: Data,+q: Raw.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t),H>,valid: RawArrow.Valid(U,Original.raw(U,s,t,H,q))) -> Arrow.Valid(U,Original.code(U,s,t,H,q)):
  match q:
    case Raw.Code{Fn.Code{sf},Fn.Code{tf}}:
      match valid:
        case ((sv,tv),((sl,tl),(keys,respect))):
          Original.valid(U,s,t,H,q,sv,tv,(x => sl(Vertex.Box{x}),x => tl(Vertex.Box{x})))

def function_valid(-U: Data,+s: Vertex.Code<U>,+t: Vertex.Code<U>,+f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>,valid: RawArrow.Valid(U,Spans.function(U,s,t,f))) -> Arrow.Valid(U,function(U,s,t,f)):
  original_valid(U,s,t,Vertex.Carrier(U,s),Raw.Code{Fn.identity(Vertex.Carrier(U,s)),f},valid)

def args(-V: Data,-E: Data,-F: Data,-S: Data,-I: @f:F -> Data,-evaluate:@f:F -> I(f) -> E) -> Arrow.Code<Tags.Object<V,E,F,S>>:
  Original.code(Tags.Object<V,E,F,S>,Basic.formulas(V,E,F,S),Basic.maps(V,E,F,S),Dependent.Head<F,I>,Arguments.span(F,E,I,evaluate))

def args_valid(-V: Data,-E: Data,-F: Data,-S: Data,-I: @f:F -> Data,-evaluate:@f:F -> I(f) -> E,valid: RawArrow.Valid(Tags.Object<V,E,F,S>,Arguments.arrow(V,E,F,S,I,evaluate))) -> Arrow.Valid(Tags.Object<V,E,F,S>,args(V,E,F,S,I,evaluate)):
  original_valid(Tags.Object<V,E,F,S>,Basic.formulas(V,E,F,S),Basic.maps(V,E,F,S),Dependent.Head<F,I>,Arguments.span(F,E,I,evaluate),valid)

# The actual Figure 21c arrow identities, including the two distinct name arrows.
# [impl->req~formalcd-metamodel-realization~1]
def arrow(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, edge: Shape.Edge) -> Arrow.Code<Tags.Object<V,E,F,S>>:
  match edge:
    case Shape.ClassIn{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Fn.Code{Actions.class_in(V,E)})
    case Shape.MapIn{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Fn.Code{Actions.map_in(V,E)})
    case Shape.InclIn{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Incl{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Fn.Code{Actions.subset_in(E,Classification.inclusions(V,E,Id,metadata))})
    case Shape.PredefIn{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Fn.Code{Actions.subset_in(V,Classification.predefined(V,E,Id,metadata))})
    case Shape.SingIn{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Sing{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Actions.singles_in(V,E,Id,registry,metadata))
    case Shape.DomIn{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Dom{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Actions.domains_in(V,E,Id,registry,metadata))
    case Shape.PredefStrIn{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(H,Name.Name,Image.referent(Id,Name.Name,H,image)))
    case Shape.Name{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata)))
    case Shape.PredefName{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Predefined.action(V,E,Id,H,metadata,image))
    case Shape.So{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.source(V,E,shape)))
    case Shape.Ta{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.target(V,E,shape)))
    case Shape.Pred{}: function(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Formula{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Signature{}),Functions.boxed(F,S,Functions.predicate(F,S,A,R,V,E,decode)))
    case Shape.Args{}: args(V,E,F,S,f => R(Formula.symbol(S,A,R,V,E,decode(f))),evaluate)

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

# [proof->req~formalcd-realization-boundaries~1]
def projected(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,+edge: Shape.Edge) ->
    {Arrow.raw(Tags.Object<V,E,F,S>,arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)) == Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge) : RawArrow.Code<Tags.Object<V,E,F,S>>}:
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

# [proof->req~formalcd-realization-boundaries~1]
def exact(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) ->
    Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Projection.binding(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)):
  (n => {==},projected(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))

# [proof->req~formalcd-metamodel-realization~1]
def arrow_valid(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,inputs: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>,+edge: Shape.Edge) -> Arrow.Valid(Tags.Object<V,E,F,S>,arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)):
  match edge:
    case Shape.ClassIn{}: function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Fn.Code{Actions.class_in(V,E)},Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge))
    case Shape.MapIn{}: function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Fn.Code{Actions.map_in(V,E)},Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge))
    case Shape.InclIn{}: function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Incl{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Fn.Code{Actions.subset_in(E,Classification.inclusions(V,E,Id,metadata))},Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge))
    case Shape.PredefIn{}: function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Fn.Code{Actions.subset_in(V,Classification.predefined(V,E,Id,metadata))},Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge))
    case Shape.SingIn{}: function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Sing{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Actions.singles_in(V,E,Id,registry,metadata),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge))
    case Shape.DomIn{}: function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Dom{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Actions.domains_in(V,E,Id,registry,metadata),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge))
    case Shape.PredefStrIn{}: function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(H,Name.Name,Image.referent(Id,Name.Name,H,image)),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge))
    case Shape.Name{}: function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata)),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge))
    case Shape.PredefName{}: function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Predefined.action(V,E,Id,H,metadata,image),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge))
    case Shape.So{}: function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.source(V,E,shape)),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge))
    case Shape.Ta{}: function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.target(V,E,shape)),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge))
    case Shape.Pred{}: function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Formula{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Signature{}),Functions.boxed(F,S,Functions.predicate(F,S,A,R,V,E,decode)),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge))
    case Shape.Args{}: args_valid(V,E,F,S,f => R(Formula.symbol(S,A,R,V,E,decode(f))),evaluate,Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge))

# [proof->req~setmap-semantic-graph~1]
def valid(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,vertex_image: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>,inputs: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>) ->
    Binding.Valid(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Shape.shape(),code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)):
  (incidence(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),
   (n => (Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,n),({==},Extents.valid(V,E,F,S,Id,H,registry,metadata,image,vertex_image,n))),
    e => (arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,e),({==},arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,e)))))
