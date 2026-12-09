import Base
import ./Construct.bend as Construct
import ./Spans.bend as Spans
import ./Actions.bend as Actions
import ./Functions.bend as Functions
import ./Predefined.bend as Predefined
import ./Arguments.bend as Arguments
import ./Live.bend as Live
import ../reification/Tags.bend as Tags
import ../reification/Extents.bend as Extents
import ../reification/Basic.bend as Basic
import ../reification/Subset.bend as Subset
import ../reification/Classification.bend as Classification
import ../reification/Reserved.bend as Reserved
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../vocabulary/Formula.bend as Formula
import ../realization/Arguments.bend as Original
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding

# Independent affine resources certify the same fixed source descriptions.
# They do not assume satisfaction of the target metamodel.
# [impl->req~formalcd-realization-boundaries~1]
type Inputs<-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    -registry: Metadata.Registry<Id>, -metadata: Metadata.Code<V,E,Id>, -image: Image.Code<Id,Name.Name,H>, -shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E> is Type:
  Inputs{source_image: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>,
         target_image: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>,
         action_image: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>,
         metadata_live: Metadata.Live(V,E,Id,metadata), endpoints: Graph.ShapeValid(V,E,shape),
         formulas: @+f: F -> (&c: Formula.Code<S,A,R,V,E> -> {c == decode(f) : Formula.Code<S,A,R,V,E>}),
         arguments: Original.Exact<F,S,A,R,V,E,decode,evaluate>}

def labels(-Id: Data, -H: Data, +names: Fn.Code<Id,Name.Name>, +image: Image.Code<Id,Name.Name,H>,
    valid: Image.Valid<Id,Name.Name,H,names,image>) -> Fn.Realizes(Id,H,Image.label(Id,Name.Name,H,image)):
  match valid:
    case Image.Valid{labels,referents,representatives,factor,injective,section}:
      Image.realize_label(Id,H,Image.label(Id,Name.Name,H,image),labels)

def referents(-Id: Data, -H: Data, +names: Fn.Code<Id,Name.Name>, +image: Image.Code<Id,Name.Name,H>,
    valid: Image.Valid<Id,Name.Name,H,names,image>) -> Fn.Realizes(H,Name.Name,Image.referent(Id,Name.Name,H,image)):
  match valid:
    case Image.Valid{labels,referents,representatives,factor,injective,section}: referents

# [proof->req~formalcd-metamodel-realization~1]
def arrow_valid(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, inputs: Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>, +edge: Shape.Edge) ->
    Arrow.Valid(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)):
  match inputs:
    case Inputs{source_image,target_image,action_image,metadata_live,endpoints,formulas,arguments}:
      match edge:
        case Shape.ClassIn{}:
          Spans.function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Fn.Code{Actions.class_in(V,E)},
            Extents.valid(V,E,F,S,Id,H,registry,metadata,image,source_image,Shape.Class{}),Extents.valid(V,E,F,S,Id,H,registry,metadata,image,target_image,Shape.Classifier{}),Live.class_in(V,E))
        case Shape.MapIn{}:
          Spans.function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Fn.Code{Actions.map_in(V,E)},
            Extents.valid(V,E,F,S,Id,H,registry,metadata,image,source_image,Shape.Map{}),Extents.valid(V,E,F,S,Id,H,registry,metadata,image,target_image,Shape.Classifier{}),Live.map_in(V,E))
        case Shape.InclIn{}:
          Spans.function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Incl{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Fn.Code{Actions.subset_in(E,Classification.inclusions(V,E,Id,metadata))},
            Extents.valid(V,E,F,S,Id,H,registry,metadata,image,source_image,Shape.Incl{}),Extents.valid(V,E,F,S,Id,H,registry,metadata,image,target_image,Shape.Map{}),Live.subset_in(E,Classification.inclusions(V,E,Id,metadata)))
        case Shape.PredefIn{}:
          Spans.function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Fn.Code{Actions.subset_in(V,Classification.predefined(V,E,Id,metadata))},
            Extents.valid(V,E,F,S,Id,H,registry,metadata,image,source_image,Shape.Predef{}),Extents.valid(V,E,F,S,Id,H,registry,metadata,image,target_image,Shape.Class{}),Live.subset_in(V,Classification.predefined(V,E,Id,metadata)))
        case Shape.SingIn{}:
          Spans.function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Sing{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Actions.singles_in(V,E,Id,registry,metadata),
            Extents.valid(V,E,F,S,Id,H,registry,metadata,image,source_image,Shape.Sing{}),Extents.valid(V,E,F,S,Id,H,registry,metadata,image,target_image,Shape.Predef{}),Live.singles_in(V,E,Id,registry,metadata,metadata_live))
        case Shape.DomIn{}:
          Spans.function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Dom{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Actions.domains_in(V,E,Id,registry,metadata),
            Extents.valid(V,E,F,S,Id,H,registry,metadata,image,source_image,Shape.Dom{}),Extents.valid(V,E,F,S,Id,H,registry,metadata,image,target_image,Shape.Predef{}),Live.domains_in(V,E,Id,registry,metadata,metadata_live))
        case Shape.PredefStrIn{}:
          Spans.function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(H,Name.Name,Image.referent(Id,Name.Name,H,image)),
            Extents.valid(V,E,F,S,Id,H,registry,metadata,image,source_image,Shape.PredefStr{}),Extents.valid(V,E,F,S,Id,H,registry,metadata,image,target_image,Shape.StringClass{}),Functions.boxed_live(H,Name.Name,Image.referent(Id,Name.Name,H,image),referents(Id,H,Reserved.names(Id,registry),image,action_image)))
        case Shape.Name{}:
          Spans.function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata)),
            Extents.valid(V,E,F,S,Id,H,registry,metadata,image,source_image,Shape.Classifier{}),Extents.valid(V,E,F,S,Id,H,registry,metadata,image,target_image,Shape.StringClass{}),Functions.boxed_live(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata),Functions.names_live(V,E,Id,metadata,metadata_live)))
        case Shape.PredefName{}:
          Spans.function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Predefined.action(V,E,Id,H,metadata,image),
            Extents.valid(V,E,F,S,Id,H,registry,metadata,image,source_image,Shape.Predef{}),Extents.valid(V,E,F,S,Id,H,registry,metadata,image,target_image,Shape.PredefStr{}),Live.predefined_name(V,E,Id,H,metadata,image,metadata_live,labels(Id,H,Reserved.names(Id,registry),image,action_image)))
        case Shape.So{}:
          Spans.function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.source(V,E,shape)),
            Extents.valid(V,E,F,S,Id,H,registry,metadata,image,source_image,Shape.Map{}),Extents.valid(V,E,F,S,Id,H,registry,metadata,image,target_image,Shape.Class{}),Functions.boxed_live(E,V,Functions.source(V,E,shape),Live.source(V,E,shape,endpoints)))
        case Shape.Ta{}:
          Spans.function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.target(V,E,shape)),
            Extents.valid(V,E,F,S,Id,H,registry,metadata,image,source_image,Shape.Map{}),Extents.valid(V,E,F,S,Id,H,registry,metadata,image,target_image,Shape.Class{}),Functions.boxed_live(E,V,Functions.target(V,E,shape),Live.target(V,E,shape,endpoints)))
        case Shape.Pred{}:
          Spans.function_valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Formula{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Signature{}),Functions.boxed(F,S,Functions.predicate(F,S,A,R,V,E,decode)),
            Extents.valid(V,E,F,S,Id,H,registry,metadata,image,source_image,Shape.Formula{}),Extents.valid(V,E,F,S,Id,H,registry,metadata,image,target_image,Shape.Signature{}),Functions.boxed_live(F,S,Functions.predicate(F,S,A,R,V,E,decode),Functions.predicate_live(F,S,A,R,V,E,decode,formulas)))
        case Shape.Args{}: Arguments.exact_valid(V,E,F,S,A,R,decode,evaluate,arguments)

# [proof->req~setmap-semantic-graph~1]
def admission(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    vertex_image: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>, inputs: Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>) ->
    Binding.Admission(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)):
  (n => (Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,n),({==},Extents.valid(V,E,F,S,Id,H,registry,metadata,image,vertex_image,n))),
   e => (Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,e),({==},arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,e))))

# [proof->req~formalcd-metamodel-realization~1]
def binding(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    vertex_image: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>, inputs: Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>) ->
    Binding.Binding<Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Shape.shape()>:
  Binding.Binding{Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),
    (Construct.incidence(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),admission(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,vertex_image,inputs))}
