import Base
import ../disciplines/FiberContext.bend as FiberContext
import ../disciplines/FiberInterpretation.bend as Interpretation
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../disciplines/ArityPacket.bend as ArityPacket
import ../disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../canonical_names/Context.bend as NameContext
import ../canonical_names/Construct.bend as Names
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_arities/Construct.bend as Arities
import ../canonical_arities/Descriptor.bend as CanonicalDescriptor
import ../canonical_arities/Packet.bend as CanonicalPacket
import ../canonical_builtins/Inclusions.bend as Inclusions
import ../canonical_builtins/Unary.bend as Unary
import ../canonical_builtins/Partitions.bend as Partitions
import ../canonical_restrictions/Choice.bend as Choice
import ../canonical_restrictions/LiteralKey.bend as Key
import ../canonical_reflection/Arguments.bend as Total
import ../canonical_reflection/KeySatisfaction.bend as LiteralKey
import ../encoding/Admission.bend as Admission
import ../encoding/Construct.bend as Encoding
import ../realization/Arguments.bend as Arguments
import ../realization/Conditions.bend as Conditions
import ../reification/Reserved.bend as Reserved
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Bindings.bend as Bindings
import ../structure/Arrow.bend as UnaryBinding
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/Extension.bend as Extension
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# Source resources are independent certificates of the same fixed descriptions.
# None assumes the target model, the selected discipline, support or separation.
# [impl->req~formalcd-realization-boundaries~1]
type Inputs<-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    -registry: Metadata.Registry<Id>, -metadata: Metadata.Code<V,E,Id>, -image: Image.Code<Id,Name.Name,H>, -shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>> is Type:
  Inputs{admission0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>, admission1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>, admission2: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>,
    name_image: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>, names: Names.Inputs<V,E,Id,H,registry,metadata,image>,
    arities: Arities.Inputs<V,E,F,S,A,R,arity,shape,decode,evaluate>,
    endpoints: Graph.ShapeValid(V,E,shape), formulas: Fn.Realizes(F,Formula.Code<S,A,R,V,E>,Fn.Code{decode}), arguments: Arguments.Exact<F,S,A,R,V,E,decode,evaluate>,
    kinds: Metadata.RegistryLive(Id,registry),
    annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    refinement: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    admission_annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))}

# Affine indexed conjunction requests only the source obligation being used.
# Its mathematical interpretation is Supported and Separated.
# [impl->req~formalcd-metamodel-realization~1]
def SourceConditions(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Type:
  Choice.Select(Conditions.Supported(F,S,A,R,V,E,decode),Key.Separated(V,E,F,S,A,R,decode,evaluate))

# [impl->req~formalcd-metamodel-realization~1]
def Holds(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,
    -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>, +formula: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>) -> Type:
  FormulaSatisfaction.At(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Interpretation.meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,registry,FiberContext.Code{NameContext.code(V,E,F,S,Id,metadata),ArityContext.code(V,E,F,S),describe}),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),formula)

# [impl->req~formalcd-metamodel-realization~1]
def IsModel(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,
    -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>) -> Type:
  Model.IsModel(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.shape(),Declarations.declarations,Interpretation.meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,registry,FiberContext.Code{NameContext.code(V,E,F,S,Id,metadata),ArityContext.code(V,E,F,S),describe}),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))
