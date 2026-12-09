import Base
import ./Context.bend as Context
import ./Interpretation.bend as Interpretation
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
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Ambient
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

import ../canonical_model/Source.bend as Source
import ./Model.bend as Closed
import ./Construct.bend as Construct
import ./Declarations.bend as Cases
import ./Reference.bend as Reference
import ./Projection.bend as Projection
import ./Lift.bend as Lift
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/signature/Arity.bend as BuiltinArity

import ./Whole.bend as Whole
import ./Default.bend as Default
# Independent source observations for the three consumers of reference admission.
# No field supplies an interpretation selector, descriptor alignment or model.
# [impl->req~formalcd-realization-boundaries~1]
type Inputs<-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    -registry: Metadata.Registry<Id>, -metadata: Metadata.Code<V,E,Id>, -image: Image.Code<Id,Name.Name,H>, -shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>> is Type:
  Inputs{image0:Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>,admission0:Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>,image1:Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>,admission1:Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>,image2:Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>,admission2:Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>}

# [proof->req~formalcd-realization-boundaries~1]
def reference(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,inputs:Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>) -> Reference.Inputs<Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Shape.shape(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)>:
  match inputs:
    case Inputs{image0,admission0,image1,admission1,image2,admission2}:
      Reference.Inputs{Default.valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,image0,admission0),Default.valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,image1,admission1),Default.valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,image2,admission2),Default.exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)}

# [proof->req~formalcd-metamodel-realization~1]
def of_conditions(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,references:Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>,inputs:Source.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>,conditions:Source.SourceConditions(V,E,F,S,A,R,decode,evaluate)) -> Closed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)):
  Whole.of_conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),reference(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,references),inputs,conditions)

# [proof->req~formalcd-metamodel-realization~1]
def model(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,references:Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>,inputs:Source.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>,conditions:Source.SourceConditions(V,E,F,S,A,R,decode,evaluate)) ->
    Model.Model<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.shape(),Ambient.shape(Tags.Object<V,E,F,S>),Declarations.declarations,Interpretation.meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,registry,Closed.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)))>:
  Whole.model(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Default.incidence(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),reference(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,references),inputs,conditions)

# [proof->req~formalcd-metamodel-realization~1]
def supported(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,model:Closed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))) -> Conditions.Supported(F,S,A,R,V,E,decode):
  Whole.supported(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Default.exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),model)

# [proof->req~formalcd-metamodel-realization~1]
def separated(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,model:Closed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))) -> Key.Separated(V,E,F,S,A,R,decode,evaluate):
  Whole.separated(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Default.exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),model)

# [proof->req~formalcd-metamodel-realization~1]
def conditions(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,model:Closed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))) -> Source.SourceConditions(V,E,F,S,A,R,decode,evaluate):
  Whole.conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,Default.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Default.exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),model)
