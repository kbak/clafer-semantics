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

import ./Source.bend as Source

# SoSyM Figure 21c: derive every authored declaration at its full binding.
# [proof->req~formalcd-metamodel-realization~1]
def declaration(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,
    -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>, +selected: {CanonicalDescriptor.code(V,E,F,S,A,R,shape,decode,evaluate) == describe(CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)) : Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)>}, inputs: Source.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>, conditions: Source.SourceConditions(V,E,F,S,A,R,decode,evaluate), +d: Declarations.Declaration) -> Source.Holds(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,Declarations.declaration(d)):
  match inputs:
    case Source.Inputs{admission0,admission1,admission2,name_image,names,arities,endpoints,formulas,arguments,kinds,annotations,refinement,admission_annotations}:
      match d:
        case Declarations.PredefStrIn{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.ReservedStrings{},admission0,admission1,admission2)
        case Declarations.ClassIn{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.Classes{},admission0,admission1,admission2)
        case Declarations.MapIn{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.Maps{},admission0,admission1,admission2)
        case Declarations.PredefIn{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.Predefined{},admission0,admission1,admission2)
        case Declarations.SingIn{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.Singletons{},admission0,admission1,admission2)
        case Declarations.DomIn{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.Domains{},admission0,admission1,admission2)
        case Declarations.InclIn{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.InclusionMaps{},admission0,admission1,admission2)
        case Declarations.NameSet{}: Unary.set_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Names{},admission0,admission1)
        case Declarations.NameTotal{}: Unary.total_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Names{},admission0,admission1)
        case Declarations.NameSingle{}: Unary.single_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Names{},admission0,admission1)
        case Declarations.PredefNameSet{}: Unary.set_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.ReservedNames{},admission0,admission1)
        case Declarations.PredefNameTotal{}: Unary.total_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.ReservedNames{},admission0,admission1)
        case Declarations.PredefNameSingle{}: Unary.single_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.ReservedNames{},admission0,admission1)
        case Declarations.SoSet{}: Unary.set_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Sources{},admission0,admission1)
        case Declarations.SoTotal{}: Unary.total_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Sources{},admission0,admission1)
        case Declarations.SoSingle{}: Unary.single_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Sources{},admission0,admission1)
        case Declarations.TaSet{}: Unary.set_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Targets{},admission0,admission1)
        case Declarations.TaTotal{}: Unary.total_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Targets{},admission0,admission1)
        case Declarations.TaSingle{}: Unary.single_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Targets{},admission0,admission1)
        case Declarations.PredSet{}: Unary.set_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Predicates{},admission0,admission1)
        case Declarations.PredTotal{}: Unary.total_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Predicates{},admission0,admission1)
        case Declarations.PredSingle{}: Unary.single_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Predicates{},admission0,admission1)
        case Declarations.ArgsTotal{}: Total.introduce_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arguments,conditions(Index.ZeroIndex{}))
        case Declarations.ClassifiersCover{}: Partitions.classifiers_cover_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)
        case Declarations.ClassifiersDisjoint{}: Partitions.classifiers_disjoint_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)
        case Declarations.PredefinedCover{}: Partitions.predefined_cover_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,kinds,annotations,refinement,admission_annotations)
        case Declarations.PredefinedDisjoint{}: Partitions.predefined_disjoint_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,kinds,annotations,admission_annotations)
        case Declarations.LiteralKey{}: LiteralKey.from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,endpoints,formulas,arguments,conditions(Index.NextIndex{Index.ZeroIndex{}}))
        case Declarations.Nd{}: Names.meaning(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,Admission.admission(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,name_image,admission0),names)
        case Declarations.Ad{}: Arities.full_meaning(V,E,F,S,A,R,shape,decode,evaluate,arity,Id,H,registry,metadata,image,NameContext.code(V,E,F,S,Id,metadata),describe,selected,arities)
