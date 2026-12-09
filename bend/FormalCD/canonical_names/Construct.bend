import Base
import ./Context.bend as Source
import ./Packet.bend as SourcePacket
import ../disciplines/NameContext.bend as Context
import ../disciplines/Name.bend as Law
import ../disciplines/NamePacket.bend as Packet
import ../reification/Tags.bend as Tags
import ../reification/Membership.bend as Membership
import ../reification/Classification.bend as Classification
import ../reification/Subset.bend as Subset
import ../reification/Reserved.bend as Reserved
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/referent/Image.bend as Image
import ../metamodel/Shape.bend as Shape
import ./Naming.bend as Naming
import ./Inclusion.bend as Inclusion
import ./Realized.bend as Realized
import ./Reserved.bend as ReservedLaw
import ./Kinds.bend as Kinds
import ./Square.bend as Square
import ./Admission.bend as Admission
import ../disciplines/NameMeaning.bend as Meaning
import ../encoding/Construct.bend as Construct
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding

# Each field concerns the same original source description. Independent copies
# let affine consumers request the live data needed for their own conclusions.
# [impl->req~formalcd-realization-boundaries~1]
type Inputs<-V: Data, -E: Data, -Id: Data, -H: Data,
    -registry: Metadata.Registry<Id>, -metadata: Metadata.Code<V,E,Id>, -image: Image.Code<Id,Name.Name,H>> is Type:
  Inputs{predefined: Metadata.Naming<V,E,Id,registry,metadata>, user: Metadata.Naming<V,E,Id,registry,metadata>,
    unique: Metadata.Naming<V,E,Id,registry,metadata>, inclusion: Metadata.Naming<V,E,Id,registry,metadata>,
    realized: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)),
    reserved_forward: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>, reserved_backward: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>,
    single_annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)), single_kinds: Fn.Realizes(Id,Metadata.PredefinedKind,Kinds.registry_kinds(Id,registry)),
    domain_annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)), domain_kinds: Fn.Realizes(Id,Metadata.PredefinedKind,Kinds.registry_kinds(Id,registry)),
    modes: Fn.Realizes(E,Metadata.Mode,Metadata.modes(V,E,Id,metadata)), square: Square.Inputs<V,E,Id,H,registry,metadata,image>}

# SoSyM §6.1.3 and Figure 21c: all ten obligations of the canonical name packet.
# [proof->req~formalcd-metamodel-realization~1]
def discipline(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, inputs: Inputs<V,E,Id,H,registry,metadata,image>) -> Law.Discipline<Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)>:
  match inputs:
    case Inputs{predefined,user,unique,inclusion,realized,reserved_forward,reserved_backward,single_annotations,single_kinds,domain_annotations,domain_kinds,modes,square}:
      Law.Discipline{Naming.names(V,E,F,S,Id,H,registry,metadata,image),Naming.predefined_names(V,E,F,S,Id,H,registry,metadata,image,predefined),Naming.user_names(V,E,F,S,Id,H,registry,metadata,image,user),Naming.unique_identifier(V,E,F,S,Id,H,registry,metadata,image,unique),
        (Realized.forward(V,E,F,S,Id,H,registry,metadata,image,realized),Realized.backward(V,E,F,S,Id,H,registry,metadata,image)),
        (ReservedLaw.forward(V,E,F,S,Id,H,registry,metadata,image,reserved_forward),ReservedLaw.backward(V,E,F,S,Id,H,registry,metadata,image,reserved_backward)),
        (Kinds.single_forward(V,E,F,S,Id,H,registry,metadata,image,single_annotations,single_kinds),Kinds.single_backward(V,E,F,S,Id,H,registry,metadata,image)),
        (Kinds.domain_forward(V,E,F,S,Id,H,registry,metadata,image,domain_annotations,domain_kinds),Kinds.domain_backward(V,E,F,S,Id,H,registry,metadata,image)),
        Inclusion.inclusion_names(V,E,F,S,Id,H,registry,metadata,image,inclusion,modes),Square.restriction(V,E,F,S,Id,H,registry,metadata,image,square)}

# [proof->req~formalcd-metamodel-realization~1]
def meaning(-V: Data, -E: Data, -F: Data, -S: Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, -A: @s: S -> Data, -R: @s: S -> Data, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    full: Binding.Admission(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)), inputs: Inputs<V,E,Id,H,registry,metadata,image>) ->
    Meaning.Meaning(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,Graph.compose(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.name_binding(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))):
  Meaning.transport(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,Packet.code(Tags.Object<V,E,F,S>,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image)),Graph.compose(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.name_binding(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),SourcePacket.full_map_same(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate),
    Meaning.introduce(Tags.Object<V,E,F,S>,Id,Source.code(V,E,F,S,Id,metadata),registry,SourcePacket.packet(V,E,F,S,Id,H,registry,metadata,image),Admission.restricted(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,full),discipline(V,E,F,S,Id,H,registry,metadata,image,inputs)))
