import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../FormalCD/vocabulary/Code.bend as Vocabulary
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/descent/Defaults.bend as Generic
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_labels/Code.bend as Labels
import ../mcs_gluing/Code.bend as Gluing
import ../mcs_gluing/Declarations.bend as Declarations
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bank.bend as Bank
import ./Metadata.bend as MCSMetadata
import ./DefaultImage.bend as ImageDefaults

# SoSyM §6.2.5: source completeness is an explicit exact full-declaration
# obligation. Ordinary maps require SetValued, inclusion maps Inclusion;
# bag maps impose neither obligation. No formulas are inserted here.
# [impl->req~clafer-gluing-formalcd~1]
def Source(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,
    -A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,-Id: Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    +annotations: Fn.Code<V,Metadata.Annotation<Id>>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>,
    +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,+vocabulary: Vocabulary.Code<S,A,R,include>) -> Type:
  Raw.Defaults<S,A,R,arity,include,V,Occurrence.MapId<C,family>,Id,vocabulary,Roles.graph(C,V,family,roles),BankCode.Member(C,V,Occurrence.MapId<C,family>,F,S,A,R,bank),MCSMetadata.code(C,V,CR,MR,Id,family,labels,annotations)>

def Inputs(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,
    -A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,-Id: Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    +annotations: Fn.Code<V,Metadata.Annotation<Id>>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>,
    +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,+vocabulary: Vocabulary.Code<S,A,R,include>) -> Type:
  Generic.Inputs<S,A,R,arity,include,V,Occurrence.MapId<C,family>,CR,MR,UV,UE,vocabulary,Roles.graph(C,V,family,roles),Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Gluing.classes(C,V,CR,MR,UV,UE,family,image),Gluing.maps(C,V,CR,MR,UV,UE,family,image)>

# [proof->req~clafer-gluing-formalcd~1]
def descend(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,
    -A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,-Id: Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    +annotations: Fn.Code<V,Metadata.Annotation<Id>>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>,
    +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,+vocabulary: Vocabulary.Code<S,A,R,include>,
    inputs: Inputs(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary),defaults: Source(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary)) ->
    Raw.Defaults<S,A,R,arity,include,UV,UE,Id,vocabulary,Gluing.graph(C,V,CR,MR,UV,UE,family,roles,image),BankCode.Member(C,UV,UE,F,S,A,R,Declarations.bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,image,bank)),MCSMetadata.descend(C,V,CR,MR,UV,UE,Id,family,labels,annotations,image)>:
  match image:
    case Gluing.Code{classes,maps}:
      ImageDefaults.descend(S,A,R,arity,include,V,Occurrence.MapId<C,family>,CR,MR,UV,UE,C,F,Id,vocabulary,Roles.graph(C,V,family,roles),MCSMetadata.code(C,V,CR,MR,Id,family,labels,annotations),
        Labels.map_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),Gluing.classes(C,V,CR,MR,UV,UE,family,image),Gluing.maps(C,V,CR,MR,UV,UE,family,image),bank,inputs,defaults)
