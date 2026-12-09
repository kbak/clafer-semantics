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
import ./Naming.bend as Naming
import ./Defaults.bend as Defaults

# SoSyM §6.2.5. This inspectable raw object has exactly the used graph,
# complete translated bank and descended metadata. It does not add defaults.
# [impl->req~clafer-gluing-formalcd~1]
def raw(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,
    -A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,-Id: Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    +annotations: Fn.Code<V,Metadata.Annotation<Id>>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>,
    +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,+vocabulary: Vocabulary.Code<S,A,R,include>,target_live: Graph.ShapeValid(UV,UE,Gluing.graph(C,V,CR,MR,UV,UE,family,roles,image))) -> Raw.Raw<S,A,R,UV,UE,Id>:
  Raw.Raw{Declarations.diagram(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,image,bank,target_live),MCSMetadata.descend(C,V,CR,MR,UV,UE,Id,family,labels,annotations,image)}

# Compatible labels, source naming and already-effective defaults are separate
# hypotheses. Compatibility also certifies the metadata-label contract.
# [proof->req~clafer-gluing-formalcd~1]
def well_formed(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,
    -A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,-Id: Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    +annotations: Fn.Code<V,Metadata.Annotation<Id>>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>,
    +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,+vocabulary: Vocabulary.Code<S,A,R,include>,+registry: Metadata.Registry<Id>,
    supported: Vocabulary.Valid<S,A,R,arity,include,vocabulary>,
    target_live: Graph.ShapeValid(UV,UE,Gluing.graph(C,V,CR,MR,UV,UE,family,roles,image)),
    compatible: MCSMetadata.Compatible<C,V,CR,MR,Id,family,roles,labels,annotations>,
    naming_inputs: Naming.Inputs(C,V,CR,MR,UV,UE,family,labels,image),source_naming: Naming.Source(C,V,CR,MR,Id,family,labels,annotations,registry),
    default_inputs: Defaults.Inputs(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary),source_defaults: Defaults.Source(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary)) -> Supported.CD<S,A,R,arity,include,UV,UE,Id,registry,vocabulary>:
  Supported.Supported{supported,Raw.CD{raw(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,target_live),
    (Naming.descend(C,V,CR,MR,UV,UE,Id,family,labels,annotations,registry,image,naming_inputs,source_naming),
     Defaults.descend(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,default_inputs,source_defaults))}}

# The public result retains admission of every translated original bank member,
# separately from the six FormalCD naming/default obligations.
# [proof->req~clafer-gluing-formalcd~1]
def complete(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,
    -A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,-Id: Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    +annotations: Fn.Code<V,Metadata.Annotation<Id>>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>,
    +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,+vocabulary: Vocabulary.Code<S,A,R,include>,+registry: Metadata.Registry<Id>,
    supported: Vocabulary.Valid<S,A,R,arity,include,vocabulary>,
    target_live: Graph.ShapeValid(UV,UE,Gluing.graph(C,V,CR,MR,UV,UE,family,roles,image)),
    compatible: MCSMetadata.Compatible<C,V,CR,MR,Id,family,roles,labels,annotations>,
    naming_inputs: Naming.Inputs(C,V,CR,MR,UV,UE,family,labels,image),source_naming: Naming.Source(C,V,CR,MR,Id,family,labels,annotations,registry),
    default_inputs: Defaults.Inputs(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary),source_defaults: Defaults.Source(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary),
    signature: Diagram.Signature<S,A,R,arity>,
    graph_inputs: Gluing.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,image),
    admitted: Bank.Admission(C,V,Occurrence.MapId<C,family>,F,S,A,R,arity,Roles.graph(C,V,family,roles),bank)) -> (Supported.CD<S,A,R,arity,include,UV,UE,Id,registry,vocabulary> & Bank.Admission(C,UV,UE,F,S,A,R,arity,Gluing.graph(C,V,CR,MR,UV,UE,family,roles,image),Declarations.bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,image,bank))):
  (well_formed(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,registry,supported,target_live,compatible,naming_inputs,source_naming,default_inputs,source_defaults),
   Declarations.admission(C,V,CR,MR,UV,UE,F,S,A,R,arity,family,roles,labels,image,bank,signature,graph_inputs,admitted))

def first(-X: Type,-Y: Type,pair: X & Y) -> X:
  match pair:
    case (x,y): x

# [impl->req~clafer-gluing-formalcd~1]
def build(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,
    -A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,-Id: Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    +annotations: Fn.Code<V,Metadata.Annotation<Id>>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>,
    +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,+vocabulary: Vocabulary.Code<S,A,R,include>,+registry: Metadata.Registry<Id>,
    supported: Vocabulary.Valid<S,A,R,arity,include,vocabulary>,
    target_live: Graph.ShapeValid(UV,UE,Gluing.graph(C,V,CR,MR,UV,UE,family,roles,image)),
    compatible: MCSMetadata.Compatible<C,V,CR,MR,Id,family,roles,labels,annotations>,
    naming_inputs: Naming.Inputs(C,V,CR,MR,UV,UE,family,labels,image),source_naming: Naming.Source(C,V,CR,MR,Id,family,labels,annotations,registry),
    default_inputs: Defaults.Inputs(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary),source_defaults: Defaults.Source(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary),
    signature: Diagram.Signature<S,A,R,arity>,
    graph_inputs: Gluing.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,image),
    admitted: Bank.Admission(C,V,Occurrence.MapId<C,family>,F,S,A,R,arity,Roles.graph(C,V,family,roles),bank)) -> Supported.CD<S,A,R,arity,include,UV,UE,Id,registry,vocabulary>:
  first(Supported.CD<S,A,R,arity,include,UV,UE,Id,registry,vocabulary>,
    Bank.Admission(C,UV,UE,F,S,A,R,arity,Gluing.graph(C,V,CR,MR,UV,UE,family,roles,image),Declarations.bank(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,image,bank)),
    complete(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,registry,supported,target_live,compatible,naming_inputs,source_naming,default_inputs,source_defaults,signature,graph_inputs,admitted))

# Observe the metadata of the actual returned raw object, including raw objects
# whose naming or effective-default obligations have not been established.
def metadata(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-V: Data,-E: Data,-Id: Data,
    value: Raw.Raw<S,A,R,V,E,Id>) -> Metadata.Code<V,E,Id>:
  match value:
    case Raw.Raw{object,metadata}: metadata

# [proof->req~clafer-gluing-formalcd~1]
def raw_metadata(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,
    -A: @p: S -> Data,-R: @p: S -> Data,-arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,-Id: Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    +annotations: Fn.Code<V,Metadata.Annotation<Id>>,+image: Gluing.Code<C,V,CR,MR,UV,UE,family>,
    +bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,+vocabulary: Vocabulary.Code<S,A,R,include>,target_live: Graph.ShapeValid(UV,UE,Gluing.graph(C,V,CR,MR,UV,UE,family,roles,image))) ->
    {metadata(S,A,R,UV,UE,Id,raw(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,target_live)) == MCSMetadata.descend(C,V,CR,MR,UV,UE,Id,family,labels,annotations,image) : Metadata.Code<UV,UE,Id>}:
  {==}
