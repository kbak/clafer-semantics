import Base
import ../syntax/Data.bend as Syntax
import ./Registry.bend as Registry
import ./HeadInverse.bend as Inverse
import ./Annotations.bend as Annotations
import ./Naming.bend as Naming
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Cojoining.bend as Cojoining
import ../mcs_labels/Code.bend as Labels
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bank.bend as Bank
import ../mcs_formulas/Bundle.bend as Bundle
import ../mcs_gluing/Code.bend as Gluing
import ../mcs_descent/Metadata.bend as MetadataDescent
import ../mcs_descent/Naming.bend as NamingDescent
import ../mcs_descent/Defaults.bend as Defaults
import ../mcs_descent/Raw.bend as Raw
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Code.bend as Vocabulary
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Function.bend as Fn

# The retained owner description comes directly from this valid MCS's actual
# cojoining witness; it is not an independent chosen inverse assumption.
# [impl->req~clafer-gluing-formalcd~1]
def owners(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,
    valid: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>) -> Fn.Code<V,C>:
  match valid:
    case Bundle.ValidParts{family_valid,cojoining,naming,formulas}:
      Inverse.inverse(C,V,Roles.heads(C,V,family,roles),Annotations.selection(C,V,family,roles,cojoining))

# [impl->req~clafer-gluing-formalcd~1]
def annotations(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,
    valid: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>) -> Fn.Code<V,Metadata.Annotation<Registry.Id>>:
  Annotations.code(C,V,family,owners(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid))

# Each live observation is produced from the very same fixed selection.
# Independent consumers may supply independent certificates of these same data.
# [proof->req~clafer-gluing-formalcd~1]
def owner_at(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,
    valid: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>,+v: V) ->
    Annotations.At(C,V,Roles.heads(C,V,family,roles),owners(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid),v):
  match valid:
    case Bundle.ValidParts{family_valid,cojoining,naming,formulas}:
      Annotations.observe(C,V,Roles.heads(C,V,family,roles),Annotations.selection(C,V,family,roles,cojoining),v)

# [proof->req~clafer-gluing-formalcd~1]
def annotations_head(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,
    valid: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>,live: Fn.Realizes(C,V,Roles.heads(C,V,family,roles))) ->
    Fn.Same(C,Metadata.Annotation<Registry.Id>,Fn.compose(C,V,Metadata.Annotation<Registry.Id>,Roles.heads(C,V,family,roles),annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid)),
      Fn.compose(C,Syntax.Origin,Metadata.Annotation<Registry.Id>,Annotations.origins(C,family),Fn.Code{Registry.annotation})):
  match valid:
    case Bundle.ValidParts{family_valid,cojoining,naming,formulas}:
      match cojoining:
        case Cojoining.Cojoining{injective,selected,parent,target}: Annotations.head(C,V,family,roles,injective,selected,live)

# [proof->req~clafer-gluing-formalcd~1]
def naming_of_valid(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,
    valid: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>,inputs: Naming.Inputs<C,V,CR,MR,family,roles,labels,owners(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid)>) ->
    NamingDescent.Source(C,V,CR,MR,Registry.Id,family,labels,annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid),Registry.registry()):
  match valid:
    case Bundle.ValidParts{family_valid,cojoining,naming,formulas}:
      match cojoining:
        case Cojoining.Cojoining{injective,selected,parent,target}:
          +owner: Fn.Code<V,C> = Inverse.inverse(C,V,Roles.heads(C,V,family,roles),selected)
          Naming.derive(C,V,CR,MR,family,roles,labels,owner,inputs,family_valid,naming)

# SoSyM §6.2.5: derive naming from the actual valid MCS, then compose the
# existing descent. Metadata compatibility and source default completeness
# remain explicit hypotheses. No target declarations are added.
# [proof->req~clafer-gluing-formalcd~1]
def of_valid(-C: Data,-V: Data,-CR: Data,-MR: Data,-UV: Data,-UE: Data,-F: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    +image: Gluing.Code<C,V,CR,MR,UV,UE,family>,+bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,+vocabulary: Vocabulary.Code<S,A,R,include>,
    valid: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>,
    naming_observations: Naming.Inputs<C,V,CR,MR,family,roles,labels,owners(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid)>,
    supported: Vocabulary.Valid<S,A,R,arity,include,vocabulary>,
    target_live: Graph.ShapeValid(UV,UE,Gluing.graph(C,V,CR,MR,UV,UE,family,roles,image)),
    compatible: MetadataDescent.Compatible<C,V,CR,MR,Registry.Id,family,roles,labels,annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid)>,
    naming_inputs: NamingDescent.Inputs(C,V,CR,MR,UV,UE,family,labels,image),
    default_inputs: Defaults.Inputs(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Registry.Id,family,roles,labels,annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid),image,bank,vocabulary),source_defaults: Defaults.Source(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Registry.Id,family,roles,labels,annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid),image,bank,vocabulary),
    signature: Diagram.Signature<S,A,R,arity>,graph_inputs: Gluing.Inputs(C,V,CR,MR,UV,UE,family,roles,labels,image),
    admitted: Bank.Admission(C,V,Occurrence.MapId<C,family>,F,S,A,R,arity,Roles.graph(C,V,family,roles),bank)) ->
    Supported.CD<S,A,R,arity,include,UV,UE,Registry.Id,Registry.registry(),vocabulary>:
  match valid:
    case Bundle.ValidParts{family_valid,cojoining,naming,formulas}:
      match cojoining:
        case Cojoining.Cojoining{injective,selected,parent,target}:
          +owner: Fn.Code<V,C> = Inverse.inverse(C,V,Roles.heads(C,V,family,roles),selected)
          Raw.build(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Registry.Id,family,roles,labels,Annotations.code(C,V,family,owner),image,bank,vocabulary,Registry.registry(),
            supported,target_live,compatible,naming_inputs,Naming.derive(C,V,CR,MR,family,roles,labels,owner,naming_observations,family_valid,naming),
            default_inputs,source_defaults,signature,graph_inputs,admitted)

# The chosen owner witness may differ, but semantic annotations cannot.
# [proof->req~clafer-gluing-formalcd~1]
def annotations_independent(-C: Data,-V: Data,-F: Data,-CR: Data,-MR: Data,-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    +family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+bank: BankCode.Code<C,V,Occurrence.MapId<C,family>,F,S,A,R>,
    first: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>,second: Bundle.ValidParts<C,V,F,CR,MR,S,A,R,family,roles,labels,bank>) ->
    Fn.Same(V,Metadata.Annotation<Registry.Id>,annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,first),annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,second)):
  match first:
    case Bundle.ValidParts{family1,cojoining1,naming1,formulas1}:
      match cojoining1:
        case Cojoining.Cojoining{injective1,selected1,parent1,target1}:
          match second:
            case Bundle.ValidParts{family2,cojoining2,naming2,formulas2}:
              match cojoining2:
                case Cojoining.Cojoining{injective2,selected2,parent2,target2}:
                  Annotations.independent(C,V,family,roles,injective1,selected1,selected2)
