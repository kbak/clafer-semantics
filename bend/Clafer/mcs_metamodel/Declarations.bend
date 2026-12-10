import Base
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta
import ./Metadata.bend as MetaData
import ./Bindings.bend as Bindings
import ../syntax/Defaults.bend as Defaults
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/FormulaEquality.bend as FormulaEquality
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Graph.bend as Graph

# SoSyM §6.2.3/Figure 23, with the accepted seven-association ownership correction.
# Conditions index the original effective alternatives; Formula.Same below
# compares the complete formulas independently of certificate identity.
# [impl->req~clafer-mcs-metamodel~1]
type Declaration is Data:
  InclusionDefault{+edge: Shape.Edge,+mode: {MetaData.mode(edge) == Metadata.Inclusion{} : Metadata.Mode}}
  OrdinaryDefault{+edge: Shape.Edge,+mode: {MetaData.mode(edge) == Metadata.Ordinary{} : Metadata.Mode}}
  Total{+edge: Shape.Edge,+enabled: {MetaData.is_total(edge) == True{} : Bool}}
  Single{+edge: Shape.Edge,+enabled: {MetaData.is_single(edge) == True{} : Bool}}
  Owned{+edge: Shape.Edge,+enabled: {MetaData.is_owned(edge) == True{} : Bool}}
  Corrected{+edge: Shape.Edge,+enabled: {MetaData.corrected(edge) == True{} : Bool}}
  RoleCover{}
  RoleDisjoint{}
  LiteralKey{}
  Nd{}
  Ad{}

def declaration(item: Declaration) -> Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>:
  match item:
    case InclusionDefault{edge,mode}: Formula.Formula{Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),edge)}
    case OrdinaryDefault{edge,mode}: Formula.Formula{Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),edge)}
    case Total{edge,enabled}: Formula.Formula{Inl{Builtin.Total{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),edge)}
    case Single{edge,enabled}: Formula.Formula{Inl{Builtin.SingleValued{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),edge)}
    case Owned{edge,enabled}: Formula.Formula{Inl{Builtin.SourceMultiplicity{Defaults.one()}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),edge)}
    case Corrected{edge,enabled}: Formula.Formula{Inl{Builtin.SourceMultiplicity{Defaults.optional()}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),edge)}
    case RoleCover{}: Formula.Formula{Inl{Builtin.Cover{2n}},Bindings.partition()}
    case RoleDisjoint{}: Formula.Formula{Inl{Builtin.Disjoint{2n}},Bindings.partition()}
    case LiteralKey{}: Formula.Formula{Inl{Builtin.KeyFamily{2n}},Bindings.key()}
    case Nd{}: Meta.discipline(Meta.Nd{})
    case Ad{}: Meta.discipline(Meta.Ad{})

# [proof->req~clafer-mcs-metamodel~1]
def valid(+item: Declaration) -> Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),declaration(item)):
  match item:
    case InclusionDefault{edge,mode}: Arrow.inclusion_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),edge,Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.Inclusion{}),Shape.valid())
    case OrdinaryDefault{edge,mode}: Arrow.set_valued_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),edge,Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.SetValued{}),Shape.valid())
    case Total{edge,enabled}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),edge,Shape.valid())
    case Single{edge,enabled}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),edge,Shape.valid())
    case Owned{edge,enabled}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),edge,Shape.valid())
    case Corrected{edge,enabled}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),edge,Shape.valid())
    case RoleCover{}: Bindings.partition_valid()
    case RoleDisjoint{}: Bindings.partition_valid()
    case LiteralKey{}: Bindings.key_valid()
    case Nd{}: Meta.discipline_valid(Meta.Nd{})
    case Ad{}: Meta.discipline_valid(Meta.Ad{})

# [impl->req~clafer-mcs-metamodel~1]
type Entry<-formula: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>> is Type:
  Member{+item: Declaration,same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,declaration(item),formula)}

def declarations(p: Meta.Symbol(),binding: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>) -> Type:
  Entry<Formula.Formula{p,binding}>

# [proof->req~clafer-mcs-metamodel~1]
def indexed(+item: Declaration) -> Entry<declaration(item)>:
  Member{item,Formula.refl(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,declaration(item))}

def respects(+p: Meta.Symbol(),+b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>,+c: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>,
    same: Graph.Same(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge,b,c),member: declarations(p,b)) -> declarations(p,c):
  match member:
    case Member{item,original}: Member{item,FormulaEquality.trans(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,declaration(item),Formula.Formula{p,b},Formula.Formula{p,c},original,({==},same))}

# Optional source ownership is restricted to precisely the corrected associations.
# [proof->req~clafer-mcs-metamodel~1]
def corrected_declared(+edge: Shape.Edge,+enabled: {MetaData.corrected(edge) == True{} : Bool}) ->
    Entry<Formula.Formula{Inl{Builtin.SourceMultiplicity{Defaults.optional()}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),edge)}>:
  indexed(Corrected{edge,enabled})

# [proof->req~clafer-mcs-metamodel~1]
def ownership_declared(+edge: Shape.Edge,+enabled: {MetaData.is_owned(edge) == True{} : Bool}) ->
    Entry<Formula.Formula{Inl{Builtin.SourceMultiplicity{Defaults.one()}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),edge)}>:
  indexed(Owned{edge,enabled})

# [proof->req~clafer-mcs-metamodel~1]
def args_total_declared() -> Entry<Formula.Formula{Inl{Builtin.Total{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Args{})}>:
  indexed(Total{Shape.Args{},{==}})

# [proof->req~clafer-mcs-metamodel~1]
def literal_key_declared() -> Entry<Formula.Formula{Inl{Builtin.KeyFamily{2n}},Bindings.key()}>:
  indexed(LiteralKey{})
