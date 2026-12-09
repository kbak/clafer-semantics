import Base
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta
import ./Metadata.bend as MetaData
import ./Declarations.bend as Declarations
import ./ObservationFixture.bend as Observation
import ../syntax/Defaults.bend as Defaults
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

def owned_not_parent(+edge: Shape.Edge,enabled: {MetaData.is_owned(edge) == True{} : Bool}) -> {Observation.is_parent(edge) == False{} : Bool}:
  match edge:
    case Shape.ClassIn{}: {==}
    case Shape.MapIn{}: {==}
    case Shape.InclIn{}: {==}
    case Shape.PredefStrIn{}: {==}
    case Shape.Label{}: {==}
    case Shape.So{}: {==}
    case Shape.Ta{}: {==}
    case Shape.Args{}: {==}
    case Shape.Pred{}: {==}
    case Shape.HeadClass{}: {==}
    case Shape.SourceClass{}: {==}
    case Shape.TargetClass{}: {==}
    case Shape.HeadMap{}: {==}
    case Shape.ParentMap{}: Index.absurd({True{} == False{} : Bool},Logic.false_true(enabled))
    case Shape.DrefMap{}: {==}
    case Shape.TargetMap{}: {==}
    case Shape.SuperS{}: {==}
    case Shape.SuperH{}: {==}
    case Shape.SuperT{}: {==}
    case Shape.Formulas{}: {==}

def source_index_false(+item: Declarations.Declaration) -> Fn.Same(Unit,Bool,Observation.source_parent_observe(Declarations.declaration(item)),Fn.Code{x => False{}}):
  match item:
    case Declarations.InclusionDefault{edge,mode}: x => {==}
    case Declarations.OrdinaryDefault{edge,mode}: x => {==}
    case Declarations.Total{edge,enabled}: x => {==}
    case Declarations.Single{edge,enabled}: x => {==}
    case Declarations.Owned{edge,enabled}: x => owned_not_parent(edge,enabled)
    case Declarations.Corrected{edge,enabled}: x => {==}
    case Declarations.RoleCover{}: x => {==}
    case Declarations.RoleDisjoint{}: x => {==}
    case Declarations.LiteralKey{}: x => {==}
    case Declarations.Nd{}: x => {==}
    case Declarations.Ad{}: x => {==}

def one_parent() -> Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>:
  Formula.Formula{Inl{Builtin.SourceMultiplicity{Defaults.one()}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.ParentMap{})}

# The printed lower-one requirement is absent from this corrected association,
# even though the same lower-one source bound is retained on head and formulas.
# [proof->req~clafer-mcs-metamodel~1]
def one_parent_rejected(member: Declarations.Entry<one_parent()>) -> Empty:
  match member:
    case Declarations.Member{item,same}:
      Logic.false_true(Fn.trans(Unit,Bool,Fn.Code{x => False{}},Observation.source_parent_observe(Declarations.declaration(item)),Observation.source_parent_observe(one_parent()),
        Fn.sym(Unit,Bool,Observation.source_parent_observe(Declarations.declaration(item)),Fn.Code{x => False{}},source_index_false(item)),
        Observation.source_parent_respects(Declarations.declaration(item),one_parent(),same))(Unit{}))

def ordinary(mode: Metadata.Mode) -> Bool:
  match mode:
    case Metadata.Ordinary{}: True{}
    case Metadata.Inclusion{}: False{}
    case Metadata.Bag{}: False{}

def ordinary_not_args(+edge: Shape.Edge,mode: {MetaData.mode(edge) == Metadata.Ordinary{} : Metadata.Mode}) -> {Observation.is_args(edge) == False{} : Bool}:
  match edge:
    case Shape.ClassIn{}: {==}
    case Shape.MapIn{}: {==}
    case Shape.InclIn{}: {==}
    case Shape.PredefStrIn{}: {==}
    case Shape.Label{}: {==}
    case Shape.So{}: {==}
    case Shape.Ta{}: {==}
    case Shape.Args{}: Index.absurd({True{} == False{} : Bool},Logic.false_true(Equal.cong(Metadata.Mode,Bool,ordinary,Metadata.Bag{},Metadata.Ordinary{},mode)))
    case Shape.Pred{}: {==}
    case Shape.HeadClass{}: {==}
    case Shape.SourceClass{}: {==}
    case Shape.TargetClass{}: {==}
    case Shape.HeadMap{}: {==}
    case Shape.ParentMap{}: {==}
    case Shape.DrefMap{}: {==}
    case Shape.TargetMap{}: {==}
    case Shape.SuperS{}: {==}
    case Shape.SuperH{}: {==}
    case Shape.SuperT{}: {==}
    case Shape.Formulas{}: {==}

def set_index_false(+item: Declarations.Declaration) -> Fn.Same(Unit,Bool,Observation.set_args_observe(Declarations.declaration(item)),Fn.Code{x => False{}}):
  match item:
    case Declarations.InclusionDefault{edge,mode}: x => {==}
    case Declarations.OrdinaryDefault{edge,mode}: x => ordinary_not_args(edge,mode)
    case Declarations.Total{edge,enabled}: x => {==}
    case Declarations.Single{edge,enabled}: x => {==}
    case Declarations.Owned{edge,enabled}: x => {==}
    case Declarations.Corrected{edge,enabled}: x => {==}
    case Declarations.RoleCover{}: x => {==}
    case Declarations.RoleDisjoint{}: x => {==}
    case Declarations.LiteralKey{}: x => {==}
    case Declarations.Nd{}: x => {==}
    case Declarations.Ad{}: x => {==}

def args_set() -> Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>:
  Formula.Formula{Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Args{})}

# Total args keeps bag semantics independently of the literal two-component key.
# [proof->req~clafer-mcs-metamodel~1]
def args_set_rejected(member: Declarations.Entry<args_set()>) -> Empty:
  match member:
    case Declarations.Member{item,same}:
      Logic.false_true(Fn.trans(Unit,Bool,Fn.Code{x => False{}},Observation.set_args_observe(Declarations.declaration(item)),Observation.set_args_observe(args_set()),
        Fn.sym(Unit,Bool,Observation.set_args_observe(Declarations.declaration(item)),Fn.Code{x => False{}},set_index_false(item)),
        Observation.set_args_respects(Declarations.declaration(item),args_set(),same))(Unit{}))
