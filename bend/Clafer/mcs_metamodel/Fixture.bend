import Base
import ./Shape.bend as Shape
import ./Indexing.bend as Indexing
import ./Basic.bend as Basic
import ./Vocabulary.bend as Meta
import ./Metadata.bend as MetaData
import ./Declarations.bend as Declarations
import ./ObservationFixture.bend as Observation
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic

def nodes() -> List<&2,Shape.Node>:
  [Shape.Clafer{},Shape.Role{},Shape.ClassRole{},Shape.MapRole{},Shape.InclRole{},Shape.StringClass{},Shape.PredefStr{},Shape.Formula{},Shape.Signature{}]

def nodes_numbers(xs: List<&2,Shape.Node>) -> List<&2,Nat>:
  match xs:
    case []: []
    case h <> t: Index.value(9n,Indexing.node_index(h)) <> nodes_numbers(t)

def edges() -> List<&2,Shape.Edge>:
  [Shape.ClassIn{},Shape.MapIn{},Shape.InclIn{},Shape.PredefStrIn{},Shape.Label{},Shape.So{},Shape.Ta{},Shape.Args{},Shape.Pred{},Shape.HeadClass{},Shape.SourceClass{},Shape.TargetClass{},Shape.HeadMap{},Shape.ParentMap{},Shape.DrefMap{},Shape.TargetMap{},Shape.SuperS{},Shape.SuperH{},Shape.SuperT{},Shape.Formulas{}]

def edges_numbers(xs: List<&2,Shape.Edge>) -> List<&2,Nat>:
  match xs:
    case []: []
    case h <> t: Index.value(20n,Indexing.edge_index(h)) <> edges_numbers(t)

def contains(+value: Nat,xs: List<&2,Nat>) -> Bool:
  match xs:
    case []: False{}
    case h <> t: Bool.or(Nat.is_eq(value,h),contains(value,t))

def unique(xs: List<&2,Nat>) -> Bool:
  match xs:
    case []: True{}
    case h <> t:
      +rest = t
      Bool.and(Bool.not(contains(h,rest)),unique(rest))

# [proof->req~clafer-mcs-metamodel~1]
def nodes_complete(+x: Shape.Node) -> {contains(Index.value(9n,Indexing.node_index(x)),nodes_numbers(nodes())) == True{} : Bool}:
  match x:
    case Shape.Clafer{}: {==}
    case Shape.Role{}: {==}
    case Shape.ClassRole{}: {==}
    case Shape.MapRole{}: {==}
    case Shape.InclRole{}: {==}
    case Shape.StringClass{}: {==}
    case Shape.PredefStr{}: {==}
    case Shape.Formula{}: {==}
    case Shape.Signature{}: {==}

# [proof->req~clafer-mcs-metamodel~1]
def nodes_unique() -> {unique(nodes_numbers(nodes())) == True{} : Bool}:
  {==}

# [proof->req~clafer-mcs-metamodel~1]
def edges_complete(+x: Shape.Edge) -> {contains(Index.value(20n,Indexing.edge_index(x)),edges_numbers(edges())) == True{} : Bool}:
  match x:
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
    case Shape.ParentMap{}: {==}
    case Shape.DrefMap{}: {==}
    case Shape.TargetMap{}: {==}
    case Shape.SuperS{}: {==}
    case Shape.SuperH{}: {==}
    case Shape.SuperT{}: {==}
    case Shape.Formulas{}: {==}

# [proof->req~clafer-mcs-metamodel~1]
def edges_unique() -> {unique(edges_numbers(edges())) == True{} : Bool}:
  {==}

def bit(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

def corrected_count(xs: List<&2,Shape.Edge>) -> Nat:
  match xs:
    case []: 0n
    case e <> rest: Nat.add(bit(MetaData.corrected(e)),corrected_count(rest))

# [proof->req~clafer-mcs-metamodel~1]
def seven_corrected() -> {corrected_count(edges()) == 7n : Nat}:
  {==}

def declared_result(+formula: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>,
    valid: Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),formula),member: Declarations.Entry<formula>) ->
    Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Declarations.declarations,
      Formula.symbol(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,formula),
      Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,formula)):
  match formula:
    case Formula.Formula{p,b}: (valid,member)

# [proof->req~clafer-mcs-metamodel~1]
def declared(+item: Declarations.Declaration) ->
    Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Declarations.declarations,
      Formula.symbol(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration(item)),
      Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration(item))):
  declared_result(Declarations.declaration(item),Declarations.valid(item),Declarations.indexed(item))

# [proof->req~clafer-mcs-metamodel~1]
def parent_corrected() -> Declarations.Entry<Formula.Formula{Inl{Builtin.SourceMultiplicity{Builtin.Range{0n,Builtin.Finite{1n}}}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.ParentMap{})}>:
  Declarations.corrected_declared(Shape.ParentMap{},{==})

def observed_mode(+edge: Shape.Edge) -> Metadata.Mode:
  Fn.observe(Shape.Edge,Metadata.Mode,Metadata.modes(Shape.Node,Shape.Edge,Empty,MetaData.code()),edge,e => (MetaData.mode(e),{==}))

def observed_name(+edge: Shape.Edge) -> Name.Name:
  Metadata.observe_map(Shape.Node,Shape.Edge,Empty,MetaData.code(),MetaData.live(),edge)

# Repeated labels never identify the original class/map association arrows.
# [proof->req~clafer-mcs-metamodel~1]
def head_name_equal() -> Name.Same(observed_name(Shape.HeadClass{}),observed_name(Shape.HeadMap{})):
  {==}

def is_headclass(edge: Shape.Edge) -> Bool:
  match edge:
    case Shape.ClassIn{}: False{}
    case Shape.MapIn{}: False{}
    case Shape.InclIn{}: False{}
    case Shape.PredefStrIn{}: False{}
    case Shape.Label{}: False{}
    case Shape.So{}: False{}
    case Shape.Ta{}: False{}
    case Shape.Args{}: False{}
    case Shape.Pred{}: False{}
    case Shape.HeadClass{}: True{}
    case Shape.SourceClass{}: False{}
    case Shape.TargetClass{}: False{}
    case Shape.HeadMap{}: False{}
    case Shape.ParentMap{}: False{}
    case Shape.DrefMap{}: False{}
    case Shape.TargetMap{}: False{}
    case Shape.SuperS{}: False{}
    case Shape.SuperH{}: False{}
    case Shape.SuperT{}: False{}
    case Shape.Formulas{}: False{}

# [proof->req~clafer-mcs-metamodel~1]
def head_identity_distinct(same: {Shape.HeadClass{} == Shape.HeadMap{} : Shape.Edge}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Shape.Edge,Bool,is_headclass,Shape.HeadClass{},Shape.HeadMap{},same)))

# [proof->req~clafer-mcs-metamodel~1]
def args_bag() -> {observed_mode(Shape.Args{}) == Metadata.Bag{} : Metadata.Mode}:
  {==}
