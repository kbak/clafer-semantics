import Base
import ../vc/Graph.bend as Shape
import ../vc/Shape.bend as VC
import ../vc/Vocabulary.bend as Meta
import ./Metadata.bend as MetaData
import ./Declarations.bend as Declarations
import ../structure/Raw.bend as Raw
import ../structure/Supported.bend as Supported
import ../structure/Metadata.bend as Metadata
import ../structure/Arrow.bend as Arrow
import ../vocabulary/Extension.bend as Extension
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic

# Figure 21b's actual raw object retains all authored and default formulas.
# [impl->req~formalcd-figure21-example~1]
def raw() -> Raw.Raw<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,Unit>:
  Raw.Raw{Diagram.Object{Shape.shape(),Shape.valid(),Declarations.declarations,
    p => b => c => same => member => Declarations.respects(p,b,c,same,member)},MetaData.code()}

def is_inclusion(m: Metadata.Mode) -> Bool:
  match m:
    case Metadata.Inclusion{}: True{}
    case Metadata.Ordinary{}: False{}
    case Metadata.Bag{}: False{}

def is_ordinary(m: Metadata.Mode) -> Bool:
  match m:
    case Metadata.Inclusion{}: False{}
    case Metadata.Ordinary{}: True{}
    case Metadata.Bag{}: False{}

# [proof->req~formalcd-figure21-example~1]
def inclusion(+e: Shape.Edge, h: {MetaData.mode(e) == Metadata.Inclusion{} : Metadata.Mode}) ->
    Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),VC.Node,Shape.Edge,Shape.shape(),Declarations.declarations,Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),e)):
  match e:
    case Shape.I1{}: (Arrow.inclusion_valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.I1{},Extension.at(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra(),Builtin.Inclusion{}),Shape.valid()),Declarations.indexed(Declarations.I1{}))
    case Shape.I2{}: (Arrow.inclusion_valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.I2{},Extension.at(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra(),Builtin.Inclusion{}),Shape.valid()),Declarations.indexed(Declarations.I2{}))
    case Shape.Server{}: Logic.absurd(Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),VC.Node,Shape.Edge,Shape.shape(),Declarations.declarations,Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Server{})),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},h)))
    case Shape.Display{}: Logic.absurd(Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),VC.Node,Shape.Edge,Shape.shape(),Declarations.declarations,Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Display{})),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},h)))
    case Shape.Version{}: Logic.absurd(Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),VC.Node,Shape.Edge,Shape.shape(),Declarations.declarations,Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Version{})),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},h)))

# [proof->req~formalcd-figure21-example~1]
def ordinary(+e: Shape.Edge, h: {MetaData.mode(e) == Metadata.Ordinary{} : Metadata.Mode}) ->
    Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),VC.Node,Shape.Edge,Shape.shape(),Declarations.declarations,Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),e)):
  match e:
    case Shape.I1{}: Logic.absurd(Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),VC.Node,Shape.Edge,Shape.shape(),Declarations.declarations,Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.I1{})),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_ordinary,Metadata.Inclusion{},Metadata.Ordinary{},h)))
    case Shape.I2{}: Logic.absurd(Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),VC.Node,Shape.Edge,Shape.shape(),Declarations.declarations,Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.I2{})),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_ordinary,Metadata.Inclusion{},Metadata.Ordinary{},h)))
    case Shape.Server{}: (Arrow.set_valued_valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Server{},Extension.at(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra(),Builtin.SetValued{}),Shape.valid()),Declarations.indexed(Declarations.ServerSet{}))
    case Shape.Display{}: (Arrow.set_valued_valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Display{},Extension.at(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra(),Builtin.SetValued{}),Shape.valid()),Declarations.indexed(Declarations.DisplaySet{}))
    case Shape.Version{}: (Arrow.set_valued_valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Version{},Extension.at(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra(),Builtin.SetValued{}),Shape.valid()),Declarations.indexed(Declarations.VersionSet{}))

def defaults() -> Raw.Defaults<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Unit,Meta.code(),Shape.shape(),Declarations.declarations,MetaData.code()>:
  Raw.Defaults{inclusion,ordinary}

# Local well-formedness is distinct from satisfaction or self-instantiation.
# [proof->req~formalcd-figure21-example~1]
def well_formed() -> Raw.WellFormed(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Unit,MetaData.registry(),Meta.code(),raw()):
  (MetaData.naming(),defaults())

# [impl->req~formalcd-figure21-example~1]
def diagram() -> Supported.CD<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Unit,MetaData.registry(),Meta.code()>:
  Supported.build(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Unit,MetaData.registry(),Meta.code(),Meta.valid(),Raw.CD{raw(),well_formed()})
