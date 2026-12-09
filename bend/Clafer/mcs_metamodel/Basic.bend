import Base
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta
import ./Metadata.bend as MetaData
import ./Declarations.bend as Declarations
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Diagram.bend as Diagram

# Figure 23's exact effective typed diagram, separate from MCS instances.
# [impl->req~clafer-mcs-metamodel~1]
def raw() -> Raw.Raw<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Empty>:
  Raw.Raw{Diagram.Object{Shape.shape(),Shape.valid(),Declarations.declarations,
    p => b => c => same => member => Declarations.respects(p,b,c,same,member)},MetaData.code()}

# [proof->req~formalcd-declarations~1]
# [proof->req~clafer-mcs-metamodel~1]
def inclusion(+edge: Shape.Edge,proof: Metadata.ModeAt(Shape.Node,Shape.Edge,Empty,MetaData.code(),edge,Metadata.Inclusion{})) ->
    Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Declarations.declarations,Inl{Builtin.Inclusion{}},
      Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),edge)):
  +proof: {MetaData.mode(edge) == Metadata.Inclusion{} : Metadata.Mode} = proof
  (Declarations.valid(Declarations.InclusionDefault{edge,proof}),Declarations.indexed(Declarations.InclusionDefault{edge,proof}))

# [proof->req~formalcd-declarations~1]
# [proof->req~clafer-mcs-metamodel~1]
def ordinary(+edge: Shape.Edge,proof: Metadata.ModeAt(Shape.Node,Shape.Edge,Empty,MetaData.code(),edge,Metadata.Ordinary{})) ->
    Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Declarations.declarations,Inl{Builtin.SetValued{}},
      Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),edge)):
  +proof: {MetaData.mode(edge) == Metadata.Ordinary{} : Metadata.Mode} = proof
  (Declarations.valid(Declarations.OrdinaryDefault{edge,proof}),Declarations.indexed(Declarations.OrdinaryDefault{edge,proof}))

def defaults() -> Raw.Defaults<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Empty,Meta.code(),Shape.shape(),Declarations.declarations,MetaData.code()>:
  Raw.Defaults{inclusion,ordinary}

# [proof->req~clafer-mcs-metamodel~1]
def well_formed() -> Raw.WellFormed(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Empty,MetaData.registry(),Meta.code(),raw()):
  (MetaData.naming(),defaults())

# [impl->req~clafer-mcs-metamodel~1]
def diagram() -> Supported.CD<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Empty,MetaData.registry(),Meta.code()>:
  Supported.build(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Empty,MetaData.registry(),Meta.code(),Meta.valid(),Raw.CD{raw(),well_formed()})
