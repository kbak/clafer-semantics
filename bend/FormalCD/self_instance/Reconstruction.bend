import Base
import ./Inputs.bend as Inputs
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Metadata.bend as MetaData
import ../vocabulary/Extension.bend as Extension
import ../self_inventory/Classifier.bend as Classifier
import ../self_inventory/Bank.bend as Bank
import ../reification/Tags.bend as Tags
import ../structure/Raw.bend as Raw
import ../local_reconstruction/Closed.bend as LocalClosed
import ../local_reconstruction/Representation.bend as Local
import ../local_reconstruction/Decode.bend as Decode
import ../reconstruction/Same.bend as Same
import ../../DPGraph/semantic/Diagram.bend as Diagram

# Figure 21c's exact raw source, including all effective typed declarations.
# [impl->req~formalcd-metamodel-self-instance~1]
def raw() -> Raw.Raw<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Unit>:
  Raw.Raw{Diagram.Object{Shape.shape(),Shape.valid(),Declarations.declarations,Declarations.respects},MetaData.code()}

# Retains the actual self-instance's fixed context and original raw map.
def representation() -> Local.Code<Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>:
  LocalClosed.canonical(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()))

# [proof->req~formalcd-metamodel-self-instance~1]
def valid() -> Local.Valid(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,representation()):
  LocalClosed.canonical_valid(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.valid())

def decoded() -> Raw.Raw<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Unit>:
  Decode.raw(Tags.Object<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol()>,Unit,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,representation(),valid())

# Source: FormalCD.Metamodel.Realization.Self.self_reconstruction.
# [proof->req~formalcd-metamodel-self-instance~1]
def roundtrip() -> Same.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Unit,decoded(),raw()):
  LocalClosed.roundtrip(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),Inputs.image(),Shape.shape(),Declarations.declaration,Classifier.evaluate,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Declarations.declarations,Shape.valid(),Declarations.respects,Bank.exact())
