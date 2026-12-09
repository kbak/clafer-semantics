import Base
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../structure/Raw.bend as Raw
import ../structure/Metadata.bend as Metadata
import ../structure/Supported.bend as Supported
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../metamodel/Metadata.bend as MetaData
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Basic.bend as Basic
import ../binding/Identity.bend as Identity
import ../binding/Admission.bend as Admission

import ./Description.bend as Description
import ../metamodel/Fixture.bend as Fixture

law construction:
  (Supported.CD<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Unit,MetaData.registry(),Meta.code()>)

law well_formed:
  (Raw.WellFormed(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Unit,MetaData.registry(),Meta.code(),Description.raw()))

law shape_exact:
  ({Description.raw_shape(Description.raw()) == Shape.shape() : Graph.Shape<Shape.Node,Shape.Edge>})

law metadata_exact:
  ({Description.raw_metadata(Description.raw()) == MetaData.code() : Metadata.Code<Shape.Node,Shape.Edge,Unit>})

law declared:
  for +d: Declarations.Declaration
  (Description.member(Declarations.declaration(d)))

law indexed_member:
  for +f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>
  for valid: Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),f)
  for entry: Declarations.Entry<f>
  (Description.member(f))

law exact_bank:
  for +f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>
  for proof: Description.member(f)
  (Declarations.Entry<f>)

law candidate_roundtrip:
  for +candidate: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>
  for valid: Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),candidate)
  (Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Description.describe(Description.reconstruct(candidate,valid)),candidate))

law formula_roundtrip:
  for formula: Formula.Certified<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape()>
  (Identity.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Description.reconstruct(Description.describe(formula),Identity.admitted(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),formula)),formula))

law admitted:
  for +candidate: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>
  for represented: Admission.Represents<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),candidate>
  (Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),candidate))

law represents:
  for +candidate: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>
  for valid: Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),candidate)
  (Admission.Represents<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),candidate>)

law node_inventory:
  for +x: Shape.Node
  (Fixture.contains(Shape.Node,x,Fixture.nodes()))

law edge_inventory:
  for +x: Shape.Edge
  (Fixture.contains(Shape.Edge,x,Fixture.edges()))

law inventory_counts:
  ({Fixture.main() == [11n,13n,30n,1n,12n,1n,9n,10n,11n,8n,9n] : List<&2,Nat>})

