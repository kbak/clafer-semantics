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
import ./LAWS.bend as Laws

# [proof->req~formalcd-bounded-self-description~1]
def Laws.construction():
  Description.representation()

# [proof->req~formalcd-bounded-self-description~1]
def Laws.well_formed():
  Description.well_formed()

# [proof->req~formalcd-bounded-self-description~1]
def Laws.shape_exact():
  Description.shape_exact()

# [proof->req~formalcd-bounded-self-description~1]
def Laws.metadata_exact():
  Description.metadata_exact()

# [proof->req~formalcd-bounded-self-description~1]
def Laws.declared(d):
  Description.declared(d)

# [proof->req~formalcd-bounded-self-description~1]
def Laws.indexed_member(f,valid,entry):
  Description.indexed_member(f,valid,entry)

# [proof->req~formalcd-bounded-self-description~1]
def Laws.exact_bank(f,proof):
  Description.exact_bank(f,proof)

# [proof->req~formalcd-bounded-self-description~1]
def Laws.candidate_roundtrip(candidate,valid):
  Description.candidate_roundtrip(candidate,valid)

# [proof->req~formalcd-bounded-self-description~1]
def Laws.formula_roundtrip(formula):
  Description.formula_roundtrip(formula)

# [proof->req~formalcd-bounded-self-description~1]
def Laws.admitted(candidate,represented):
  Description.admitted(candidate,represented)

# [proof->req~formalcd-bounded-self-description~1]
def Laws.represents(candidate,valid):
  Description.represents(candidate,valid)

# [proof->req~formalcd-bounded-self-description~1]
def Laws.node_inventory(x):
  Fixture.nodes_complete(x)

# [proof->req~formalcd-bounded-self-description~1]
def Laws.edge_inventory(x):
  Fixture.edges_complete(x)

# [proof->req~formalcd-bounded-self-description~1]
def Laws.inventory_counts():
  {==}

