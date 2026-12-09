import Base
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# Only this actual source-bound payload changes. The full binding, graph,
# metadata and original local declaration family remain fixed.
# [impl->req~clafer-mcs-metamodel~1]
def lower() -> Nat:
  0n

def formula() -> Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>:
  Formula.Formula{Inl{Builtin.SourceMultiplicity{Builtin.Range{lower(),Builtin.Finite{1n}}}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.ParentMap{})}

# All syntactic ranges have the same full unary arity, including the mutation.
# [proof->req~clafer-mcs-metamodel~1]
def valid() -> Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),formula()):
  Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),Shape.ParentMap{},Shape.valid())
