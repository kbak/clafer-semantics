import Base
import ./Shape.bend as Shape
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Code.bend as Vocabulary
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# SoSyM §6.2.3/Figure 23; accepted explicit whole-context nd/ad attachments.
# This signature does not define the structural disciplines' meanings.
# [impl->req~clafer-mcs-metamodel~1]
type Discipline is Data:
  Nd{}
  Ad{}

def extra_vertices(p: Discipline) -> Data:
  Shape.Node

def extra_edges(p: Discipline) -> Data:
  Shape.Edge

def extra_source(p: Discipline) -> Shape.Edge -> Shape.Node:
  Shape.source

def extra_target(p: Discipline) -> Shape.Edge -> Shape.Node:
  Shape.target

def extra() -> Extension.Extra<Discipline,extra_vertices,extra_edges>:
  Extension.Extra{extra_source,extra_target}

def extra_at(+p: Discipline) ->
    (&actual: Graph.Shape<extra_vertices(p),extra_edges(p)> ->
      ({actual == Extension.extra_shape(Discipline,extra_vertices,extra_edges,extra(),p) : Graph.Shape<extra_vertices(p),extra_edges(p)>} &
       Graph.ShapeValid(extra_vertices(p),extra_edges(p),actual))):
  (Shape.shape(),({==},Shape.valid()))

def extra_signature() -> Diagram.Signature<Discipline,extra_vertices,extra_edges,Extension.extra_shape(Discipline,extra_vertices,extra_edges,extra())>:
  Diagram.Signature{extra_at}

def Symbol() -> Data:
  Extension.Symbols(Discipline)

# [proof->req~clafer-mcs-metamodel~1]
def signature() -> Diagram.Signature<Symbol(),Extension.vertices(Discipline,extra_vertices),Extension.edges(Discipline,extra_edges),Extension.shape(Discipline,extra_vertices,extra_edges,extra())>:
  Extension.signature(Discipline,extra_vertices,extra_edges,extra(),extra_signature())

def code() -> Vocabulary.Code<Symbol(),Extension.vertices(Discipline,extra_vertices),Extension.edges(Discipline,extra_edges),Extension.include(Discipline)>:
  Extension.code(Discipline,extra_vertices,extra_edges)

# [proof->req~clafer-mcs-metamodel~1]
def valid() -> Vocabulary.Valid<Symbol(),Extension.vertices(Discipline,extra_vertices),Extension.edges(Discipline,extra_edges),Extension.shape(Discipline,extra_vertices,extra_edges,extra()),Extension.include(Discipline),code()>:
  Extension.valid(Discipline,extra_vertices,extra_edges,extra())

# [impl->req~clafer-mcs-metamodel~1]
def discipline(+p: Discipline) -> Formula.Code<Symbol(),Extension.vertices(Discipline,extra_vertices),Extension.edges(Discipline,extra_edges),Shape.Node,Shape.Edge>:
  Formula.Formula{Inr{p},Graph.identity(Shape.Node,Shape.Edge)}

# [proof->req~clafer-mcs-metamodel~1]
def discipline_valid(+p: Discipline) -> Formula.Valid(Symbol(),Extension.vertices(Discipline,extra_vertices),Extension.edges(Discipline,extra_edges),Extension.shape(Discipline,extra_vertices,extra_edges,extra()),Shape.Node,Shape.Edge,Shape.shape(),discipline(p)):
  Graph.valid_identity(Shape.Node,Shape.Edge,Shape.shape())
