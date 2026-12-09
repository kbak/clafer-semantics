import Base
import ./Shape.bend as Shape
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Code.bend as Vocabulary
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# Figure 21c's accepted inferred discipline arities, with their whole bindings.
# [impl->req~formalcd-metamodel-shape~1]
type Discipline is Data:
  Nd{}
  Ad{}

def extra_vertices(p: Discipline) -> Data:
  match p:
    case Nd{}: Shape.NameNode
    case Ad{}: Shape.ArityNode

def extra_edges(p: Discipline) -> Data:
  match p:
    case Nd{}: Shape.NameEdge
    case Ad{}: Shape.ArityEdge

def extra_source(p: Discipline) -> extra_edges(p) -> extra_vertices(p):
  match p:
    case Nd{}: Shape.name_source
    case Ad{}: Shape.arity_source

def extra_target(p: Discipline) -> extra_edges(p) -> extra_vertices(p):
  match p:
    case Nd{}: Shape.name_target
    case Ad{}: Shape.arity_target

def extra() -> Extension.Extra<Discipline,extra_vertices,extra_edges>:
  Extension.Extra{extra_source,extra_target}

def extra_at(+p: Discipline) ->
    (&actual: Graph.Shape<extra_vertices(p),extra_edges(p)> ->
      ({actual == Extension.extra_shape(Discipline,extra_vertices,extra_edges,extra(),p) : Graph.Shape<extra_vertices(p),extra_edges(p)>} &
       Graph.ShapeValid(extra_vertices(p),extra_edges(p),actual))):
  match p:
    case Nd{}: (Shape.name_shape(),({==},Shape.name_valid()))
    case Ad{}: (Shape.arity_shape(),({==},Shape.arity_valid()))

def extra_signature() -> Diagram.Signature<Discipline,extra_vertices,extra_edges,Extension.extra_shape(Discipline,extra_vertices,extra_edges,extra())>:
  Diagram.Signature{extra_at}

def Symbol() -> Data:
  Extension.Symbols(Discipline)

# [proof->req~formalcd-metamodel-shape~1]
def signature() -> Diagram.Signature<Symbol(),Extension.vertices(Discipline,extra_vertices),Extension.edges(Discipline,extra_edges),Extension.shape(Discipline,extra_vertices,extra_edges,extra())>:
  Extension.signature(Discipline,extra_vertices,extra_edges,extra(),extra_signature())

def code() -> Vocabulary.Code<Symbol(),Extension.vertices(Discipline,extra_vertices),Extension.edges(Discipline,extra_edges),Extension.include(Discipline)>:
  Extension.code(Discipline,extra_vertices,extra_edges)

# [proof->req~formalcd-metamodel-shape~1]
def valid() -> Vocabulary.Valid<Symbol(),Extension.vertices(Discipline,extra_vertices),Extension.edges(Discipline,extra_edges),Extension.shape(Discipline,extra_vertices,extra_edges,extra()),Extension.include(Discipline),code()>:
  Extension.valid(Discipline,extra_vertices,extra_edges,extra())

# [impl->req~formalcd-metamodel-shape~1]
def nd() -> Formula.Code<Symbol(),Extension.vertices(Discipline,extra_vertices),Extension.edges(Discipline,extra_edges),Shape.Node,Shape.Edge>:
  Formula.Formula{Inr{Nd{}},Shape.name_binding()}

def ad() -> Formula.Code<Symbol(),Extension.vertices(Discipline,extra_vertices),Extension.edges(Discipline,extra_edges),Shape.Node,Shape.Edge>:
  Formula.Formula{Inr{Ad{}},Shape.arity_binding()}

# [proof->req~formalcd-metamodel-shape~1]
def nd_valid() -> Formula.Valid(Symbol(),Extension.vertices(Discipline,extra_vertices),Extension.edges(Discipline,extra_edges),Extension.shape(Discipline,extra_vertices,extra_edges,extra()),Shape.Node,Shape.Edge,Shape.shape(),nd()):
  Shape.name_binding_valid()

# [proof->req~formalcd-metamodel-shape~1]
def ad_valid() -> Formula.Valid(Symbol(),Extension.vertices(Discipline,extra_vertices),Extension.edges(Discipline,extra_edges),Extension.shape(Discipline,extra_vertices,extra_edges,extra()),Shape.Node,Shape.Edge,Shape.shape(),ad()):
  Shape.arity_binding_valid()
