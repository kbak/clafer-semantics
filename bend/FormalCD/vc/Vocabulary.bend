import Base
import ./Shape.bend as Shape
import ./Graph.bend as Example
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Code.bend as Vocabulary
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# Figure 21b adds one predicate; the built-in catalogue remains unchanged.
# [impl->req~formalcd-signature-extension~1]
type Extra is Data:
  VC{}

def vertices(p: Extra) -> Data: Shape.Node
def edges(p: Extra) -> Data: Shape.Edge

def extra() -> Extension.Extra<Extra,vertices,edges>:
  Extension.Extra{p => Shape.source,p => Shape.target}

def Symbol() -> Data: Extension.Symbols(Extra)

def arity() -> Diagram.Signature<Extra,vertices,edges,Extension.extra_shape(Extra,vertices,edges,extra())>:
  Diagram.Signature{p => (Shape.shape(),({==},Shape.valid()))}

# [proof->req~formalcd-signature-extension~1]
def signature() -> Diagram.Signature<Symbol(),Extension.vertices(Extra,vertices),Extension.edges(Extra,edges),Extension.shape(Extra,vertices,edges,extra())>:
  Extension.signature(Extra,vertices,edges,extra(),arity())

def code() -> Vocabulary.Code<Symbol(),Extension.vertices(Extra,vertices),Extension.edges(Extra,edges),Extension.include(Extra)>:
  Extension.code(Extra,vertices,edges)

# [proof->req~formalcd-signature-extension~1]
def valid() -> Vocabulary.Valid<Symbol(),Extension.vertices(Extra,vertices),Extension.edges(Extra,edges),Extension.shape(Extra,vertices,edges,extra()),Extension.include(Extra),code()>:
  Extension.valid(Extra,vertices,edges,extra())

# The actual typed formula retains all four node images and all four arrows.
# [impl->req~formalcd-vc-semantics~1]
def formula() -> Formula.Code<Symbol(),Extension.vertices(Extra,vertices),Extension.edges(Extra,edges),Shape.Node,Example.Edge>:
  Formula.Formula{Inr{VC{}},Example.binding()}

# [proof->req~formalcd-vc-semantics~1]
def formula_valid() -> Formula.Valid(Symbol(),Extension.vertices(Extra,vertices),Extension.edges(Extra,edges),Extension.shape(Extra,vertices,edges,extra()),Shape.Node,Example.Edge,Example.shape(),formula()):
  Example.binding_valid()
