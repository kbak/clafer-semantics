import Base
import ./Extents.bend as Extents
import ./Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/inclusion/Ambient.bend as Ambient

# Both identifiers are unrealized and share a name; there is one string object.
def registry_name(i: Bool) -> Name.Name:
  Name.Name{"Reserved",{==}}

def kind(i: Bool) -> Metadata.PredefinedKind:
  match i:
    case False{}: Metadata.Singleton{}
    case True{}: Metadata.Primitive{}

def registry() -> Metadata.Registry<Bool>:
  Metadata.Registry{Fn.Code{registry_name},Fn.Code{kind}}

def metadata() -> Metadata.Code<Bool,Bool,Bool>:
  Metadata.Code{Fn.Code{v => Name.Name{"User",{==}}},Fn.Code{e => Name.Name{"edge",{==}}},
    Fn.Code{v => Metadata.NoPredefined{}},Fn.Code{e => Metadata.Bag{}}}

# Original parallel arrows share endpoints and names, not identity.
def shape() -> Graph.Shape<Bool,Bool>:
  Graph.Shape{Fn.Code{e => False{}},Fn.Code{e => True{}}}

def shape_valid() -> Graph.ShapeValid(Bool,Bool,shape()):
  (e => (False{},{==}),e => (True{},{==}))

# This actual image action is the wrong-extent mutation site.
def represented(u: Unit) -> Name.Name:
  Name.Name{"Reserved",{==}}

def image() -> Image.Code<Bool,Name.Name,Unit>:
  Image.Code{Fn.Code{i => Unit{}},Fn.Code{represented},Fn.Code{u => False{}}}

def unit_equal(+x: Unit, +y: Unit) -> {x == y : Unit}:
  match x y:
    case Unit{} Unit{}: {==}

# The candidate stays an admitted subset even if its represented name is wrong.
def image_admitted() -> Ambient.Valid(Unit,Name.Name,Fn.Code{represented}):
  (u => (represented(u),{==}),x => y => same => unit_equal(x,y))

# Empty effective bank; the full unbounded built-in symbol and Unicode domains.
# [impl->req~formalcd-realization-boundaries~1]
def vertex(node: Shape.Node) -> Vertex.Code<Tags.Object<Bool,Bool,Empty,Symbol.Symbol>>:
  Extents.vertex(Bool,Bool,Empty,Symbol.Symbol,Bool,Unit,registry(),metadata(),image(),node)

# [proof->req~setmap-semantic-graph~1]
def admitted(+node: Shape.Node) -> Vertex.Valid(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,vertex(node)):
  Extents.admitted(Bool,Bool,Empty,Symbol.Symbol,Bool,Unit,registry(),metadata(),image(),image_admitted(),node)
