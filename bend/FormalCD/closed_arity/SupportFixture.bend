import Base
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_model/FixtureResources.bend as Resources
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_arities/Packet.bend as Canonical
import ../canonical_arities/Descriptor.bend as Descriptor
import ../canonical_arities/Construct.bend as Construct
import ../canonical_arities/Fiber.bend as Fiber
import ../canonical_arities/Structural.bend as Structural
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_names/Context.bend as NameContext
import ../disciplines/ArityPacket.bend as Packet
import ../disciplines/FiberArity.bend as Arity
import ../disciplines/FiberDescriptor.bend as FiberDescriptor
import ../encoding/Functions.bend as Functions
import ../encoding/Arguments.bend as Arguments
import ../reification/Tags.bend as Tags
import ../reification/Basic.bend as Basic
import ../metamodel/Shape.bend as Shape
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/predicates/Unary.bend as Unary

def Ambient() -> Data:
  Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>

# Each original source link is observed twice, retaining the SAME original
# semantic key. This must not change the decoded span or selected meaning.
type Duplicate is Data:
  Duplicate{+edge: Syntax.Edge,+copy: Bool}

def original(h: Duplicate) -> Syntax.Edge:
  match h:
    case Duplicate{edge,copy}: edge

def copy(h: Duplicate) -> Bool:
  match h:
    case Duplicate{edge,copy}: copy

def source(h: Duplicate) -> Vertex.Box<Syntax.Edge>:
  Vertex.Box{original(h)}

def target(h: Duplicate) -> Vertex.Box<Bool>:
  Vertex.Box{Syntax.edge_source(original(h))}

def span() -> Raw.Code<Vertex.Box<Syntax.Edge>,Vertex.Box<Bool>,Duplicate>:
  Raw.Code{Fn.Code{source},Fn.Code{target}}

def packet() -> Packet.Code<Ambient()>:
  Packet.Code{Basic.formulas(Bool,Syntax.Edge,Unit,Syntax.Symbol),Basic.symbols(Bool,Syntax.Edge,Unit,Syntax.Symbol),Basic.maps(Bool,Syntax.Edge,Unit,Syntax.Symbol),Basic.classes(Bool,Syntax.Edge,Unit,Syntax.Symbol),
    Edge.Edge{Duplicate,Vertex.Box<Syntax.Edge>,span(),Fn.Code{source}},
    Canonical.function(Ambient(),Basic.maps(Bool,Syntax.Edge,Unit,Syntax.Symbol),Basic.classes(Bool,Syntax.Edge,Unit,Syntax.Symbol),Functions.boxed(Syntax.Edge,Bool,Functions.target(Bool,Syntax.Edge,Syntax.shape()))),
    Edge.Edge{Dependent.Head<Unit,f => Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_decode(f)))>,Dependent.Head<Unit,f => Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_decode(f)))>,Arguments.span(Unit,Syntax.Edge,f => Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_decode(f))),Syntax.positive_evaluate),Fn.identity(Dependent.Head<Unit,f => Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_decode(f)))>)},
    Canonical.function(Ambient(),Basic.formulas(Bool,Syntax.Edge,Unit,Syntax.Symbol),Basic.symbols(Bool,Syntax.Edge,Unit,Syntax.Symbol),Functions.boxed(Unit,Syntax.Symbol,Functions.predicate(Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_decode)))}

def respect(+x: Duplicate,+y: Duplicate,+same: {source(x) == source(y) : Vertex.Box<Syntax.Edge>}) -> Ends.Ends<Vertex.Box<Syntax.Edge>,Vertex.Box<Bool>,Duplicate,Duplicate,span(),span(),x,y>:
  Ends.Ends{same,Equal.cong(Vertex.Box<Syntax.Edge>,Vertex.Box<Bool>,e => Vertex.Box{Syntax.edge_source(Vertex.unbox(Syntax.Edge,e))},source(x),source(y),same)}

def duplicate_valid() -> Arrow.Valid(Ambient(),Packet.edge(Ambient(),packet(),Shape.ASo{})):
  Arrow.admit(Ambient(),Basic.maps(Bool,Syntax.Edge,Unit,Syntax.Symbol),Basic.classes(Bool,Syntax.Edge,Unit,Syntax.Symbol),Duplicate,Vertex.Box<Syntax.Edge>,span(),Fn.Code{source},Basic.maps_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol),Basic.classes_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol),
    ((x => (source(x),{==}),x => (target(x),{==})),(x => (source(x),{==}),x => y => same => respect(x,y,same))))

def edge_valid(+e: Shape.ArityEdge) -> Arrow.Valid(Ambient(),Packet.edge(Ambient(),packet(),e)):
  match e:
    case Shape.ASo{}: duplicate_valid()
    case Shape.ATa{}: Structural.edge_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.endpoint_live(),Resources.repeated_formulas(),Resources.repeated_arguments(),e)
    case Shape.AArgs{}: Structural.edge_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.endpoint_live(),Resources.repeated_formulas(),Resources.repeated_arguments(),e)
    case Shape.APred{}: Structural.edge_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.endpoint_live(),Resources.repeated_formulas(),Resources.repeated_arguments(),e)

def vertex_valid(+n: Shape.ArityNode) -> Vertex.Valid(Ambient(),Packet.vertex(Ambient(),packet(),n)):
  match n:
    case Shape.AFormula{}: Structural.vertex_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,n)
    case Shape.ASignature{}: Structural.vertex_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,n)
    case Shape.AMap{}: Structural.vertex_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,n)
    case Shape.AClass{}: Structural.vertex_valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,n)

# [proof->req~setmap-semantic-graph~1]
def admitted() -> Packet.Admitted(Ambient(),packet()):
  (vertex_valid,edge_valid)

# The duplicate so links satisfy the original endpoint law, including their
# exact original map identity; no single-valuedness premise is introduced.
def sources() -> Arity.Sources(Ambient(),Syntax.Symbol,Bool,Syntax.Edge,Syntax.shape(),ArityContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),packet()):
  e => l => same => Equal.cong(Syntax.Edge,Ambient(),x => Tags.Vertex{Syntax.edge_source(x)},original(Vertex.unbox(Duplicate,l)),e,
    Tags.arrow_injective(Bool,Syntax.Edge,Unit,Syntax.Symbol,original(Vertex.unbox(Duplicate,l)),e,same))

def representative(k: Vertex.Box<Syntax.Edge>) -> Duplicate:
  Duplicate{Vertex.unbox(Syntax.Edge,k),False{}}

# These witnesses give equality of the original key images and endpoints;
# they do not merely provide an arbitrary renaming isomorphism.
# [proof->req~span-representation~1]
def key_image_covered(+k: Vertex.Box<Syntax.Edge>) -> {source(representative(k)) == k : Vertex.Box<Syntax.Edge>}:
  match k:
    case Vertex.Box{edge}: {==}

# [proof->req~span-representation~1]
def key_image_preserved(+x: Duplicate) -> {source(x) == Vertex.Box{original(x)} : Vertex.Box<Syntax.Edge>}:
  {==}

# [proof->req~span-representation~1]
def target_by_original_key(+x: Duplicate) -> {target(x) == Vertex.Box{Syntax.edge_source(Vertex.unbox(Syntax.Edge,source(x)))} : Vertex.Box<Bool>}:
  {==}

# [proof->req~span-representation~1]
def distinct_supports(+e: Syntax.Edge,same: {Duplicate{e,False{}} == Duplicate{e,True{}} : Duplicate}) -> Empty:
  Logic.false_true(Equal.cong(Duplicate,Bool,copy,Duplicate{e,False{}},Duplicate{e,True{}},same))

# [proof->req~span-representation~1]
def same_original_key(+e: Syntax.Edge) -> {source(Duplicate{e,False{}}) == source(Duplicate{e,True{}}) : Vertex.Box<Syntax.Edge>}:
  {==}

def formula() -> Packet.Formulas(Ambient(),packet()):
  Vertex.Box{Unit{}}

# The missing branch cannot account for this semantically canonical binding:
# its formula extent really is inhabited by the retained repeated declaration.
# [proof->req~formalcd-metamodel-disciplines~1]
def missing_rejected(proof: Arity.Meaning<Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),ArityContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),packet(),FiberDescriptor.missing(Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,packet())>) -> Empty:
  FiberDescriptor.missing_rejected(Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),ArityContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),packet(),formula(),
    Arity.formula(Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),ArityContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),packet(),FiberDescriptor.missing(Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,packet()),formula(),proof))

# The unchanged selected full formula and occurrence index are valid on the
# duplicated-support presentation, because those fields retain the same data.
def descriptor() -> FiberDescriptor.Code<Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,packet()>:
  FiberDescriptor.Code{Descriptor.candidate(Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_decode),f => l => Some{Fiber.index(Unit,Syntax.Edge,x => Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_decode(x))),Syntax.positive_evaluate,f,l)}}

def formula_transferred(+f: Vertex.Box<Unit>,proof: FiberDescriptor.ValidAt<Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),ArityContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),Syntax.positive_packet(),Descriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate),f>) -> FiberDescriptor.ValidAt<Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),ArityContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),packet(),descriptor(),f>:
  match proof:
    case FiberDescriptor.ValidAt{candidate,selected,admitted,forward,backward,injective,coherent,pred_nonempty,pred_values}:
      FiberDescriptor.ValidAt{candidate,selected,admitted,forward,backward,injective,coherent,pred_nonempty,pred_values}

# [proof->req~formalcd-metamodel-disciplines~1]
def with_supports(proof: Arity.Meaning<Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),ArityContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),Syntax.positive_packet(),Descriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)>) -> Arity.Meaning<Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),ArityContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),packet(),descriptor()>:
  match proof:
    case Arity.Meaning{old_admitted,classes,maps,symbols,old_sources,targets,formulas}:
      Arity.Meaning{admitted(),classes,maps,symbols,sources(),targets,f => formula_transferred(f,formulas(f))}

# [proof->req~formalcd-metamodel-disciplines~1]
def discipline() -> Arity.Meaning<Ambient(),Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),ArityContext.code(Bool,Syntax.Edge,Unit,Syntax.Symbol),packet(),descriptor()>:
  with_supports(Construct.discipline(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,Resources.repeated_arities()))

# Raw support duplication retains a single represented link for each source.
# [proof->req~predicate-unary-maps~1]
def single() -> Unary.SingleValued(Vertex.Box<Syntax.Edge>,Vertex.Box<Bool>,Duplicate,Vertex.Box<Syntax.Edge>,span(),Fn.Code{source}):
  x => y => same => same
