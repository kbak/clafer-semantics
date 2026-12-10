import Base
import ./Fixture.bend as Fixture
import ./Candidate.bend as Candidate
import ./Representation.bend as Representation
import ../reconstruction/Canonical.bend as Canonical
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_reflection/KeyFixture.bend as Prior
import ../disciplines/ArityPacket.bend as Packet
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../structure/Raw.bend as Raw
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ../reification/Tags.bend as Tags
import ../canonical_model/FixtureSource.bend as Source
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex

def raw_metadata(raw:Raw.Raw<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Empty>) -> Metadata.Code<Bool,Syntax.Edge,Empty>:
  match raw:
    case Raw.Raw{object,metadata}: metadata

def metadata() -> Metadata.Code<Bool,Syntax.Edge,Empty>:
  raw_metadata(Fixture.candidate_raw())

def classes_live() -> Fn.Realizes(Bool,Name.Name,Metadata.class_names(Bool,Syntax.Edge,Empty,metadata())):
  v => (Name.Name{"class",{==}},{==})

def maps_live() -> Fn.Realizes(Syntax.Edge,Name.Name,Metadata.map_names(Bool,Syntax.Edge,Empty,metadata())):
  e => (Name.Name{"map",{==}},{==})

def modes_live() -> Fn.Realizes(Syntax.Edge,Metadata.Mode,Metadata.modes(Bool,Syntax.Edge,Empty,metadata())):
  e => (Metadata.Bag{},{==})

def class_name(+v:Bool) -> Name.Name:
  Fn.observe(Bool,Name.Name,Metadata.class_names(Bool,Syntax.Edge,Empty,metadata()),v,classes_live())

def map_name(+e:Syntax.Edge) -> Name.Name:
  Fn.observe(Syntax.Edge,Name.Name,Metadata.map_names(Bool,Syntax.Edge,Empty,metadata()),e,maps_live())

def mode(+e:Syntax.Edge) -> Metadata.Mode:
  Fn.observe(Syntax.Edge,Metadata.Mode,Metadata.modes(Bool,Syntax.Edge,Empty,metadata()),e,modes_live())

def selected() -> Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>:
  Fn.observe(Vertex.Box<Unit>,Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>,Descriptor.candidates(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_packet(),Representation.descriptor(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.candidate_code())),Vertex.Box{Unit{}},Candidate.selected_at(Candidate.canonical()))

def collision_slot(+f:Vertex.Box<Bool>) -> Fn.RealizationAt(Vertex.Box<Bool>,Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>,Descriptor.candidates(Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.collision_packet(),Representation.descriptor(Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.collision_code())),f):
  match f:
    case Vertex.Box{b}: (Some{Syntax.collision_decode(b)},{==})

def collision_choice(+f:Bool) -> Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>:
  Fn.observe(Vertex.Box<Bool>,Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>,Descriptor.candidates(Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.collision_packet(),Representation.descriptor(Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.collision_code())),Vertex.Box{f},collision_slot)

# Retain both full binding actions and the actual selected local candidate.
type Chosen<-f:Bool> is Type:
  Chosen{+code:Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,
    +selected:{collision_choice(f) == Some{code} : Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>},
    +node:Syntax.vertices(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,code)),
    valid:Formula.Valid(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),code)}

# The literal selected-value field used by the executable projection equals
# the candidate of the actual retained local descriptor.
# [proof->req~formalcd-formula-identity~1]
def local_candidate(+f:Bool) -> Descriptor.Selected(Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.collision_packet(),Representation.descriptor(Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Fixture.collision_code()),Vertex.Box{f},Syntax.collision_decode(f)):
  Canonical.candidate_roundtrip(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,f)

# [proof->req~formalcd-formula-identity~1]
def chosen(+f:Bool) -> Chosen<f>:
  Chosen{Syntax.collision_decode(f),Canonical.candidate_roundtrip(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,f),Syntax.Isolated{},Syntax.full_valid(f)}

def vertex(+c:Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,+node:Syntax.vertices(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,c)),valid:Formula.Valid(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),c)) -> Bool:
  match c:
    case Formula.Formula{symbol,binding}:
      match binding:
        case Graph.Code{vertices,edges}:
          match valid:
            case (vs,es): Fn.observe(Syntax.vertices(symbol),Bool,vertices,node,vs)

def isolated_at(+f:Bool,chosen:Chosen<f>) -> Bool:
  match chosen:
    case Chosen{code,selected,node,valid}: vertex(code,node,valid)

def isolated(+f:Bool) -> Bool:
  isolated_at(f,chosen(f))

# [proof->req~formalcd-formula-identity~1]
def isolated_exact(+f:Bool) -> {isolated(f) == f : Bool}:
  {==}

# [proof->req~formalcd-realization-boundaries~1]
def duplicate_class_names() -> {String.eq(Name.text(class_name(False{})),Name.text(class_name(True{}))) == True{} : Bool}:
  {==}

# [proof->req~formalcd-realization-boundaries~1]
def duplicate_map_names() -> {String.eq(Name.text(map_name(Syntax.Edge{False{},False{},False{}})),Name.text(map_name(Syntax.Edge{False{},False{},True{}}))) == True{} : Bool}:
  {==}

# [proof->req~formalcd-realization-boundaries~1]
def retained_mode(+e:Syntax.Edge) -> {mode(e) == Metadata.Bag{} : Metadata.Mode}:
  {==}
