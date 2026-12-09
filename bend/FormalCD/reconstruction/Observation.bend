import Base
import ./Candidate.bend as Candidate
import ./Representation.bend as Representation
import ./Decode.bend as Decode
import ./Canonical.bend as Canonical
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_arities/Packet.bend as Packet
import ../canonical_arities/Descriptor.bend as Descriptor
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_names/Context.bend as NameContext
import ../canonical_reflection/KeyFixture.bend as Prior
import ../disciplines/ArityPacket.bend as ArityPacket
import ../disciplines/FiberDescriptor.bend as FiberDescriptor
import ../disciplines/FiberContext.bend as Context
import ../reification/Tags.bend as Tags
import ../vocabulary/Formula.bend as Formula
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex

# Metadata projection does not inspect the selector. This deliberately absent
# selector is used only to compute that projection; no alignment is claimed.
def absent(-F: Data,p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,F,Syntax.Symbol>>) -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,F,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>:
  FiberDescriptor.Code{f => None{},f => l => None{}}

def context(-F: Data,-describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,F,Syntax.Symbol>> -> FiberDescriptor.Code<Tags.Object<Bool,Syntax.Edge,F,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>) -> Context.Code<Tags.Object<Bool,Syntax.Edge,F,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>:
  Context.Code{NameContext.code(Bool,Syntax.Edge,F,Syntax.Symbol,Empty,Source.metadata()),ArityContext.code(Bool,Syntax.Edge,F,Syntax.Symbol),describe}

def metadata() -> Metadata.Code<Bool,Syntax.Edge,Empty>:
  Decode.metadata(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,context(Unit,absent(Unit)),Candidate.modes())

def classes_live() -> Fn.Realizes(Bool,Name.Name,Metadata.class_names(Bool,Syntax.Edge,Empty,metadata())):
  v => (Name.Name{"class",{==}},{==})

def maps_live() -> Fn.Realizes(Syntax.Edge,Name.Name,Metadata.map_names(Bool,Syntax.Edge,Empty,metadata())):
  e => (Name.Name{"map",{==}},{==})

def modes_live() -> Fn.Realizes(Syntax.Edge,Metadata.Mode,Metadata.modes(Bool,Syntax.Edge,Empty,metadata())):
  Candidate.live()

def class_name(+v: Bool) -> Name.Name:
  Fn.observe(Bool,Name.Name,Metadata.class_names(Bool,Syntax.Edge,Empty,metadata()),v,classes_live())

def map_name(+e: Syntax.Edge) -> Name.Name:
  Fn.observe(Syntax.Edge,Name.Name,Metadata.map_names(Bool,Syntax.Edge,Empty,metadata()),e,maps_live())

def mode(+e: Syntax.Edge) -> Metadata.Mode:
  Fn.observe(Syntax.Edge,Metadata.Mode,Metadata.modes(Bool,Syntax.Edge,Empty,metadata()),e,modes_live())

# A live chosen full formula carries equality to the descriptor's actual
# candidate and validity of both its vertex and arrow actions.
type Chosen<-f: Bool> is Type:
  Chosen{+code: Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,
    +selected: {Some{Syntax.collision_decode(f)} == Some{code} : Maybe<&2,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>>},
    +node: Syntax.vertices(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,code)),
    valid: Formula.Valid(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),code)}

# [proof->req~formalcd-formula-identity~1]
def chosen(+f: Bool) -> Chosen<f>:
  Chosen{Syntax.collision_decode(f),Canonical.candidate_roundtrip(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,f),Syntax.Isolated{},Syntax.full_valid(f)}

def vertex(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-V: Data,-E: Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,+shape: Graph.Shape<V,E>,+c: Formula.Code<S,A,R,V,E>,
    +node: A(Formula.symbol(S,A,R,V,E,c)),valid: Formula.Valid(S,A,R,arity,V,E,shape,c)) -> V:
  match c:
    case Formula.Formula{p,b}:
      match b:
        case Graph.Code{v,e}:
          match valid:
            case (vs,es): Fn.observe(A(p),V,v,node,vs)

def chosen_isolated_at(+f: Bool,chosen: Chosen<f>) -> Bool:
  match chosen:
    case Chosen{c,selected,node,valid}: vertex(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),c,node,valid)

def chosen_isolated(+f: Bool) -> Bool:
  chosen_isolated_at(f,chosen(f))

# [proof->req~formalcd-formula-identity~1]
def isolated_exact(+f: Bool) -> {chosen_isolated(f) == f : Bool}:
  {==}

# [proof->req~span-family-correspondence~1]
def occurrence_count_exact() -> {Prior.occurrence_count() == 2n : Nat}:
  {==}

# [proof->req~formalcd-structure~1]
def duplicate_class_names() -> {String.eq(Name.text(class_name(False{})),Name.text(class_name(True{}))) == True{} : Bool}:
  {==}

# Distinct parallel map identities retain the same original name.
# [proof->req~formalcd-structure~1]
def duplicate_map_names() -> {String.eq(Name.text(map_name(Syntax.Edge{False{},False{},False{}})),Name.text(map_name(Syntax.Edge{False{},False{},True{}}))) == True{} : Bool}:
  {==}

# This statement follows whichever retained mode is actually decoded. The fixed
# whole-raw roundtrip law separately requires agreement with the original mode.
# [proof->req~formalcd-structure~1]
def actual_mode(+e: Syntax.Edge) -> {mode(e) == Candidate.retained() : Metadata.Mode}:
  {==}
