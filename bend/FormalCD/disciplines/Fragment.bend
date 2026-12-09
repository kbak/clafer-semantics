import Base
import ./Context.bend as Context
import ./NameContext.bend as Names
import ./ArityFixture.bend as Fixture
import ./ArityPacket.bend as Packet
import ./ArityMeaning.bend as ArityMeaning
import ./Interpretation.bend as Interpretation
import ./FragmentBuiltins.bend as Builtins
import ./FormulaSatisfaction.bend as Satisfaction
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as Equality
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Registry
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Vocabulary
import ../vocabulary/Extension.bend as Extension
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient

# Closed fragment: ad, the unchanged literal key(args,pred), and total args on
# the full arity shape. All extents and link carriers are inhabited. This does
# not assert the rest of Figure 21c or semantic self-instantiation.
def empty_value(-T: Data, impossible: Empty) -> T:
  match impossible:

def registry() -> Registry.Registry<Empty>:
  Registry.Registry{Fn.Code{empty_value(Name.Name)},Fn.Code{empty_value(Registry.PredefinedKind)}}

def user_name() -> Name.Name:
  Name.Name{"User",{==}}

def names() -> Names.Code<String,Empty>:
  Names.Code{Fn.Code{Name.text},Fn.Code{x => user_name()},Fn.Code{x => Registry.NoPredefined{}}}

def names_valid() -> Names.Valid<String,Empty,names()>:
  Names.Valid{n => (Name.text(n),{==}),x => (user_name(),{==}),x => (Registry.NoPredefined{},{==}),a => b => same => same,a => b => same => same}

def context() -> Context.Code<String,Empty,Unit,Fixture.vertices,Fixture.edges(Unit),Unit,Unit>:
  Context.Code{names(),Fixture.context(),p => Fixture.constant_descriptor(p)}

# [proof->req~formalcd-metamodel-examples~1]
def context_valid() -> Context.Valid(String,Empty,Unit,Fixture.vertices,Fixture.edges(Unit),Unit,Unit,context()):
  (names_valid(),(Fixture.context_valid(),p => (Fixture.constant_descriptor(p),{==})))

def model_code() -> Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>>:
  Packet.binding(String,Fixture.packet(Unit))

# [proof->req~formalcd-metamodel-examples~1]
def admitted() -> Ambient.Valid(String,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),model_code()):
  Packet.admitted_binding(String,Fixture.packet(Unit),Fixture.admitted(Unit))

# [proof->req~formalcd-metamodel-examples~1]
def meaning() -> ArityMeaning.Meaning(String,Empty,Unit,Fixture.vertices,Fixture.edges(Unit),Unit,Unit,Fixture.arity(Unit),Fixture.graph(Unit),context(),model_code()):
  ArityMeaning.introduce(String,Empty,Unit,Fixture.vertices,Fixture.edges(Unit),Unit,Unit,Fixture.arity(Unit),Fixture.graph(Unit),context(),
    Fixture.packet(Unit),Fixture.constant_descriptor(Fixture.packet(Unit)),{==},Fixture.context_valid(),Fixture.unit_meaning())

# Fixed optional descriptor realization is exposed as actual returned data.
def chosen() -> Context.At(String,Empty,Unit,Fixture.vertices,Fixture.edges(Unit),Unit,Unit,context(),Fixture.packet(Unit)):
  Context.describe(String,Empty,Unit,Fixture.vertices,Fixture.edges(Unit),Unit,Unit,context(),Fixture.packet(Unit),context_valid())

def semantics(p: Vocabulary.Symbol(), binding: Graph.Code<Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices,p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges,p),Vertex.Code<String>,Arrow.Code<String>>) -> Type:
  Interpretation.meaning(String,Empty,Unit,Fixture.vertices,Fixture.edges(Unit),Unit,Unit,Fixture.arity(Unit),Fixture.graph(Unit),registry(),context(),p,binding)

def at_identity() -> Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,semantics,Inr{Vocabulary.Ad{}},Graph.identity(Shape.ArityNode,Shape.ArityEdge),model_code()):
  ArityMeaning.transport(String,Empty,Unit,Fixture.vertices,Fixture.edges(Unit),Unit,Unit,Fixture.arity(Unit),Fixture.graph(Unit),context(),model_code(),
    Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,Graph.identity(Shape.ArityNode,Shape.ArityEdge),model_code()),
    Graph.sym(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,
      Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,Graph.identity(Shape.ArityNode,Shape.ArityEdge),model_code()),model_code(),
      Graph.identity_left(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,model_code())),meaning())

type Declaration is Data:
  Ad{}
  LiteralKey{}
  ArgsTotal{}

def declaration(d: Declaration) -> Formula.Code<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge>:
  match d:
    case Ad{}: Formula.Formula{Inr{Vocabulary.Ad{}},Graph.identity(Shape.ArityNode,Shape.ArityEdge)}
    case LiteralKey{}: Formula.Formula{Inl{Builtin.KeyFamily{2n}},Builtins.key_binding()}
    case ArgsTotal{}: Formula.Formula{Inl{Builtin.Total{}},Builtins.total_binding()}

# Membership compares the whole symbol/vertex/edge binding.
def declarations(p: Vocabulary.Symbol(), binding: Graph.Code<Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices)(p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges)(p),Shape.ArityNode,Shape.ArityEdge>) -> Type:
  &d: Declaration -> Formula.Same(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,declaration(d),Formula.Formula{p,binding})

def live(+d: Declaration) -> Satisfaction.Live(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,declaration(d)):
  match d:
    case Ad{}: (Fn.realize_identity(Shape.ArityNode),Fn.realize_identity(Shape.ArityEdge))
    case LiteralKey{}: Graph.realizes(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.ArityNode,Shape.ArityEdge,Arity.fan_out(2n),Shape.arity_shape(),Builtins.key_binding(),Builtins.key_binding_valid())
    case ArgsTotal{}: Graph.realizes(Arity.Unary,Unit,Shape.ArityNode,Shape.ArityEdge,Arity.unary(),Shape.arity_shape(),Builtins.total_binding(),Builtins.total_binding_valid())

# [proof->req~formalcd-metamodel-examples~1]
def satisfied(+d: Declaration) -> Satisfaction.At(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,semantics,model_code(),declaration(d)):
  match d:
    case Ad{}: at_identity()
    case LiteralKey{}: Builtins.key()
    case ArgsTotal{}: Builtins.total()

def respects(+p: Vocabulary.Symbol(), +b: Graph.Code<Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices)(p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges)(p),Vertex.Code<String>,Arrow.Code<String>>, +c: Graph.Code<Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices)(p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges)(p),Vertex.Code<String>,Arrow.Code<String>>,
  same: Graph.Same(Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices)(p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges)(p),Vertex.Code<String>,Arrow.Code<String>,b,c), proof: semantics(p,b)) -> semantics(p,c):
  match p:
    case Inl{builtin}: Concrete.respects(String)(builtin,b,c,same,proof)
    case Inr{extra}: Interpretation.extra_transport(String,Empty,Unit,Fixture.vertices,Fixture.edges(Unit),Unit,Unit,Fixture.arity(Unit),Fixture.graph(Unit),registry(),context(),extra,b,c,same,proof)

def member_satisfied(+p: Vocabulary.Symbol(), +binding: Graph.Code<Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices)(p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges)(p),Shape.ArityNode,Shape.ArityEdge>, +d: Declaration,
  same: Formula.Same(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,declaration(d),Formula.Formula{p,binding})) ->
  Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,semantics,p,binding,model_code()):
  Satisfaction.transport(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,semantics,p => b => c => same => proof => respects(p,b,c,same,proof),model_code(),
    declaration(d),Formula.Formula{p,binding},live(d),same,satisfied(d))

def holds_at(+p: Vocabulary.Symbol(), +binding: Graph.Code<Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices)(p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges)(p),Shape.ArityNode,Shape.ArityEdge>,
  entry: Diagram.Declared(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Extension.shape(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vocabulary.extra()),Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),declarations,p,binding)) ->
  Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,semantics,p,binding,model_code()):
  match entry:
    case (valid,(d,same)): member_satisfied(p,binding,d,same)

# [proof->req~formalcd-metamodel-examples~1]
def model() -> Model.Model<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Extension.shape(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vocabulary.extra()),Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,Shape.arity_shape(),Ambient.shape(String),declarations,semantics>:
  Model.Model{model_code(),Packet.binding_valid(String,Fixture.packet(Unit)),p => binding => entry => holds_at(p,binding,entry)}

# [proof->req~formalcd-metamodel-examples~1]
def declaration_valid(+d: Declaration) -> Formula.Valid(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Extension.shape(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vocabulary.extra()),Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),declaration(d)):
  match d:
    case Ad{}: Graph.valid_identity(Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape())
    case LiteralKey{}: Builtins.key_binding_valid()
    case ArgsTotal{}: Builtins.total_binding_valid()

def member(+d: Declaration) -> declarations(Formula.symbol(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,declaration(d)),Formula.binding(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,declaration(d))):
  match d:
    case Ad{}: (Ad{},Formula.refl(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,declaration(Ad{})))
    case LiteralKey{}: (LiteralKey{},Formula.refl(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,declaration(LiteralKey{})))
    case ArgsTotal{}: (ArgsTotal{},Formula.refl(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,declaration(ArgsTotal{})))

# [proof->req~formalcd-metamodel-examples~1]
def declared(+d: Declaration) -> Diagram.Declared(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Extension.shape(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vocabulary.extra()),Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),declarations,Formula.symbol(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,declaration(d)),Formula.binding(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,declaration(d))):
  (declaration_valid(d),member(d))

# [proof->req~formalcd-metamodel-examples~1]
def declarations_respects(+p: Vocabulary.Symbol(), +b: Graph.Code<Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices)(p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges)(p),Shape.ArityNode,Shape.ArityEdge>, +c: Graph.Code<Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices)(p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges)(p),Shape.ArityNode,Shape.ArityEdge>,
  same: Graph.Same(Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices)(p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges)(p),Shape.ArityNode,Shape.ArityEdge,b,c), member: declarations(p,b)) -> declarations(p,c):
  match member:
    case (d,original):
      +d: Declaration = d
      (d,Equality.trans(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,declaration(d),Formula.Formula{p,b},Formula.Formula{p,c},original,({==},same)))

# [proof->req~formalcd-metamodel-examples~1]
def object() -> Diagram.Object<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge>:
  Diagram.Object{Shape.arity_shape(),Shape.arity_valid(),declarations,p => b => c => same => member => declarations_respects(p,b,c,same,member)}
