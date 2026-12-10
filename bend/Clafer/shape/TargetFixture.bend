import Base
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Builtins.bend as Builtins

# Arbitrary natural IDs retain infinitely many target arrows and isolated
# vertices. This is a valid FormalCD; no semantic-model premise is asserted.
# [impl->req~clafer-individual-shapes~1]
type Edge is Data:
  OrdinaryEdge{+id: Nat}
  BagEdge{+id: Nat}
  InclusionEdge{+id: Nat}

def shape() -> Graph.Shape<Nat,Edge>:
  Graph.Shape{Fn.Code{x => 0n},Fn.Code{x => 0n}}

def endpoints() -> Graph.ShapeValid(Nat,Edge,shape()):
  (x => (0n,{==}),x => (0n,{==}))

def object_name() -> Name.Name:
  Name.Name{"object",{==}}

def arrow_name(edge: Edge) -> Name.Name:
  match edge:
    case OrdinaryEdge{id}: Name.Name{"map",{==}}
    case BagEdge{id}: Name.Name{"map",{==}}
    case InclusionEdge{id}: Name.inclusion()

def bag_kind(flag: Bool) -> Metadata.Mode:
  match flag:
    case False{}: Metadata.Ordinary{}
    case True{}: Metadata.Bag{}

def mode(+flag: Bool,edge: Edge) -> Metadata.Mode:
  match edge:
    case OrdinaryEdge{id}: Metadata.Ordinary{}
    case BagEdge{id}: bag_kind(flag)
    case InclusionEdge{id}: Metadata.Inclusion{}

def mode_number(mode: Metadata.Mode) -> Nat:
  match mode:
    case Metadata.Ordinary{}: 0n
    case Metadata.Inclusion{}: 1n
    case Metadata.Bag{}: 2n

def is_inclusion(mode: Metadata.Mode) -> Bool:
  match mode:
    case Metadata.Ordinary{}: False{}
    case Metadata.Inclusion{}: True{}
    case Metadata.Bag{}: False{}

def metadata(+flag: Bool) -> Metadata.Code<Nat,Edge,Empty>:
  Metadata.Code{Fn.Code{x => object_name()},Fn.Code{arrow_name},Fn.Code{x => Metadata.NoPredefined{}},Fn.Code{mode(flag)}}

def live(+flag: Bool) -> Metadata.Live(Nat,Edge,Empty,metadata(flag)):
  ((x => (object_name(),{==}),x => (arrow_name(x),{==})),
    (x => (Metadata.NoPredefined{},{==}),x => (mode(flag,x),{==})))

def registry() -> Metadata.Registry<Empty>:
  Metadata.Registry{Fn.Code{x => Index.absurd(Name.Name,x)},Fn.Code{x => Index.absurd(Metadata.PredefinedKind,x)}}

def naming_edge(+flag: Bool,+edge: Edge,equal: Metadata.ModeAt(Nat,Edge,Empty,metadata(flag),edge,Metadata.Inclusion{})) ->
    Metadata.InclusionNameAt(Nat,Edge,Empty,metadata(flag),edge):
  match flag edge:
    case False{} InclusionEdge{id}: {==}
    case True{} InclusionEdge{id}: {==}
    case False{} OrdinaryEdge{id}:
      Index.absurd(Metadata.InclusionNameAt(Nat,Edge,Empty,metadata(False{}),OrdinaryEdge{id}),
        Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},equal)))
    case True{} OrdinaryEdge{id}:
      Index.absurd(Metadata.InclusionNameAt(Nat,Edge,Empty,metadata(True{}),OrdinaryEdge{id}),
        Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},equal)))
    case False{} BagEdge{id}:
      Index.absurd(Metadata.InclusionNameAt(Nat,Edge,Empty,metadata(False{}),BagEdge{id}),
        Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},equal)))
    case True{} BagEdge{id}:
      Index.absurd(Metadata.InclusionNameAt(Nat,Edge,Empty,metadata(True{}),BagEdge{id}),
        Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Bag{},Metadata.Inclusion{},equal)))

def naming(+flag: Bool) -> Metadata.Naming<Nat,Edge,Empty,registry(),metadata(flag)>:
  Metadata.Naming{v => i => h => Index.absurd(Metadata.CanonicalAt(Nat,Edge,Empty,registry(),metadata(flag),v,i),i),
    v => h => i => equal => Index.absurd(Empty,i),
    v => w => i => hv => hw => Index.absurd({v == w : Nat},i),naming_edge(flag)}

# Every full typed binding is declared; declarations still retain Graph.Valid.
def declares(p: Builtin.Symbol,b: Graph.Code<Arity.vertices(p),Arity.edges(p),Nat,Edge>) -> Type:
  Unit

def extensional() -> Diagram.Extensional(Builtin.Symbol,Arity.vertices,Arity.edges,Nat,Edge,declares):
  p => b => c => same => proof => proof

def defaults(+flag: Bool) -> Raw.Defaults<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Edge,Empty,Builtins.code(),shape(),declares,metadata(flag)>:
  Raw.Defaults{
    edge => mode => (Arrow.inclusion_valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Edge,Builtins.code(),shape(),edge,Builtins.at(Builtin.Inclusion{}),endpoints()),Unit{}),
    edge => mode => (Arrow.set_valued_valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Edge,Builtins.code(),shape(),edge,Builtins.at(Builtin.SetValued{}),endpoints()),Unit{})}

# [impl->req~clafer-individual-shapes~1]
def raw(+flag: Bool) -> Raw.Raw<Builtin.Symbol,Arity.vertices,Arity.edges,Nat,Edge,Empty>:
  Raw.Raw{Diagram.Object{shape(),endpoints(),declares,extensional()},metadata(flag)}

# Both metadata choices retain complete FormalCD validity and the same bank.
# [proof->req~clafer-individual-shapes~1]
def diagram(+flag: Bool) -> Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Edge,Empty,registry(),Builtins.code()>:
  Supported.Supported{Builtins.valid(),Raw.CD{raw(flag),(naming(flag),defaults(flag))}}

def observed_mode(+flag: Bool,+edge: Edge) -> Metadata.Mode:
  Fn.observe(Edge,Metadata.Mode,Metadata.modes(Nat,Edge,Empty,metadata(flag)),edge,x => (mode(flag,x),{==}))

# [proof->req~clafer-individual-shapes~1]
def mode_observed(+flag: Bool,+edge: Edge) -> {observed_mode(flag,edge) == mode(flag,edge) : Metadata.Mode}:
  {==}

def zero(value: Nat) -> Bool:
  match value:
    case 0n: True{}
    case 1n+n: False{}

# An unbounded family of genuine isolated target vertices is retained.
# [proof->req~clafer-individual-shapes~1]
def isolated_source(+n: Nat,+edge: Edge,same: Fn.At(Edge,Nat,Arrow.source(Nat,Edge,shape()),edge,1n+n)) -> Empty:
  Logic.false_true(Equal.cong(Nat,Bool,zero,1n+n,0n,same))

# [proof->req~clafer-individual-shapes~1]
def isolated_target(+n: Nat,+edge: Edge,same: Fn.At(Edge,Nat,Arrow.target(Nat,Edge,shape()),edge,1n+n)) -> Empty:
  Logic.false_true(Equal.cong(Nat,Bool,zero,1n+n,0n,same))
