import Base
import ./Fixture.bend as Fixture
import ./TargetFixture.bend as Target
import ./Recipe.bend as Recipe
import ./Slots.bend as Slots
import ./Roles.bend as Roles
import ./Shared.bend as Shared
import ./Realization.bend as Realization
import ./Inclusions.bend as Inclusions
import ../syntax/Data.bend as Syntax
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Builtins.bend as Builtins

def role_number(role: Roles.MapRole) -> Nat:
  match role:
    case Roles.HeadArrow{}: 0n
    case Roles.ParentArrow{}: 1n
    case Roles.DereferenceArrow{}: 2n
    case Roles.TargetArrow{}: 3n

def chosen(mode: Metadata.Mode,id: Nat) -> Target.Edge:
  match mode:
    case Metadata.Ordinary{}: Target.OrdinaryEdge{id}
    case Metadata.Bag{}: Target.BagEdge{id}
    case Metadata.Inclusion{}: Target.InclusionEdge{id}

def chosen_mode(+mode: Metadata.Mode,+id: Nat) -> {Target.mode(True{},chosen(mode,id)) == mode : Metadata.Mode}:
  match mode:
    case Metadata.Ordinary{}: {==}
    case Metadata.Bag{}: {==}
    case Metadata.Inclusion{}: {==}

def edge(+recipe: Recipe.Code,+role: Recipe.Maps(recipe)) -> Target.Edge:
  chosen(Realization.expected(recipe,role),role_number(Roles.map_role(Slots.Enabled(Recipe.parent(recipe)),Slots.Enabled(Roles.reference(Recipe.kind(recipe))),role)))

def binding(+recipe: Recipe.Code) -> Graph.Code<Recipe.Classes(recipe),Recipe.Maps(recipe),Nat,Target.Edge>:
  Graph.Code{Fn.Code{x => 0n},Fn.Code{x => edge(recipe,x)}}

# Every role, including isolated class roles, receives an actual image.
# [proof->req~clafer-individual-shapes~1]
def graph_valid(+recipe: Recipe.Code) -> Graph.Valid(Recipe.Classes(recipe),Recipe.Maps(recipe),Nat,Target.Edge,Recipe.graph(recipe),Target.shape(),binding(recipe)):
  (x => (0n,{==}),x => (edge(recipe,x),({==},({==},{==}))))

# [proof->req~clafer-individual-shapes~1]
def modes(+recipe: Recipe.Code) -> Realization.Modes(Nat,Target.Edge,Empty,recipe,Target.metadata(True{}),binding(recipe)):
  role => chosen_mode(Realization.expected(recipe,role),role_number(Roles.map_role(Slots.Enabled(Recipe.parent(recipe)),Slots.Enabled(Roles.reference(Recipe.kind(recipe))),role)))

# This supplies real graph incidence and mode preservation for every recipe.
# [proof->req~clafer-individual-shapes~1]
def valid(+recipe: Recipe.Code) -> Realization.Valid(Nat,Target.Edge,Empty,recipe,Target.shape(),Target.metadata(True{}),binding(recipe)):
  (graph_valid(recipe),modes(recipe))

# [proof->req~clafer-individual-shapes~1]
def realization(+recipe: Recipe.Code) -> Realization.ForSupported(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Target.Edge,Empty,Target.registry(),Builtins.code(),recipe,Target.diagram(True{})):
  Realization.Realization{binding(recipe),valid(recipe)}

def is_bag(mode: Metadata.Mode) -> Bool:
  match mode:
    case Metadata.Ordinary{}: False{}
    case Metadata.Inclusion{}: False{}
    case Metadata.Bag{}: True{}

def ordinary_not_bag(same: {Metadata.Ordinary{} == Metadata.Bag{} : Metadata.Mode}) -> Empty:
  Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_bag,Metadata.Ordinary{},Metadata.Bag{},same))


# The mutated target remains a valid CD, but the actual bag-target edge fails
# the fixed realization law. This is about the unchanged full binding.
# [proof->req~clafer-individual-shapes~1]
def wrong_mode_rejected(proof: Realization.Valid(Nat,Target.Edge,Empty,Fixture.bag(True{}),Target.shape(),Target.metadata(False{}),binding(Fixture.bag(True{})))) -> Empty:
  ordinary_not_bag(Realization.modes(Nat,Target.Edge,Empty,Fixture.bag(True{}),Target.shape(),Target.metadata(False{}),binding(Fixture.bag(True{})),proof)(Slots.TargetMap{Unit{},Unit{}}))

def shared_number(role: Shared.Class(Fixture.set(True{}),Fixture.set(False{}))) -> Nat:
  match role:
    case Slots.HeadClass{}: 0n
    case Slots.SourceClass{impossible}: Index.absurd(Nat,impossible)
    case Slots.TargetClass{present}: 2n

def inclusion_maps() -> Fn.Code<Shared.Class(Fixture.set(True{}),Fixture.set(False{})),Target.Edge>:
  Fn.Code{r => Target.InclusionEdge{shared_number(r)}}

def inclusion_valid() -> Inclusions.Valid(Nat,Target.Edge,Empty,Fixture.set(True{}),Fixture.set(False{}),Target.shape(),Target.metadata(True{}),binding(Fixture.set(True{})),binding(Fixture.set(False{})),inclusion_maps()):
  r => (Target.InclusionEdge{shared_number(r)},({==},(({==},{==}),{==})))

# [proof->req~clafer-individual-shapes~1]
def inclusions() -> Inclusions.ForSupported(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Target.Edge,Empty,Target.registry(),Builtins.code(),Fixture.set(True{}),Fixture.set(False{}),Target.diagram(True{}),realization(Fixture.set(True{})),realization(Fixture.set(False{}))):
  Inclusions.Inclusions{inclusion_maps(),inclusion_valid()}

# The returned membership is derived from the existing target CD's default.
# [proof->req~clafer-individual-shapes~1]
def included(+role: Shared.Class(Fixture.set(True{}),Fixture.set(False{}))) ->
    &edge: Target.Edge -> (Fn.At(Shared.Class(Fixture.set(True{}),Fixture.set(False{})),Target.Edge,inclusion_maps(),role,edge) &
      Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Target.Edge,Target.shape(),Target.declares,Builtin.Inclusion{},Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Nat,Target.Edge,Builtins.code(),Target.shape(),edge))):
  Inclusions.declared_supported(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Target.Edge,Empty,Target.registry(),Builtins.code(),Fixture.set(True{}),Fixture.set(False{}),Target.diagram(True{}),realization(Fixture.set(True{})),realization(Fixture.set(False{})),inclusions(),role)

# [proof->req~clafer-individual-shapes~1]
def no_super() -> Inclusions.OptionalRealized(Nat,Target.Edge,Empty,Fixture.basic(False{}),Target.shape(),Target.metadata(True{}),realization(Fixture.basic(False{})),None{}):
  Inclusions.no_super_realized(Nat,Target.Edge,Empty,Fixture.basic(False{}),Target.shape(),Target.metadata(True{}),realization(Fixture.basic(False{})))

# [proof->req~clafer-individual-shapes~1]
def has_super() -> Inclusions.OptionalRealized(Nat,Target.Edge,Empty,Fixture.set(True{}),Target.shape(),Target.metadata(True{}),realization(Fixture.set(True{})),Some{Fixture.set(False{})}):
  Inclusions.with_super(Nat,Target.Edge,Empty,Fixture.set(True{}),Fixture.set(False{}),Target.shape(),Target.metadata(True{}),realization(Fixture.set(True{})),realization(Fixture.set(False{})),inclusions())
