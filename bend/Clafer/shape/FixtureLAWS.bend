import Base
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Fixture.bend as Fixture
import ./Inclusions.bend as Inclusions
import ./Presence.bend as Presence
import ./Realization.bend as Realization
import ./RealizationFixture.bend as RealizationFixture
import ./Recipe.bend as Recipe
import ./Roles.bend as Roles
import ./Shared.bend as Shared
import ./Slots.bend as Slots
import ./TargetFixture.bend as TargetFixture

law candidate_realization:
  (Realization.Valid(Nat,TargetFixture.Edge,Empty,Fixture.bag(True{}),TargetFixture.shape(),TargetFixture.metadata(Candidate.bag_mode()),RealizationFixture.binding(Fixture.bag(True{}))))

law targetfixture_diagram:
  for +flag: Bool
  (Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,TargetFixture.Edge,Empty,TargetFixture.registry(),Builtins.code()>)

law targetfixture_mode_observed:
  for +flag: Bool
  for +edge: TargetFixture.Edge
  ({TargetFixture.observed_mode(flag,edge) == TargetFixture.mode(flag,edge) : Metadata.Mode})

law targetfixture_isolated_source:
  for +n: Nat
  for +edge: TargetFixture.Edge
  for same: Fn.At(TargetFixture.Edge,Nat,Arrow.source(Nat,TargetFixture.Edge,TargetFixture.shape()),edge,1n+n)
  (Empty)

law targetfixture_isolated_target:
  for +n: Nat
  for +edge: TargetFixture.Edge
  for same: Fn.At(TargetFixture.Edge,Nat,Arrow.target(Nat,TargetFixture.Edge,TargetFixture.shape()),edge,1n+n)
  (Empty)

law fixture_local_name:
  for +kind: Syntax.DeclKind
  for +parent: Bool
  (Name.Same(Recipe.name(Recipe.decode(Fixture.located(kind,parent))),Name.Name{"κλάση",{==}}))

law fixture_local_bounds:
  for +kind: Syntax.DeclKind
  for +parent: Bool
  ({Recipe.multiplicity(Recipe.decode(Fixture.located(kind,parent))) == Builtin.Range{2n,Builtin.Finite{5n}} : Builtin.Range})

law fixture_abstract_head:
  for +kind: Syntax.DeclKind
  for +parent: Bool
  (Recipe.Classes(Recipe.decode(Fixture.located(kind,parent))))

law fixture_root_only_head:
  for +role: Recipe.Classes(Fixture.basic(False{}))
  ({role == Slots.HeadClass{} : Recipe.Classes(Fixture.basic(False{}))})

law fixture_root_no_maps:
  for edge: Recipe.Maps(Fixture.basic(False{}))
  (Empty)

law fixture_reference_root_only_deref:
  for +edge: Recipe.Maps(Fixture.bag(False{}))
  ({Roles.map_role(Empty,Unit,edge) == Roles.DereferenceArrow{} : Roles.MapRole})

law fixture_head_source:
  ({Roles.source(Syntax.ReferenceBag{},True{},Slots.HeadMap{Unit{}}) == Slots.SourceClass{Unit{}} : Recipe.Classes(Fixture.bag(True{}))})

law fixture_head_target:
  ({Roles.target(Syntax.ReferenceBag{},True{},Slots.HeadMap{Unit{}}) == Slots.HeadClass{} : Recipe.Classes(Fixture.bag(True{}))})

law fixture_shared_head:
  ({Shared.subclass(Fixture.set(True{}),Fixture.set(False{}),Shared.head(Fixture.set(True{}),Fixture.set(False{}))) == Recipe.head(Fixture.set(True{})) : Recipe.Classes(Fixture.set(True{}))})

law fixture_shared_no_source:
  for +role: Shared.Class(Fixture.set(True{}),Fixture.set(False{}))
  for same: {Roles.class_role(Empty,Unit,role) == Roles.SourceRole{} : Roles.ClassRole}
  (Empty)

law realizationfixture_graph_valid:
  for +recipe: Recipe.Code
  (Graph.Valid(Recipe.Classes(recipe),Recipe.Maps(recipe),Nat,TargetFixture.Edge,Recipe.graph(recipe),TargetFixture.shape(),RealizationFixture.binding(recipe)))

law realizationfixture_modes:
  for +recipe: Recipe.Code
  (Realization.Modes(Nat,TargetFixture.Edge,Empty,recipe,TargetFixture.metadata(True{}),RealizationFixture.binding(recipe)))

law realizationfixture_valid:
  for +recipe: Recipe.Code
  (Realization.Valid(Nat,TargetFixture.Edge,Empty,recipe,TargetFixture.shape(),TargetFixture.metadata(True{}),RealizationFixture.binding(recipe)))

law realizationfixture_realization:
  for +recipe: Recipe.Code
  (Realization.ForSupported(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,TargetFixture.Edge,Empty,TargetFixture.registry(),Builtins.code(),recipe,TargetFixture.diagram(True{})))

law realizationfixture_wrong_mode_rejected:
  for proof: Realization.Valid(Nat,TargetFixture.Edge,Empty,Fixture.bag(True{}),TargetFixture.shape(),TargetFixture.metadata(False{}),RealizationFixture.binding(Fixture.bag(True{})))
  (Empty)

law realizationfixture_inclusions:
  (Inclusions.ForSupported(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,TargetFixture.Edge,Empty,TargetFixture.registry(),Builtins.code(),Fixture.set(True{}),Fixture.set(False{}),TargetFixture.diagram(True{}),RealizationFixture.realization(Fixture.set(True{})),RealizationFixture.realization(Fixture.set(False{}))))

law realizationfixture_included:
  for +role: Shared.Class(Fixture.set(True{}),Fixture.set(False{}))
  (&RealizationFixture.edge: TargetFixture.Edge -> (Fn.At(Shared.Class(Fixture.set(True{}),Fixture.set(False{})),TargetFixture.Edge,RealizationFixture.inclusion_maps(),role,RealizationFixture.edge) & Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,TargetFixture.Edge,TargetFixture.shape(),TargetFixture.declares,Builtin.Inclusion{},Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Nat,TargetFixture.Edge,Builtins.code(),TargetFixture.shape(),RealizationFixture.edge))))

law realizationfixture_no_super:
  (Inclusions.OptionalRealized(Nat,TargetFixture.Edge,Empty,Fixture.basic(False{}),TargetFixture.shape(),TargetFixture.metadata(True{}),RealizationFixture.realization(Fixture.basic(False{})),None{}))

law realizationfixture_has_super:
  (Inclusions.OptionalRealized(Nat,TargetFixture.Edge,Empty,Fixture.set(True{}),TargetFixture.shape(),TargetFixture.metadata(True{}),RealizationFixture.realization(Fixture.set(True{})),Some{Fixture.set(False{})}))

law observations:
  ({Comparison.main() == [2n,2n,3n,4n,3n,4n,1n,0n,2n,1n,2n,1n,2n,1n,2n] : List<&2,Nat>})
