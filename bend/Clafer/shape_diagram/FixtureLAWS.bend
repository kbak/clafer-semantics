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
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../shape/Presence.bend as Presence
import ../shape/Realization.bend as Realization
import ../shape/Recipe.bend as Recipe
import ../shape/Roles.bend as Roles
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ./Basic.bend as Basic
import ./BindingFixture.bend as BindingFixture
import ./Bindings.bend as Bindings
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Declarations.bend as Declarations
import ./Fixture.bend as Fixture
import ./Membership.bend as Membership
import ./Metadata.bend as LocalMetadata
import ./NegativeFixture.bend as NegativeFixture
import ./ObservationFixture.bend as ObservationFixture

law candidate_declared:
  (Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Recipe.Classes(BindingFixture.set()),Recipe.Maps(BindingFixture.set()),Recipe.graph(BindingFixture.set()),Declarations.declarations(BindingFixture.set()),Builtin.KeyFamily{2n},BindingFixture.key(Candidate.canonical())))

law bindingfixture_swapped_valid:
  (Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(BindingFixture.set()),Recipe.Maps(BindingFixture.set()),Arity.fan_out(2n),Recipe.graph(BindingFixture.set()),BindingFixture.swapped()))

law bindingfixture_key_valid:
  for +flag: Bool
  (Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(BindingFixture.set()),Recipe.Maps(BindingFixture.set()),Arity.fan_out(2n),Recipe.graph(BindingFixture.set()),BindingFixture.key(flag)))

law bindingfixture_image_exact:
  for +flag: Bool
  for +i: Index.At(2n)
  ({BindingFixture.observed(flag,i) == BindingFixture.image(flag,i) : Recipe.Maps(BindingFixture.set())})

law bindingfixture_swapped_not_same:
  for same: Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(BindingFixture.set()),Recipe.Maps(BindingFixture.set()),Bindings.key(BindingFixture.set(),Unit{},Unit{}),BindingFixture.swapped())
  (Empty)

law bindingfixture_root_key_valid:
  (Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(BindingFixture.recipe(Syntax.ReferenceSet{},False{})),Recipe.Maps(BindingFixture.recipe(Syntax.ReferenceSet{},False{})),Arity.fan_out(2n),Recipe.graph(BindingFixture.recipe(Syntax.ReferenceSet{},False{})),BindingFixture.root_key()))

law negativefixture_swapped_rejected:
  for member: Declarations.Entry<BindingFixture.set(),Formula.Formula{Builtin.KeyFamily{2n},BindingFixture.swapped()}>
  (Empty)

law negativefixture_bag_target_not_set:
  for member: Declarations.Entry<BindingFixture.bag(),NegativeFixture.bag_set_formula()>
  (Empty)

law negativefixture_bag_no_key:
  for +formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(BindingFixture.bag()),Recipe.Maps(BindingFixture.bag())>
  for member: Declarations.Entry<BindingFixture.bag(),formula>
  for selected: {Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(BindingFixture.bag()),Recipe.Maps(BindingFixture.bag()),formula) == Builtin.KeyFamily{2n} : Builtin.Symbol}
  (Empty)

law negativefixture_root_set_no_key:
  for +formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(BindingFixture.recipe(Syntax.ReferenceSet{},False{})),Recipe.Maps(BindingFixture.recipe(Syntax.ReferenceSet{},False{}))>
  for member: Declarations.Entry<BindingFixture.recipe(Syntax.ReferenceSet{},False{}),formula>
  for selected: {Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(BindingFixture.recipe(Syntax.ReferenceSet{},False{})),Recipe.Maps(BindingFixture.recipe(Syntax.ReferenceSet{},False{})),formula) == Builtin.KeyFamily{2n} : Builtin.Symbol}
  (Empty)

law negativefixture_empty_root_bank:
  for +formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(BindingFixture.recipe(Syntax.Basic{},False{})),Recipe.Maps(BindingFixture.recipe(Syntax.Basic{},False{}))>
  for member: Declarations.Entry<BindingFixture.recipe(Syntax.Basic{},False{}),formula>
  (Empty)

law observationfixture_set_target_respects:
  for +recipe: Recipe.Code
  for +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>
  for +g: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>
  for same: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),f,g)
  (Fn.Same(Unit,Bool,ObservationFixture.set_target_observe(recipe,f),ObservationFixture.set_target_observe(recipe,g)))

law observationfixture_key_deref_respects:
  for +recipe: Recipe.Code
  for +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>
  for +g: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>
  for same: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),f,g)
  (Fn.Same(Unit,Bool,ObservationFixture.key_deref_observe(recipe,f),ObservationFixture.key_deref_observe(recipe,g)))

law fixture_declared:
  for +recipe: Recipe.Code
  for +item: Declarations.Declaration<recipe>
  (Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Declarations.declarations(recipe), Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,item)), Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,item))))

law fixture_diagram:
  for +kind: Syntax.DeclKind
  for +parent: Bool
  (Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(BindingFixture.recipe(kind,parent)),Recipe.Maps(BindingFixture.recipe(kind,parent)),Empty,LocalMetadata.registry(),Builtins.code()>)

law fixture_identity:
  for +kind: Syntax.DeclKind
  for +parent: Bool
  (Realization.ForSupported(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(BindingFixture.recipe(kind,parent)),Recipe.Maps(BindingFixture.recipe(kind,parent)),Empty,LocalMetadata.registry(),Builtins.code(),BindingFixture.recipe(kind,parent),Fixture.diagram(kind,parent)))

law fixture_key_declared:
  (Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Recipe.Classes(BindingFixture.set()),Recipe.Maps(BindingFixture.set()),Recipe.graph(BindingFixture.set()),Declarations.declarations(BindingFixture.set()),Builtin.KeyFamily{2n},BindingFixture.key(True{})))

law fixture_invalid_interval_diagram:
  (Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(Fixture.invalid_interval()),Recipe.Maps(Fixture.invalid_interval()),Empty,LocalMetadata.registry(),Builtins.code()>)

law fixture_empty_name_diagram:
  (Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(Fixture.empty_name()),Recipe.Maps(Fixture.empty_name()),Empty,LocalMetadata.registry(),Builtins.code()>)

law fixture_unicode_name_exact:
  (Name.Same(Fixture.unicode_target_name(),Name.Name{"相机📷*",{==}}))

law fixture_empty_name_exact:
  (Name.Same(Fixture.empty_target_name(),Name.Name{"*",{==}}))

law fixture_inverse_image_exact:
  ({Fixture.inverse_image() == Slots.HeadMap{Unit{}} : Recipe.Maps(BindingFixture.set())})

law fixture_triangle_image_exact:
  ({Fixture.triangle_image() == Slots.TargetMap{Unit{},Unit{}} : Recipe.Maps(BindingFixture.set())})

law observations:
  ({Comparison.main() == [1n,1n,1n,1n,1n,1n,0n,0n,0n,2n,2n,1n,1n,1n,1n,0n,3n,1n] : List<&2,Nat>})
