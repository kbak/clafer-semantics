import Base
import ./BindingFixture.bend as Binding
import ./Basic.bend as Basic
import ./Bindings.bend as Bindings
import ./Declarations.bend as Declarations
import ./Metadata.bend as LocalMetadata
import ./Membership.bend as Membership
import ../shape/Recipe.bend as Recipe
import ../shape/Realization.bend as Realization
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Function.bend as Fn

def declared_result(+recipe: Recipe.Code,+formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,valid: Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),formula),member: Declarations.Entry<recipe,formula>) ->
    Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Declarations.declarations(recipe),
      Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),
      Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula)):
  match formula:
    case Formula.Formula{p,b}: (valid,member)

# Every full declared binding has both actual endpoint validity and exact
# complete formula membership, including all symbol payloads.
# [proof->req~clafer-individual-shapes~1]
def declared(+recipe: Recipe.Code,+item: Declarations.Declaration<recipe>) ->
    Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Declarations.declarations(recipe),
      Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,item)),
      Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,item))):
  declared_result(recipe,Declarations.declaration(recipe,item),Declarations.valid(recipe,item),Declarations.indexed(recipe,item))

# [proof->req~clafer-individual-shapes~1]
def diagram(+kind: Syntax.DeclKind,+parent: Bool) -> Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(Binding.recipe(kind,parent)),Recipe.Maps(Binding.recipe(kind,parent)),Empty,LocalMetadata.registry(),Builtins.code()>:
  Basic.diagram(Binding.recipe(kind,parent))

# [proof->req~clafer-individual-shapes~1]
def identity(+kind: Syntax.DeclKind,+parent: Bool) -> Realization.ForSupported(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(Binding.recipe(kind,parent)),Recipe.Maps(Binding.recipe(kind,parent)),Empty,LocalMetadata.registry(),Builtins.code(),Binding.recipe(kind,parent),diagram(kind,parent)):
  Basic.supported_realization(Binding.recipe(kind,parent))

# [proof->req~clafer-individual-shapes~1]
def key_declared() -> Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Recipe.Classes(Binding.set()),Recipe.Maps(Binding.set()),Recipe.graph(Binding.set()),Declarations.declarations(Binding.set()),Builtin.KeyFamily{2n},Binding.key(True{})):
  (Binding.key_valid(True{}),Membership.key_declared(Binding.set(),Unit{},Unit{}))

def empty_name() -> Recipe.Code:
  Recipe.Code{Syntax.ReferenceBag{},True{},Name.Name{"",{==}},Builtin.Range{2n,Builtin.Finite{5n}}}

def invalid_interval() -> Recipe.Code:
  Recipe.Code{Syntax.ReferenceSet{},True{},Name.Name{"相机📷",{==}},Builtin.Range{3n,Builtin.Finite{1n}}}

# Raw local FormalCD validity imposes no source AST or model-existence premise.
# [proof->req~clafer-individual-shapes~1]
def invalid_interval_diagram() -> Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(invalid_interval()),Recipe.Maps(invalid_interval()),Empty,LocalMetadata.registry(),Builtins.code()>:
  Basic.diagram(invalid_interval())

# [proof->req~clafer-individual-shapes~1]
def empty_name_diagram() -> Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(empty_name()),Recipe.Maps(empty_name()),Empty,LocalMetadata.registry(),Builtins.code()>:
  Basic.diagram(empty_name())

# These observations consume the actual fixed metadata's live evaluators.
def unicode_target_name() -> Name.Name:
  Metadata.observe_map(Recipe.Classes(Binding.bag()),Recipe.Maps(Binding.bag()),Empty,LocalMetadata.code(Binding.bag()),LocalMetadata.live(Binding.bag()),Slots.TargetMap{Unit{},Unit{}})

def empty_target_name() -> Name.Name:
  Metadata.observe_map(Recipe.Classes(empty_name()),Recipe.Maps(empty_name()),Empty,LocalMetadata.code(empty_name()),LocalMetadata.live(empty_name()),Slots.TargetMap{Unit{},Unit{}})

# [proof->req~clafer-individual-shapes~1]
def unicode_name_exact() -> Name.Same(unicode_target_name(),Name.Name{"相机📷*",{==}}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def empty_name_exact() -> Name.Same(empty_target_name(),Name.Name{"*",{==}}):
  {==}

def inverse_image() -> Recipe.Maps(Binding.set()):
  Fn.observe(Bool,Recipe.Maps(Binding.set()),Graph.edge_code(Arity.Opposite,Bool,Recipe.Classes(Binding.set()),Recipe.Maps(Binding.set()),Bindings.inverse(Binding.set(),Unit{})),False{},e => (Bindings.inverse_edge(Binding.set(),Unit{},e),{==}))

def triangle_image() -> Recipe.Maps(Binding.set()):
  Fn.observe(Arity.TriangleEdge,Recipe.Maps(Binding.set()),Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(Binding.set()),Recipe.Maps(Binding.set()),Bindings.triangle(Binding.set(),Unit{},Unit{})),Arity.DirectArrow{},e => (Bindings.triangle_edge(Binding.set(),Unit{},Unit{},e),{==}))

# [proof->req~clafer-individual-shapes~1]
def inverse_image_exact() -> {inverse_image() == Slots.HeadMap{Unit{}} : Recipe.Maps(Binding.set())}:
  {==}

# [proof->req~clafer-individual-shapes~1]
def triangle_image_exact() -> {triangle_image() == Slots.TargetMap{Unit{},Unit{}} : Recipe.Maps(Binding.set())}:
  {==}
