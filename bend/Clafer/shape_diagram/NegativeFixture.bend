import Base
import ./BindingFixture.bend as Binding
import ./ObservationFixture.bend as Observation
import ./Bindings.bend as Bindings
import ./Declarations.bend as Declarations
import ./Membership.bend as Membership
import ../shape/Recipe.bend as Recipe
import ../shape/Slots.bend as Slots
import ../shape/Presence.bend as Presence
import ../shape/Realization.bend as Realization
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic

def key_index_false(+recipe: Recipe.Code,+d: Declarations.Declaration<recipe>) -> Fn.Same(Unit,Bool,Observation.key_deref_observe(recipe,Declarations.declaration(recipe,d)),Fn.Code{x => False{}}):
  match d:
    case Declarations.OrdinaryDefault{edge,ordinary}: x => {==}
    case Declarations.HeadMultiplicity{parent}: x => {==}
    case Declarations.TargetMultiplicity{parent,reference}: x => {==}
    case Declarations.ParentMultiplicity{parent}: x => {==}
    case Declarations.DereferenceMultiplicity{reference}: x => {==}
    case Declarations.Inverse{parent}: x => {==}
    case Declarations.Triangle{parent,reference}: x => {==}
    case Declarations.LiteralKey{set,parent}: x => {==}

# A coherent permutation is still not the original complete declaration.
# [proof->req~clafer-individual-shapes~1]
def swapped_rejected(member: Declarations.Entry<Binding.set(),Formula.Formula{Builtin.KeyFamily{2n},Binding.swapped()}>) -> Empty:
  match member:
    case Declarations.Member{d,same}:
      Logic.false_true(Fn.trans(Unit,Bool,Fn.Code{x => False{}},Observation.key_deref_observe(Binding.set(),Declarations.declaration(Binding.set(),d)),Observation.key_deref_observe(Binding.set(),Formula.Formula{Builtin.KeyFamily{2n},Binding.swapped()}),
        Fn.sym(Unit,Bool,Observation.key_deref_observe(Binding.set(),Declarations.declaration(Binding.set(),d)),Fn.Code{x => False{}},key_index_false(Binding.set(),d)),
        Observation.key_deref_respects(Binding.set(),Declarations.declaration(Binding.set(),d),Formula.Formula{Builtin.KeyFamily{2n},Binding.swapped()},same))(Unit{}))

def ordinary(mode: Metadata.Mode) -> Bool:
  match mode:
    case Metadata.Ordinary{}: True{}
    case Metadata.Bag{}: False{}
    case Metadata.Inclusion{}: False{}

def bag_ordinary_false(equal: {Metadata.Bag{} == Metadata.Ordinary{} : Metadata.Mode}) -> Empty:
  Logic.false_true(Equal.cong(Metadata.Mode,Bool,ordinary,Metadata.Bag{},Metadata.Ordinary{},equal))

def bag_default_false(+edge: Recipe.Maps(Binding.bag()),same: {Realization.expected(Binding.bag(),edge) == Metadata.Ordinary{} : Metadata.Mode}) ->
    Fn.Same(Unit,Bool,Observation.set_target_observe(Binding.bag(),Declarations.declaration(Binding.bag(),Declarations.OrdinaryDefault{edge,same})),Fn.Code{x => False{}}):
  match edge:
    case Slots.HeadMap{parent}: x => {==}
    case Slots.ParentMap{parent}: x => {==}
    case Slots.DereferenceMap{reference}: x => {==}
    case Slots.TargetMap{parent,reference}:
      Index.absurd(Fn.Same(Unit,Bool,Observation.set_target_observe(Binding.bag(),Declarations.declaration(Binding.bag(),Declarations.OrdinaryDefault{edge,same})),Fn.Code{x => False{}}),bag_ordinary_false(same))

def bag_index_false(+d: Declarations.Declaration<Binding.bag()>) -> Fn.Same(Unit,Bool,Observation.set_target_observe(Binding.bag(),Declarations.declaration(Binding.bag(),d)),Fn.Code{x => False{}}):
  match d:
    case Declarations.OrdinaryDefault{edge,ordinary}: bag_default_false(edge,ordinary)
    case Declarations.HeadMultiplicity{parent}: x => {==}
    case Declarations.TargetMultiplicity{parent,reference}: x => {==}
    case Declarations.ParentMultiplicity{parent}: x => {==}
    case Declarations.DereferenceMultiplicity{reference}: x => {==}
    case Declarations.Inverse{parent}: x => {==}
    case Declarations.Triangle{parent,reference}: x => {==}
    case Declarations.LiteralKey{set,parent}: x => {==}

def bag_set_formula() -> Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Binding.bag()),Recipe.Maps(Binding.bag())>:
  Formula.Formula{Builtin.SetValued{},Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Recipe.Classes(Binding.bag()),Recipe.Maps(Binding.bag()),Builtins.code(),Recipe.graph(Binding.bag()),Slots.TargetMap{Unit{},Unit{}})}

# No implicit set-valued default exists on a bag's composite target.
# [proof->req~clafer-individual-shapes~1]
def bag_target_not_set(member: Declarations.Entry<Binding.bag(),bag_set_formula()>) -> Empty:
  match member:
    case Declarations.Member{d,same}:
      Logic.false_true(Fn.trans(Unit,Bool,Fn.Code{x => False{}},Observation.set_target_observe(Binding.bag(),Declarations.declaration(Binding.bag(),d)),Observation.set_target_observe(Binding.bag(),bag_set_formula()),
        Fn.sym(Unit,Bool,Observation.set_target_observe(Binding.bag(),Declarations.declaration(Binding.bag(),d)),Fn.Code{x => False{}},bag_index_false(d)),
        Observation.set_target_respects(Binding.bag(),Declarations.declaration(Binding.bag(),d),bag_set_formula(),same))(Unit{}))

def bag_key_finish(-formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Binding.bag()),Recipe.Maps(Binding.bag())>,proof: Membership.KeyWitness(Binding.bag(),formula)) -> Empty:
  match proof:
    case (set,rest): set

# [proof->req~clafer-individual-shapes~1]
def bag_no_key(+formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Binding.bag()),Recipe.Maps(Binding.bag())>,member: Declarations.Entry<Binding.bag(),formula>,
    selected: {Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Binding.bag()),Recipe.Maps(Binding.bag()),formula) == Builtin.KeyFamily{2n} : Builtin.Symbol}) -> Empty:
  bag_key_finish(formula,Membership.key_binding(Binding.bag(),formula,member,selected))

def root_key_finish(-formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Binding.recipe(Syntax.ReferenceSet{},False{})),Recipe.Maps(Binding.recipe(Syntax.ReferenceSet{},False{}))>,proof: Membership.KeyWitness(Binding.recipe(Syntax.ReferenceSet{},False{}),formula)) -> Empty:
  match proof:
    case (set,(parent,same)): parent

# [proof->req~clafer-individual-shapes~1]
def root_set_no_key(+formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Binding.recipe(Syntax.ReferenceSet{},False{})),Recipe.Maps(Binding.recipe(Syntax.ReferenceSet{},False{}))>,member: Declarations.Entry<Binding.recipe(Syntax.ReferenceSet{},False{}),formula>,
    selected: {Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Binding.recipe(Syntax.ReferenceSet{},False{})),Recipe.Maps(Binding.recipe(Syntax.ReferenceSet{},False{})),formula) == Builtin.KeyFamily{2n} : Builtin.Symbol}) -> Empty:
  root_key_finish(formula,Membership.key_binding(Binding.recipe(Syntax.ReferenceSet{},False{}),formula,member,selected))

def no_root_index(item: Declarations.Declaration<Binding.recipe(Syntax.Basic{},False{})>) -> Empty:
  match item:
    case Declarations.OrdinaryDefault{edge,ordinary}: Presence.root_no_maps(edge)
    case Declarations.HeadMultiplicity{parent}: parent
    case Declarations.TargetMultiplicity{parent,reference}: parent
    case Declarations.ParentMultiplicity{parent}: parent
    case Declarations.DereferenceMultiplicity{reference}: reference
    case Declarations.Inverse{parent}: parent
    case Declarations.Triangle{parent,reference}: parent
    case Declarations.LiteralKey{set,parent}: set

# [proof->req~clafer-individual-shapes~1]
def empty_root_bank(+formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Binding.recipe(Syntax.Basic{},False{})),Recipe.Maps(Binding.recipe(Syntax.Basic{},False{}))>,member: Declarations.Entry<Binding.recipe(Syntax.Basic{},False{}),formula>) -> Empty:
  match member:
    case Declarations.Member{item,same}: no_root_index(item)
