import Base
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./BindingFixture.bend as Binding
import ./NegativeFixture.bend as Negative
import ./Declarations.bend as Declarations
import ./Bindings.bend as Bindings
import ./Metadata.bend as LocalMetadata
import ../shape/Recipe.bend as Recipe
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index

def accept(+recipe: Recipe.Code,proof: Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,LocalMetadata.registry(),Builtins.code()>) -> Nat:
  1n

def reject(-A: Type,proof: A -> Empty) -> Nat:
  0n

def lower(range: Builtin.Range) -> Nat:
  match range:
    case Builtin.Range{low,up}: low

def multiplicity(p: Builtin.Symbol) -> Nat:
  match p:
    case Builtin.Inverse{}: 0n
    case Builtin.Commutation{}: 0n
    case Builtin.KeyFamily{n}: 0n
    case Builtin.Cover{n}: 0n
    case Builtin.Disjoint{n}: 0n
    case Builtin.SetValued{}: 0n
    case Builtin.Total{}: 0n
    case Builtin.SingleValued{}: 0n
    case Builtin.Inclusion{}: 0n
    case Builtin.TargetMultiplicity{range}: lower(range)
    case Builtin.SourceMultiplicity{range}: 0n

def actual_lower(+item: Declarations.Declaration<Binding.bag()>) -> Nat:
  multiplicity(Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Binding.bag()),Recipe.Maps(Binding.bag()),Declarations.declaration(Binding.bag(),item)))

def bit(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

# [impl->req~clafer-individual-shapes~1]
def main() -> List<&2,Nat>:
  [accept(Binding.recipe(Syntax.Basic{},True{}),Fixture.diagram(Syntax.Basic{},True{})),
   accept(Binding.set(),Fixture.diagram(Syntax.ReferenceSet{},True{})),
   accept(Binding.bag(),Fixture.diagram(Syntax.ReferenceBag{},True{})),
   accept(Binding.recipe(Syntax.Basic{},False{}),Fixture.diagram(Syntax.Basic{},False{})),
   accept(Binding.recipe(Syntax.ReferenceSet{},False{}),Fixture.diagram(Syntax.ReferenceSet{},False{})),
   accept(Binding.recipe(Syntax.ReferenceBag{},False{}),Fixture.diagram(Syntax.ReferenceBag{},False{})),
   reject(Declarations.Entry<Binding.bag(),Formula.Formula{Builtin.KeyFamily{2n},Bindings.key(Binding.bag(),Unit{},Unit{})}>,mem => Negative.bag_no_key(Formula.Formula{Builtin.KeyFamily{2n},Bindings.key(Binding.bag(),Unit{},Unit{})},mem,{==})),
   reject(Declarations.Entry<Binding.recipe(Syntax.ReferenceSet{},False{}),Formula.Formula{Builtin.KeyFamily{2n},Binding.root_key()}>,mem => Negative.root_set_no_key(Formula.Formula{Builtin.KeyFamily{2n},Binding.root_key()},mem,{==})),
   reject(Declarations.Entry<Binding.bag(),Negative.bag_set_formula()>,Negative.bag_target_not_set),
   actual_lower(Declarations.HeadMultiplicity{Unit{}}),actual_lower(Declarations.TargetMultiplicity{Unit{},Unit{}}),
   actual_lower(Declarations.ParentMultiplicity{Unit{}}),actual_lower(Declarations.DereferenceMultiplicity{Unit{}}),
   bit(String.eq(Name.text(Fixture.unicode_target_name()),"相机📷*")),bit(String.eq(Name.text(Fixture.empty_target_name()),"*")),
   Binding.role_number(Binding.set(),Fixture.inverse_image()),Binding.role_number(Binding.set(),Fixture.triangle_image()),
   Binding.role_number(Binding.set(),Binding.observed(Candidate.canonical(),Index.ZeroIndex{}))]
