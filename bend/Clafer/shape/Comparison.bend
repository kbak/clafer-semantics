import Base
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./TargetFixture.bend as Target
import ./RealizationFixture.bend as Actual
import ./Recipe.bend as Recipe
import ./Slots.bend as Slots
import ./Shared.bend as Shared
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Builtins.bend as Builtins

def inclusion_status(result: &edge: Target.Edge -> (Fn.At(Shared.Class(Fixture.set(True{}),Fixture.set(False{})),Target.Edge,Actual.inclusion_maps(),Shared.head(Fixture.set(True{}),Fixture.set(False{})),edge) &
    Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Target.Edge,Target.shape(),Target.declares,Builtin.Inclusion{},Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Nat,Target.Edge,Builtins.code(),Target.shape(),edge)))) -> Nat:
  match result:
    case (edge,(actual,declared)): 1n

def mapped_bag() -> Target.Edge:
  Fn.observe(Recipe.Maps(Fixture.bag(True{})),Target.Edge,
    Graph.edge_code(Recipe.Classes(Fixture.bag(True{})),Recipe.Maps(Fixture.bag(True{})),Nat,Target.Edge,Actual.binding(Fixture.bag(True{}))),
    Slots.TargetMap{Unit{},Unit{}},e => (Actual.edge(Fixture.bag(True{}),e),{==}))

# Inventories are accompanied by complete inverse indices. The last two
# values consume the existing declaration witness and observe actual metadata
# at the realized composite target arrow; neither is a Boolean proxy checker.
# [impl->req~clafer-individual-shapes~1]
def main() -> List<&2,Nat>:
  [Recipe.class_count(Fixture.basic(True{})),Recipe.map_count(Fixture.basic(True{})),
   Recipe.class_count(Fixture.set(True{})),Recipe.map_count(Fixture.set(True{})),
   Recipe.class_count(Fixture.bag(True{})),Recipe.map_count(Fixture.bag(True{})),
   Recipe.class_count(Fixture.basic(False{})),Recipe.map_count(Fixture.basic(False{})),
   Recipe.class_count(Fixture.set(False{})),Recipe.map_count(Fixture.set(False{})),
   Recipe.class_count(Fixture.bag(False{})),Recipe.map_count(Fixture.bag(False{})),
   Shared.count(Fixture.set(True{}),Fixture.set(False{})),
   inclusion_status(Actual.included(Shared.head(Fixture.set(True{}),Fixture.set(False{})))),
   Target.mode_number(Target.observed_mode(Candidate.bag_mode(),mapped_bag()))]
