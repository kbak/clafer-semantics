import Base
import ./Support.bend as Support
import ./Resolution.bend as Resolution
import ./Widen.bend as Widen
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ../syntax/Context.bend as Context
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index

def accept(-P: Type, proof: P) -> Nat:
  1n

def reject(-P: Data, proof: @+x: P -> Empty) -> Nat:
  0n

def main() -> List<&2,Nat>:
  [accept(Graph.ShapeValid(Support.Vertex(Source.support()),Support.Edge(Source.support()),Support.shape(Source.support())),Fixture.support_shape_valid()),
   accept(Resolution.Resolved<Source.ast(),Source.support()>,Fixture.support_resolved()),
   Support.class_count(Source.support()),
   Support.map_count(Source.support()),
   Support.map_count(Source.int_support()),
   accept(Resolution.Resolved<Source.ast(),Source.int_support()>,Fixture.int_support_resolved()),
   accept(Widen.Extends<Source.ast(),Context.DeclId{7n},Context.DeclId{6n}>,Fixture.widening_follows_super()),
   accept((({Source.v3() == Source.v4() : Index.At(5n)} -> Empty) & {Context.DeclId{2n} == Context.DeclId{2n} : Context.DeclId}),Fixture.repeated_scope_retained()),
   accept(({Support.map_ref(Source.support(),Source.e1()) == Support.map_ref(Source.support(),Source.e6()) : Support.MapRef<5n>} &
     ({Source.e1() == Source.e6() : Support.Edge(Source.support())} -> Empty)),Fixture.repeated_maps_retained()),
   reject({Support.map_kind(Source.support(),Source.e1()) == Support.InclusionKind{} : Support.MapKind},x => Fixture.non_inclusion_cannot_widen(x)),
   reject(Widen.Widen<Source.support(),Source.v1(),Source.v0()>,Fixture.unrelated_widening_rejected),
   reject(Support.Arrow<Source.support(),Source.v0(),Source.v2()>,Fixture.wrong_map_incidence_rejected),
   reject(Resolution.Resolved<Source.ast(),Source.bad_int_support()>,Fixture.bad_integer_origin_rejected),
   Index.value(5n,Support.map_target(Candidate.support(),Source.e3()))]
