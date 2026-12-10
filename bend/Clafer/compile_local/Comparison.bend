import Base
import ./Id.bend as Id
import ./Bank.bend as LocalBank
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bank.bend as Bank
import ../mcs_formulas/WellFormed.bend as WellFormed
import ../shape/Slots.bend as Slots
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

def accept(-P: Type, proof: P) -> Nat:
  1n

def reject(-P: Type, proof: P -> Empty) -> Nat:
  0n

def root_has_local(pair: &id: Id.LocalId<Source.Owner,Source.family()> -> {Id.owner(Source.Owner,Source.family(),id) == Source.Root{} : Source.Owner}) -> Empty:
  match pair:
    case (id,at_root): Fixture.root_no_local(id,at_root)

def admitted_ok() -> Nat:
  accept(Bank.Admission(Source.Owner,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,Id.LocalId<Source.Owner,Source.family()>,
    Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,LocalBank.graph(Source.Owner,Source.family()),LocalBank.code(Source.Owner,Source.family())),Fixture.admitted())

def well_formed_ok() -> Nat:
  accept(WellFormed.WellFormed<Source.Owner,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,Id.LocalId<Source.Owner,Source.family()>,
    Builtin.Symbol,Arity.vertices,Arity.edges,LocalBank.code(Source.Owner,Source.family())>,Fixture.well_formed())

def all_six_ok() -> Nat:
  accept(Fixture.AllSixClassified,Fixture.all_six_classified())

def bag_target_rejected() -> Nat:
  reject(Id.OrdinaryAt(Source.Owner,Source.family(),Source.BagFeature{},Family.MapBox{Slots.TargetMap{Unit{},Unit{}}}),Fixture.bag_target_not_ordinary)

def bag_key_rejected() -> Nat:
  reject(Id.SetAt(Source.Owner,Source.family(),Source.BagFeature{}),Fixture.bag_no_key)

def root_empty_ok() -> Nat:
  reject(&id: Id.LocalId<Source.Owner,Source.family()> -> {Id.owner(Source.Owner,Source.family(),id) == Source.Root{} : Source.Owner},root_has_local)

def parallel_distinct_ok() -> Nat:
  reject({Source.set_parent_map() == Source.set_deref_map() : Occurrence.MapId<Source.Owner,Source.family()>},Fixture.parallel_maps_distinct)

def permuted_ordered_no() -> Nat:
  reject(Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,Fixture.canonical_key_formula()),
    Fixture.permuted_key_binding()),Fixture.permuted_ordered_rejected)

def permuted_bag_ok() -> Nat:
  accept(Arguments.SameBag(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Fixture.canonical_key_formula(),Fixture.permuted_key_formula()),Fixture.permuted_same_bag())

def mutated_bag_no() -> Nat:
  reject(Arguments.SameBag(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Candidate.key_formula_at(False{}),Fixture.canonical_key_formula()),Fixture.changed_bag_rejected)

def main() -> List<&2,Nat>:
  [admitted_ok(),
   well_formed_ok(),
   all_six_ok(),
   Fixture.range_lower(Fixture.observed_symbol(Fixture.mult_head())),
   Fixture.range_upper(Fixture.observed_symbol(Fixture.mult_target())),
   Fixture.range_upper(Fixture.observed_symbol(Fixture.mult_parent())),
   Fixture.range_lower(Fixture.observed_symbol(Fixture.mult_deref())),
   bag_target_rejected(),
   bag_key_rejected(),
   root_empty_ok(),
   parallel_distinct_ok(),
   permuted_ordered_no(),
   permuted_bag_ok(),
   mutated_bag_no(),
   Source.map_role_index(Candidate.leg1_map())]
