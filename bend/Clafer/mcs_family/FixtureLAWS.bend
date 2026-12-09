import Base
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Kinds.bend as Kinds
import ./Candidate.bend as Candidate
import ./Canonical.bend as Canonical
import ./Cojoining.bend as Cojoining
import ./Comparison.bend as Comparison
import ./Family.bend as Family
import ./Fixture.bend as Fixture
import ./GuardFixture.bend as GuardFixture
import ./Live.bend as Live
import ./MovedFixture.bend as MovedFixture
import ./Occurrence.bend as Occurrence
import ./PositiveFixture.bend as PositiveFixture
import ./Rank.bend as Rank
import ./Reference.bend as Reference
import ./RoleFixture.bend as RoleFixture
import ./Roles.bend as Roles
import ./Shared.bend as Shared
import ./SourceFixture.bend as SourceFixture
import ./WellFormed.bend as WF

law candidate_cojoining:
  (Cojoining.Cojoining<Nat,Nat,SourceFixture.family(),RoleFixture.roles()>)

law sourcefixture_live:
  (Family.Live(Nat,SourceFixture.family()))

law sourcefixture_cycle:
  ((Family.ReferenceAt(Nat,SourceFixture.family(),1n,Reference.Set{2n}) & Family.ReferenceAt(Nat,SourceFixture.family(),2n,Reference.Set{1n})))

law sourcefixture_group_retained:
  for +owner: Nat
  ({Family.group(Nat,SourceFixture.row(owner)) == SourceFixture.group() : Syntax.GroupMultiplicity})

law positivefixture_valid:
  (WF.WellFormed<Nat,SourceFixture.family()>)

law rolefixture_live:
  (Roles.Live(Nat,Nat,SourceFixture.family(),RoleFixture.roles()))

law rolefixture_endpoints:
  (Graph.ShapeValid(Nat,Occurrence.MapId<Nat,SourceFixture.family()>,RoleFixture.shape()))

law rolefixture_local_valid:
  for +owner: Nat
  (Graph.Valid(Family.Classes(Nat,SourceFixture.family(),owner),Family.Maps(Nat,SourceFixture.family(),owner),Nat,Occurrence.MapId<Nat,SourceFixture.family()>,Roles.local_graph(Nat,SourceFixture.family(),owner),RoleFixture.shape(),Roles.binding(Nat,Nat,SourceFixture.family(),RoleFixture.roles(),owner)))

law movedfixture_endpoints:
  (Graph.ShapeValid(Nat,Occurrence.MapId<Nat,SourceFixture.family()>,Roles.graph(Nat,Nat,SourceFixture.family(),MovedFixture.code())))

law movedfixture_rejected:
  for proof: Cojoining.Cojoining<Nat,Nat,SourceFixture.family(),MovedFixture.code()>
  (Empty)

law guardfixture_head_only:
  for +slot: Occurrence.At(Bool,GuardFixture.family(),False{})
  ({slot == Occurrence.SelectedBox{Shared.Head{}} : Occurrence.At(Bool,GuardFixture.family(),False{})})

law guardfixture_super_head_only:
  for +slot: Occurrence.At(Bool,GuardFixture.reverse_family(),False{})
  ({slot == Occurrence.SelectedBox{Shared.Head{}} : Occurrence.At(Bool,GuardFixture.reverse_family(),False{})})

law guardfixture_cojoining:
  (Cojoining.Cojoining<Bool,Bool,GuardFixture.family(),Canonical.code(Bool,GuardFixture.family())>)

law guardfixture_endpoints:
  (({Roles.source_function(Bool,Bool,False{},GuardFixture.row,c => slot => Canonical.vertex(Bool,False{},GuardFixture.row,c,slot),Occurrence.Inclusion{False{},Occurrence.SelectedBox{Shared.Head{}}}) == False{} : Bool} & {Roles.target_function(Bool,Bool,False{},GuardFixture.row,c => slot => Canonical.vertex(Bool,False{},GuardFixture.row,c,slot),Occurrence.Inclusion{False{},Occurrence.SelectedBox{Shared.Head{}}}) == True{} : Bool}))

law fixture_cojoining:
  (Cojoining.Cojoining<Nat,Nat,SourceFixture.family(),Canonical.code(Nat,SourceFixture.family())>)

law fixture_endpoints:
  (Graph.ShapeValid(Nat,Occurrence.MapId<Nat,SourceFixture.family()>,Fixture.graph()))

law fixture_head_exact:
  for +owner: Nat
  ({Fixture.head(owner) == owner : Nat})

law fixture_head_incidence:
  (({Fixture.source(RoleFixture.head_inclusion()) == 2n : Nat} & {Fixture.target(RoleFixture.head_inclusion()) == 1n : Nat}))

law fixture_source_incidence:
  (({Fixture.source(RoleFixture.source_inclusion()) == 0n : Nat} & {Fixture.target(RoleFixture.source_inclusion()) == 0n : Nat}))

law fixture_target_incidence:
  (({Fixture.source(RoleFixture.target_inclusion()) == 1n : Nat} & {Fixture.target(RoleFixture.target_inclusion()) == 2n : Nat}))

law fixture_no_super:
  for slot: Occurrence.At(Nat,SourceFixture.family(),1n)
  (Empty)

law fixture_root_no_maps:
  for slot: Family.Maps(Nat,SourceFixture.family(),0n)
  (Empty)

law fixture_inclusion_mode:
  ({Fixture.observed_mode(RoleFixture.head_inclusion()) == Metadata.Inclusion{} : Metadata.Mode})

law fixture_ordinary_owner:
  ({Occurrence.owner(Nat,SourceFixture.family(),RoleFixture.head_map()) == 1n : Nat})

law fixture_inclusion_owner:
  ({Occurrence.owner(Nat,SourceFixture.family(),RoleFixture.head_inclusion()) == 2n : Nat})

law fixture_parallel_endpoints:
  (({Fixture.source(RoleFixture.target_map()) == Fixture.source(Fixture.parallel_map()) : Nat} & {Fixture.target(RoleFixture.target_map()) == Fixture.target(Fixture.parallel_map()) : Nat}))

law fixture_parallel_distinct:
  for same: {RoleFixture.target_map() == Fixture.parallel_map() : Occurrence.MapId<Nat,SourceFixture.family()>}
  (Empty)

law observations:
  ({Comparison.main() == [1n,1n,25n,2n,1n,0n,0n,1n,2n,2n,1n,0n] : List<&2,Nat>})
