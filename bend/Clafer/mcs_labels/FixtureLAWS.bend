import Base
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../FormalCD/structure/Name.bend as Name
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Shared.bend as Shared
import ../shape/Roles.bend as Local
import ../shape/Slots.bend as Slots
import ../shape_diagram/Names.bend as Names
import ../syntax/Data.bend as Syntax
import ./Candidate.bend as Candidate
import ./Code.bend as Labels
import ./Comparison.bend as Comparison
import ./Expected.bend as Expected
import ./Facts.bend as Facts
import ./Fixture.bend as Fixture
import ./MovedFixture.bend as Moved
import ./NameFixture.bend as NameFixture
import ./Naming.bend as Naming
import ./NegativeFixture.bend as NegativeFixture
import ./PositiveFixture.bend as PositiveFixture
import ./Reserved.bend as Reserved
import ./SourceFixture.bend as Source

law candidate_naming:
  (Naming.Naming<Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Candidate.code()>)

law namefixture_class_live:
  (Fn.Realizes(Source.Owner,Name.Name,Labels.class_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law namefixture_map_live:
  (Fn.Realizes(Source.Maps(),Name.Name,Labels.map_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law namefixture_class_ref_live:
  (Fn.Realizes(Source.Owner,Source.ClassRef,Labels.class_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law namefixture_map_ref_live:
  (Fn.Realizes(Source.Maps(),Source.MapRef,Labels.map_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law namefixture_role_live:
  (Fn.Realizes(Labels.Role(Source.Owner,Source.Maps()),Name.Name,Labels.labels(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law namefixture_role_class:
  for +owner: Source.Owner
  (Name.Same(NameFixture.read_role(Inl{owner}),NameFixture.read_class(owner)))

law namefixture_role_map:
  for +edge: Source.Maps()
  (Name.Same(NameFixture.read_role(Inr{edge}),NameFixture.read_map(edge)))

law positivefixture_sing_forward:
  for +owner: Source.Owner
  for same: Family.OriginAt(Source.Owner,Source.family(),owner,Syntax.SyntheticRoot{})
  (Name.Same(Source.name(owner),Name.Name{"Sing",{==}}))

law positivefixture_sing_backward:
  for +owner: Source.Owner
  for same: Name.Same(Source.name(owner),Name.Name{"Sing",{==}})
  (Family.OriginAt(Source.Owner,Source.family(),owner,Syntax.SyntheticRoot{}))

law positivefixture_primitive_forward:
  for +owner: Source.Owner
  for +domain: Syntax.PrimitiveDomain
  for same: Family.OriginAt(Source.Owner,Source.family(),owner,Syntax.Primitive{domain})
  (Name.Same(Source.name(owner),Syntax.primitive_name(domain)))

law positivefixture_primitive_backward:
  for +owner: Source.Owner
  for +domain: Syntax.PrimitiveDomain
  for same: Name.Same(Source.name(owner),Syntax.primitive_name(domain))
  (Family.OriginAt(Source.Owner,Source.family(),owner,Syntax.Primitive{domain}))

law positivefixture_valid:
  (Naming.Naming<Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),NameFixture.code()>)

law candidate_class_refs_retained:
  for +choice: Bool
  (Fn.Same(Source.Owner,Source.ClassRef,Labels.class_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Candidate.code_at(choice)),Labels.class_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law candidate_map_refs_retained:
  for +choice: Bool
  (Fn.Same(Source.Maps(),Source.MapRef,Labels.map_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Candidate.code_at(choice)),Labels.map_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law candidate_class_names_retained:
  for +choice: Bool
  (Fn.Same(Source.Owner,Name.Name,Labels.class_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Candidate.code_at(choice)),Labels.class_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law negativefixture_moved_rejected:
  for proof: Naming.Naming<Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Moved.code()>
  (Empty)

law fixture_parent_names:
  (Name.Same(NameFixture.read_map(Fixture.basic_parent()),NameFixture.read_map(Fixture.set_parent())))

law fixture_dref_names:
  (Name.Same(NameFixture.read_map(Fixture.set_dref()),NameFixture.read_map(Fixture.bag_dref())))

law fixture_inclusion_names:
  (Name.Same(NameFixture.read_map(Fixture.head_inclusion()),NameFixture.read_map(Fixture.target_inclusion())))

law fixture_class_names:
  (Name.Same(NameFixture.read_class(Source.BasicOwner{}),NameFixture.read_class(Source.SetOwner{})))

law fixture_unicode_target:
  (Name.Same(NameFixture.read_map(Fixture.set_target()),Name.Name{"相机📷*",{==}}))

law fixture_target_via_head:
  ({Name.text(NameFixture.read_map(Fixture.set_target())) == String.append(Name.text(NameFixture.read_map(Fixture.set_head())),"*") : String})

law fixture_parents_distinct:
  for same: {Fixture.basic_parent() == Fixture.set_parent() : Source.Maps()}
  (Empty)

law fixture_drefs_distinct:
  for same: {Fixture.set_dref() == Fixture.bag_dref() : Source.Maps()}
  (Empty)

law fixture_inclusions_distinct:
  for same: {Fixture.head_inclusion() == Fixture.target_inclusion() : Source.Maps()}
  (Empty)

law fixture_class_refs_distinct:
  for same: {NameFixture.read_class_ref(Source.BasicOwner{}) == NameFixture.read_class_ref(Source.SetOwner{}) : Source.ClassRef}
  (Empty)

law fixture_parent_refs_distinct:
  for same: {NameFixture.read_map_ref(Fixture.basic_parent()) == NameFixture.read_map_ref(Fixture.set_parent()) : Source.MapRef}
  (Empty)

law fixture_dref_refs_distinct:
  for same: {NameFixture.read_map_ref(Fixture.set_dref()) == NameFixture.read_map_ref(Fixture.bag_dref()) : Source.MapRef}
  (Empty)

law fixture_inclusion_refs_distinct:
  for same: {NameFixture.read_map_ref(Fixture.head_inclusion()) == NameFixture.read_map_ref(Fixture.target_inclusion()) : Source.MapRef}
  (Empty)

law fixture_role_cover:
  for +role: Labels.Role(Source.Owner,Source.Maps())
  (Labels.Covered<Source.Owner,Source.Maps(),role>)

law fixture_role_disjoint:
  for same: {Inl{Source.BasicOwner{}} == Inr{Fixture.basic_parent()} : Labels.Role(Source.Owner,Source.Maps())}
  (Empty)

law fixture_user_reserved_rejected:
  for +owner: Source.Owner
  for +user: Family.OriginAt(Source.Owner,Source.family(),owner,Syntax.User{})
  for reserved: Reserved.At(Source.Owner,Expected.heads(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),NameFixture.code()),owner)
  (Empty)

law fixture_graph_valid:
  (Graph.ShapeValid(Source.Owner,Source.Maps(),Roles.graph(Source.Owner,Source.Owner,Source.family(),Source.roles())))

law observations:
  ({Comparison.main() == [1n,4n,3n,6n,4n,1n,1n,1n,1n,0n] : List<&2,Nat>})
