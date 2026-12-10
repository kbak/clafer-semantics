import Base
import ./Code.bend as ImplCode
import ../../DPGraph/semantic/Function.bend as CodeFn
import ../../FormalCD/structure/Name.bend as CodeName
import ./Naming.bend as ImplNaming
import ./Expected.bend as NamingExpected
import ../mcs_family/Family.bend as NamingFamily
import ../mcs_family/Occurrence.bend as NamingOccurrence
import ../mcs_family/Roles.bend as NamingRoles
import ./Facts.bend as ImplFacts
import ../shape/Roles.bend as FactsLocal
import ../syntax/Data.bend as FactsSyntax
import ./Reserved.bend as ImplReserved
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Shared.bend as Shared
import ../shape/Slots.bend as Slots
import ../shape_diagram/Names.bend as Names
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Fixture.bend as Fixture
import ./MovedFixture.bend as Moved
import ./NameFixture.bend as NameFixture
import ./NegativeFixture.bend as NegativeFixture
import ./PositiveFixture.bend as PositiveFixture
import ./SourceFixture.bend as Source


# Complete MCS naming, original role projections and independent referents.
# [proof->req~clafer-mcs-metamodel~1]
law code_role_cover:
  for -V: Data
  for -E: Data
  for +role: ImplCode.Role(V,E)
  (ImplCode.Covered<V,E,role>)

# [proof->req~clafer-mcs-metamodel~1]
law code_role_disjoint:
  for -V: Data
  for -E: Data
  for +v: V
  for +e: E
  for equal: {Inl{v} == Inr{e} : ImplCode.Role(V,E)}
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
law code_class_label:
  for -V: Data
  for -E: Data
  for -ClassRef: Data
  for -MapRef: Data
  for +code: ImplCode.Code<V,E,ClassRef,MapRef>
  for +v: V
  for +name: CodeName.Name
  for observed: CodeFn.At(V,CodeName.Name,ImplCode.class_names(V,E,ClassRef,MapRef,code),v,name)
  (CodeFn.At(ImplCode.Role(V,E),CodeName.Name,ImplCode.labels(V,E,ClassRef,MapRef,code),Inl{v},name))

# [proof->req~clafer-mcs-disciplines~1]
law code_map_label:
  for -V: Data
  for -E: Data
  for -ClassRef: Data
  for -MapRef: Data
  for +code: ImplCode.Code<V,E,ClassRef,MapRef>
  for +e: E
  for +name: CodeName.Name
  for observed: CodeFn.At(E,CodeName.Name,ImplCode.map_names(V,E,ClassRef,MapRef,code),e,name)
  (CodeFn.At(ImplCode.Role(V,E),CodeName.Name,ImplCode.labels(V,E,ClassRef,MapRef,code),Inr{e},name))

# [proof->req~clafer-mcs-disciplines~1]
law code_live:
  for -V: Data
  for -E: Data
  for -ClassRef: Data
  for -MapRef: Data
  for +code: ImplCode.Code<V,E,ClassRef,MapRef>
  for classes: CodeFn.Realizes(V,CodeName.Name,ImplCode.class_names(V,E,ClassRef,MapRef,code))
  for maps: CodeFn.Realizes(E,CodeName.Name,ImplCode.map_names(V,E,ClassRef,MapRef,code))
  (CodeFn.Realizes(ImplCode.Role(V,E),CodeName.Name,ImplCode.labels(V,E,ClassRef,MapRef,code)))

# [proof->req~clafer-mcs-disciplines~1]
law naming_ordinary:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: NamingFamily.Code<C>
  for +roles: NamingRoles.Code<C,V,family>
  for +labels: ImplCode.Code<V,NamingOccurrence.MapId<C,family>,CR,MR>
  for +c: C
  for +map: NamingFamily.Maps(C,family,c)
  for proof: ImplNaming.Ordinary<C,V,CR,MR,family,roles,labels,c>
  (NamingExpected.OrdinaryAt(C,V,CR,MR,family,roles,labels,c,map,NamingExpected.role(C,family,c,map)))

# [proof->req~clafer-mcs-disciplines~1]
law naming_ordinary_name:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: NamingFamily.Code<C>
  for +roles: NamingRoles.Code<C,V,family>
  for +labels: ImplCode.Code<V,NamingOccurrence.MapId<C,family>,CR,MR>
  for naming: ImplNaming.Naming<C,V,CR,MR,family,roles,labels>
  for +c: C
  for +map: NamingFamily.Maps(C,family,c)
  (NamingExpected.OrdinaryAt(C,V,CR,MR,family,roles,labels,c,map,NamingExpected.role(C,family,c,map)))

# [proof->req~clafer-mcs-disciplines~1]
law facts_head_name:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: NamingFamily.Code<C>
  for +roles: NamingRoles.Code<C,V,family>
  for +labels: ImplCode.Code<V,NamingOccurrence.MapId<C,family>,CR,MR>
  for naming: ImplNaming.Naming<C,V,CR,MR,family,roles,labels>
  for +c: C
  (NamingExpected.SameAt(C,NamingExpected.heads(C,V,CR,MR,family,roles,labels),NamingExpected.family_names(C,family),c))

# [proof->req~clafer-mcs-disciplines~1]
law facts_inclusion_name:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: NamingFamily.Code<C>
  for +roles: NamingRoles.Code<C,V,family>
  for +labels: ImplCode.Code<V,NamingOccurrence.MapId<C,family>,CR,MR>
  for naming: ImplNaming.Naming<C,V,CR,MR,family,roles,labels>
  for +c: C
  for +slot: NamingOccurrence.At(C,family,c)
  (NamingExpected.InclusionAt(C,V,CR,MR,family,labels,c,slot))

# [proof->req~clafer-mcs-disciplines~1]
law facts_sing_forward:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: NamingFamily.Code<C>
  for +roles: NamingRoles.Code<C,V,family>
  for +labels: ImplCode.Code<V,NamingOccurrence.MapId<C,family>,CR,MR>
  for naming: ImplNaming.Naming<C,V,CR,MR,family,roles,labels>
  for +c: C
  for given: NamingFamily.OriginAt(C,family,c,FactsSyntax.SyntheticRoot{})
  (NamingExpected.TextAt(C,NamingExpected.heads(C,V,CR,MR,family,roles,labels),c,"Sing"))

# [proof->req~clafer-mcs-disciplines~1]
law facts_sing_backward:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: NamingFamily.Code<C>
  for +roles: NamingRoles.Code<C,V,family>
  for +labels: ImplCode.Code<V,NamingOccurrence.MapId<C,family>,CR,MR>
  for naming: ImplNaming.Naming<C,V,CR,MR,family,roles,labels>
  for +c: C
  for given: NamingExpected.TextAt(C,NamingExpected.heads(C,V,CR,MR,family,roles,labels),c,"Sing")
  (NamingFamily.OriginAt(C,family,c,FactsSyntax.SyntheticRoot{}))

# [proof->req~clafer-mcs-disciplines~1]
law facts_primitive_forward:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: NamingFamily.Code<C>
  for +roles: NamingRoles.Code<C,V,family>
  for +labels: ImplCode.Code<V,NamingOccurrence.MapId<C,family>,CR,MR>
  for naming: ImplNaming.Naming<C,V,CR,MR,family,roles,labels>
  for +c: C
  for +domain: FactsSyntax.PrimitiveDomain
  for given: NamingFamily.OriginAt(C,family,c,FactsSyntax.Primitive{domain})
  (NamingExpected.TextAt(C,NamingExpected.heads(C,V,CR,MR,family,roles,labels),c,CodeName.text(FactsSyntax.primitive_name(domain))))

# [proof->req~clafer-mcs-disciplines~1]
law facts_primitive_backward:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: NamingFamily.Code<C>
  for +roles: NamingRoles.Code<C,V,family>
  for +labels: ImplCode.Code<V,NamingOccurrence.MapId<C,family>,CR,MR>
  for naming: ImplNaming.Naming<C,V,CR,MR,family,roles,labels>
  for +c: C
  for +domain: FactsSyntax.PrimitiveDomain
  for given: NamingExpected.TextAt(C,NamingExpected.heads(C,V,CR,MR,family,roles,labels),c,CodeName.text(FactsSyntax.primitive_name(domain)))
  (NamingFamily.OriginAt(C,family,c,FactsSyntax.Primitive{domain}))

# [proof->req~clafer-mcs-disciplines~1]
law facts_target_name_via_head:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: NamingFamily.Code<C>
  for +roles: NamingRoles.Code<C,V,family>
  for +labels: ImplCode.Code<V,NamingOccurrence.MapId<C,family>,CR,MR>
  for naming: ImplNaming.Naming<C,V,CR,MR,family,roles,labels>
  for +c: C
  for +target: NamingFamily.Maps(C,family,c)
  for +head: NamingFamily.Maps(C,family,c)
  for target_role: NamingExpected.RoleAt(C,family,c,target,FactsLocal.TargetArrow{})
  for head_role: NamingExpected.RoleAt(C,family,c,head,FactsLocal.HeadArrow{})
  (ImplFacts.TargetViaHead(C,family,ImplCode.map_names(V,NamingOccurrence.MapId<C,family>,CR,MR,labels),c,target,head))

# [proof->req~clafer-mcs-disciplines~1]
law reserved_users:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: NamingFamily.Code<C>
  for +roles: NamingRoles.Code<C,V,family>
  for +labels: ImplCode.Code<V,NamingOccurrence.MapId<C,family>,CR,MR>
  for naming: ImplNaming.Naming<C,V,CR,MR,family,roles,labels>
  for +c: C
  for +user: NamingFamily.OriginAt(C,family,c,FactsSyntax.User{})
  (((NamingExpected.TextAt(C,NamingExpected.heads(C,V,CR,MR,family,roles,labels),c,"Sing") -> Empty) &
     (@+domain: FactsSyntax.PrimitiveDomain -> NamingExpected.TextAt(C,NamingExpected.heads(C,V,CR,MR,family,roles,labels),c,CodeName.text(FactsSyntax.primitive_name(domain))) -> Empty)))

# [proof->req~clafer-mcs-disciplines~1]
law reserved_reserved_names_exclude_users:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: NamingFamily.Code<C>
  for +roles: NamingRoles.Code<C,V,family>
  for +labels: ImplCode.Code<V,NamingOccurrence.MapId<C,family>,CR,MR>
  for naming: ImplNaming.Naming<C,V,CR,MR,family,roles,labels>
  for +c: C
  for +user: NamingFamily.OriginAt(C,family,c,FactsSyntax.User{})
  for reserved: ImplReserved.At(C,NamingExpected.heads(C,V,CR,MR,family,roles,labels),c)
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
law target_head_for_target:
  for -C: Data
  for +family: NamingFamily.Code<C>
  for +c: C
  for +target: NamingFamily.Maps(C,family,c)
  for tag: NamingExpected.RoleAt(C,family,c,target,FactsLocal.TargetArrow{})
  (&head: NamingFamily.Maps(C,family,c) -> NamingExpected.RoleAt(C,family,c,head,FactsLocal.HeadArrow{}))

# [proof->req~clafer-mcs-disciplines~1]
law target_target_name_via_actual_head:
  for -C: Data
  for -V: Data
  for -CR: Data
  for -MR: Data
  for +family: NamingFamily.Code<C>
  for +roles: NamingRoles.Code<C,V,family>
  for +labels: ImplCode.Code<V,NamingOccurrence.MapId<C,family>,CR,MR>
  for naming: ImplNaming.Naming<C,V,CR,MR,family,roles,labels>
  for +c: C
  for +target: NamingFamily.Maps(C,family,c)
  for +tag: NamingExpected.RoleAt(C,family,c,target,FactsLocal.TargetArrow{})
  (&head: NamingFamily.Maps(C,family,c) -> (NamingExpected.RoleAt(C,family,c,head,FactsLocal.HeadArrow{}) & ImplFacts.TargetViaHead(C,family,ImplCode.map_names(V,NamingOccurrence.MapId<C,family>,CR,MR,labels),c,target,head)))



law candidate_naming:
  (ImplNaming.Naming<Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Candidate.code()>)

law namefixture_class_live:
  (CodeFn.Realizes(Source.Owner,CodeName.Name,ImplCode.class_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law namefixture_map_live:
  (CodeFn.Realizes(Source.Maps(),CodeName.Name,ImplCode.map_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law namefixture_class_ref_live:
  (CodeFn.Realizes(Source.Owner,Source.ClassRef,ImplCode.class_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law namefixture_map_ref_live:
  (CodeFn.Realizes(Source.Maps(),Source.MapRef,ImplCode.map_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law namefixture_role_live:
  (CodeFn.Realizes(ImplCode.Role(Source.Owner,Source.Maps()),CodeName.Name,ImplCode.labels(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law namefixture_role_class:
  for +owner: Source.Owner
  (CodeName.Same(NameFixture.read_role(Inl{owner}),NameFixture.read_class(owner)))

law namefixture_role_map:
  for +edge: Source.Maps()
  (CodeName.Same(NameFixture.read_role(Inr{edge}),NameFixture.read_map(edge)))

law positivefixture_sing_forward:
  for +owner: Source.Owner
  for same: NamingFamily.OriginAt(Source.Owner,Source.family(),owner,FactsSyntax.SyntheticRoot{})
  (CodeName.Same(Source.name(owner),CodeName.Name{"Sing",{==}}))

law positivefixture_sing_backward:
  for +owner: Source.Owner
  for same: CodeName.Same(Source.name(owner),CodeName.Name{"Sing",{==}})
  (NamingFamily.OriginAt(Source.Owner,Source.family(),owner,FactsSyntax.SyntheticRoot{}))

law positivefixture_primitive_forward:
  for +owner: Source.Owner
  for +domain: FactsSyntax.PrimitiveDomain
  for same: NamingFamily.OriginAt(Source.Owner,Source.family(),owner,FactsSyntax.Primitive{domain})
  (CodeName.Same(Source.name(owner),FactsSyntax.primitive_name(domain)))

law positivefixture_primitive_backward:
  for +owner: Source.Owner
  for +domain: FactsSyntax.PrimitiveDomain
  for same: CodeName.Same(Source.name(owner),FactsSyntax.primitive_name(domain))
  (NamingFamily.OriginAt(Source.Owner,Source.family(),owner,FactsSyntax.Primitive{domain}))

law positivefixture_valid:
  (ImplNaming.Naming<Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),NameFixture.code()>)

law candidate_class_refs_retained:
  for +choice: Bool
  (CodeFn.Same(Source.Owner,Source.ClassRef,ImplCode.class_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Candidate.code_at(choice)),ImplCode.class_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law candidate_map_refs_retained:
  for +choice: Bool
  (CodeFn.Same(Source.Maps(),Source.MapRef,ImplCode.map_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Candidate.code_at(choice)),ImplCode.map_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law candidate_class_names_retained:
  for +choice: Bool
  (CodeFn.Same(Source.Owner,CodeName.Name,ImplCode.class_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,Candidate.code_at(choice)),ImplCode.class_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,NameFixture.code())))

law negativefixture_moved_rejected:
  for proof: ImplNaming.Naming<Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Moved.code()>
  (Empty)

law fixture_parent_names:
  (CodeName.Same(NameFixture.read_map(Fixture.basic_parent()),NameFixture.read_map(Fixture.set_parent())))

law fixture_dref_names:
  (CodeName.Same(NameFixture.read_map(Fixture.set_dref()),NameFixture.read_map(Fixture.bag_dref())))

law fixture_inclusion_names:
  (CodeName.Same(NameFixture.read_map(Fixture.head_inclusion()),NameFixture.read_map(Fixture.target_inclusion())))

law fixture_class_names:
  (CodeName.Same(NameFixture.read_class(Source.BasicOwner{}),NameFixture.read_class(Source.SetOwner{})))

law fixture_unicode_target:
  (CodeName.Same(NameFixture.read_map(Fixture.set_target()),CodeName.Name{"相机📷*",{==}}))

law fixture_target_via_head:
  ({CodeName.text(NameFixture.read_map(Fixture.set_target())) == String.append(CodeName.text(NameFixture.read_map(Fixture.set_head())),"*") : String})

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
  for +role: ImplCode.Role(Source.Owner,Source.Maps())
  (ImplCode.Covered<Source.Owner,Source.Maps(),role>)

law fixture_role_disjoint:
  for same: {Inl{Source.BasicOwner{}} == Inr{Fixture.basic_parent()} : ImplCode.Role(Source.Owner,Source.Maps())}
  (Empty)

law fixture_user_reserved_rejected:
  for +owner: Source.Owner
  for +user: NamingFamily.OriginAt(Source.Owner,Source.family(),owner,FactsSyntax.User{})
  for reserved: ImplReserved.At(Source.Owner,NamingExpected.heads(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),NameFixture.code()),owner)
  (Empty)

law fixture_graph_valid:
  (Graph.ShapeValid(Source.Owner,Source.Maps(),NamingRoles.graph(Source.Owner,Source.Owner,Source.family(),Source.roles())))

law observations:
  ({Comparison.main() == [1n,4n,3n,6n,4n,1n,1n,1n,1n,0n] : List<&2,Nat>})
