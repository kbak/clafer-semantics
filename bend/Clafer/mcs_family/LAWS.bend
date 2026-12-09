import Base
import ./Reference.bend as ImplReference
import ../shape/Roles.bend as ReferenceRoles
import ./Family.bend as ImplFamily
import ../syntax/Data.bend as FamilySyntax
import ../../DPGraph/semantic/Function.bend as FamilyFn
import ./Rank.bend as ImplRank
import ./WellFormed.bend as ImplWellFormed
import ./Shared.bend as ImplShared
import ./Occurrence.bend as ImplOccurrence
import ./Roles.bend as ImplRoles
import ../../DPGraph/semantic/Graph.bend as RolesGraph
import ./Canonical.bend as ImplCanonical
import ./Cojoining.bend as CanonicalCojoining
import ./Inclusions.bend as ImplInclusions
import ../../FormalCD/structure/Metadata.bend as InclusionsMetadata
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index
import ../../FormalCD/structure/Name.bend as Name
import ../shape/Slots.bend as Slots
import ../syntax/Defaults.bend as Defaults
import ../syntax/Kinds.bend as Kinds
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Fixture.bend as Fixture
import ./GuardFixture.bend as GuardFixture
import ./Live.bend as Live
import ./MovedFixture.bend as MovedFixture
import ./PositiveFixture.bend as PositiveFixture
import ./RoleFixture.bend as RoleFixture
import ./SourceFixture.bend as SourceFixture


# Exact resolved MCS families, occurrence graphs and canonical cojoining.
# [proof->req~clafer-mcs-disciplines~1]
law reference_target_iff:
  for -C: Data
  for +reference: ImplReference.Reference<C>
  ({ImplReference.present(C,ImplReference.target(C,reference)) == ReferenceRoles.reference(ImplReference.kind(C,reference)) : Bool})

# [proof->req~clafer-compile-group-data~1]
law family_group_observation:
  for -C: Data
  for +code: ImplFamily.Code<C>
  for +c: C
  for +actual: ImplFamily.Row<C>
  for same: FamilyFn.At(C,ImplFamily.Row<C>,ImplFamily.rows(C,code),c,actual)
  (FamilyFn.At(C,FamilySyntax.GroupMultiplicity,ImplFamily.groups(C,code),c,ImplFamily.group(C,actual)))

# [proof->req~clafer-mcs-disciplines~1]
law rank_no_self:
  for -C: Data
  for +next: FamilyFn.Code<C,Maybe<&2,C>>
  for ranked: ImplRank.Ranked<C,next>
  for +c: C
  for self: FamilyFn.At(C,Maybe<&2,C>,next,c,Some{c})
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
law wellformed_no_self_parent:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for valid: ImplWellFormed.WellFormed<C,family>
  for +c: C
  for self: ImplFamily.ParentAt(C,family,c,Some{c})
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
law wellformed_no_self_super:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for valid: ImplWellFormed.WellFormed<C,family>
  for +c: C
  for self: ImplFamily.SuperAt(C,family,c,Some{c})
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
law shared_sub_role:
  for -P: Data
  for -Q: Data
  for -R: Data
  for -S: Data
  for +slot: ImplShared.Class<P,Q,R,S>
  ({ReferenceRoles.class_role(P,R,ImplShared.sub(P,Q,R,S,slot)) == ImplShared.role(P,Q,R,S,slot) : ReferenceRoles.ClassRole})

# [proof->req~clafer-mcs-disciplines~1]
law shared_super_role:
  for -P: Data
  for -Q: Data
  for -R: Data
  for -S: Data
  for +slot: ImplShared.Class<P,Q,R,S>
  ({ReferenceRoles.class_role(Q,S,ImplShared.sup(P,Q,R,S,slot)) == ImplShared.role(P,Q,R,S,slot) : ReferenceRoles.ClassRole})

# [proof->req~clafer-mcs-disciplines~1]
law occurrence_owner_unique:
  for -C: Data
  for -family: ImplFamily.Code<C>
  for -first: ImplOccurrence.MapId<C,family>
  for -second: ImplOccurrence.MapId<C,family>
  for same: {first == second : ImplOccurrence.MapId<C,family>}
  ({ImplOccurrence.owner(C,family,first) == ImplOccurrence.owner(C,family,second) : C})

# [proof->req~clafer-mcs-disciplines~1]
law roles_local_graph_valid:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for -c: C
  (RolesGraph.ShapeValid(ImplFamily.Classes(C,family,c),ImplFamily.Maps(C,family,c),ImplRoles.local_graph(C,family,c)))

# [proof->req~clafer-mcs-disciplines~1]
law roles_binding_at:
  for -C: Data
  for -V: Data
  for +family: ImplFamily.Code<C>
  for +roles: ImplRoles.Code<C,V,family>
  for +c: C
  for +slot: ImplFamily.Maps(C,family,c)
  (RolesGraph.EdgeAt(ImplFamily.Classes(C,family,c),ImplFamily.Maps(C,family,c),V,ImplOccurrence.MapId<C,family>,ImplRoles.local_graph(C,family,c),ImplRoles.graph(C,V,family,roles),ImplRoles.binding(C,V,family,roles,c),slot))

# [proof->req~clafer-mcs-disciplines~1]
law roles_binding_valid:
  for -C: Data
  for -V: Data
  for +family: ImplFamily.Code<C>
  for +roles: ImplRoles.Code<C,V,family>
  for +c: C
  for live: ImplRoles.Live(C,V,family,roles)
  (RolesGraph.Valid(ImplFamily.Classes(C,family,c),ImplFamily.Maps(C,family,c),V,ImplOccurrence.MapId<C,family>,ImplRoles.local_graph(C,family,c),ImplRoles.graph(C,V,family,roles),ImplRoles.binding(C,V,family,roles,c)))

# [proof->req~clafer-mcs-disciplines~1]
law roles_arrow_identity:
  for -C: Data
  for -V: Data
  for +family: ImplFamily.Code<C>
  for +roles: ImplRoles.Code<C,V,family>
  for -first: ImplOccurrence.MapId<C,family>
  for -second: ImplOccurrence.MapId<C,family>
  for +same: {first == second : ImplOccurrence.MapId<C,family>}
  (ImplRoles.SameEndpoints(V,ImplOccurrence.MapId<C,family>,ImplRoles.graph(C,V,family,roles),first,second))

# [proof->req~clafer-mcs-disciplines~1]
law live_endpoints:
  for -C: Data
  for -V: Data
  for +family: ImplFamily.Code<C>
  for +roles: ImplRoles.Code<C,V,family>
  for source_rows: ImplFamily.Live(C,family)
  for source_slots: ImplRoles.Live(C,V,family,roles)
  for target_rows: ImplFamily.Live(C,family)
  for target_slots: ImplRoles.Live(C,V,family,roles)
  (ImplRoles.Endpoints(C,V,family,roles))

# [proof->req~clafer-mcs-disciplines~1]
law canonical_parent:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for +c: C
  for +p: C
  for parent: ImplFamily.ParentAt(C,family,c,Some{p})
  for +slot: ImplFamily.Classes(C,family,c)
  for source: CanonicalCojoining.RoleAt(C,family,c,slot,ReferenceRoles.SourceRole{})
  (CanonicalCojoining.SameVertices(C,C,family,ImplCanonical.code(C,family),c,slot,p,ImplRoles.head(C,family,p)))

# [proof->req~clafer-mcs-disciplines~1]
law canonical_target:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for +c: C
  for +t: C
  for target: ImplFamily.TargetAt(C,family,c,Some{t})
  for +slot: ImplFamily.Classes(C,family,c)
  for selected: CanonicalCojoining.RoleAt(C,family,c,slot,ReferenceRoles.TargetRole{})
  (CanonicalCojoining.SameVertices(C,C,family,ImplCanonical.code(C,family),c,slot,t,ImplRoles.head(C,family,t)))

# [proof->req~clafer-mcs-disciplines~1]
law canonical_cojoining:
  for -C: Data
  for +family: ImplFamily.Code<C>
  (CanonicalCojoining.Cojoining<C,C,family,ImplCanonical.code(C,family)>)

# [proof->req~clafer-mcs-disciplines~1]
law canonical_live:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for rows: ImplFamily.Live(C,family)
  (ImplRoles.Live(C,C,family,ImplCanonical.code(C,family)))

# [proof->req~clafer-mcs-disciplines~1]
law canonical_endpoints:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for source_rows: ImplFamily.Live(C,family)
  for source_slots: ImplFamily.Live(C,family)
  for target_rows: ImplFamily.Live(C,family)
  for target_slots: ImplFamily.Live(C,family)
  (ImplRoles.Endpoints(C,C,family,ImplCanonical.code(C,family)))

# [proof->req~clafer-mcs-disciplines~1]
law inclusions_no_super:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for +c: C
  for absent: ImplFamily.SuperAt(C,family,c,None{})
  for at: ImplOccurrence.At(C,family,c)
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
law inclusions_head:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for +c: C
  for +s: C
  for selected: ImplFamily.SuperAt(C,family,c,Some{s})
  (ImplOccurrence.At(C,family,c))

# [proof->req~clafer-mcs-disciplines~1]
law inclusions_head_role:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for +c: C
  for +s: C
  for +selected: ImplFamily.SuperAt(C,family,c,Some{s})
  (ImplInclusions.RoleAt(C,family,c,ImplInclusions.head(C,family,c,s,selected),ReferenceRoles.HeadRole{}))

# [proof->req~clafer-mcs-disciplines~1]
law inclusions_head_owner:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for +c: C
  for +s: C
  for +selected: ImplFamily.SuperAt(C,family,c,Some{s})
  ({ImplOccurrence.owner(C,family,ImplOccurrence.Inclusion{c,ImplInclusions.head(C,family,c,s,selected)}) == c : C})

# [proof->req~clafer-mcs-disciplines~1]
law inclusions_inclusion_mode:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for +c: C
  for +at: ImplOccurrence.At(C,family,c)
  (FamilyFn.At(ImplOccurrence.MapId<C,family>,InclusionsMetadata.Mode,ImplOccurrence.modes(C,family),ImplOccurrence.Inclusion{c,at},InclusionsMetadata.Inclusion{}))

# [proof->req~clafer-mcs-disciplines~1]
law inclusions_ordinary_disjoint:
  for -C: Data
  for -family: ImplFamily.Code<C>
  for -c: C
  for -slot: ImplFamily.Maps(C,family,c)
  for -d: C
  for -included: ImplOccurrence.At(C,family,d)
  for same: {ImplOccurrence.Ordinary{c,slot} == ImplOccurrence.Inclusion{d,included} : ImplOccurrence.MapId<C,family>}
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
law inclusions_selected_super:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for +c: C
  for at: ImplOccurrence.At(C,family,c)
  for rows: ImplFamily.Live(C,family)
  (&s: C -> ImplFamily.SuperAt(C,family,c,Some{s}))

# [proof->req~clafer-mcs-disciplines~1]
law inclusions_incidence:
  for -C: Data
  for -V: Data
  for +family: ImplFamily.Code<C>
  for +roles: ImplRoles.Code<C,V,family>
  for +c: C
  for +s: C
  for +selected: ImplFamily.SuperAt(C,family,c,Some{s})
  for +at: ImplOccurrence.At(C,family,c)
  (ImplInclusions.Incidence(C,V,family,roles,c,s,selected,at))

# [proof->req~clafer-mcs-disciplines~1]
law guards_missing_sub_source:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for +c: C
  for +s: C
  for +selected: ImplFamily.SuperAt(C,family,c,Some{s})
  for +at: ImplOccurrence.At(C,family,c)
  for absent: ImplFamily.ParentAt(C,family,c,None{})
  for role: ImplInclusions.RoleAt(C,family,c,at,ReferenceRoles.SourceRole{})
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
law guards_missing_super_source:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for +c: C
  for +s: C
  for +selected: ImplFamily.SuperAt(C,family,c,Some{s})
  for +at: ImplOccurrence.At(C,family,c)
  for absent: ImplFamily.ParentAt(C,family,s,None{})
  for role: ImplInclusions.RoleAt(C,family,c,at,ReferenceRoles.SourceRole{})
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
law guards_missing_sub_target:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for +c: C
  for +s: C
  for +selected: ImplFamily.SuperAt(C,family,c,Some{s})
  for +at: ImplOccurrence.At(C,family,c)
  for absent: ImplFamily.ReferenceAt(C,family,c,ImplReference.Basic{})
  for role: ImplInclusions.RoleAt(C,family,c,at,ReferenceRoles.TargetRole{})
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
law guards_missing_super_target:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for +c: C
  for +s: C
  for +selected: ImplFamily.SuperAt(C,family,c,Some{s})
  for +at: ImplOccurrence.At(C,family,c)
  for absent: ImplFamily.ReferenceAt(C,family,s,ImplReference.Basic{})
  for role: ImplInclusions.RoleAt(C,family,c,at,ReferenceRoles.TargetRole{})
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
law consequences_root_no_maps:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for valid: ImplWellFormed.WellFormed<C,family>
  for map: ImplFamily.Maps(C,family,ImplFamily.root(C,family))
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
law consequences_root_has_head:
  for -C: Data
  for +family: ImplFamily.Code<C>
  (ImplFamily.Classes(C,family,ImplFamily.root(C,family)))

# [proof->req~clafer-mcs-disciplines~1]
law consequences_primitive_no_target:
  for -C: Data
  for +family: ImplFamily.Code<C>
  for valid: ImplWellFormed.WellFormed<C,family>
  for +c: C
  for +d: FamilySyntax.PrimitiveDomain
  for selected: ImplFamily.OriginAt(C,family,c,FamilySyntax.Primitive{d})
  for +slot: ImplFamily.Classes(C,family,c)
  for target: CanonicalCojoining.RoleAt(C,family,c,slot,ReferenceRoles.TargetRole{})
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
law consequences_primitive_cojoins_root:
  for -C: Data
  for -V: Data
  for +family: ImplFamily.Code<C>
  for +roles: ImplRoles.Code<C,V,family>
  for valid: ImplWellFormed.WellFormed<C,family>
  for cojoining: CanonicalCojoining.Cojoining<C,V,family,roles>
  for +c: C
  for +d: FamilySyntax.PrimitiveDomain
  for selected: ImplFamily.OriginAt(C,family,c,FamilySyntax.Primitive{d})
  (&slot: ImplFamily.Classes(C,family,c) -> (CanonicalCojoining.RoleAt(C,family,c,slot,ReferenceRoles.SourceRole{}) & CanonicalCojoining.SameVertices(C,V,family,roles,c,slot,ImplFamily.root(C,family),ImplRoles.head(C,family,ImplFamily.root(C,family)))))



law candidate_cojoining:
  (CanonicalCojoining.Cojoining<Nat,Nat,SourceFixture.family(),RoleFixture.roles()>)

law sourcefixture_live:
  (ImplFamily.Live(Nat,SourceFixture.family()))

law sourcefixture_cycle:
  ((ImplFamily.ReferenceAt(Nat,SourceFixture.family(),1n,ImplReference.Set{2n}) & ImplFamily.ReferenceAt(Nat,SourceFixture.family(),2n,ImplReference.Set{1n})))

law sourcefixture_group_retained:
  for +owner: Nat
  ({ImplFamily.group(Nat,SourceFixture.row(owner)) == SourceFixture.group() : FamilySyntax.GroupMultiplicity})

law positivefixture_valid:
  (ImplWellFormed.WellFormed<Nat,SourceFixture.family()>)

law rolefixture_live:
  (ImplRoles.Live(Nat,Nat,SourceFixture.family(),RoleFixture.roles()))

law rolefixture_endpoints:
  (RolesGraph.ShapeValid(Nat,ImplOccurrence.MapId<Nat,SourceFixture.family()>,RoleFixture.shape()))

law rolefixture_local_valid:
  for +owner: Nat
  (RolesGraph.Valid(ImplFamily.Classes(Nat,SourceFixture.family(),owner),ImplFamily.Maps(Nat,SourceFixture.family(),owner),Nat,ImplOccurrence.MapId<Nat,SourceFixture.family()>,ImplRoles.local_graph(Nat,SourceFixture.family(),owner),RoleFixture.shape(),ImplRoles.binding(Nat,Nat,SourceFixture.family(),RoleFixture.roles(),owner)))

law movedfixture_endpoints:
  (RolesGraph.ShapeValid(Nat,ImplOccurrence.MapId<Nat,SourceFixture.family()>,ImplRoles.graph(Nat,Nat,SourceFixture.family(),MovedFixture.code())))

law movedfixture_rejected:
  for proof: CanonicalCojoining.Cojoining<Nat,Nat,SourceFixture.family(),MovedFixture.code()>
  (Empty)

law guardfixture_head_only:
  for +slot: ImplOccurrence.At(Bool,GuardFixture.family(),False{})
  ({slot == ImplOccurrence.SelectedBox{ImplShared.Head{}} : ImplOccurrence.At(Bool,GuardFixture.family(),False{})})

law guardfixture_super_head_only:
  for +slot: ImplOccurrence.At(Bool,GuardFixture.reverse_family(),False{})
  ({slot == ImplOccurrence.SelectedBox{ImplShared.Head{}} : ImplOccurrence.At(Bool,GuardFixture.reverse_family(),False{})})

law guardfixture_cojoining:
  (CanonicalCojoining.Cojoining<Bool,Bool,GuardFixture.family(),ImplCanonical.code(Bool,GuardFixture.family())>)

law guardfixture_endpoints:
  (({ImplRoles.source_function(Bool,Bool,False{},GuardFixture.row,c => slot => ImplCanonical.vertex(Bool,False{},GuardFixture.row,c,slot),ImplOccurrence.Inclusion{False{},ImplOccurrence.SelectedBox{ImplShared.Head{}}}) == False{} : Bool} & {ImplRoles.target_function(Bool,Bool,False{},GuardFixture.row,c => slot => ImplCanonical.vertex(Bool,False{},GuardFixture.row,c,slot),ImplOccurrence.Inclusion{False{},ImplOccurrence.SelectedBox{ImplShared.Head{}}}) == True{} : Bool}))

law fixture_cojoining:
  (CanonicalCojoining.Cojoining<Nat,Nat,SourceFixture.family(),ImplCanonical.code(Nat,SourceFixture.family())>)

law fixture_endpoints:
  (RolesGraph.ShapeValid(Nat,ImplOccurrence.MapId<Nat,SourceFixture.family()>,Fixture.graph()))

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
  for slot: ImplOccurrence.At(Nat,SourceFixture.family(),1n)
  (Empty)

law fixture_root_no_maps:
  for slot: ImplFamily.Maps(Nat,SourceFixture.family(),0n)
  (Empty)

law fixture_inclusion_mode:
  ({Fixture.observed_mode(RoleFixture.head_inclusion()) == InclusionsMetadata.Inclusion{} : InclusionsMetadata.Mode})

law fixture_ordinary_owner:
  ({ImplOccurrence.owner(Nat,SourceFixture.family(),RoleFixture.head_map()) == 1n : Nat})

law fixture_inclusion_owner:
  ({ImplOccurrence.owner(Nat,SourceFixture.family(),RoleFixture.head_inclusion()) == 2n : Nat})

law fixture_parallel_endpoints:
  (({Fixture.source(RoleFixture.target_map()) == Fixture.source(Fixture.parallel_map()) : Nat} & {Fixture.target(RoleFixture.target_map()) == Fixture.target(Fixture.parallel_map()) : Nat}))

law fixture_parallel_distinct:
  for same: {RoleFixture.target_map() == Fixture.parallel_map() : ImplOccurrence.MapId<Nat,SourceFixture.family()>}
  (Empty)

law observations:
  ({Comparison.main() == [1n,1n,25n,2n,1n,0n,0n,1n,2n,2n,1n,0n] : List<&2,Nat>})
