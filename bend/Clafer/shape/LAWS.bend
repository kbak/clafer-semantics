import Base
import ./Roles.bend as ImplRoles
import ../syntax/Data.bend as RolesSyntax
import ./Slots.bend as RolesSlots
import ../../FormalCD/structure/Metadata.bend as RolesMetadata
import ../../DPGraph/semantic/Graph.bend as RolesGraph
import ./Indexing.bend as ImplIndexing
import ../../DPGraph/signature/Index.bend as IndexingIndex
import ./Recipe.bend as ImplRecipe
import ../syntax/Context.bend as RecipeContext
import ../syntax/Traversal.bend as RecipeTraversal
import ../../FormalCD/structure/Name.bend as RecipeName
import ../../DPGraph/signature/Vocabulary.bend as RecipeVocabulary
import ./Realization.bend as ImplRealization
import ../../DPGraph/semantic/Function.bend as RealizationFn
import ./Shared.bend as ImplShared
import ./Inclusions.bend as ImplInclusions
import ../../DPGraph/semantic/Diagram.bend as InclusionsDiagram
import ../../FormalCD/structure/Arrow.bend as InclusionsArrow
import ../../FormalCD/structure/Raw.bend as InclusionsRaw
import ../../FormalCD/structure/Supported.bend as InclusionsSupported
import ../../FormalCD/vocabulary/Code.bend as InclusionsVocabulary
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Arity.bend as Arity
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Fixture.bend as Fixture
import ./Presence.bend as Presence
import ./RealizationFixture.bend as RealizationFixture
import ./TargetFixture.bend as TargetFixture


# Exact individual Shape roles, full realizations and inherited inclusion families.
# [proof->req~clafer-individual-shapes~1]
law roles_graph_valid:
  for -kind: RolesSyntax.DeclKind
  for -parent: Bool
  (RolesGraph.ShapeValid(ImplRoles.Class(kind,parent),ImplRoles.Maps(kind,parent),ImplRoles.graph(kind,parent)))

# [proof->req~clafer-individual-shapes~1]
law roles_source_incidence:
  for -P: Data
  for -R: Data
  for +edge: RolesSlots.MapSlots<P,R>
  ({ImplRoles.class_role(P,R,RolesSlots.source(P,R,edge)) == ImplRoles.source_role(ImplRoles.map_role(P,R,edge)) : ImplRoles.ClassRole})

# [proof->req~clafer-individual-shapes~1]
law roles_target_incidence:
  for -P: Data
  for -R: Data
  for +edge: RolesSlots.MapSlots<P,R>
  ({ImplRoles.class_role(P,R,RolesSlots.target(P,R,edge)) == ImplRoles.target_role(ImplRoles.map_role(P,R,edge)) : ImplRoles.ClassRole})

# [proof->req~clafer-individual-shapes~1]
law roles_bag_target:
  ({ImplRoles.mode(RolesSyntax.ReferenceBag{},ImplRoles.TargetArrow{}) == RolesMetadata.Bag{} : RolesMetadata.Mode})

# [proof->req~clafer-individual-shapes~1]
law roles_set_ordinary:
  for +role: ImplRoles.MapRole
  ({ImplRoles.mode(RolesSyntax.ReferenceSet{},role) == RolesMetadata.Ordinary{} : RolesMetadata.Mode})

# [proof->req~clafer-individual-shapes~1]
law roles_bag_dereference:
  ({ImplRoles.mode(RolesSyntax.ReferenceBag{},ImplRoles.DereferenceArrow{}) == RolesMetadata.Ordinary{} : RolesMetadata.Mode})

# [proof->req~clafer-finite-traversal~1]
law indexing_class_roundtrip:
  for +parent: Bool
  for +reference: Bool
  for +role: RolesSlots.Class(parent,reference)
  ({ImplIndexing.class_at(parent,reference,ImplIndexing.class_index(parent,reference,role)) == role : RolesSlots.Class(parent,reference)})

# [proof->req~clafer-finite-traversal~1]
law indexing_class_position:
  for +parent: Bool
  for +reference: Bool
  for +i: IndexingIndex.At(RolesSlots.classes(parent,reference))
  ({ImplIndexing.class_index(parent,reference,ImplIndexing.class_at(parent,reference,i)) == i : IndexingIndex.At(RolesSlots.classes(parent,reference))})

# [proof->req~clafer-finite-traversal~1]
law indexing_map_roundtrip:
  for +parent: Bool
  for +reference: Bool
  for +role: RolesSlots.Maps(parent,reference)
  ({ImplIndexing.map_at(parent,reference,ImplIndexing.map_index(parent,reference,role)) == role : RolesSlots.Maps(parent,reference)})

# [proof->req~clafer-finite-traversal~1]
law indexing_map_position:
  for +parent: Bool
  for +reference: Bool
  for +i: IndexingIndex.At(RolesSlots.maps(parent,reference))
  ({ImplIndexing.map_index(parent,reference,ImplIndexing.map_at(parent,reference,i)) == i : IndexingIndex.At(RolesSlots.maps(parent,reference))})

# [proof->req~clafer-individual-shapes~1]
law presence_class_present:
  for +kind: RolesSyntax.DeclKind
  for +parent: Bool
  for +role: ImplRoles.Class(kind,parent)
  ({ImplRoles.class_present(kind,parent,ImplRoles.class_role(RolesSlots.Enabled(parent),RolesSlots.Enabled(ImplRoles.reference(kind)),role)) == True{} : Bool})

# [proof->req~clafer-individual-shapes~1]
law presence_map_present:
  for +kind: RolesSyntax.DeclKind
  for +parent: Bool
  for +role: ImplRoles.Maps(kind,parent)
  ({ImplRoles.map_present(kind,parent,ImplRoles.map_role(RolesSlots.Enabled(parent),RolesSlots.Enabled(ImplRoles.reference(kind)),role)) == True{} : Bool})

# [proof->req~clafer-individual-shapes~1]
law presence_no_basic_target:
  for +parent: Bool
  for +role: ImplRoles.Class(RolesSyntax.Basic{},parent)
  ({ImplRoles.class_role(RolesSlots.Enabled(parent),Empty,role) == ImplRoles.TargetRole{} : ImplRoles.ClassRole} -> Empty)

# [proof->req~clafer-individual-shapes~1]
law presence_no_parent_source:
  for +kind: RolesSyntax.DeclKind
  for +role: ImplRoles.Class(kind,False{})
  ({ImplRoles.class_role(Empty,RolesSlots.Enabled(ImplRoles.reference(kind)),role) == ImplRoles.SourceRole{} : ImplRoles.ClassRole} -> Empty)

# [proof->req~clafer-individual-shapes~1]
law presence_no_parent_maps:
  for -kind: RolesSyntax.DeclKind
  for +map: ImplRoles.Maps(kind,False{})
  ({ImplRoles.map_role(Empty,RolesSlots.Enabled(ImplRoles.reference(kind)),map) == ImplRoles.DereferenceArrow{} : ImplRoles.MapRole})

# [proof->req~clafer-individual-shapes~1]
law presence_root_only_head:
  for +role: ImplRoles.Class(RolesSyntax.Basic{},False{})
  ({role == ImplRoles.head(RolesSyntax.Basic{},False{}) : ImplRoles.Class(RolesSyntax.Basic{},False{})})

# [proof->req~clafer-individual-shapes~1]
law presence_root_no_maps:
  for map: ImplRoles.Maps(RolesSyntax.Basic{},False{})
  (Empty)

# [proof->req~clafer-individual-shapes~1]
law presence_no_head_from_head:
  for +kind: RolesSyntax.DeclKind
  for +parent: Bool
  for +edge: ImplRoles.Maps(kind,parent)
  for is_arrow: {ImplRoles.map_role(RolesSlots.Enabled(parent),RolesSlots.Enabled(ImplRoles.reference(kind)),edge) == ImplRoles.HeadArrow{} : ImplRoles.MapRole}
  for is_source: {ImplRoles.source(kind,parent,edge) == ImplRoles.head(kind,parent) : ImplRoles.Class(kind,parent)}
  (Empty)

# [proof->req~clafer-individual-shapes~1]
law recipe_head:
  for -code: ImplRecipe.Code
  (ImplRecipe.Classes(code))

# [proof->req~clafer-individual-shapes~1]
law recipe_name_exact:
  for +located: RecipeTraversal.Located
  (RecipeName.Same(ImplRecipe.name(ImplRecipe.decode(located)),RolesSyntax.name(RecipeTraversal.declaration(located))))

# [proof->req~clafer-individual-shapes~1]
law recipe_bounds_exact:
  for +located: RecipeTraversal.Located
  ({ImplRecipe.multiplicity(ImplRecipe.decode(located)) == RolesSyntax.effective_multiplicity(RolesSyntax.multiplicity(RecipeTraversal.declaration(located))) : RecipeVocabulary.Range})

# [proof->req~clafer-individual-shapes~1]
law recipe_parentless_no_source:
  for +located: RecipeTraversal.Located
  for +role: ImplRecipe.Classes(ImplRecipe.decode(located))
  for no_parent: {RecipeTraversal.parent(located) == None{} : Maybe<&2,RecipeContext.DeclId>}
  for is_source: {ImplRoles.class_role(RolesSlots.Enabled(ImplRecipe.parent(ImplRecipe.decode(located))),RolesSlots.Enabled(ImplRoles.reference(ImplRecipe.kind(ImplRecipe.decode(located)))),role) == ImplRoles.SourceRole{} : ImplRoles.ClassRole}
  (Empty)

# [proof->req~clafer-finite-traversal~1]
law recipe_class_roundtrip:
  for +recipe: ImplRecipe.Code
  for +role: ImplRecipe.Classes(recipe)
  ({ImplRecipe.class_at(recipe,ImplRecipe.class_index(recipe,role)) == role : ImplRecipe.Classes(recipe)})

# [proof->req~clafer-finite-traversal~1]
law recipe_map_roundtrip:
  for +recipe: ImplRecipe.Code
  for +role: ImplRecipe.Maps(recipe)
  ({ImplRecipe.map_at(recipe,ImplRecipe.map_index(recipe,role)) == role : ImplRecipe.Maps(recipe)})

# [proof->req~clafer-individual-shapes~1]
law realization_graph_valid:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +recipe: ImplRecipe.Code
  for +target: RolesGraph.Shape<V,E>
  for +metadata: RolesMetadata.Code<V,E,Id>
  for +binding: RolesGraph.Code<ImplRecipe.Classes(recipe),ImplRecipe.Maps(recipe),V,E>
  for valid: ImplRealization.Valid(V,E,Id,recipe,target,metadata,binding)
  (RolesGraph.Valid(ImplRecipe.Classes(recipe),ImplRecipe.Maps(recipe),V,E,ImplRecipe.graph(recipe),target,binding))

# [proof->req~clafer-individual-shapes~1]
law realization_modes:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +recipe: ImplRecipe.Code
  for +target: RolesGraph.Shape<V,E>
  for +metadata: RolesMetadata.Code<V,E,Id>
  for +binding: RolesGraph.Code<ImplRecipe.Classes(recipe),ImplRecipe.Maps(recipe),V,E>
  for valid: ImplRealization.Valid(V,E,Id,recipe,target,metadata,binding)
  (ImplRealization.Modes(V,E,Id,recipe,metadata,binding))

# [proof->req~clafer-individual-shapes~1]
law realization_mode_at:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +recipe: ImplRecipe.Code
  for +metadata: RolesMetadata.Code<V,E,Id>
  for +binding: RolesGraph.Code<ImplRecipe.Classes(recipe),ImplRecipe.Maps(recipe),V,E>
  for +edge: ImplRecipe.Maps(recipe)
  for +mapped: E
  for same: RealizationFn.At(ImplRecipe.Maps(recipe),E,RolesGraph.edge_code(ImplRecipe.Classes(recipe),ImplRecipe.Maps(recipe),V,E,binding),edge,mapped)
  for proof: ImplRealization.Modes(V,E,Id,recipe,metadata,binding)
  (RolesMetadata.ModeAt(V,E,Id,metadata,mapped,ImplRealization.expected(recipe,edge)))

# [proof->req~clafer-individual-shapes~1]
law shared_head:
  for -sub: ImplRecipe.Code
  for -sup: ImplRecipe.Code
  (ImplShared.Class(sub,sup))

# [proof->req~clafer-individual-shapes~1]
law shared_sub_role:
  for +sub: ImplRecipe.Code
  for +sup: ImplRecipe.Code
  for +role: ImplShared.Class(sub,sup)
  ({ImplRoles.class_role(RolesSlots.Enabled(ImplRecipe.parent(sub)),RolesSlots.Enabled(ImplRoles.reference(ImplRecipe.kind(sub))),ImplShared.subclass(sub,sup,role)) ==
     ImplRoles.class_role(RolesSlots.Enabled(ImplShared.parent(sub,sup)),RolesSlots.Enabled(ImplShared.reference(sub,sup)),role) : ImplRoles.ClassRole})

# [proof->req~clafer-individual-shapes~1]
law shared_super_role:
  for +sub: ImplRecipe.Code
  for +sup: ImplRecipe.Code
  for +role: ImplShared.Class(sub,sup)
  ({ImplRoles.class_role(RolesSlots.Enabled(ImplRecipe.parent(sup)),RolesSlots.Enabled(ImplRoles.reference(ImplRecipe.kind(sup))),ImplShared.superclass(sub,sup,role)) ==
     ImplRoles.class_role(RolesSlots.Enabled(ImplShared.parent(sub,sup)),RolesSlots.Enabled(ImplShared.reference(sub,sup)),role) : ImplRoles.ClassRole})

# [proof->req~clafer-finite-traversal~1]
law shared_roundtrip:
  for +sub: ImplRecipe.Code
  for +sup: ImplRecipe.Code
  for +role: ImplShared.Class(sub,sup)
  ({ImplShared.at(sub,sup,ImplShared.index(sub,sup,role)) == role : ImplShared.Class(sub,sup)})

# [proof->req~clafer-finite-traversal~1]
law shared_position:
  for +sub: ImplRecipe.Code
  for +sup: ImplRecipe.Code
  for +i: IndexingIndex.At(ImplShared.count(sub,sup))
  ({ImplShared.index(sub,sup,ImplShared.at(sub,sup,i)) == i : IndexingIndex.At(ImplShared.count(sub,sup))})

# [proof->req~clafer-individual-shapes~1]
law shared_no_source:
  for +sub: ImplRecipe.Code
  for +sup: ImplRecipe.Code
  for +role: ImplShared.Class(sub,sup)
  for absent: {ImplRecipe.parent(sub) == False{} : Bool}
  ({ImplRoles.class_role(RolesSlots.Enabled(ImplShared.parent(sub,sup)),RolesSlots.Enabled(ImplShared.reference(sub,sup)),role) == ImplRoles.SourceRole{} : ImplRoles.ClassRole} -> Empty)

# [proof->req~clafer-individual-shapes~1]
law shared_head_sub:
  for +sub: ImplRecipe.Code
  for +sup: ImplRecipe.Code
  ({ImplShared.subclass(sub,sup,ImplShared.head(sub,sup)) == ImplRecipe.head(sub) : ImplRecipe.Classes(sub)})

# [proof->req~clafer-individual-shapes~1]
law shared_head_super:
  for +sub: ImplRecipe.Code
  for +sup: ImplRecipe.Code
  ({ImplShared.superclass(sub,sup,ImplShared.head(sub,sup)) == ImplRecipe.head(sup) : ImplRecipe.Classes(sup)})

# [proof->req~clafer-individual-shapes~1]
law inclusions_no_super_realized:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +sub: ImplRecipe.Code
  for +target: RolesGraph.Shape<V,E>
  for +metadata: RolesMetadata.Code<V,E,Id>
  for first: ImplRealization.Realization<V,E,Id,sub,target,metadata>
  (ImplInclusions.OptionalRealized(V,E,Id,sub,target,metadata,first,None{}))

# [proof->req~clafer-individual-shapes~1]
law inclusions_with_super:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +sub: ImplRecipe.Code
  for +sup: ImplRecipe.Code
  for +target: RolesGraph.Shape<V,E>
  for +metadata: RolesMetadata.Code<V,E,Id>
  for first: ImplRealization.Realization<V,E,Id,sub,target,metadata>
  for second: ImplRealization.Realization<V,E,Id,sup,target,metadata>
  for inclusions: ImplInclusions.Between(V,E,Id,sub,sup,target,metadata,first,second)
  (ImplInclusions.OptionalRealized(V,E,Id,sub,target,metadata,first,Some{sup}))

# [proof->req~clafer-individual-shapes~1]
law inclusions_declared:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> RolesGraph.Shape<A(p),R(p)>
  for -include: RecipeVocabulary.Symbol -> S
  for -V: Data
  for -E: Data
  for -Id: Data
  for -vocabulary: InclusionsVocabulary.Code<S,A,R,include>
  for +sub: ImplRecipe.Code
  for +sup: ImplRecipe.Code
  for +target: RolesGraph.Shape<V,E>
  for -P: @p: S -> @b: RolesGraph.Code<A(p),R(p),V,E> -> Type
  for +metadata: RolesMetadata.Code<V,E,Id>
  for +first: RolesGraph.Code<ImplRecipe.Classes(sub),ImplRecipe.Maps(sub),V,E>
  for +second: RolesGraph.Code<ImplRecipe.Classes(sup),ImplRecipe.Maps(sup),V,E>
  for +maps: RealizationFn.Code<ImplShared.Class(sub,sup),E>
  for +role: ImplShared.Class(sub,sup)
  for defaults: InclusionsRaw.Defaults<S,A,R,arity,include,V,E,Id,vocabulary,target,P,metadata>
  for inclusions: ImplInclusions.Valid(V,E,Id,sub,sup,target,metadata,first,second,maps)
  (&edge: E -> (RealizationFn.At(ImplShared.Class(sub,sup),E,maps,role,edge) &
      InclusionsDiagram.Declared(S,A,R,arity,V,E,target,P,include(RecipeVocabulary.Inclusion{}),InclusionsArrow.inclusion(S,A,R,include,V,E,vocabulary,target,edge))))

# [proof->req~clafer-individual-shapes~1]
law inclusions_declared_raw:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> RolesGraph.Shape<A(p),R(p)>
  for -include: RecipeVocabulary.Symbol -> S
  for -V: Data
  for -E: Data
  for -Id: Data
  for -registry: RolesMetadata.Registry<Id>
  for -vocabulary: InclusionsVocabulary.Code<S,A,R,include>
  for +sub: ImplRecipe.Code
  for +sup: ImplRecipe.Code
  for raw: InclusionsRaw.Raw<S,A,R,V,E,Id>
  for first: ImplRealization.ForRaw(S,A,R,V,E,Id,sub,raw)
  for second: ImplRealization.ForRaw(S,A,R,V,E,Id,sup,raw)
  for well_formed: InclusionsRaw.WellFormed(S,A,R,arity,include,V,E,Id,registry,vocabulary,raw)
  for inclusions: ImplInclusions.ForRaw(S,A,R,V,E,Id,sub,sup,raw,first,second)
  for +role: ImplShared.Class(sub,sup)
  (ImplInclusions.DeclaredInRaw(S,A,R,arity,include,V,E,Id,vocabulary,sub,sup,ImplInclusions.selected_in_raw(S,A,R,V,E,Id,sub,sup,raw,first,second,inclusions),role,raw))

# [proof->req~clafer-individual-shapes~1]
law inclusions_declared_supported:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> RolesGraph.Shape<A(p),R(p)>
  for -include: RecipeVocabulary.Symbol -> S
  for -V: Data
  for -E: Data
  for -Id: Data
  for -registry: RolesMetadata.Registry<Id>
  for -vocabulary: InclusionsVocabulary.Code<S,A,R,include>
  for +sub: ImplRecipe.Code
  for +sup: ImplRecipe.Code
  for cd: InclusionsSupported.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>
  for first: ImplRealization.ForSupported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,cd)
  for second: ImplRealization.ForSupported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sup,cd)
  for inclusions: ImplInclusions.ForSupported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,sup,cd,first,second)
  for +role: ImplShared.Class(sub,sup)
  (ImplInclusions.DeclaredInRaw(S,A,R,arity,include,V,E,Id,vocabulary,sub,sup,
      ImplInclusions.selected_in_supported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,sup,cd,first,second,inclusions),role,
      InclusionsSupported.forget(S,A,R,arity,include,V,E,Id,registry,vocabulary,cd)))



law candidate_realization:
  (ImplRealization.Valid(Nat,TargetFixture.Edge,Empty,Fixture.bag(True{}),TargetFixture.shape(),TargetFixture.metadata(Candidate.bag_mode()),RealizationFixture.binding(Fixture.bag(True{}))))

law targetfixture_diagram:
  for +flag: Bool
  (InclusionsSupported.CD<RecipeVocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,TargetFixture.Edge,Empty,TargetFixture.registry(),Builtins.code()>)

law targetfixture_mode_observed:
  for +flag: Bool
  for +edge: TargetFixture.Edge
  ({TargetFixture.observed_mode(flag,edge) == TargetFixture.mode(flag,edge) : RolesMetadata.Mode})

law targetfixture_isolated_source:
  for +n: Nat
  for +edge: TargetFixture.Edge
  for same: RealizationFn.At(TargetFixture.Edge,Nat,InclusionsArrow.source(Nat,TargetFixture.Edge,TargetFixture.shape()),edge,1n+n)
  (Empty)

law targetfixture_isolated_target:
  for +n: Nat
  for +edge: TargetFixture.Edge
  for same: RealizationFn.At(TargetFixture.Edge,Nat,InclusionsArrow.target(Nat,TargetFixture.Edge,TargetFixture.shape()),edge,1n+n)
  (Empty)

law fixture_local_name:
  for +kind: RolesSyntax.DeclKind
  for +parent: Bool
  (RecipeName.Same(ImplRecipe.name(ImplRecipe.decode(Fixture.located(kind,parent))),RecipeName.Name{"κλάση",{==}}))

law fixture_local_bounds:
  for +kind: RolesSyntax.DeclKind
  for +parent: Bool
  ({ImplRecipe.multiplicity(ImplRecipe.decode(Fixture.located(kind,parent))) == RecipeVocabulary.Range{2n,RecipeVocabulary.Finite{5n}} : RecipeVocabulary.Range})

law fixture_abstract_head:
  for +kind: RolesSyntax.DeclKind
  for +parent: Bool
  (ImplRecipe.Classes(ImplRecipe.decode(Fixture.located(kind,parent))))

law fixture_root_only_head:
  for +role: ImplRecipe.Classes(Fixture.basic(False{}))
  ({role == RolesSlots.HeadClass{} : ImplRecipe.Classes(Fixture.basic(False{}))})

law fixture_root_no_maps:
  for edge: ImplRecipe.Maps(Fixture.basic(False{}))
  (Empty)

law fixture_reference_root_only_deref:
  for +edge: ImplRecipe.Maps(Fixture.bag(False{}))
  ({ImplRoles.map_role(Empty,Unit,edge) == ImplRoles.DereferenceArrow{} : ImplRoles.MapRole})

law fixture_head_source:
  ({ImplRoles.source(RolesSyntax.ReferenceBag{},True{},RolesSlots.HeadMap{Unit{}}) == RolesSlots.SourceClass{Unit{}} : ImplRecipe.Classes(Fixture.bag(True{}))})

law fixture_head_target:
  ({ImplRoles.target(RolesSyntax.ReferenceBag{},True{},RolesSlots.HeadMap{Unit{}}) == RolesSlots.HeadClass{} : ImplRecipe.Classes(Fixture.bag(True{}))})

law fixture_shared_head:
  ({ImplShared.subclass(Fixture.set(True{}),Fixture.set(False{}),ImplShared.head(Fixture.set(True{}),Fixture.set(False{}))) == ImplRecipe.head(Fixture.set(True{})) : ImplRecipe.Classes(Fixture.set(True{}))})

law fixture_shared_no_source:
  for +role: ImplShared.Class(Fixture.set(True{}),Fixture.set(False{}))
  for same: {ImplRoles.class_role(Empty,Unit,role) == ImplRoles.SourceRole{} : ImplRoles.ClassRole}
  (Empty)

law realizationfixture_graph_valid:
  for +recipe: ImplRecipe.Code
  (RolesGraph.Valid(ImplRecipe.Classes(recipe),ImplRecipe.Maps(recipe),Nat,TargetFixture.Edge,ImplRecipe.graph(recipe),TargetFixture.shape(),RealizationFixture.binding(recipe)))

law realizationfixture_modes:
  for +recipe: ImplRecipe.Code
  (ImplRealization.Modes(Nat,TargetFixture.Edge,Empty,recipe,TargetFixture.metadata(True{}),RealizationFixture.binding(recipe)))

law realizationfixture_valid:
  for +recipe: ImplRecipe.Code
  (ImplRealization.Valid(Nat,TargetFixture.Edge,Empty,recipe,TargetFixture.shape(),TargetFixture.metadata(True{}),RealizationFixture.binding(recipe)))

law realizationfixture_realization:
  for +recipe: ImplRecipe.Code
  (ImplRealization.ForSupported(RecipeVocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,TargetFixture.Edge,Empty,TargetFixture.registry(),Builtins.code(),recipe,TargetFixture.diagram(True{})))

law realizationfixture_wrong_mode_rejected:
  for proof: ImplRealization.Valid(Nat,TargetFixture.Edge,Empty,Fixture.bag(True{}),TargetFixture.shape(),TargetFixture.metadata(False{}),RealizationFixture.binding(Fixture.bag(True{})))
  (Empty)

law realizationfixture_inclusions:
  (ImplInclusions.ForSupported(RecipeVocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,TargetFixture.Edge,Empty,TargetFixture.registry(),Builtins.code(),Fixture.set(True{}),Fixture.set(False{}),TargetFixture.diagram(True{}),RealizationFixture.realization(Fixture.set(True{})),RealizationFixture.realization(Fixture.set(False{}))))

law realizationfixture_included:
  for +role: ImplShared.Class(Fixture.set(True{}),Fixture.set(False{}))
  (&RealizationFixture.edge: TargetFixture.Edge -> (RealizationFn.At(ImplShared.Class(Fixture.set(True{}),Fixture.set(False{})),TargetFixture.Edge,RealizationFixture.inclusion_maps(),role,RealizationFixture.edge) & InclusionsDiagram.Declared(RecipeVocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,TargetFixture.Edge,TargetFixture.shape(),TargetFixture.declares,RecipeVocabulary.Inclusion{},InclusionsArrow.inclusion(RecipeVocabulary.Symbol,Arity.vertices,Arity.edges,Builtins.include,Nat,TargetFixture.Edge,Builtins.code(),TargetFixture.shape(),RealizationFixture.edge))))

law realizationfixture_no_super:
  (ImplInclusions.OptionalRealized(Nat,TargetFixture.Edge,Empty,Fixture.basic(False{}),TargetFixture.shape(),TargetFixture.metadata(True{}),RealizationFixture.realization(Fixture.basic(False{})),None{}))

law realizationfixture_has_super:
  (ImplInclusions.OptionalRealized(Nat,TargetFixture.Edge,Empty,Fixture.set(True{}),TargetFixture.shape(),TargetFixture.metadata(True{}),RealizationFixture.realization(Fixture.set(True{})),Some{Fixture.set(False{})}))

law observations:
  ({Comparison.main() == [2n,2n,3n,4n,3n,4n,1n,0n,2n,1n,2n,1n,2n,1n,2n] : List<&2,Nat>})
