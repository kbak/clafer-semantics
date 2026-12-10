import Base
import ./Lookup.bend as Lookup
import ./Input.bend as CompileInput
import ./Family.bend as CompileFamily
import ./Labels.bend as CompileLabels
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../validity/WellFormed.bend as WellFormed
import ../shape/Recipe.bend as Recipe
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/WellFormed.bend as FamWF
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Cojoining.bend as Cojoining
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Expected.bend as Expected
import ../mcs_labels/Naming.bend as Naming
import ../constraint_support/Support.bend as Support
import ../constraint_support/Source.bend as SupportSource
import ../constraint_typing/Constraint.bend as ConstraintTyping
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn

# SoSyM §6.2.4 and Tables 5–8: terminating preorder lookup, Compile.Input contract,
# resolved MCS family, group preservation, direct-child head maps, canonical roles
# and complete Naming discipline.

# [proof->req~clafer-compile-structure~1]
# [proof->req~clafer-finite-traversal~1]
law lookup_resolve_id:
  for +ast: Traversal.AST
  for +id: Context.DeclId
  for known: Occurrence.Known(ast,id)
  ({Occurrence.id(ast,Lookup.resolve(ast,id,known)) == id : Context.DeclId})

# [proof->req~clafer-compile-structure~1]
law lookup_source_id_injective:
  for +ast: Traversal.AST
  for valid: WellFormed.WellFormed<ast>
  for +c: Occurrence.At(ast)
  for +d: Occurrence.At(ast)
  for same: {Lookup.source_id(ast,c) == Lookup.source_id(ast,d) : Context.DeclId}
  ({c == d : Occurrence.At(ast)})

# [proof->req~clafer-compile-structure~1]
law lookup_reference_kind:
  for +ast: Traversal.AST
  for +fallback: Occurrence.At(ast)
  for +r: Syntax.Reference
  ({FamilyRef.kind(Occurrence.At(ast),Lookup.reference(ast,fallback,r)) == Syntax.kind(r) : Syntax.DeclKind})

# [proof->req~clafer-compile-group-data~1]
law family_group_preserved:
  for +ast: Traversal.AST
  for +c: Occurrence.At(ast)
  ({Family.group(Occurrence.At(ast),CompileFamily.row_at(ast,c)) ==
    Syntax.group(Occurrence.declaration(ast,c)) : Syntax.GroupMultiplicity})

# [proof->req~clafer-compile-group-data~1]
law family_group_bounds_valid:
  for +ast: Traversal.AST
  for valid: WellFormed.WellFormed<ast>
  for +c: Occurrence.At(ast)
  (Defaults.ValidRange(Defaults.group_range(
    Syntax.effective_group(Family.group(Occurrence.At(ast),CompileFamily.row_at(ast,c))))))

# [proof->req~clafer-compile-structure~1]
law family_shape_preserved:
  for +ast: Traversal.AST
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +c: Occurrence.At(ast)
  for parent_known: @+id: Context.DeclId -> {Occurrence.parent(ast,c) == Some{id} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,id)
  ({Family.shape(Occurrence.At(ast),CompileFamily.row_at(ast,c)) ==
    Recipe.Code{Syntax.kind(Syntax.reference(Occurrence.declaration(ast,c))),
      FamilyRef.present(Context.DeclId,Occurrence.parent(ast,c)),
      Syntax.name(Occurrence.declaration(ast,c)),
      Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,c)))} : Recipe.Code})

# [proof->req~clafer-compile-group-data~1]
law direct_child_head_injective:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +p: Occurrence.At(ast)
  for +dc1: CompileFamily.DirectChild<ast,root_fallback,p>
  for +dc2: CompileFamily.DirectChild<ast,root_fallback,p>
  for same: {CompileFamily.direct_child_head(ast,root_fallback,p,dc1) ==
             CompileFamily.direct_child_head(ast,root_fallback,p,dc2) :
             FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>}
  ({CompileFamily.direct_child_val(ast,root_fallback,p,dc1) ==
    CompileFamily.direct_child_val(ast,root_fallback,p,dc2) : Occurrence.At(ast)})

# [proof->req~clafer-compile-contract~1]
law compile_family_well_formed:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for valid: WellFormed.WellFormed<ast>
  (FamWF.WellFormed<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>)

# [proof->req~clafer-compile-structure~1]
# [proof->req~clafer-mcs-disciplines~1]
law compile_naming:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for input: CompileInput.Input<ast>
  (Naming.Naming<Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    CompileFamily.family_code(ast,root_fallback),
    CompileFamily.roles_code(ast,root_fallback),
    CompileLabels.labels_code(ast,root_fallback)>)

# [proof->req~clafer-compile-structure~1]
law compile_fresh_heads:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +c: Occurrence.At(ast)
  for +d: Occurrence.At(ast)
  for distinct: {c == d : Occurrence.At(ast)} -> Empty
  for same_head: Cojoining.SameVertices(Occurrence.At(ast),Occurrence.At(ast),
    CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback),
    c,Roles.head(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c),
    d,Roles.head(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),d))
  (Empty)

# [proof->req~clafer-compile-structure~1]
law compile_names_preserved:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +c: Occurrence.At(ast)
  (Fn.At(Occurrence.At(ast),Name.Name,
    Expected.heads(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      CompileLabels.labels_code(ast,root_fallback)),
    c,Syntax.name(Occurrence.declaration(ast,c))))

# [proof->req~clafer-compile-structure~1]
law compile_referents_preserved:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +c: Occurrence.At(ast)
  (Fn.At(Occurrence.At(ast),Context.DeclId,
    Fn.compose(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      Roles.heads(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      Labels.class_referents(Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Context.DeclId,FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileLabels.labels_code(ast,root_fallback))),
    c,Lookup.source_id(ast,c)))

# [proof->req~clafer-compile-contract~1]
law input_reserved_user_rejected:
  for +ast: Traversal.AST
  for +c: Occurrence.At(ast)
  for hu: {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.User{} : Syntax.Origin}
  for hr: CompileInput.ReservedName(Syntax.name(Occurrence.declaration(ast,c)))
  for input: CompileInput.Input<ast>
  (Empty)

# [proof->req~clafer-compile-contract~1]
law input_zero_map_rejected:
  for +ast: Traversal.AST
  for +q: CompileInput.ConstraintId<ast>
  for input: CompileInput.Input<ast>
  for hz: {Support.map_count(ConstraintTyping.constraint_support(
            CompileInput.constraint_at(ast,CompileInput.input_attachments(ast,input),q))) == 0n : Nat}
  (Empty)

# [proof->req~clafer-compile-structure~1]
law fixture_nested_repeated_names:
  (Fn.At(Occurrence.At(Source.ast()),Name.Name,
     Expected.heads(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Context.DeclId,
       FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
       Source.family(),Fixture.roles(),Fixture.labels()),
     Source.basic(),Name.Name{"same",{==}}) &
   (Fn.At(Occurrence.At(Source.ast()),Name.Name,
      Expected.heads(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Context.DeclId,
        FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
        Source.family(),Fixture.roles(),Fixture.labels()),
      Source.nested(),Name.Name{"same",{==}}) &
    (({Source.basic() == Source.nested() : Occurrence.At(Source.ast())} -> Empty) &
     Family.ParentAt(Occurrence.At(Source.ast()),Source.family(),Source.nested(),Some{Source.basic()}))))

# [proof->req~clafer-compile-structure~1]
law fixture_shared_target_distinct_dereferences:
  (Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
     CompileFamily.shape_target(Occurrence.At(Source.ast()),
       FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
       Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),Fixture.roles())),
     Source.derived_dref(),Source.basic()) &
   (Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
      CompileFamily.shape_target(Occurrence.At(Source.ast()),
        FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
        Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),Fixture.roles())),
      Source.abstract_dref(),Source.basic()) &
    ({CompileLabels.map_name_at(Source.ast(),Source.c0(),Source.derived_dref()) ==
      CompileLabels.map_name_at(Source.ast(),Source.c0(),Source.abstract_dref()) : Name.Name} &
     ({Source.derived_dref() == Source.abstract_dref() :
       FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>} -> Empty))))

# [proof->req~clafer-compile-group-data~1]
law fixture_empty_xor_no_direct_children:
  for +dc: CompileFamily.DirectChild<Source.ast(),Source.c0(),Source.nested()>
  (Empty)

# [proof->req~clafer-compile-group-data~1]
law fixture_nested_child_head_incidence:
  (Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
     CompileFamily.shape_source(Occurrence.At(Source.ast()),
       FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
       Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),Fixture.roles())),
     CompileFamily.direct_child_head(Source.ast(),Source.c0(),Source.basic(),Source.nested_child()),
     Source.basic()) &
   Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
     CompileFamily.shape_target(Occurrence.At(Source.ast()),
       FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
       Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),Fixture.roles())),
     CompileFamily.direct_child_head(Source.ast(),Source.c0(),Source.basic(),Source.nested_child()),
     Source.nested()))

# [proof->req~clafer-compile-group-data~1]
law fixture_reference_child_head_not_target:
  (Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
     CompileFamily.shape_target(Occurrence.At(Source.ast()),
       FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
       Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),Fixture.roles())),
     CompileFamily.direct_child_head(Source.ast(),Source.c0(),Source.c0(),Source.derived_child()),
     Source.derived()) &
   (Family.TargetAt(Occurrence.At(Source.ast()),Source.family(),Source.derived(),Some{Source.basic()}) &
    ({Source.derived() == Source.basic() : Occurrence.At(Source.ast())} -> Empty)))

# [proof->req~clafer-compile-contract~1]
law fixture_zero_generic_accepted:
  (ConstraintTyping.Input<Source.ast(),Source.zero_constraint(),CompileInput.boundary(Source.ast(),Source.q0())>)

# [proof->req~clafer-compile-contract~1]
law fixture_zero_attachment_rejected:
  for +att: CompileInput.Attachment<Source.ast(),SupportSource.boundary()>
  for hzero: {CompileInput.attachment_body(Source.ast(),SupportSource.boundary(),att) == Source.zero_constraint() :
              ConstraintTyping.Constraint}
  (Empty)

# [proof->req~clafer-compile-group-data~1]
law candidate_original_exact:
  ({Candidate.selected_child_map() ==
    CompileFamily.direct_child_head(Source.ast(),Source.c0(),Source.c0(),Source.derived_child()) :
    FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>})

# [proof->req~clafer-compile-group-data~1]
law candidate_source_preserved:
  for +keep: Bool
  (Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
    CompileFamily.shape_source(Occurrence.At(Source.ast()),
      FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
      Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),Fixture.roles())),
    Candidate.selected_child_map_at(keep),
    Source.c0()))

# [proof->req~clafer-compile-group-data~1]
law candidate_mutated_rejected:
  for bad: Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
    CompileFamily.shape_target(Occurrence.At(Source.ast()),
      FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
      Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),Fixture.roles())),
    Candidate.selected_child_map_at(False{}),
    Source.derived())
  (Empty)

# [proof->req~clafer-mcs-disciplines~1]
# [proof->req~clafer-finite-traversal~1]
law observations:
  ({Comparison.main() == [10n,1n,1n,1n,1n,1n,1n,0n,0n,0n,0n,6n] : List<&2,Nat>})
