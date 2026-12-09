import Base
import ./Occurrence.bend as ImplOccurrence
import ../syntax/Context.bend as OccurrenceContext
import ../syntax/Traversal.bend as OccurrenceTraversal
import ./Facts.bend as ImplFacts
import ../syntax/Data.bend as FactsSyntax
import ./Rank.bend as FactsRank
import ../../DPGraph/navigation/FiniteOrder.bend as FactsOrder
import ../syntax/Defaults.bend as ProjectDefaults
import ../syntax/Kinds.bend as ProjectKinds
import ../syntax/Lists.bend as ProjectLists
import ../syntax/Resolution.bend as ProjectResolution
import ./WellFormed.bend as ProjectInput
import ../../FormalCD/structure/Name.bend as ProjectName
import ./Measures.bend as ImplMeasures
import ../../DPGraph/multiplicity/Finite.bend as MeasuresFinite
import ./Measure.bend as ImplMeasure
import ../../DPGraph/signature/Index.bend as MeasureIndex
import ./Access.bend as ImplAccess
import ./Induction.bend as ImplInduction
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../syntax/Natural.bend as Natural
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Consequences.bend as Consequences
import ./Fixture.bend as Fixture
import ./InductionFixture.bend as InductionFixture
import ./Negative.bend as Negative
import ./Positions.bend as Positions
import ./Positive.bend as Positive
import ./Project.bend as Project
import ./ProofHelpers.bend as Helper
import ./SourceFixture.bend as Source


# Complete resolved input obligations and well-founded actual parent/super traversal.
# [proof->req~clafer-finite-traversal~1]
law occurrence_known_member:
  for +ast: OccurrenceTraversal.AST
  for -value: OccurrenceContext.DeclId
  for known: ImplOccurrence.Known(ast,value)
  (OccurrenceTraversal.Known(ast,value))

# [proof->req~clafer-finite-traversal~1]
law occurrence_known_occurrence:
  for +ast: OccurrenceTraversal.AST
  for +value: OccurrenceContext.DeclId
  for known: OccurrenceTraversal.Known(ast,value)
  (ImplOccurrence.Known(ast,value))

# [proof->req~clafer-input-wellformedness~1]
law facts_matches_sound:
  for +referent: Maybe<&2,OccurrenceContext.DeclId>
  for +id: OccurrenceContext.DeclId
  for same: {ImplFacts.matches(referent,id) == True{} : Bool}
  ({referent == Some{id} : Maybe<&2,OccurrenceContext.DeclId>})

# [proof->req~clafer-input-wellformedness~1]
law facts_matches_complete:
  for -referent: Maybe<&2,OccurrenceContext.DeclId>
  for +id: OccurrenceContext.DeclId
  for same: {referent == Some{id} : Maybe<&2,OccurrenceContext.DeclId>}
  ({ImplFacts.matches(referent,id) == True{} : Bool})

# [proof->req~clafer-input-wellformedness~1]
law facts_parent_cell:
  for +child: OccurrenceTraversal.Located
  for +parent: OccurrenceTraversal.Located
  for proof: {OccurrenceTraversal.parent(child) == Some{FactsSyntax.id(OccurrenceTraversal.declaration(parent))} : Maybe<&2,OccurrenceContext.DeclId>} ->
      FactsOrder.LE(1n+OccurrenceTraversal.depth(parent),OccurrenceTraversal.depth(child))
  (ImplFacts.ParentCell(child,parent))

# [proof->req~clafer-input-wellformedness~1]
law facts_super_cell:
  for +table: List<&2,FactsRank.Entry>
  for +child: OccurrenceTraversal.Located
  for +super: OccurrenceTraversal.Located
  for proof: {FactsSyntax.super(OccurrenceTraversal.declaration(child)) == Some{FactsSyntax.id(OccurrenceTraversal.declaration(super))} : Maybe<&2,OccurrenceContext.DeclId>} ->
      FactsOrder.LE(1n+FactsRank.value(table,FactsSyntax.id(OccurrenceTraversal.declaration(super))),FactsRank.value(table,FactsSyntax.id(OccurrenceTraversal.declaration(child))))
  (ImplFacts.SuperCell(table,child,super))

# [proof->req~clafer-input-wellformedness~1]
law facts_parent_lower:
  for +ast: OccurrenceTraversal.AST
  for +d: ImplOccurrence.At(ast)
  for +p: ImplOccurrence.At(ast)
  for facts: ImplFacts.ParentFacts(ast)
  for edge: ImplOccurrence.Parent(ast,p,d)
  (FactsOrder.LE(1n+ImplOccurrence.depth(ast,p),ImplOccurrence.depth(ast,d)))

# [proof->req~clafer-input-wellformedness~1]
law facts_super_lower:
  for +ast: OccurrenceTraversal.AST
  for +table: List<&2,FactsRank.Entry>
  for +d: ImplOccurrence.At(ast)
  for +s: ImplOccurrence.At(ast)
  for facts: ImplFacts.SuperFacts(ast,table)
  for edge: ImplOccurrence.Super(ast,s,d)
  (FactsOrder.LE(1n+FactsRank.value(table,ImplOccurrence.id(ast,s)),FactsRank.value(table,ImplOccurrence.id(ast,d))))

# [proof->req~clafer-input-wellformedness~1]
law project_unique_ids:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (ProjectLists.Nodup(OccurrenceContext.DeclId,ImplOccurrence.ids(OccurrenceTraversal.ast_entries(ast))))

# [proof->req~clafer-input-wellformedness~1]
law project_root_exists:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (ImplOccurrence.Known(ast,OccurrenceTraversal.ast_root(ast)))

# [proof->req~clafer-input-wellformedness~1]
law project_root_origin:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+i: ImplOccurrence.At(ast) ->
      ({FactsSyntax.origin(ImplOccurrence.declaration(ast,i)) == FactsSyntax.SyntheticRoot{} : FactsSyntax.Origin} -> {ImplOccurrence.id(ast,i) == OccurrenceTraversal.ast_root(ast) : OccurrenceContext.DeclId}) &
      ({ImplOccurrence.id(ast,i) == OccurrenceTraversal.ast_root(ast) : OccurrenceContext.DeclId} -> {FactsSyntax.origin(ImplOccurrence.declaration(ast,i)) == FactsSyntax.SyntheticRoot{} : FactsSyntax.Origin}))

# [proof->req~clafer-input-wellformedness~1]
law project_root_shape:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+i: ImplOccurrence.At(ast) -> {ImplOccurrence.id(ast,i) == OccurrenceTraversal.ast_root(ast) : OccurrenceContext.DeclId} ->
      {ImplOccurrence.parent(ast,i) == None{} : Maybe<&2,OccurrenceContext.DeclId>} &
      ({FactsSyntax.reference(ImplOccurrence.declaration(ast,i)) == FactsSyntax.BasicReference{} : FactsSyntax.Reference} &
       ({FactsSyntax.super(ImplOccurrence.declaration(ast,i)) == None{} : Maybe<&2,OccurrenceContext.DeclId>} &
        {FactsSyntax.abstract(ImplOccurrence.declaration(ast,i)) == False{} : Bool})))

# [proof->req~clafer-input-wellformedness~1]
law project_parent_exists:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+i: ImplOccurrence.At(ast) -> @+p: OccurrenceContext.DeclId ->
      {ImplOccurrence.parent(ast,i) == Some{p} : Maybe<&2,OccurrenceContext.DeclId>} -> ImplOccurrence.Known(ast,p))

# [proof->req~clafer-input-wellformedness~1]
law project_parentless_abstract:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+i: ImplOccurrence.At(ast) -> {ImplOccurrence.parent(ast,i) == None{} : Maybe<&2,OccurrenceContext.DeclId>} ->
      ({ImplOccurrence.id(ast,i) == OccurrenceTraversal.ast_root(ast) : OccurrenceContext.DeclId} -> Empty) ->
      {FactsSyntax.abstract(ImplOccurrence.declaration(ast,i)) == True{} : Bool})

# [proof->req~clafer-input-wellformedness~1]
law project_nested_abstract:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+d: ImplOccurrence.At(ast) -> @+p: ImplOccurrence.At(ast) -> ImplOccurrence.Parent(ast,p,d) ->
      {FactsSyntax.abstract(ImplOccurrence.declaration(ast,d)) == True{} : Bool} ->
      {FactsSyntax.abstract(ImplOccurrence.declaration(ast,p)) == True{} : Bool})

# [proof->req~clafer-input-wellformedness~1]
law project_primitive_shape:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+i: ImplOccurrence.At(ast) -> @+domain: FactsSyntax.PrimitiveDomain ->
      {FactsSyntax.origin(ImplOccurrence.declaration(ast,i)) == FactsSyntax.Primitive{domain} : FactsSyntax.Origin} ->
      {ImplOccurrence.parent(ast,i) == Some{OccurrenceTraversal.ast_root(ast)} : Maybe<&2,OccurrenceContext.DeclId>} &
      ({FactsSyntax.reference(ImplOccurrence.declaration(ast,i)) == FactsSyntax.BasicReference{} : FactsSyntax.Reference} &
       ({FactsSyntax.super(ImplOccurrence.declaration(ast,i)) == None{} : Maybe<&2,OccurrenceContext.DeclId>} &
        ProjectName.Same(FactsSyntax.name(ImplOccurrence.declaration(ast,i)),FactsSyntax.primitive_name(domain)))))

# [proof->req~clafer-input-wellformedness~1]
law project_unique_domains:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+i: ImplOccurrence.At(ast) -> @+j: ImplOccurrence.At(ast) -> @+domain: FactsSyntax.PrimitiveDomain ->
      {FactsSyntax.origin(ImplOccurrence.declaration(ast,i)) == FactsSyntax.Primitive{domain} : FactsSyntax.Origin} ->
      {FactsSyntax.origin(ImplOccurrence.declaration(ast,j)) == FactsSyntax.Primitive{domain} : FactsSyntax.Origin} ->
      {ImplOccurrence.entry(ast,i) == ImplOccurrence.entry(ast,j) : OccurrenceTraversal.Located})

# [proof->req~clafer-input-wellformedness~1]
law project_targets_resolved:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+i: ImplOccurrence.At(ast) -> @+t: OccurrenceContext.DeclId ->
      {FactsSyntax.target(FactsSyntax.reference(ImplOccurrence.declaration(ast,i))) == Some{t} : Maybe<&2,OccurrenceContext.DeclId>} -> ImplOccurrence.Known(ast,t))

# [proof->req~clafer-input-wellformedness~1]
law project_supers_resolved:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+i: ImplOccurrence.At(ast) -> @+s: OccurrenceContext.DeclId ->
      {FactsSyntax.super(ImplOccurrence.declaration(ast,i)) == Some{s} : Maybe<&2,OccurrenceContext.DeclId>} -> ImplOccurrence.Known(ast,s))

# [proof->req~clafer-input-wellformedness~1]
law project_inheritance_kind:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+d: ImplOccurrence.At(ast) -> @+s: ImplOccurrence.At(ast) -> ImplOccurrence.Super(ast,s,d) ->
      ProjectKinds.CanExtend(FactsSyntax.kind(FactsSyntax.reference(ImplOccurrence.declaration(ast,d))),FactsSyntax.kind(FactsSyntax.reference(ImplOccurrence.declaration(ast,s)))))

# [proof->req~clafer-input-wellformedness~1]
law project_inheritance_parent:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+d: ImplOccurrence.At(ast) -> @+s: ImplOccurrence.At(ast) -> ImplOccurrence.Super(ast,s,d) ->
      ({ImplOccurrence.parent(ast,s) == None{} : Maybe<&2,OccurrenceContext.DeclId>} -> Empty) ->
      {ImplOccurrence.parent(ast,d) == ImplOccurrence.parent(ast,s) : Maybe<&2,OccurrenceContext.DeclId>})

# [proof->req~clafer-input-wellformedness~1]
law project_valid_bounds:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+i: ImplOccurrence.At(ast) ->
      ProjectDefaults.ValidRange(FactsSyntax.effective_multiplicity(FactsSyntax.multiplicity(ImplOccurrence.declaration(ast,i)))) &
      ProjectDefaults.ValidRange(ProjectDefaults.group_range(FactsSyntax.effective_group(FactsSyntax.group(ImplOccurrence.declaration(ast,i))))))

# [proof->req~clafer-input-wellformedness~1]
law project_defaults:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+i: ImplOccurrence.At(ast) -> {FactsSyntax.origin(ImplOccurrence.declaration(ast,i)) == FactsSyntax.User{} : FactsSyntax.Origin} ->
      @+p: Maybe<&2,ImplOccurrence.At(ast)> -> @+s: Maybe<&2,ImplOccurrence.At(ast)> ->
      {ImplOccurrence.option_id(ast,p) == ImplOccurrence.parent(ast,i) : Maybe<&2,OccurrenceContext.DeclId>} ->
      {ImplOccurrence.option_id(ast,s) == FactsSyntax.super(ImplOccurrence.declaration(ast,i)) : Maybe<&2,OccurrenceContext.DeclId>} ->
      ProjectDefaults.Defaults(ImplOccurrence.declaration(ast,i),ImplOccurrence.option_decl(ast,p),ImplOccurrence.option_decl(ast,s)))

# [proof->req~clafer-constraint-boundary~1]
law project_constraints_resolved:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+i: ImplOccurrence.At(ast) -> @+j: ImplOccurrence.Constraints(ast,i) ->
      {OccurrenceContext.constraint_context(ImplOccurrence.constraint(ast,i,j)) == ImplOccurrence.id(ast,i) : OccurrenceContext.DeclId} &
      ProjectResolution.Resolved(value => ImplOccurrence.Known(ast,value),ImplOccurrence.constraint(ast,i,j)))

# [proof->req~clafer-input-wellformedness~1]
law consequences_parent_lower:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  for +d: ImplOccurrence.At(ast)
  for +p: ImplOccurrence.At(ast)
  for edge: ImplOccurrence.Parent(ast,p,d)
  (FactsOrder.LE(1n+ImplOccurrence.depth(ast,p),ImplOccurrence.depth(ast,d)))

# [proof->req~clafer-input-wellformedness~1]
law consequences_no_self_parent:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  for +i: ImplOccurrence.At(ast)
  (ImplOccurrence.Parent(ast,i,i) -> Empty)

# [proof->req~clafer-input-wellformedness~1]
law consequences_no_self_super:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  for +i: ImplOccurrence.At(ast)
  (ImplOccurrence.Super(ast,i,i) -> Empty)

# [proof->req~clafer-input-wellformedness~1]
law consequences_rank_witness:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (&table: List<&2,FactsRank.Entry> -> FactsRank.Decreasing(ast,table))

# [proof->req~clafer-finite-traversal~1]
law measures_depth_at:
  for +entries: List<&2,OccurrenceTraversal.Located>
  for +i: ProjectLists.At(OccurrenceTraversal.Located,entries)
  ({MeasuresFinite.get(Nat,List.length(&2,OccurrenceTraversal.Located,entries),ImplMeasures.depths(entries),i) == OccurrenceTraversal.depth(ProjectLists.get(OccurrenceTraversal.Located,entries,i)) : Nat})

# [proof->req~clafer-finite-traversal~1]
law measures_rank_at:
  for +table: List<&2,FactsRank.Entry>
  for +entries: List<&2,OccurrenceTraversal.Located>
  for +i: ProjectLists.At(OccurrenceTraversal.Located,entries)
  ({MeasuresFinite.get(Nat,List.length(&2,OccurrenceTraversal.Located,entries),ImplMeasures.ranks(table,entries),i) == FactsRank.value(table,FactsSyntax.id(OccurrenceTraversal.declaration(ProjectLists.get(OccurrenceTraversal.Located,entries,i)))) : Nat})

# [proof->req~clafer-finite-traversal~1]
law measure_accessible:
  for +n: Nat
  for +ranks: MeasuresFinite.Vec(Nat,n)
  for +x: MeasureIndex.At(n)
  (ImplMeasure.Acc<n,ranks,x>)

# [proof->req~clafer-finite-traversal~1]
law access_parent_accessible:
  for +ast: OccurrenceTraversal.AST
  for +facts: ImplFacts.ParentFacts(ast)
  for +x: ImplOccurrence.At(ast)
  (ImplAccess.ParentAcc<ast,x>)

# [proof->req~clafer-finite-traversal~1]
law access_super_accessible:
  for +ast: OccurrenceTraversal.AST
  for +ranked: ImplFacts.Ranked<ast>
  for +x: ImplOccurrence.At(ast)
  (ImplAccess.SuperAcc<ast,x>)

# [proof->req~clafer-finite-traversal~1]
law access_parent_wellFounded:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+x: ImplOccurrence.At(ast) -> ImplAccess.ParentAcc<ast,x>)

# [proof->req~clafer-finite-traversal~1]
law access_super_wellFounded:
  for +ast: OccurrenceTraversal.AST
  for valid: ProjectInput.WellFormed<ast>
  (@+x: ImplOccurrence.At(ast) -> ImplAccess.SuperAcc<ast,x>)

# [proof->req~clafer-finite-traversal~1]
law access_parent_next:
  for -ast: OccurrenceTraversal.AST
  for -x: ImplOccurrence.At(ast)
  for +y: ImplOccurrence.At(ast)
  for accessible: ImplAccess.ParentAcc<ast,x>
  for edge: ImplOccurrence.Parent(ast,y,x)
  (ImplAccess.ParentAcc<ast,y>)

# [proof->req~clafer-finite-traversal~1]
law access_super_next:
  for -ast: OccurrenceTraversal.AST
  for -x: ImplOccurrence.At(ast)
  for +y: ImplOccurrence.At(ast)
  for accessible: ImplAccess.SuperAcc<ast,x>
  for edge: ImplOccurrence.Super(ast,y,x)
  (ImplAccess.SuperAcc<ast,y>)

# [proof->req~clafer-finite-traversal~1]
law induction_parent_bounded:
  for +ast: OccurrenceTraversal.AST
  for -P: ImplOccurrence.At(ast) -> Type
  for +facts: ImplFacts.ParentFacts(ast)
  for +bound: Nat
  for +x: ImplOccurrence.At(ast)
  for +fits: FactsOrder.LE(ImplOccurrence.depth(ast,x),bound)
  for supplies: ImplInduction.ParentSupplies(ast,P,bound,x)
  (P(x))

# [proof->req~clafer-finite-traversal~1]
law induction_parent:
  for +ast: OccurrenceTraversal.AST
  for -P: ImplOccurrence.At(ast) -> Type
  for valid: ProjectInput.WellFormed<ast>
  for +x: ImplOccurrence.At(ast)
  for supplies: ImplInduction.ParentSupplies(ast,P,ImplOccurrence.depth(ast,x),x)
  (P(x))

# [proof->req~clafer-finite-traversal~1]
law induction_super_bounded:
  for +ast: OccurrenceTraversal.AST
  for -P: ImplOccurrence.At(ast) -> Type
  for +ranked: ImplFacts.Ranked<ast>
  for +bound: Nat
  for +x: ImplOccurrence.At(ast)
  for +fits: FactsOrder.LE(FactsRank.value(ImplFacts.ranks(ast,ranked),ImplOccurrence.id(ast,x)),bound)
  for supplies: ImplInduction.SuperSupplies(ast,P,bound,x)
  (P(x))

# [proof->req~clafer-finite-traversal~1]
law induction_super:
  for +ast: OccurrenceTraversal.AST
  for -P: ImplOccurrence.At(ast) -> Type
  for +ranked: ImplFacts.Ranked<ast>
  for +x: ImplOccurrence.At(ast)
  for supplies: ImplInduction.SuperSupplies(ast,P,FactsRank.value(ImplFacts.ranks(ast,ranked),ImplOccurrence.id(ast,x)),x)
  (P(x))

# [proof->req~clafer-finite-traversal~1]
law induction_super_from_valid:
  for +ast: OccurrenceTraversal.AST
  for -P: ImplOccurrence.At(ast) -> Type
  for valid: ProjectInput.WellFormed<ast>
  for +x: ImplOccurrence.At(ast)
  (&ranked: ImplFacts.Ranked<ast> -> ImplInduction.SuperSupplies(ast,P,FactsRank.value(ImplFacts.ranks(ast,ranked),ImplOccurrence.id(ast,x)),x) -> P(x))



law candidate_wellformed:
  (ProjectInput.WellFormed<Candidate.ast()>)

law positive_sample_valid:
  (ProjectInput.WellFormed<Source.original()>)

law positions_unique:
  (ProjectLists.Nodup(OccurrenceContext.DeclId,ImplOccurrence.ids(OccurrenceTraversal.ast_entries(Source.original()))))

law positions_recover_index:
  for +i: ImplOccurrence.At(Source.original())
  ({Positions.recover(OccurrenceContext.decl_value(ImplOccurrence.id(Source.original(),i))) == Some{i} : Maybe<&2,ImplOccurrence.At(Source.original())>})

law positions_select:
  for +picked: Maybe<&2,ImplOccurrence.At(Source.original())>
  for +expected: Maybe<&2,ImplOccurrence.At(Source.original())>
  for same: {ImplOccurrence.option_id(Source.original(),picked) == ImplOccurrence.option_id(Source.original(),expected) : Maybe<&2,OccurrenceContext.DeclId>}
  ({ImplOccurrence.option_decl(Source.original(),picked) == ImplOccurrence.option_decl(Source.original(),expected) : Maybe<&2,FactsSyntax.Declaration>})

law fixture_occurrence_count:
  for +id: Nat
  ({List.length(&2,OccurrenceTraversal.Located,OccurrenceTraversal.ast_entries(Source.sample(id))) == 9n : Nat})

law fixture_repeated_names:
  (ProjectName.Same(FactsSyntax.name(Source.basic(2n)),FactsSyntax.name(Source.set())))

law fixture_distinct_ids:
  for same: {FactsSyntax.id(Source.basic(2n)) == FactsSyntax.id(Source.set()) : OccurrenceContext.DeclId}
  (Empty)

law fixture_reference_cycle:
  ({FactsSyntax.target(FactsSyntax.reference(Source.set())) == Some{FactsSyntax.id(Source.bag())} : Maybe<&2,OccurrenceContext.DeclId>} & {FactsSyntax.target(FactsSyntax.reference(Source.bag())) == Some{FactsSyntax.id(Source.set())} : Maybe<&2,OccurrenceContext.DeclId>})

law negative_duplicate:
  for valid: ProjectInput.WellFormed<Source.duplicate()>
  (Empty)

law negative_orphan:
  for valid: ProjectInput.WellFormed<Source.orphan()>
  (Empty)

law negative_bad_parents:
  for valid: ProjectInput.WellFormed<Source.bad_parents()>
  (Empty)

law negative_bad_kind:
  for valid: ProjectInput.WellFormed<Source.bad_kind()>
  (Empty)

law negative_self_super:
  for valid: ProjectInput.WellFormed<Source.self_super()>
  (Empty)

law negative_cyclic_super:
  for valid: ProjectInput.WellFormed<Source.cyclic_super()>
  (Empty)

law negative_bad_primitive:
  for valid: ProjectInput.WellFormed<Source.bad_primitive()>
  (Empty)

law negative_bad_scope:
  for valid: ProjectInput.WellFormed<Source.bad_scope()>
  (Empty)

law negative_bad_domain:
  for valid: ProjectInput.WellFormed<Source.bad_domain()>
  (Empty)

law negative_candidate_duplicate:
  for valid: ProjectInput.WellFormed<Source.sample(3n)>
  (Empty)

law inductionfixture_parent_actual_path:
  ({InductionFixture.parent_path() == [8n,5n] : List<&2,Nat>})

law inductionfixture_super_actual_path:
  ({InductionFixture.super_path() == [7n,6n] : List<&2,Nat>})

law observations:
  ({Comparison.main() == [1n,9n,1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,2n] : List<&2,Nat>})
