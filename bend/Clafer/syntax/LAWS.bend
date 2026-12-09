import Base
import ./Kinds.bend as ImplKinds
import ./Data.bend as KindsSyntax
import ./Defaults.bend as ImplDefaults
import ./Context.bend as DefaultsContext
import ../../FormalCD/structure/Name.bend as DefaultsName
import ../../DPGraph/signature/Vocabulary.bend as DefaultsBounds
import ./Lists.bend as ImplLists
import ../../DPGraph/signature/Index.bend as ListsIndex
import ./Resolution.bend as ImplResolution
import ./Forest.bend as ImplForest
import ../../DPGraph/navigation/FiniteOrder.bend as ForestOrder
import ./Traversal.bend as ImplTraversal
import ./Fold.bend as ImplFold
import ../../DPGraph/semantic/Function.bend as FoldFn
import ./BoundaryFixture.bend as BoundaryFixture
import ./CandidateDefault.bend as CandidateDefault
import ./CandidateTraversal.bend as CandidateTraversal
import ./Comparison.bend as Comparison
import ./DefaultFixture.bend as DefaultFixture
import ./Fixture.bend as Fixture
import ./SourceFixture.bend as SourceFixture


# Resolved syntax defaults, constraint occurrences, and structural traversal/fold laws.
# [proof->req~clafer-input-wellformedness~1]
law kinds_sound:
  for +sub: KindsSyntax.DeclKind
  for +sup: KindsSyntax.DeclKind
  for yes: {ImplKinds.check(sub,sup) == True{} : Bool}
  (ImplKinds.CanExtend(sub,sup))

# [proof->req~clafer-input-wellformedness~1]
law kinds_complete:
  for +sub: KindsSyntax.DeclKind
  for +sup: KindsSyntax.DeclKind
  for proof: ImplKinds.CanExtend(sub,sup)
  ({ImplKinds.check(sub,sup) == True{} : Bool})

# [proof->req~clafer-input-wellformedness~1]
law defaults_apply_correct:
  for +d: KindsSyntax.Declaration
  for +parent: Maybe<&2,KindsSyntax.Declaration>
  for +super: Maybe<&2,KindsSyntax.Declaration>
  (ImplDefaults.Defaults(ImplDefaults.apply(d,parent,super),parent,super))

# [proof->req~clafer-resolved-syntax~1]
law defaults_numeric_unrestricted_child:
  ({ImplDefaults.child_default(KindsSyntax.Numeric{ImplDefaults.unrestricted()}) == ImplDefaults.one() : DefaultsBounds.Range})

# [proof->req~clafer-resolved-syntax~1]
law defaults_opt_child:
  ({ImplDefaults.child_default(KindsSyntax.Opt{}) == ImplDefaults.optional() : DefaultsBounds.Range})

# [proof->req~clafer-resolved-syntax~1]
law defaults_opt_range:
  ({ImplDefaults.group_range(KindsSyntax.Opt{}) == ImplDefaults.group_range(KindsSyntax.Numeric{ImplDefaults.unrestricted()}) : DefaultsBounds.Range})

# [proof->req~clafer-resolved-syntax~1]
law defaults_numeric_finite_child:
  for +lower: Nat
  for +upper: Nat
  ({ImplDefaults.child_default(KindsSyntax.Numeric{DefaultsBounds.Range{lower,DefaultsBounds.Finite{upper}}}) == ImplDefaults.optional() : DefaultsBounds.Range})

# [proof->req~clafer-resolved-syntax~1]
law defaults_numeric_positive_child:
  for +lower: Nat
  for +upper: DefaultsBounds.Upper
  ({ImplDefaults.child_default(KindsSyntax.Numeric{DefaultsBounds.Range{1n+lower,upper}}) == ImplDefaults.optional() : DefaultsBounds.Range})

# [proof->req~clafer-resolved-syntax~1]
law defaults_apply_preserves:
  for +d: KindsSyntax.Declaration
  for +parent: Maybe<&2,KindsSyntax.Declaration>
  for +super: Maybe<&2,KindsSyntax.Declaration>
  ({KindsSyntax.id(ImplDefaults.apply(d,parent,super)) == KindsSyntax.id(d) : DefaultsContext.DeclId} &
    {KindsSyntax.name(ImplDefaults.apply(d,parent,super)) == KindsSyntax.name(d) : DefaultsName.Name} &
    {KindsSyntax.origin(ImplDefaults.apply(d,parent,super)) == KindsSyntax.origin(d) : KindsSyntax.Origin} &
    {KindsSyntax.reference(ImplDefaults.apply(d,parent,super)) == KindsSyntax.reference(d) : KindsSyntax.Reference} &
    {KindsSyntax.super(ImplDefaults.apply(d,parent,super)) == KindsSyntax.super(d) : Maybe<&2,DefaultsContext.DeclId>} &
    {KindsSyntax.authored_abstract(ImplDefaults.apply(d,parent,super)) == KindsSyntax.authored_abstract(d) : Bool} &
    {KindsSyntax.constraints(ImplDefaults.apply(d,parent,super)) == KindsSyntax.constraints(d) : List<&2,DefaultsContext.Constraint>} &
    {KindsSyntax.authored_multiplicity(KindsSyntax.multiplicity(ImplDefaults.apply(d,parent,super))) == KindsSyntax.authored_multiplicity(KindsSyntax.multiplicity(d)) : Maybe<&2,DefaultsBounds.Range>} &
    {KindsSyntax.authored_group(KindsSyntax.group(ImplDefaults.apply(d,parent,super))) == KindsSyntax.authored_group(KindsSyntax.group(d)) : Maybe<&2,KindsSyntax.GroupCard>})

# [proof->req~clafer-resolved-syntax~1]
law defaults_authored_override:
  for -A: Data
  for +value: A
  for +fallback: A
  ({ImplDefaults.select(A,Some{value},fallback) == value : A})

# [proof->req~clafer-resolved-syntax~1]
law defaults_group_inherited:
  for +super: KindsSyntax.Declaration
  ({ImplDefaults.select(KindsSyntax.GroupCard,None{},ImplDefaults.inherited_group(Some{super})) == KindsSyntax.effective_group(KindsSyntax.group(super)) : KindsSyntax.GroupCard})

# [proof->req~clafer-finite-traversal~1]
law lists_every_member:
  for -A: Data
  for +xs: List<&2,A>
  for +x: A
  for member: ImplLists.Member(A,x,xs)
  (&i: ImplLists.At(A,xs) -> {ImplLists.get(A,xs,i) == x : A})

# [proof->req~clafer-finite-traversal~1]
law lists_indexed_member:
  for -A: Data
  for +xs: List<&2,A>
  for +i: ImplLists.At(A,xs)
  (ImplLists.Member(A,ImplLists.get(A,xs,i),xs))

# [proof->req~clafer-finite-traversal~1]
law lists_get_exact:
  for -A: Data
  for +xs: List<&2,A>
  for +i: ImplLists.At(A,xs)
  ({List.get(&2,A,xs,ListsIndex.value(List.length(&2,A,xs),i)) == Some{ImplLists.get(A,xs,i)} : Maybe<&2,A>})

# [proof->req~clafer-constraint-boundary~1]
law resolution_referenced_exact:
  for +c: DefaultsContext.Constraint
  for +i: ImplResolution.Occurrence(c)
  ({List.get(&2,DefaultsContext.DeclId,DefaultsContext.constraint_scope(c),ListsIndex.value(List.length(&2,DefaultsContext.DeclId,DefaultsContext.constraint_scope(c)),i)) == Some{ImplResolution.referenced(c,i)} : Maybe<&2,DefaultsContext.DeclId>})

# [proof->req~clafer-constraint-boundary~1]
law resolution_every_reference:
  for +c: DefaultsContext.Constraint
  for +id: DefaultsContext.DeclId
  for member: ImplLists.Member(DefaultsContext.DeclId,id,DefaultsContext.constraint_scope(c))
  (&i: ImplResolution.Occurrence(c) -> {ImplResolution.referenced(c,i) == id : DefaultsContext.DeclId})

# [proof->req~clafer-constraint-boundary~1]
law resolution_context_known:
  for -known: DefaultsContext.DeclId -> Type
  for +c: DefaultsContext.Constraint
  for resolved: ImplResolution.Resolved(known,c)
  (known(DefaultsContext.constraint_context(c)))

# [proof->req~clafer-constraint-boundary~1]
law resolution_scope_known:
  for -known: DefaultsContext.DeclId -> Type
  for +c: DefaultsContext.Constraint
  for +i: ImplResolution.Occurrence(c)
  for resolved: ImplResolution.Resolved(known,c)
  (known(ImplResolution.referenced(c,i)))

# [proof->req~clafer-constraint-boundary~1]
law resolution_binders_unique:
  for -known: DefaultsContext.DeclId -> Type
  for +c: DefaultsContext.Constraint
  for resolved: ImplResolution.Resolved(known,c)
  (ImplLists.Nodup(DefaultsContext.BinderId,ImplResolution.binder_ids(DefaultsContext.constraint_binders(c))))

# [proof->req~clafer-constraint-boundary~1]
law resolution_domain_known:
  for -known: DefaultsContext.DeclId -> Type
  for +c: DefaultsContext.Constraint
  for +i: ImplLists.At(DefaultsContext.Binder,DefaultsContext.constraint_binders(c))
  for +j: ImplLists.At(DefaultsContext.DeclId,DefaultsContext.binder_domain(ImplResolution.binder_at(c,i)))
  for resolved: ImplResolution.Resolved(known,c)
  (known(ImplLists.get(DefaultsContext.DeclId,DefaultsContext.binder_domain(ImplResolution.binder_at(c,i)),j)))

# [proof->req~clafer-resolved-syntax~1]
law forest_list_forest:
  for +forest: ImplForest.Forest
  ({ImplForest.of_list(ImplForest.to_list(forest)) == forest : ImplForest.Forest})

# [proof->req~clafer-resolved-syntax~1]
law forest_forest_list:
  for +trees: List<&2,ImplForest.Tree>
  ({ImplForest.to_list(ImplForest.of_list(trees)) == trees : List<&2,ImplForest.Tree>})

# [proof->req~clafer-finite-traversal~1]
law forest_child_smaller:
  for +declaration: KindsSyntax.Declaration
  for +children: ImplForest.Forest
  for +tree: ImplForest.Tree
  for child: ImplForest.Child(tree,children)
  (ForestOrder.LE(1n+ImplForest.tree_measure(tree),ImplForest.tree_measure(ImplForest.Tree{declaration,children})))

# [proof->req~clafer-finite-traversal~1]
law forest_branch_child_smaller:
  for +declaration: KindsSyntax.Declaration
  for +children: List<&2,ImplForest.Tree>
  for +tree: ImplForest.Tree
  for member: ImplLists.Member(ImplForest.Tree,tree,children)
  (ForestOrder.LE(1n+ImplForest.tree_measure(tree),ImplForest.tree_measure(ImplForest.branch(declaration,children))))

# [proof->req~clafer-finite-traversal~1]
law traversal_entries_empty:
  for +parent: Maybe<&2,DefaultsContext.DeclId>
  for +depth: Nat
  ({ImplTraversal.entries(ImplForest.EmptyForest{},parent,depth) == [] : List<&2,ImplTraversal.Located>})

# [proof->req~clafer-finite-traversal~1]
law traversal_entries_branch:
  for +d: KindsSyntax.Declaration
  for +children: ImplForest.Forest
  for +siblings: ImplForest.Forest
  for +parent: Maybe<&2,DefaultsContext.DeclId>
  for +depth: Nat
  ({ImplTraversal.entries(ImplForest.Branch{d,children,siblings},parent,depth) == ImplTraversal.Located{d,parent,depth} <> List.append(&2,ImplTraversal.Located,ImplTraversal.entries(children,Some{KindsSyntax.id(d)},1n+depth),ImplTraversal.entries(siblings,parent,depth)) : List<&2,ImplTraversal.Located>})

# [proof->req~clafer-finite-traversal~1]
law traversal_entries_cons:
  for +tree: ImplForest.Tree
  for +siblings: ImplForest.Forest
  for +parent: Maybe<&2,DefaultsContext.DeclId>
  for +depth: Nat
  ({ImplTraversal.entries(ImplForest.cons(tree,siblings),parent,depth) == List.append(&2,ImplTraversal.Located,ImplTraversal.tree_entries(tree,parent,depth),ImplTraversal.entries(siblings,parent,depth)) : List<&2,ImplTraversal.Located>})

# [proof->req~clafer-finite-traversal~1]
law traversal_entries_length:
  for +forest: ImplForest.Forest
  for +parent: Maybe<&2,DefaultsContext.DeclId>
  for +depth: Nat
  ({List.length(&2,ImplTraversal.Located,ImplTraversal.entries(forest,parent,depth)) == ImplForest.measure(forest) : Nat})

# [proof->req~clafer-finite-traversal~1]
law traversal_every_entry:
  for +ast: ImplTraversal.AST
  for +entry: ImplTraversal.Located
  for member: ImplLists.Member(ImplTraversal.Located,entry,ImplTraversal.ast_entries(ast))
  (&i: ImplTraversal.Occurrence(ast) -> {ImplTraversal.at(ast,i) == entry : ImplTraversal.Located})

# [proof->req~clafer-finite-traversal~1]
law traversal_at_member:
  for +ast: ImplTraversal.AST
  for +i: ImplTraversal.Occurrence(ast)
  (ImplLists.Member(ImplTraversal.Located,ImplTraversal.at(ast,i),ImplTraversal.ast_entries(ast)))

# [proof->req~clafer-finite-traversal~1]
law traversal_at_exact:
  for +ast: ImplTraversal.AST
  for +i: ImplTraversal.Occurrence(ast)
  ({List.get(&2,ImplTraversal.Located,ImplTraversal.ast_entries(ast),ListsIndex.value(List.length(&2,ImplTraversal.Located,ImplTraversal.ast_entries(ast)),i)) == Some{ImplTraversal.at(ast,i)} : Maybe<&2,ImplTraversal.Located>})

# [proof->req~clafer-finite-traversal~1]
law fold_run_correct:
  for -A: Data
  for +forest: ImplForest.Forest
  for +algebra: FoldFn.Code<ImplFold.Input<A>,A>
  for supplies: ImplFold.Supplies(A,algebra,forest)
  (ImplFold.Folded(A,algebra,forest,ImplFold.values(A,algebra,forest,ImplFold.run(A,forest,algebra,supplies))))

# [proof->req~clafer-finite-traversal~1]
law fold_empty_equation:
  for -A: Data
  for +algebra: FoldFn.Code<ImplFold.Input<A>,A>
  ({ImplFold.values(A,algebra,ImplForest.EmptyForest{},ImplFold.run(A,ImplForest.EmptyForest{},algebra,Unit{})) == [] : List<&2,A>})

# [proof->req~clafer-finite-traversal~1]
law fold_branch_equation:
  for -A: Data
  for +algebra: FoldFn.Code<ImplFold.Input<A>,A>
  for +d: KindsSyntax.Declaration
  for +children: ImplForest.Forest
  for +siblings: ImplForest.Forest
  for child_supplies: ImplFold.Supplies(A,algebra,children)
  for rest_supplies: ImplFold.Supplies(A,algebra,siblings)
  for action: FoldFn.Realizes(ImplFold.Input<A>,A,algebra)
  ({ImplFold.values(A,algebra,ImplForest.Branch{d,children,siblings},ImplFold.run(A,ImplForest.Branch{d,children,siblings},algebra,(child_supplies,(rest_supplies,action)))) ==
      ImplFold.values(A,algebra,ImplForest.Branch{d,children,siblings},ImplFold.join(A,algebra,d,children,siblings,ImplFold.run(A,children,algebra,child_supplies),ImplFold.run(A,siblings,algebra,rest_supplies),action)) : List<&2,A>})

# [proof->req~clafer-finite-traversal~1]
law fold_tree_correct:
  for -A: Data
  for +tree: ImplForest.Tree
  for +algebra: FoldFn.Code<ImplFold.Input<A>,A>
  for supplies: ImplFold.TreeSupplies(A,algebra,tree)
  (ImplFold.TreeFolded(A,algebra,tree,ImplFold.tree_value(A,algebra,tree,ImplFold.tree_run(A,tree,algebra,supplies))))

# [proof->req~clafer-finite-traversal~1]
law fold_tree_equation:
  for -A: Data
  for +algebra: FoldFn.Code<ImplFold.Input<A>,A>
  for +d: KindsSyntax.Declaration
  for +children: ImplForest.Forest
  for child_supplies: ImplFold.Supplies(A,algebra,children)
  for action: FoldFn.Realizes(ImplFold.Input<A>,A,algebra)
  ({ImplFold.tree_value(A,algebra,ImplForest.Tree{d,children},ImplFold.tree_run(A,ImplForest.Tree{d,children},algebra,(child_supplies,action))) ==
     ImplFold.tree_value(A,algebra,ImplForest.Tree{d,children},ImplFold.tree_join(A,algebra,d,children,ImplFold.run(A,children,algebra,child_supplies),action)) : A})



# Full preorder equality includes every original declaration and its location.
law candidate_traversal:
  for +declaration: KindsSyntax.Declaration
  for +children: ImplForest.Forest
  for +siblings: ImplForest.Forest
  for +parent: Maybe<&2,DefaultsContext.DeclId>
  for +depth: Nat
  ({CandidateTraversal.entries(declaration,children,siblings,parent,depth) == ImplTraversal.entries(ImplForest.Branch{declaration,children,siblings},parent,depth) : List<&2,ImplTraversal.Located>})

# Same range does not erase keyword provenance in the adopted child policy.
law candidate_default:
  for +group: KindsSyntax.GroupCard
  ({CandidateDefault.child_default(group) == ImplDefaults.child_default(group) : DefaultsBounds.Range})

law sourcefixture_repeated_names:
  (DefaultsName.Same(KindsSyntax.name(SourceFixture.first()),KindsSyntax.name(SourceFixture.second())))

law sourcefixture_first_identity:
  ({DefaultsContext.decl_value(KindsSyntax.id(SourceFixture.first())) == 1n : Nat})

law sourcefixture_second_identity:
  ({DefaultsContext.decl_value(KindsSyntax.id(SourceFixture.second())) == 2n : Nat})

law sourcefixture_first_reference:
  ({KindsSyntax.target(KindsSyntax.reference(SourceFixture.first())) == Some{KindsSyntax.id(SourceFixture.second())} : Maybe<&2,DefaultsContext.DeclId>})

law sourcefixture_second_reference:
  ({KindsSyntax.target(KindsSyntax.reference(SourceFixture.second())) == Some{KindsSyntax.id(SourceFixture.first())} : Maybe<&2,DefaultsContext.DeclId>})

law sourcefixture_first_super:
  ({KindsSyntax.super(SourceFixture.first()) == Some{KindsSyntax.id(SourceFixture.second())} : Maybe<&2,DefaultsContext.DeclId>})

law sourcefixture_repeated_constraints:
  ({KindsSyntax.constraints(SourceFixture.first()) == [SourceFixture.constraint(),SourceFixture.constraint()] : List<&2,DefaultsContext.Constraint>})

law sourcefixture_repeated_scope:
  ({DefaultsContext.constraint_scope(SourceFixture.constraint()) == [DefaultsContext.DeclId{1n},DefaultsContext.DeclId{2n},DefaultsContext.DeclId{1n}] : List<&2,DefaultsContext.DeclId>})

law sourcefixture_repeated_domain:
  ({DefaultsContext.binder_domain(SourceFixture.binder()) == [DefaultsContext.DeclId{2n},DefaultsContext.DeclId{1n},DefaultsContext.DeclId{2n}] : List<&2,DefaultsContext.DeclId>})

law sourcefixture_primitive_origin:
  for +domain: KindsSyntax.PrimitiveDomain
  for +id: Nat
  ({KindsSyntax.origin(SourceFixture.primitive(domain,id)) == KindsSyntax.Primitive{domain} : KindsSyntax.Origin})

law sourcefixture_primitive_name:
  for +domain: KindsSyntax.PrimitiveDomain
  for +id: Nat
  (DefaultsName.Same(KindsSyntax.name(SourceFixture.primitive(domain,id)),KindsSyntax.primitive_name(domain)))

law defaultfixture_first_defaults:
  (ImplDefaults.Defaults(SourceFixture.first(),Some{SourceFixture.root()},Some{SourceFixture.second()}))

law defaultfixture_second_defaults:
  (ImplDefaults.Defaults(SourceFixture.second(),Some{SourceFixture.root()},None{}))

law defaultfixture_override_defaults:
  (ImplDefaults.Defaults(SourceFixture.leaf(),Some{SourceFixture.first()},None{}))

law defaultfixture_inherited_abstract:
  (ImplDefaults.Defaults(SourceFixture.abstract_child(),Some{SourceFixture.abstract_parent()},None{}))

law defaultfixture_inherited_group:
  ({KindsSyntax.effective_group(KindsSyntax.group(ImplDefaults.apply(SourceFixture.first(),Some{SourceFixture.root()},Some{SourceFixture.second()}))) == KindsSyntax.Opt{} : KindsSyntax.GroupCard})

law defaultfixture_override:
  ({KindsSyntax.effective_multiplicity(KindsSyntax.multiplicity(ImplDefaults.apply(SourceFixture.leaf(),Some{SourceFixture.first()},None{}))) == SourceFixture.override_range() : DefaultsBounds.Range})

law defaultfixture_abstract:
  ({KindsSyntax.abstract(ImplDefaults.apply(SourceFixture.abstract_child(),Some{SourceFixture.abstract_parent()},None{})) == True{} : Bool})

law defaultfixture_equal_ranges:
  ({ImplDefaults.group_range(KindsSyntax.Opt{}) == ImplDefaults.group_range(KindsSyntax.Numeric{SourceFixture.unrestricted()}) : DefaultsBounds.Range})

law defaultfixture_opt_child:
  ({ImplDefaults.child_default(KindsSyntax.Opt{}) == SourceFixture.optional() : DefaultsBounds.Range})

law defaultfixture_numeric_child:
  ({ImplDefaults.child_default(KindsSyntax.Numeric{SourceFixture.unrestricted()}) == SourceFixture.one() : DefaultsBounds.Range})

law defaultfixture_authored_group_override:
  (ImplDefaults.Defaults(SourceFixture.second(),Some{SourceFixture.root()},Some{SourceFixture.abstract_parent()}))

law fixture_preorder:
  ({Fixture.entries() == [ImplTraversal.Located{SourceFixture.root(),None{},0n},ImplTraversal.Located{SourceFixture.first(),Some{DefaultsContext.DeclId{0n}},1n},ImplTraversal.Located{SourceFixture.leaf(),Some{DefaultsContext.DeclId{1n}},2n},ImplTraversal.Located{SourceFixture.second(),Some{DefaultsContext.DeclId{0n}},1n}] : List<&2,ImplTraversal.Located>})

law fixture_third_exact:
  ({Fixture.third() == ImplTraversal.Located{SourceFixture.leaf(),Some{DefaultsContext.DeclId{1n}},2n} : ImplTraversal.Located})

law fixture_fourth_exact:
  ({Fixture.fourth() == ImplTraversal.Located{SourceFixture.second(),Some{DefaultsContext.DeclId{0n}},1n} : ImplTraversal.Located})

law fixture_postorder_exact:
  ({Fixture.postorder() == [3n,1n,2n,0n] : List<&2,Nat>})

law fixture_postorder_meaning:
  (ImplFold.TreeFolded(List<&2,Nat>,Fixture.algebra(),Fixture.tree(),Fixture.postorder()))

law fixture_repeated_scope_indices:
  ({Fixture.scope_first() == Fixture.scope_last() : DefaultsContext.DeclId})

law fixture_repeated_domain_indices:
  ({Fixture.domain_first() == Fixture.domain_last() : DefaultsContext.DeclId})

law boundaryfixture_known_first:
  (ImplTraversal.Known(Fixture.ast(),DefaultsContext.DeclId{1n}))

law boundaryfixture_known_second:
  (ImplTraversal.Known(Fixture.ast(),DefaultsContext.DeclId{2n}))

law boundaryfixture_resolved:
  (ImplResolution.Resolved(id => ImplTraversal.Known(Fixture.ast(),id),SourceFixture.constraint()))

law boundaryfixture_specialization:
  (ImplKinds.CanExtend(KindsSyntax.kind(KindsSyntax.reference(SourceFixture.first())),KindsSyntax.kind(KindsSyntax.reference(SourceFixture.second()))))

law observations:
  ({Comparison.main() == [4n,3n,2n,1n,2n,3120n,2n,3n,1n,1n,3n,2n,2n,0n,1n,2n,1n,1n,4n,0n] : List<&2,Nat>})
