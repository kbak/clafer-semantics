import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Bounds
import ../../FormalCD/structure/Name.bend as Name
import ./BoundaryFixture.bend as BoundaryFixture
import ./CandidateDefault.bend as CandidateDefault
import ./CandidateTraversal.bend as CandidateTraversal
import ./Comparison.bend as Comparison
import ./Context.bend as Context
import ./Data.bend as Syntax
import ./DefaultFixture.bend as DefaultFixture
import ./Defaults.bend as Defaults
import ./Fixture.bend as Fixture
import ./Fold.bend as Fold
import ./Forest.bend as Forest
import ./Kinds.bend as Kinds
import ./Lists.bend as Lists
import ./Resolution.bend as Resolution
import ./SourceFixture.bend as SourceFixture
import ./Traversal.bend as Traversal

# Full preorder equality includes every original declaration and its location.
law candidate_traversal:
  for +declaration: Syntax.Declaration
  for +children: Forest.Forest
  for +siblings: Forest.Forest
  for +parent: Maybe<&2,Context.DeclId>
  for +depth: Nat
  ({CandidateTraversal.entries(declaration,children,siblings,parent,depth) == Traversal.entries(Forest.Branch{declaration,children,siblings},parent,depth) : List<&2,Traversal.Located>})

# Same range does not erase keyword provenance in the adopted child policy.
law candidate_default:
  for +group: Syntax.GroupCard
  ({CandidateDefault.child_default(group) == Defaults.child_default(group) : Bounds.Range})

law sourcefixture_repeated_names:
  (Name.Same(Syntax.name(SourceFixture.first()),Syntax.name(SourceFixture.second())))

law sourcefixture_first_identity:
  ({Context.decl_value(Syntax.id(SourceFixture.first())) == 1n : Nat})

law sourcefixture_second_identity:
  ({Context.decl_value(Syntax.id(SourceFixture.second())) == 2n : Nat})

law sourcefixture_first_reference:
  ({Syntax.target(Syntax.reference(SourceFixture.first())) == Some{Syntax.id(SourceFixture.second())} : Maybe<&2,Context.DeclId>})

law sourcefixture_second_reference:
  ({Syntax.target(Syntax.reference(SourceFixture.second())) == Some{Syntax.id(SourceFixture.first())} : Maybe<&2,Context.DeclId>})

law sourcefixture_first_super:
  ({Syntax.super(SourceFixture.first()) == Some{Syntax.id(SourceFixture.second())} : Maybe<&2,Context.DeclId>})

law sourcefixture_repeated_constraints:
  ({Syntax.constraints(SourceFixture.first()) == [SourceFixture.constraint(),SourceFixture.constraint()] : List<&2,Context.Constraint>})

law sourcefixture_repeated_scope:
  ({Context.constraint_scope(SourceFixture.constraint()) == [Context.DeclId{1n},Context.DeclId{2n},Context.DeclId{1n}] : List<&2,Context.DeclId>})

law sourcefixture_repeated_domain:
  ({Context.binder_domain(SourceFixture.binder()) == [Context.DeclId{2n},Context.DeclId{1n},Context.DeclId{2n}] : List<&2,Context.DeclId>})

law sourcefixture_primitive_origin:
  for +domain: Syntax.PrimitiveDomain
  for +id: Nat
  ({Syntax.origin(SourceFixture.primitive(domain,id)) == Syntax.Primitive{domain} : Syntax.Origin})

law sourcefixture_primitive_name:
  for +domain: Syntax.PrimitiveDomain
  for +id: Nat
  (Name.Same(Syntax.name(SourceFixture.primitive(domain,id)),Syntax.primitive_name(domain)))

law defaultfixture_first_defaults:
  (Defaults.Defaults(SourceFixture.first(),Some{SourceFixture.root()},Some{SourceFixture.second()}))

law defaultfixture_second_defaults:
  (Defaults.Defaults(SourceFixture.second(),Some{SourceFixture.root()},None{}))

law defaultfixture_override_defaults:
  (Defaults.Defaults(SourceFixture.leaf(),Some{SourceFixture.first()},None{}))

law defaultfixture_inherited_abstract:
  (Defaults.Defaults(SourceFixture.abstract_child(),Some{SourceFixture.abstract_parent()},None{}))

law defaultfixture_inherited_group:
  ({Syntax.effective_group(Syntax.group(Defaults.apply(SourceFixture.first(),Some{SourceFixture.root()},Some{SourceFixture.second()}))) == Syntax.Opt{} : Syntax.GroupCard})

law defaultfixture_override:
  ({Syntax.effective_multiplicity(Syntax.multiplicity(Defaults.apply(SourceFixture.leaf(),Some{SourceFixture.first()},None{}))) == SourceFixture.override_range() : Bounds.Range})

law defaultfixture_abstract:
  ({Syntax.abstract(Defaults.apply(SourceFixture.abstract_child(),Some{SourceFixture.abstract_parent()},None{})) == True{} : Bool})

law defaultfixture_equal_ranges:
  ({Defaults.group_range(Syntax.Opt{}) == Defaults.group_range(Syntax.Numeric{SourceFixture.unrestricted()}) : Bounds.Range})

law defaultfixture_opt_child:
  ({Defaults.child_default(Syntax.Opt{}) == SourceFixture.optional() : Bounds.Range})

law defaultfixture_numeric_child:
  ({Defaults.child_default(Syntax.Numeric{SourceFixture.unrestricted()}) == SourceFixture.one() : Bounds.Range})

law defaultfixture_authored_group_override:
  (Defaults.Defaults(SourceFixture.second(),Some{SourceFixture.root()},Some{SourceFixture.abstract_parent()}))

law fixture_preorder:
  ({Fixture.entries() == [Traversal.Located{SourceFixture.root(),None{},0n},Traversal.Located{SourceFixture.first(),Some{Context.DeclId{0n}},1n},Traversal.Located{SourceFixture.leaf(),Some{Context.DeclId{1n}},2n},Traversal.Located{SourceFixture.second(),Some{Context.DeclId{0n}},1n}] : List<&2,Traversal.Located>})

law fixture_third_exact:
  ({Fixture.third() == Traversal.Located{SourceFixture.leaf(),Some{Context.DeclId{1n}},2n} : Traversal.Located})

law fixture_fourth_exact:
  ({Fixture.fourth() == Traversal.Located{SourceFixture.second(),Some{Context.DeclId{0n}},1n} : Traversal.Located})

law fixture_postorder_exact:
  ({Fixture.postorder() == [3n,1n,2n,0n] : List<&2,Nat>})

law fixture_postorder_meaning:
  (Fold.TreeFolded(List<&2,Nat>,Fixture.algebra(),Fixture.tree(),Fixture.postorder()))

law fixture_repeated_scope_indices:
  ({Fixture.scope_first() == Fixture.scope_last() : Context.DeclId})

law fixture_repeated_domain_indices:
  ({Fixture.domain_first() == Fixture.domain_last() : Context.DeclId})

law boundaryfixture_known_first:
  (Traversal.Known(Fixture.ast(),Context.DeclId{1n}))

law boundaryfixture_known_second:
  (Traversal.Known(Fixture.ast(),Context.DeclId{2n}))

law boundaryfixture_resolved:
  (Resolution.Resolved(id => Traversal.Known(Fixture.ast(),id),SourceFixture.constraint()))

law boundaryfixture_specialization:
  (Kinds.CanExtend(Syntax.kind(Syntax.reference(SourceFixture.first())),Syntax.kind(Syntax.reference(SourceFixture.second()))))

law observations:
  ({Comparison.main() == [4n,3n,2n,1n,2n,3120n,2n,3n,1n,1n,3n,2n,2n,0n,1n,2n,1n,1n,4n,0n] : List<&2,Nat>})
