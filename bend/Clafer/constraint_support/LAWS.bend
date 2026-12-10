import Base
import ./Support.bend as Support
import ./Resolution.bend as Resolution
import ./Widen.bend as Widen
import ./Boundary.bend as Boundary
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../syntax/Context.bend as Context
import ../syntax/Lists.bend as Lists
import ../syntax/Resolution.bend as SyntaxResolution
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index

# Resolved constraint support graphs, declaration-checked map roles, explicit
# inheritance widening, and boundary occurrence mappings.
# [proof->req~clafer-core-support~1]
law support_shape_valid:
  for +s: Support.Support
  (Graph.ShapeValid(Support.Vertex(s),Support.Edge(s),Support.shape(s)))

# [proof->req~clafer-core-support~1]
law support_incidence:
  for +s: Support.Support
  for -x: Support.Vertex(s)
  for -y: Support.Vertex(s)
  for +a: Support.Arrow<s,x,y>
  (Support.PairD<{Support.map_source(s,Support.arrow_edge(s,x,y,a)) == x : Support.Vertex(s)},
    {Support.map_target(s,Support.arrow_edge(s,x,y,a)) == y : Support.Vertex(s)}>)

# [proof->req~clafer-core-support~1]
law resolution_class_known:
  for +ast: Traversal.AST
  for +s: Support.Support
  for +v: Support.Vertex(s)
  for +res: Resolution.Resolved<ast,s>
  (Occurrence.Known(ast,Support.class_id(s,v)))

# [proof->req~clafer-core-support~1]
law resolution_map_resolved:
  for +ast: Traversal.AST
  for +s: Support.Support
  for +e: Support.Edge(s)
  for +res: Resolution.Resolved<ast,s>
  (Resolution.MapResolved(ast,s,e))

# [proof->req~clafer-core-support~1]
law resolution_map_owner_known:
  for +ast: Traversal.AST
  for +s: Support.Support
  for +e: Support.Edge(s)
  for +res: Resolution.Resolved<ast,s>
  (Occurrence.Known(ast,Support.map_owner(s,e)))

# [proof->req~clafer-integer-extraction~1]
law resolution_integer_resolved:
  for +ast: Traversal.AST
  for +s: Support.Support
  for +v: Support.Vertex(s)
  for +res: Resolution.Resolved<ast,s>
  for +is_int: {Support.is_integer(s,v) == True{} : Bool}
  (Resolution.IntOrigin<ast,Support.class_id(s,v)>)

# [proof->req~clafer-core-support~1]
law widen_extends_preserves:
  for +ast: Traversal.AST
  for -P: Context.DeclId -> Type
  for +sub: Context.DeclId
  for +sup: Context.DeclId
  for +ext: Widen.Extends<ast,sub,sup>
  for supply: Widen.StepSupply(ast,P,Widen.extends_steps(ast,sub,sup,ext))
  for initial: P(sub)
  (P(sup))

# [proof->req~clafer-core-typing~1]
law widen_refl:
  for +s: Support.Support
  for -x: Support.Vertex(s)
  (Widen.Widen<s,x,x>)

# [proof->req~clafer-core-support~1]
law widen_resolved:
  for +ast: Traversal.AST
  for +s: Support.Support
  for +res: Resolution.Resolved<ast,s>
  for -x: Support.Vertex(s)
  for -y: Support.Vertex(s)
  for +w: Widen.Widen<s,x,y>
  (Widen.Extends<ast,Support.class_id(s,x),Support.class_id(s,y)>)

# [proof->req~clafer-core-binding~1]
law boundary_context_eq:
  for +s: Support.Support
  for +c: Context.Constraint
  for +b: Boundary.Boundary<s,c>
  ({Support.class_id(s,Support.context(s)) == Context.constraint_context(c) : Context.DeclId})

# [proof->req~clafer-core-binding~1]
law boundary_occurrence_eq:
  for +s: Support.Support
  for +c: Context.Constraint
  for +b: Boundary.Boundary<s,c>
  for +i: SyntaxResolution.Occurrence(c)
  ({Support.class_id(s,Boundary.occurrence(s,c,b,i)) == SyntaxResolution.referenced(c,i) : Context.DeclId})

# [proof->req~clafer-core-binding~1]
law boundary_domain_eq:
  for +s: Support.Support
  for +c: Context.Constraint
  for +b: Boundary.Boundary<s,c>
  for +bi: Lists.At(Context.Binder,Context.constraint_binders(c))
  for +di: Lists.At(Context.DeclId,Context.binder_domain(SyntaxResolution.binder_at(c,bi)))
  ({Support.class_id(s,Boundary.domain(s,c,b,bi,di)) == Lists.get(Context.DeclId,Context.binder_domain(SyntaxResolution.binder_at(c,bi)),di) : Context.DeclId})

# [proof->req~clafer-core-support~1]
law candidate_support_exact:
  ({Candidate.support() == Source.support() : Support.Support})

# [proof->req~clafer-core-support~1]
law candidate_shape_valid:
  for +keep: Bool
  (Graph.ShapeValid(Support.Vertex(Candidate.support_at(keep)),Support.Edge(Candidate.support_at(keep)),Support.shape(Candidate.support_at(keep))))

# [proof->req~clafer-core-support~1]
law fixture_support_resolved:
  (Resolution.Resolved<Source.ast(),Source.support()>)

# [proof->req~clafer-integer-extraction~1]
law fixture_int_support_resolved:
  (Resolution.Resolved<Source.ast(),Source.int_support()>)

# [proof->req~clafer-core-support~1]
law fixture_widening_follows_super:
  (Widen.Extends<Source.ast(),Context.DeclId{7n},Context.DeclId{6n}>)

# [proof->req~clafer-core-typing~1]
law fixture_duplicate_id_widen:
  (Widen.Widen<Source.support(),Source.v3(),Source.v4()>)

# [proof->req~clafer-core-binding~1]
law fixture_repeated_scope_retained:
  (({Boundary.occurrence(Source.support(),Source.boundary(),Fixture.boundary_valid(),Index.ZeroIndex{}) ==
     Boundary.occurrence(Source.support(),Source.boundary(),Fixture.boundary_valid(),Index.NextIndex{Index.ZeroIndex{}}) : Index.At(5n)} -> Empty) &
   {Support.class_id(Source.support(),Boundary.occurrence(Source.support(),Source.boundary(),Fixture.boundary_valid(),Index.ZeroIndex{})) ==
    Support.class_id(Source.support(),Boundary.occurrence(Source.support(),Source.boundary(),Fixture.boundary_valid(),Index.NextIndex{Index.ZeroIndex{}})) : Context.DeclId})

# [proof->req~clafer-core-binding~1]
law fixture_repeated_domain_retained:
  (({Boundary.domain(Source.support(),Source.external_boundary(),Fixture.external_boundary_valid(),Index.ZeroIndex{},Index.ZeroIndex{}) ==
     Boundary.domain(Source.support(),Source.external_boundary(),Fixture.external_boundary_valid(),Index.ZeroIndex{},Index.NextIndex{Index.ZeroIndex{}}) : Index.At(5n)} -> Empty) &
   {Support.class_id(Source.support(),Boundary.domain(Source.support(),Source.external_boundary(),Fixture.external_boundary_valid(),Index.ZeroIndex{},Index.ZeroIndex{})) ==
    Support.class_id(Source.support(),Boundary.domain(Source.support(),Source.external_boundary(),Fixture.external_boundary_valid(),Index.ZeroIndex{},Index.NextIndex{Index.ZeroIndex{}})) : Context.DeclId})

# [proof->req~clafer-core-support~1]
law fixture_repeated_maps_retained:
  ({Support.map_ref(Source.support(),Source.e1()) == Support.map_ref(Source.support(),Source.e6()) : Support.MapRef<5n>} &
   ({Source.e1() == Source.e6() : Support.Edge(Source.support())} -> Empty))

# [proof->req~clafer-core-typing~1]
law fixture_non_inclusion_cannot_widen:
  for bad: {Support.map_kind(Source.support(),Source.e1()) == Support.InclusionKind{} : Support.MapKind}
  (Empty)

# [proof->req~clafer-core-support~1]
law fixture_unrelated_widening_rejected:
  for +w: Widen.Widen<Source.support(),Source.v1(),Source.v0()>
  (Empty)

# [proof->req~clafer-core-support~1]
law fixture_wrong_map_incidence_rejected:
  for +a: Support.Arrow<Source.support(),Source.v0(),Source.v2()>
  (Empty)

# [proof->req~clafer-integer-extraction~1]
law fixture_bad_integer_origin_rejected:
  for +res: Resolution.Resolved<Source.ast(),Source.bad_int_support()>
  (Empty)

# [proof->req~clafer-core-support~1]
law fixture_mutated_resolution_rejected:
  for +res: Resolution.Resolved<Source.ast(),Candidate.support_at(False{})>
  (Empty)

# [proof->req~clafer-core-support~1]
law observations:
  ({Comparison.main() == [1n,1n,5n,7n,0n,1n,1n,1n,1n,0n,0n,0n,0n,2n] : List<&2,Nat>})
