import Base
import ./Scope.bend as Scope
import ./Expr.bend as Expr
import ./Path.bend as Path
import ./Constraint.bend as Constraint
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../constraint_support/Support.bend as Support
import ../syntax/Context.bend as Context
import ../syntax/Lists.bend as Lists
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index

# Intrinsically typed resolved core constraints, lexical variable lookup,
# multi-step map-path navigation, external domain chains, and full-graph
# syntax-only DP-formula bindings.
# [proof->req~clafer-core-typing~1]
law scope_fresh_disjoint:
  for +s: Support.Support
  for +id: Context.BinderId
  for +ctx: List<&2,Scope.Local<s>>
  for +old: Scope.Local<s>
  for +is_fresh: {Scope.fresh_in(s,id,ctx) == True{} : Bool}
  for mem: Lists.Member(Scope.Local<s>,old,ctx)
  for +same_id: {Scope.local_id(s,old) == id : Context.BinderId}
  (Empty)

# [proof->req~clafer-core-typing~1]
law scope_var_closed:
  for +s: Support.Support
  for -x: Support.Vertex(s)
  for +v: Scope.Var<s,[],x>
  (Empty)

# [proof->req~clafer-core-typing~1]
law scope_var_index_lt:
  for +s: Support.Support
  for +ctx: List<&2,Scope.Local<s>>
  for -x: Support.Vertex(s)
  for +v: Scope.Var<s,ctx,x>
  (Order.LE(1n+Scope.var_index(s,ctx,x,v),List.length(&2,Scope.Local<s>,ctx)))

# [proof->req~clafer-core-typing~1]
law scope_var_lookup:
  for +s: Support.Support
  for +ctx: List<&2,Scope.Local<s>>
  for -x: Support.Vertex(s)
  for +v: Scope.Var<s,ctx,x>
  (Scope.VarLookup<s,ctx,x,Scope.var_index(s,ctx,x,v)>)

# [proof->req~clafer-core-typing~1]
law path_navigate_nil:
  for +s: Support.Support
  for +ctx: List<&2,Scope.Local<s>>
  for +x: Support.Vertex(s)
  for +start: Expr.Expr<s,ctx,Scope.CollectionTy{Scope.Objects{x}}>
  ({Path.navigate(s,ctx,x,x,Path.path_nil(s,x),start) == start :
    Expr.Expr<s,ctx,Scope.CollectionTy{Scope.Objects{x}}>})

# [proof->req~clafer-core-binding~1]
law signature_arity_valid:
  for -I: Data
  for constraints: I -> Constraint.Constraint
  for +i: I
  (Graph.ShapeValid(Constraint.SigVertices(I,constraints,i),
    Constraint.SigEdges(I,constraints,i),
    Constraint.sig_arity(I,constraints,i)))

# [proof->req~clafer-core-binding~1]
law constraint_formula_symbol:
  for -I: Data
  for -constraints: I -> Constraint.Constraint
  for -V: Data
  for -E: Data
  for +i: I
  for +binding: Graph.Code<Constraint.SigVertices(I,constraints,i),Constraint.SigEdges(I,constraints,i),V,E>
  ({Formula.symbol(I,k => Constraint.SigVertices(I,constraints,k),k => Constraint.SigEdges(I,constraints,k),V,E,
      Constraint.formula(I,constraints,V,E,i,binding)) == i : I})

# [proof->req~clafer-core-binding~1]
law constraint_formula_binding:
  for -I: Data
  for -constraints: I -> Constraint.Constraint
  for -V: Data
  for -E: Data
  for +i: I
  for +binding: Graph.Code<Constraint.SigVertices(I,constraints,i),Constraint.SigEdges(I,constraints,i),V,E>
  ({Formula.binding(I,k => Constraint.SigVertices(I,constraints,k),k => Constraint.SigEdges(I,constraints,k),V,E,
      Constraint.formula(I,constraints,V,E,i,binding)) == binding :
    Graph.Code<Constraint.SigVertices(I,constraints,i),Constraint.SigEdges(I,constraints,i),V,E>})

# [proof->req~clafer-core-binding~1]
law constraint_formula_valid:
  for -I: Data
  for -constraints: I -> Constraint.Constraint
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for +i: I
  for +binding: Graph.Code<Constraint.SigVertices(I,constraints,i),Constraint.SigEdges(I,constraints,i),V,E>
  for valid: Graph.Valid(Constraint.SigVertices(I,constraints,i),Constraint.SigEdges(I,constraints,i),V,E,
    Constraint.sig_arity(I,constraints,i),target,binding)
  (Formula.Valid(I,k => Constraint.SigVertices(I,constraints,k),k => Constraint.SigEdges(I,constraints,k),
    k => Constraint.sig_arity(I,constraints,k),V,E,target,
    Constraint.formula(I,constraints,V,E,i,binding)))

# [proof->req~clafer-core-typing~1]
law candidate_constraint_exact:
  ({Candidate.constraint() == Source.nested_constraint() : Constraint.Constraint})

# [proof->req~clafer-core-support~1]
law candidate_input_valid:
  for +keep: Bool
  (Constraint.Input<Source.ast(),Candidate.constraint_at(keep),Source.boundary()>)

# [proof->req~clafer-core-typing~1]
law fixture_shadowed_name_keeps_ids:
  (Name.Same(Scope.local_name(Source.support(),Source.binder_b()),
     Scope.local_name(Source.support(),Source.binder_inner())) &
   ({Scope.local_id(Source.support(),Source.binder_b()) ==
     Scope.local_id(Source.support(),Source.binder_inner()) : Context.BinderId} -> Empty))

# [proof->req~clafer-core-typing~1]
law fixture_outer_variable_position:
  ({Scope.var_index(Source.support(),Source.nested_ctx(),Source.v3(),Source.outer_var()) == 1n : Nat})

# [proof->req~clafer-core-typing~1]
law fixture_outer_lookup_recovers_b:
  ({Fixture.lookup_binder(Source.outer_var()) == Source.binder_b() : Scope.Local<Source.support()>})

# [proof->req~clafer-core-typing~1]
law fixture_path_len_exact:
  ({Path.path_len(Source.support(),Source.v1(),Source.v3(),Source.sample_path()) == 3n : Nat})

# [proof->req~clafer-core-support~1]
law fixture_constraint_input_valid:
  (Constraint.Input<Source.ast(),Source.constraint(),Source.boundary()>)

# [proof->req~clafer-core-support~1]
law fixture_external_input_valid:
  (Constraint.Input<Source.ast(),Source.external_constraint(),Source.external_boundary()>)

# [proof->req~clafer-core-binding~1]
law fixture_full_graph_binding:
  ({Formula.binding(Unit,
      k => Constraint.SigVertices(Unit,Fixture.one_constraint,k),
      k => Constraint.SigEdges(Unit,Fixture.one_constraint,k),
      Support.Vertex(Source.support()),Support.Edge(Source.support()),
      Fixture.sample_formula()) == Fixture.id_binding() :
    Graph.Code<Support.Vertex(Source.support()),Support.Edge(Source.support()),
      Support.Vertex(Source.support()),Support.Edge(Source.support())>})

# [proof->req~clafer-core-binding~1]
law fixture_sample_formula_valid:
  (Formula.Valid(Unit,
    k => Constraint.SigVertices(Unit,Fixture.one_constraint,k),
    k => Constraint.SigEdges(Unit,Fixture.one_constraint,k),
    k => Constraint.sig_arity(Unit,Fixture.one_constraint,k),
    Support.Vertex(Source.support()),Support.Edge(Source.support()),
    Support.shape(Source.support()),Fixture.sample_formula()))

# [proof->req~clafer-core-typing~1]
law fixture_closed_var_rejected:
  for +v: Scope.Var<Source.support(),[],Source.v3()>
  (Empty)

# [proof->req~clafer-core-typing~1]
law fixture_duplicate_binder_id_rejected:
  for bad: {Scope.fresh_in(Source.support(),Context.BinderId{10n},[Source.binder_b()]) == True{} : Bool}
  (Empty)

# [proof->req~clafer-integer-extraction~1]
law fixture_non_primitive_integer_of_rejected:
  for bad: {Support.is_integer(Source.support(),Source.v1()) == True{} : Bool}
  (Empty)

# [proof->req~clafer-core-typing~1]
law fixture_mismatched_path_step_rejected:
  for bad: {Support.map_source(Source.support(),Source.e0()) == Source.v1() : Index.At(5n)}
  (Empty)

# [proof->req~clafer-core-typing~1]
law fixture_wrong_locals_order_rejected:
  for bad: {Constraint.local_keys(Source.support(),
              Constraint.reverse_locals(Source.support(),[Source.binder_b(),Source.binder_inner()])) ==
            Constraint.binder_keys(Context.constraint_binders(Source.two_binder_boundary())) :
            List<&2,Support.PairD<Context.BinderId,String>>}
  (Empty)

# [proof->req~clafer-core-typing~1]
law fixture_mutated_capture_rejected:
  for bad: {Scope.local_id(Source.support(),Fixture.lookup_binder(Candidate.rhs_var_at(False{}))) ==
            Context.BinderId{10n} : Context.BinderId}
  (Empty)

# [proof->req~clafer-core-typing~1]
law observations:
  ({Comparison.main() == [1n,1n,3n,1n,1n,1n,1n,0n,0n,0n,0n,0n,1n] : List<&2,Nat>})
