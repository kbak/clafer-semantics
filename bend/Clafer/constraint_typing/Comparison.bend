import Base
import ./Scope.bend as Scope
import ./Path.bend as Path
import ./Constraint.bend as Constraint
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ../constraint_support/Support.bend as Support
import ../syntax/Context.bend as Context
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index

def accept(-P: Type, proof: P) -> Nat:
  1n

def reject(-P: Data, proof: @+x: P -> Empty) -> Nat:
  0n

def main() -> List<&2,Nat>:
  [accept((Name.Same(Scope.local_name(Source.support(),Source.binder_b()),Scope.local_name(Source.support(),Source.binder_inner())) &
     ({Scope.local_id(Source.support(),Source.binder_b()) == Scope.local_id(Source.support(),Source.binder_inner()) : Context.BinderId} -> Empty)),
     Fixture.shadowed_name_keeps_ids()),
   Scope.var_index(Source.support(),Source.nested_ctx(),Source.v3(),Source.outer_var()),
   Path.path_len(Source.support(),Source.v1(),Source.v3(),Source.sample_path()),
   accept(Constraint.Input<Source.ast(),Source.constraint(),Source.boundary()>,Fixture.constraint_input_valid()),
   accept(Constraint.Input<Source.ast(),Source.external_constraint(),Source.external_boundary()>,Fixture.external_input_valid()),
   accept(Constraint.Domains<Source.support(),Source.nested_ctx()>,Source.external_domains()),
   accept(Formula.Valid(Unit,
     k => Constraint.SigVertices(Unit,Fixture.one_constraint,k),
     k => Constraint.SigEdges(Unit,Fixture.one_constraint,k),
     k => Constraint.sig_arity(Unit,Fixture.one_constraint,k),
     Support.Vertex(Source.support()),Support.Edge(Source.support()),
     Support.shape(Source.support()),Fixture.sample_formula()),
     Fixture.sample_formula_valid()),
   reject(Scope.Var<Source.support(),[],Source.v3()>,Fixture.closed_var_rejected),
   reject({Scope.fresh_in(Source.support(),Context.BinderId{10n},[Source.binder_b()]) == True{} : Bool},x => Fixture.duplicate_binder_id_rejected(x)),
   reject({Support.is_integer(Source.support(),Source.v1()) == True{} : Bool},x => Fixture.non_primitive_integer_of_rejected(x)),
   reject({Support.map_source(Source.support(),Source.e0()) == Source.v1() : Index.At(5n)},x => Fixture.mismatched_path_step_rejected(x)),
   reject({Constraint.local_keys(Source.support(),Constraint.reverse_locals(Source.support(),[Source.binder_b(),Source.binder_inner()])) ==
     Constraint.binder_keys(Context.constraint_binders(Source.two_binder_boundary())) : List<&2,Support.PairD<Context.BinderId,String>>},
     x => Fixture.wrong_locals_order_rejected(x)),
   Scope.var_index(Source.support(),Source.nested_ctx(),Source.v3(),Candidate.rhs_var())]
