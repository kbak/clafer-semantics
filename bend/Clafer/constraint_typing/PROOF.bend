import Base
import ./LAWS.bend as Laws
import ./Scope.bend as ImplScope
import ./Path.bend as ImplPath
import ./Constraint.bend as ImplConstraint
import ./Fixture.bend as Fixture

def Laws.scope_fresh_disjoint(s,id,ctx,old,is_fresh,mem,same_id):
  ImplScope.fresh_disjoint(s,id,ctx,old,is_fresh,mem,same_id)

def Laws.scope_var_closed(s,x,v):
  ImplScope.var_closed(s,x,v)

def Laws.scope_var_index_lt(s,ctx,x,v):
  ImplScope.var_index_lt(s,ctx,x,v)

def Laws.scope_var_lookup(s,ctx,x,v):
  ImplScope.var_lookup(s,ctx,x,v)

def Laws.path_navigate_nil(s,ctx,x,start):
  ImplPath.navigate_nil(s,ctx,x,start)

def Laws.signature_arity_valid(I,constraints,i):
  ImplConstraint.sig_arity_valid(I,constraints,i)

def Laws.constraint_formula_symbol(I,constraints,V,E,i,binding):
  ImplConstraint.formula_symbol(I,constraints,V,E,i,binding)

def Laws.constraint_formula_binding(I,constraints,V,E,i,binding):
  ImplConstraint.formula_binding(I,constraints,V,E,i,binding)

def Laws.constraint_formula_valid(I,constraints,V,E,target,i,binding,valid):
  ImplConstraint.formula_valid(I,constraints,V,E,target,i,binding,valid)

def Laws.candidate_constraint_exact():
  Fixture.original_exact()

def Laws.candidate_input_valid(keep):
  Fixture.candidate_input_valid(keep)

def Laws.fixture_shadowed_name_keeps_ids():
  Fixture.shadowed_name_keeps_ids()

def Laws.fixture_outer_variable_position():
  Fixture.outer_variable_position()

def Laws.fixture_outer_lookup_recovers_b():
  Fixture.outer_lookup_recovers_b()

def Laws.fixture_path_len_exact():
  Fixture.path_len_exact()

def Laws.fixture_constraint_input_valid():
  Fixture.constraint_input_valid()

def Laws.fixture_external_input_valid():
  Fixture.external_input_valid()

def Laws.fixture_full_graph_binding():
  Fixture.full_graph_binding()

def Laws.fixture_sample_formula_valid():
  Fixture.sample_formula_valid()

def Laws.fixture_closed_var_rejected(v):
  Fixture.closed_var_rejected(v)

def Laws.fixture_duplicate_binder_id_rejected(bad):
  Fixture.duplicate_binder_id_rejected(bad)

def Laws.fixture_non_primitive_integer_of_rejected(bad):
  Fixture.non_primitive_integer_of_rejected(bad)

def Laws.fixture_mismatched_path_step_rejected(bad):
  Fixture.mismatched_path_step_rejected(bad)

def Laws.fixture_wrong_locals_order_rejected(bad):
  Fixture.wrong_locals_order_rejected(bad)

def Laws.fixture_mutated_capture_rejected(bad):
  Fixture.mutated_capture_rejected(bad)

def Laws.observations():
  {==}

def main() -> Nat:
  Zero{}
