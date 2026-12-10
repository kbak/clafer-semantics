import Base
import ./LAWS.bend as Laws
import ./Binding.bend as ImplBinding
import ./Compile.bend as ImplCompile
import ./Fixture.bend as Fixture

def Laws.binding_vertices(ast,attachments,q,v):
  ImplBinding.binding_vertices(ast,attachments,q,v)

def Laws.binding_maps(ast,root_fallback,hnodup,attachments,q,e):
  ImplBinding.binding_maps(ast,root_fallback,hnodup,attachments,q,e)

def Laws.binding_context(ast,hnodup,attachments,q,ctx_resolved):
  ImplBinding.binding_context(ast,hnodup,attachments,q,ctx_resolved)

def Laws.binding_valid(ast,root_fallback,hnodup,attachments,q):
  ImplBinding.binding_valid(ast,root_fallback,hnodup,attachments,q)

def Laws.vocabulary_valid(ast,attachments):
  ImplCompile.vocabulary_valid(ast,attachments)

def Laws.vocabulary_signature(ast,attachments):
  ImplCompile.vocabulary_signature(ast,attachments)

def Laws.formulas_admitted(ast,root_fallback,hnodup,attachments):
  ImplCompile.formulas_admitted(ast,root_fallback,hnodup,attachments)

def Laws.formulas_well_formed(ast,root_fallback,hnodup,attachments):
  ImplCompile.formulas_well_formed(ast,root_fallback,hnodup,attachments)

def Laws.compile_well_formed(ast,root_fallback,input):
  ImplCompile.well_formed(ast,root_fallback,input)

def Laws.shape_declared(ast,root_fallback,hnodup,attachments,c,p,b_loc,member):
  ImplCompile.shape_declared(ast,root_fallback,hnodup,attachments,c,p,b_loc,member)

def Laws.inclusion_declared(ast,root_fallback,hnodup,attachments,c,slot):
  ImplCompile.inclusion_declared(ast,root_fallback,hnodup,attachments,c,slot)

def Laws.constraint_declared(ast,root_fallback,hnodup,attachments,q):
  ImplCompile.constraint_declared(ast,root_fallback,hnodup,attachments,q)

def Laws.fixture_repeated_support_maps():
  Fixture.repeated_support_maps()

def Laws.fixture_repeated_support_vertices():
  Fixture.repeated_support_vertices()

def Laws.fixture_repeated_constraint_boundaries():
  Fixture.repeated_constraint_boundaries_distinct_symbols()

def Laws.fixture_isolated_vertex_retained():
  Fixture.isolated_vertex_retained()

def Laws.candidate_original_exact():
  {==}

def Laws.candidate_binding_valid(keep):
  Fixture.candidate_binding_valid(keep)

def Laws.candidate_mutated_rejected(bad):
  Fixture.mutated_isolated_vertex_rejected(bad)

def Laws.observations():
  {==}

def main() -> Nat:
  Zero{}
