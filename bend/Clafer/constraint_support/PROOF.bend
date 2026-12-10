import Base
import ./LAWS.bend as Laws
import ./Support.bend as ImplSupport
import ./Resolution.bend as ImplResolution
import ./Widen.bend as ImplWiden
import ./Boundary.bend as ImplBoundary
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture

def Laws.support_shape_valid(s):
  ImplSupport.shape_valid(s)

def Laws.support_incidence(s,x,y,a):
  ImplSupport.incidence(s,x,y,a)

def Laws.resolution_class_known(ast,s,v,res):
  ImplResolution.to_occurrence_known(ast,ImplSupport.class_id(s,v),ImplResolution.class_known(ast,s,v,res))

def Laws.resolution_map_resolved(ast,s,e,res):
  ImplResolution.map_resolved(ast,s,e,res)

def Laws.resolution_map_owner_known(ast,s,e,res):
  ImplResolution.to_occurrence_known(ast,ImplSupport.map_owner(s,e),ImplResolution.map_owner_known(ast,s,e,res))

def Laws.resolution_integer_resolved(ast,s,v,res,is_int):
  ImplResolution.integer_resolved(ast,s,v,res,is_int)

def Laws.widen_extends_preserves(ast,P,sub,sup,ext,supply,initial):
  ImplWiden.extends_preserves(ast,P,sub,sup,ext,supply,initial)

def Laws.widen_refl(s,x):
  ImplWiden.widen_refl(s,x)

def Laws.widen_resolved(ast,s,res,x,y,w):
  ImplWiden.widen_resolved(ast,s,res,x,y,w)

def Laws.boundary_context_eq(s,c,b):
  ImplBoundary.context_eq(s,c,b)

def Laws.boundary_occurrence_eq(s,c,b,i):
  ImplBoundary.occurrence_eq(s,c,b,i)

def Laws.boundary_domain_eq(s,c,b,bi,di):
  ImplBoundary.domain_eq(s,c,b,bi,di)

def Laws.candidate_support_exact():
  Fixture.original_exact()

def Laws.candidate_shape_valid(keep):
  Candidate.shape_valid_at(keep)

def Laws.fixture_support_resolved():
  Fixture.support_resolved()

def Laws.fixture_int_support_resolved():
  Fixture.int_support_resolved()

def Laws.fixture_widening_follows_super():
  Fixture.widening_follows_super()

def Laws.fixture_duplicate_id_widen():
  Fixture.duplicate_id_widen()

def Laws.fixture_repeated_scope_retained():
  Fixture.repeated_scope_retained()

def Laws.fixture_repeated_domain_retained():
  Fixture.repeated_domain_retained()

def Laws.fixture_repeated_maps_retained():
  Fixture.repeated_maps_retained()

def Laws.fixture_non_inclusion_cannot_widen(bad):
  Fixture.non_inclusion_cannot_widen(bad)

def Laws.fixture_unrelated_widening_rejected(w):
  Fixture.unrelated_widening_rejected(w)

def Laws.fixture_wrong_map_incidence_rejected(a):
  Fixture.wrong_map_incidence_rejected(a)

def Laws.fixture_bad_integer_origin_rejected(res):
  Fixture.bad_integer_origin_rejected(res)

def Laws.fixture_mutated_resolution_rejected(res):
  Fixture.mutated_resolution_rejected(res)

def Laws.observations():
  {==}

def main() -> Nat:
  Zero{}
