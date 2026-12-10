import Base
import ./LAWS.bend as Laws
import ./Lookup.bend as ImplLookup
import ./Input.bend as ImplInput
import ./Family.bend as ImplFamily
import ./Labels.bend as ImplLabels
import ./Fixture.bend as Fixture

def Laws.lookup_resolve_id(ast,id,known):
  ImplLookup.resolve_id(ast,id,known)

def Laws.lookup_source_id_injective(ast,valid,c,d,same):
  ImplLookup.source_id_injective(ast,valid,c,d,same)

def Laws.lookup_reference_kind(ast,fallback,r):
  ImplLookup.reference_kind(ast,fallback,r)

def Laws.family_group_preserved(ast,c):
  ImplFamily.group_preserved(ast,c)

def Laws.family_group_bounds_valid(ast,valid,c):
  ImplFamily.group_bounds_valid(ast,valid,c)

def Laws.family_shape_preserved(ast,hnodup,c,parent_known):
  ImplFamily.shape_preserved(ast,hnodup,c,parent_known)

def Laws.direct_child_head_injective(ast,root_fallback,p,dc1,dc2,same):
  ImplFamily.direct_child_head_injective(ast,root_fallback,p,dc1,dc2,same)

def Laws.compile_family_well_formed(ast,root_fallback,valid):
  ImplFamily.family_well_formed(ast,root_fallback,valid)

def Laws.compile_naming(ast,root_fallback,input):
  ImplLabels.naming(ast,root_fallback,input)

def Laws.compile_fresh_heads(ast,root_fallback,c,d,distinct,same_head):
  ImplLabels.fresh_heads(ast,root_fallback,c,d,distinct,same_head)

def Laws.compile_names_preserved(ast,root_fallback,c):
  ImplLabels.names_preserved(ast,root_fallback,c)

def Laws.compile_referents_preserved(ast,root_fallback,c):
  ImplLabels.referents_preserved(ast,root_fallback,c)

def Laws.input_reserved_user_rejected(ast,c,hu,hr,input):
  ImplInput.reserved_user_rejected(ast,c,hu,hr,input)

def Laws.input_zero_map_rejected(ast,q,input,hz):
  ImplInput.zero_map_rejected(ast,q,input,hz)

def Laws.fixture_nested_repeated_names():
  Fixture.nested_repeated_names()

def Laws.fixture_shared_target_distinct_dereferences():
  Fixture.shared_target_distinct_dereferences()

def Laws.fixture_empty_xor_no_direct_children(dc):
  Fixture.nested_has_no_direct_children(dc)

def Laws.fixture_nested_child_head_incidence():
  Fixture.nested_child_head_incidence()

def Laws.fixture_reference_child_head_not_target():
  Fixture.reference_child_head_not_target()

def Laws.fixture_zero_generic_accepted():
  Fixture.zero_generic_input_accepted()

def Laws.fixture_zero_attachment_rejected(att,hzero):
  Fixture.zero_attachment_rejected(att,hzero)

def Laws.candidate_original_exact():
  {==}

def Laws.candidate_source_preserved(keep):
  Fixture.candidate_source_is_root(keep)

def Laws.candidate_mutated_rejected(bad):
  Fixture.mutated_child_map_rejected(bad)

def Laws.observations():
  {==}

def main() -> Nat:
  Zero{}
