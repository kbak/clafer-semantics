import Base
import ./LAWS.bend as Laws
import ./Semantics.bend as Semantics
import ./Finite.bend as Finite
import ./Protocol.bend as Protocol
import ./Import.bend as Import

def Laws.structural_valid_sound(n, nu, core, cand, h):
  Semantics.structural_valid_sound(n, nu, core, cand, h)

def Laws.structural_valid_complete(n, nu, core, cand, v):
  Semantics.structural_valid_complete(n, nu, core, cand, v)

def Laws.check_sound(n, nu, core, cand, h):
  Finite.check_sound(n, nu, core, cand, h)

def Laws.check_complete(n, nu, core, cand, v):
  Finite.check_complete(n, nu, core, cand, v)

def Laws.failed_predicates_empty_iff(n, nu, core, cand):
  Finite.failed_predicates_empty_iff(n, nu, core, cand)

def Laws.rename_preserves_check(n, nu, core, bij, cand, hbij):
  Finite.rename_preserves_check(n, nu, core, bij, cand, hbij)

def Laws.duplicate_objects_rejected(n, core, raw, h):
  Protocol.duplicate_objects_rejected(n, core, raw, h)

def Laws.missing_root_rejected(n, core, raw, hnodup, hroot):
  Protocol.missing_root_rejected(n, core, raw, hnodup, hroot)

def Laws.ill_typed_rejected(n, core, raw, cand, htab, hdec, htyp):
  Protocol.ill_typed_rejected(n, core, raw, cand, htab, hdec, htyp)

def Laws.success_tables_valid(n, core, raw, h):
  Protocol.success_tables_valid(n, core, raw, h)

def Laws.verify_correct_sound(n, core, raw, cand, hdec, h):
  Protocol.verify_correct_sound(n, core, raw, cand, hdec, h)

def Laws.verify_correct_complete(n, core, raw, cand, htab, hdec, v):
  Protocol.verify_correct_complete(n, core, raw, cand, htab, hdec, v)

def Laws.unused_propagates(n, core, cert, d, s, hc, hsup, hu):
  Protocol.unused_propagates(n, core, cert, d, s, hc, hsup, hu)

def Laws.admitted_well_formed(n, core, cert, hc):
  Protocol.admitted_well_formed(n, core, cert, hc)

def Laws.admitted_supported(n, core, cert, hc):
  Protocol.admitted_supported(n, core, cert, hc)

def Laws.run_correct_sound(n, core, cert, raw, cand, hdec, h):
  Protocol.run_correct_sound(n, core, cert, raw, cand, hdec, h)

def Laws.run_correct_complete(n, core, cert, raw, cand, hc, htab, hdec, v):
  Protocol.run_correct_complete(n, core, cert, raw, cand, hc, htab, hdec, v)

def Laws.range_data_injective(a, b, h):
  Import.range_data_injective(a, b, h)

def Laws.candidate_counts_reference_heads():
  {==}

def Laws.observations():
  {==}
