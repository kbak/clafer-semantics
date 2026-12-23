import Base
import ./Rewrite.bend as Rewrite
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.undefined_satisfies_neither(sign):
  Rewrite.undefined_satisfies_neither(sign)

def Laws.res_and_defined_iff(a, b):
  Rewrite.res_and_defined_iff(a, b)

def Laws.res_imp_defined_iff(a, b):
  Rewrite.res_imp_defined_iff(a, b)

def Laws.mask_eq_refl_and_sound(nu, a, b, h):
  Rewrite.mask_eq_sound(nu, a, b, h)

def Laws.parent_cancel_next_defined(nu, tags, next_lhs, v_mask):
  Rewrite.parent_cancel_next_deftrue(nu, tags, next_lhs, v_mask)

def Laws.extract_empty_eq_none(nu, tags, v_mask):
  Rewrite.extract_empty_eq_none(nu, tags, v_mask)

def Laws.coerce_empty_eq_zero(nu, tags, u, ht):
  Rewrite.coerce_empty_eq_zero(nu, tags, u, ht)

def Laws.quant_defined_implies_head_body_defined(mode, nu, tags, lhs, body, u, rest, hqdef):
  Rewrite.quant_defined_implies_head_body_defined(mode, nu, tags, lhs, body, u, rest, hqdef)

def Laws.quant_head_match_tail_vacuous(mode, nu, tags, lhs, body, u, rest, heq, htail):
  Rewrite.quant_head_match_tail_vacuous(mode, nu, tags, lhs, body, u, rest, heq, htail)

def Laws.can_rewrite_rejects_nonint(nu, tags, objs, u, body, ht):
  Rewrite.can_rewrite_rejects_nonint(nu, tags, objs, u, body, ht)

def Laws.div_zero_quant_rejected():
  {==}

def Laws.observations():
  {==}

def main() -> List<&2, Nat>:
  Comparison.main()
