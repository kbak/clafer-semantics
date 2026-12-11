import Base
import ./LAWS.bend as Laws
import ./Graph.bend as Graph
import ./Span.bend as Span
import ./Predicates.bend as Predicates

def Laws.translate_id(S, nv, ne, phi):
  Graph.translate_id(S, nv, ne, phi)

def Laws.translate_comp(S, nv1, ne1, nv2, ne2, nv3, ne3, phi, f, j):
  Graph.translate_comp(S, nv1, ne1, nv2, ne2, nv3, ne3, phi, f, j)

def Laws.hom_comp_assoc(S, nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4, g1, g2, g3, g4, f, j, m):
  Graph.hom_comp_assoc(S, nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4, g1, g2, g3, g4, f, j, m)

def Laws.reduct_id(S, nv, ne, om_nv, om_ne, I, g, om, m):
  Graph.reduct_id(S, nv, ne, om_nv, om_ne, I, g, om, m)

def Laws.reduct_comp(S, nv1, ne1, nv2, ne2, nv3, ne3, om_nv, om_ne, I, g1, g2, g3, om, f, j, m):
  Graph.reduct_comp(S, nv1, ne1, nv2, ne2, nv3, ne3, om_nv, om_ne, I, g1, g2, g3, om, f, j, m)

def Laws.satisfies_translate(S, nv1, ne1, nv2, ne2, om_nv, om_ne, I, phi, f, m):
  Graph.satisfies_translate(S, nv1, ne1, nv2, ne2, om_nv, om_ne, I, phi, f, m)

def Laws.inverse_inverse(na, nb, sp):
  Span.inverse_inverse(na, nb, sp)

def Laws.red_comp(na, nb, nc, s1, s2, a, c):
  Span.red_comp(na, nb, nc, s1, s2, a, c)

def Laws.count_in_range_to_in_range(r, n, mask, cr):
  Predicates.count_in_range_to_in_range(r, n, mask, cr)

def Laws.in_range_to_count_in_range(r, n, mask, ir):
  Predicates.in_range_to_count_in_range(r, n, mask, ir)

def Laws.source_target_duality(nu, tgt_ext, r, sp):
  Predicates.source_target_duality(nu, tgt_ext, r, sp)

def Laws.inverse_symm(nu, s1, s2):
  Predicates.inverse_symm(nu, s1, s2)

def Laws.one_iff_total_single(nu, src_ext, sp):
  Predicates.one_iff_total_single(nu, src_ext, sp)

def Laws.inclusion_implies_subset(nu, src_ext, tgt_ext, sp, h):
  Predicates.inclusion_implies_subset(nu, src_ext, tgt_ext, sp, h)

def Laws.key_zero_iff_subsingleton(nu, src_ext):
  Predicates.key_zero_iff_subsingleton(nu, src_ext)

def Laws.cover_zero_iff_empty(nu, tgt_ext):
  Predicates.cover_zero_iff_empty(nu, tgt_ext)

def Laws.functional_key_iff_bag_key(nu, k, src_ext, legs, hts):
  Predicates.functional_key_iff_bag_key(nu, k, src_ext, legs, hts)

def Laws.bag_key_separates_multiplicity():
  {==}

def Laws.observations():
  {==}
