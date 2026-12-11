import Base
import ../Common/Nat.bend as NatLib
import ../Common/Fin.bend as FinLib
import ./Graph.bend as Graph
import ./Span.bend as Span
import ./Predicates.bend as Predicates
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# V2-02 DPGraph semantic laws (19 laws matching bend/check.py::DPGRAPH_SPEC.laws).

# [proof->req~formula-translation~1]
law translate_id:
  for -S: Data
  for +nv: Nat
  for +ne: Nat
  for +phi: Graph.Formula<S, nv, ne>
  {Graph.translate(S, nv, ne, nv, ne, phi, Graph.id_map(nv, ne)) == phi : Graph.Formula<S, nv, ne>}

# [proof->req~formula-translation~1]
law translate_comp:
  for -S: Data
  for +nv1: Nat
  for +ne1: Nat
  for +nv2: Nat
  for +ne2: Nat
  for +nv3: Nat
  for +ne3: Nat
  for +phi: Graph.Formula<S, nv1, ne1>
  for +f: Graph.GraphMap<nv1, ne1, nv2, ne2>
  for +j: Graph.GraphMap<nv2, ne2, nv3, ne3>
  {Graph.translate(S, nv2, ne2, nv3, ne3,
     Graph.translate(S, nv1, ne1, nv2, ne2, phi, f), j) ==
   Graph.translate(S, nv1, ne1, nv3, ne3,
     phi, Graph.comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)) :
   Graph.Formula<S, nv3, ne3>}

# [proof->req~dpgraph-category~1]
law hom_comp_assoc:
  for -S: Data
  for +nv1: Nat
  for +ne1: Nat
  for +nv2: Nat
  for +ne2: Nat
  for +nv3: Nat
  for +ne3: Nat
  for +nv4: Nat
  for +ne4: Nat
  for +g1: Graph.DPGraph<S, nv1, ne1>
  for +g2: Graph.DPGraph<S, nv2, ne2>
  for +g3: Graph.DPGraph<S, nv3, ne3>
  for +g4: Graph.DPGraph<S, nv4, ne4>
  for +f: Graph.Hom<S, nv1, ne1, nv2, ne2, g1, g2>
  for +j: Graph.Hom<S, nv2, ne2, nv3, ne3, g2, g3>
  for +m: Graph.Hom<S, nv3, ne3, nv4, ne4, g3, g4>
  {Graph.comp_hom(S, nv1, ne1, nv3, ne3, nv4, ne4, g1, g3, g4,
     Graph.comp_hom(S, nv1, ne1, nv2, ne2, nv3, ne3, g1, g2, g3, f, j), m) ==
   Graph.comp_hom(S, nv1, ne1, nv2, ne2, nv4, ne4, g1, g2, g4,
     f, Graph.comp_hom(S, nv2, ne2, nv3, ne3, nv4, ne4, g2, g3, g4, j, m)) :
   Graph.Hom<S, nv1, ne1, nv4, ne4, g1, g4>}

# [proof->req~dpgraph-model-reduct~1]
law reduct_id:
  for -S: Data
  for +nv: Nat
  for +ne: Nat
  for +om_nv: Nat
  for +om_ne: Nat
  for -I: Graph.Interpretation<S, om_nv, om_ne>
  for +g: Graph.DPGraph<S, nv, ne>
  for +om: Graph.Graph<om_nv, om_ne>
  for +m: Graph.Model<S, nv, ne, om_nv, om_ne, I, g, om>
  {Graph.reduct(S, nv, ne, nv, ne, om_nv, om_ne, I, g, g, om, Graph.id_hom(S, nv, ne, g), m) == m :
   Graph.Model<S, nv, ne, om_nv, om_ne, I, g, om>}

# [proof->req~dpgraph-model-reduct~1]
law reduct_comp:
  for -S: Data
  for +nv1: Nat
  for +ne1: Nat
  for +nv2: Nat
  for +ne2: Nat
  for +nv3: Nat
  for +ne3: Nat
  for +om_nv: Nat
  for +om_ne: Nat
  for -I: Graph.Interpretation<S, om_nv, om_ne>
  for +g1: Graph.DPGraph<S, nv1, ne1>
  for +g2: Graph.DPGraph<S, nv2, ne2>
  for +g3: Graph.DPGraph<S, nv3, ne3>
  for +om: Graph.Graph<om_nv, om_ne>
  for +f: Graph.Hom<S, nv1, ne1, nv2, ne2, g1, g2>
  for +j: Graph.Hom<S, nv2, ne2, nv3, ne3, g2, g3>
  for +m: Graph.Model<S, nv3, ne3, om_nv, om_ne, I, g3, om>
  {Graph.reduct(S, nv1, ne1, nv3, ne3, om_nv, om_ne, I, g1, g3, om,
     Graph.comp_hom(S, nv1, ne1, nv2, ne2, nv3, ne3, g1, g2, g3, f, j), m) ==
   Graph.reduct(S, nv1, ne1, nv2, ne2, om_nv, om_ne, I, g1, g2, om,
     f, Graph.reduct(S, nv2, ne2, nv3, ne3, om_nv, om_ne, I, g2, g3, om, j, m)) :
   Graph.Model<S, nv1, ne1, om_nv, om_ne, I, g1, om>}

# [proof->req~dpgraph-interpretation~1]
law satisfies_translate:
  for -S: Data
  for +nv1: Nat
  for +ne1: Nat
  for +nv2: Nat
  for +ne2: Nat
  for +om_nv: Nat
  for +om_ne: Nat
  for -I: Graph.Interpretation<S, om_nv, om_ne>
  for +phi: Graph.Formula<S, nv1, ne1>
  for +f: Graph.GraphMap<nv1, ne1, nv2, ne2>
  for +m: Graph.GraphMap<nv2, ne2, om_nv, om_ne>
  {Graph.interp_eval(S, om_nv, om_ne, I,
     Graph.translate(S, nv2, ne2, om_nv, om_ne,
       Graph.translate(S, nv1, ne1, nv2, ne2, phi, f), m)) ==
   Graph.interp_eval(S, om_nv, om_ne, I,
     Graph.translate(S, nv1, ne1, om_nv, om_ne,
       phi, Graph.comp_map(nv1, ne1, nv2, ne2, om_nv, om_ne, f, m))) :
   Bool}

# [proof->req~span-inversion~1]
law inverse_inverse:
  for +na: Nat
  for +nb: Nat
  for +sp: Span.Span(na, nb)
  {Span.inverse(nb, na, Span.inverse(na, nb, sp)) == sp : Span.Span(na, nb)}

# [proof->req~span-relation-composition~1]
# [proof->req~span-composition~1]
law red_comp:
  for +na: Nat
  for +nb: Nat
  for +nc: Nat
  for +s1: Span.Span(na, nb)
  for +s2: Span.Span(nb, nc)
  for +a: FinLib.At(na)
  for +c: FinLib.At(nc)
  {Span.red_bool(na, nc, Span.comp(na, nb, nc, s1, s2), a, c) ==
   Span.relation_comp_bool(na, nb, nc, s1, s2, a, c) : Bool}

# [proof->req~predicate-multiplicity~1]
# [proof->req~reusable-span-laws~1]
law count_in_range_to_in_range:
  for +r: NatLib.Range
  for +n: Nat
  for +mask: FinLib.Vec(Bool, n)
  for cr: NatLib.CountInRange<r, FinLib.count_true(n, mask)>
  Predicates.InRange<r, n, mask>

# [proof->req~predicate-multiplicity~1]
# [proof->req~reusable-span-laws~1]
law in_range_to_count_in_range:
  for +r: NatLib.Range
  for +n: Nat
  for +mask: FinLib.Vec(Bool, n)
  for ir: Predicates.InRange<r, n, mask>
  NatLib.CountInRange<r, FinLib.count_true(n, mask)>

# [proof->req~predicate-multiplicity~1]
law source_target_duality:
  for +nu: Nat
  for +tgt_ext: FinLib.Vec(Bool, nu)
  for +r: NatLib.Range
  for +sp: Span.Span(nu, nu)
  {Predicates.source_mult_bool(nu, tgt_ext, r, sp) ==
   Predicates.target_mult_bool(nu, tgt_ext, r, Span.inverse(nu, nu, sp)) : Bool}

# [proof->req~predicate-inverse~1]
law inverse_symm:
  for +nu: Nat
  for +s1: Span.Span(nu, nu)
  for +s2: Span.Span(nu, nu)
  {Predicates.inverse_bool(nu, s1, s2) == Predicates.inverse_bool(nu, s2, s1) : Bool}

# [proof->req~predicate-multiplicity~1]
# [proof->req~predicate-unary-maps~1]
law one_iff_total_single:
  for +nu: Nat
  for +src_ext: FinLib.Vec(Bool, nu)
  for +sp: Span.Span(nu, nu)
  {Predicates.target_mult_bool(nu, src_ext, NatLib.mandatory(), sp) ==
   Bool.and(Predicates.total_bool(nu, src_ext, sp),
     Predicates.single_valued_bool(nu, src_ext, sp)) : Bool}

# [proof->req~predicate-unary-maps~1]
law inclusion_implies_subset:
  for +nu: Nat
  for +src_ext: FinLib.Vec(Bool, nu)
  for +tgt_ext: FinLib.Vec(Bool, nu)
  for +sp: Span.Span(nu, nu)
  for +h: {Predicates.inclusion_bool(nu, src_ext, tgt_ext, sp) == True{} : Bool}
  {Predicates.subset_bool(nu, src_ext, tgt_ext) == True{} : Bool}

# [proof->req~predicate-key~1]
law key_zero_iff_subsingleton:
  for +nu: Nat
  for +src_ext: FinLib.Vec(Bool, nu)
  {Predicates.bag_key_bool(nu, 0n, src_ext, FinLib.VNil{}) ==
   Predicates.subsingleton_ext_bool(nu, src_ext) : Bool}

# [proof->req~predicate-cover~1]
law cover_zero_iff_empty:
  for +nu: Nat
  for +tgt_ext: FinLib.Vec(Bool, nu)
  {Predicates.cover_bool(nu, 0n, tgt_ext, FinLib.VNil{}) ==
   Predicates.is_empty_ext_bool(nu, tgt_ext) : Bool}

# [proof->req~predicate-key-functional~1]
law functional_key_iff_bag_key:
  for +nu: Nat
  for +k: Nat
  for +src_ext: FinLib.Vec(Bool, nu)
  for +legs: FinLib.Vec(Span.Span(nu, nu), k)
  for +hts: {Predicates.all_legs_total_single(nu, k, src_ext, legs) == True{} : Bool}
  {Predicates.func_key_bool(nu, k, src_ext, legs) ==
   Predicates.bag_key_bool(nu, k, src_ext, legs) : Bool}

# [proof->req~predicate-key~1]
# [utest->req~clafer-finite-checker~1]
# [utest->req~clafer-checker-witnesses~1]
law bag_key_separates_multiplicity:
  {Candidate.check_bag_key_witness() == True{} : Bool}

# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
law observations:
  {Comparison.main() ==
   [1n, 0n, 1n, 1n, 0n, 0n, 1n, 1n, 0n, 1n, 0n, 1n, 1n, 1n, 1n, 0n, 1n, 1n, 0n, 1n] :
   List<&2, Nat>}
