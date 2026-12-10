import Base
import ./LAWS.bend as Laws
import ./Arith.bend as Arith
import ./Environment.bend as Env
import ./Collection.bend as Collection
import ./Denotation.bend as Denotation
import ./Sugar.bend as Sugar
import ./CollectionMeaning.bend as CollectionMeaning
import ./Empty.bend as EmptyLaws
import ./Defined.bend as Defined
import ./Fixture.bend as Fixture

def Laws.arith_not_lt_eq_le(a, b):
  Arith.not_lt_eq_le(a, b)

def Laws.env_push_this(U, s, ctx, b, x, env):
  Env.push_this(U, s, ctx, b, x, env)

def Laws.env_push_here(U, s, ctx, b, x, env):
  Env.push_here(U, s, ctx, b, x, env)

def Laws.env_push_there(U, s, ctx, b, x, env, y, v):
  Env.push_there(U, s, ctx, b, x, env, y, v)

def Laws.env_push_admissible(U, s, m, ctx, env, adm, b, x, hx):
  Env.push_admissible(U, s, m, ctx, env, adm, b, x, hx)

def Laws.finite_card_unique(A, P, m, n, hm, hn):
  Collection.finite_card_unique(A, P, m, n, hm, hn)

def Laws.finite_card_finite(A, P, n, hc):
  Collection.finite_card_finite(A, P, n, hc)

def Laws.finite_card_infinite(A, P, nf):
  Collection.finite_card_infinite(A, P, nf)

def Laws.universal_empty(U, S, Body, emp):
  Denotation.universal_empty(U, S, Body, emp)

def Laws.universal_defined(U, S, Body, all_def, dec):
  Denotation.universal_defined(U, S, Body, all_def, dec)

def Laws.universal_undefined(U, S, Body, x, sx, hb):
  Denotation.universal_undefined(U, S, Body, x, sx, hb)

def Laws.denotes_some(U, s, r, m, ctx, env, k, a, n, hc):
  Sugar.denotes_some(U, s, r, m, ctx, env, k, a, n, hc)

def Laws.denotes_no(U, s, r, m, ctx, env, k, a, n, hc):
  Sugar.denotes_no(U, s, r, m, ctx, env, k, a, n, hc)

def Laws.denotes_one(U, s, r, m, ctx, env, k, a, n, hc):
  Sugar.denotes_one(U, s, r, m, ctx, env, k, a, n, hc)

def Laws.denotes_lone(U, s, r, m, ctx, env, k, a, n, hc):
  Sugar.denotes_lone(U, s, r, m, ctx, env, k, a, n, hc)

def Laws.denotes_implies(U, s, r, m, ctx, env, a, b, out):
  Sugar.denotes_implies_iff(U, s, r, m, ctx, env, a, b, out)

def Laws.denotes_iff(U, s, r, m, ctx, env, a, b, ba, bb, ha1, ha2, hb1, hb2):
  Sugar.denotes_iff(U, s, r, m, ctx, env, a, b, ba, bb, ha1, ha2, hb1, hb2)

def Laws.denotes_ge(U, s, r, m, ctx, env, a, b, out):
  Sugar.denotes_ge_iff(U, s, r, m, ctx, env, a, b, out)

def Laws.denotes_iff_true(U, s, r, m, ctx, env, a, out):
  (ha1 => ha2 => Sugar.denotes_iff_true(U, s, r, m, ctx, env, a, out, ha1, ha2),
   h => Sugar.denotes_iff_true_elim(U, s, r, m, ctx, env, a, out, h))

def Laws.collection_meaning(U, s, m, ctx, env, k, e, adm, sup):
  CollectionMeaning.collection_meaning(U, s, m, ctx, env, k, e, adm, sup)

def Laws.cardinality_objects_defined(U, s, r, m, ctx, env, x, e, adm, bsup, n, fin_x, dec):
  CollectionMeaning.cardinality_objects_defined_of_admissible(U, s, r, m, ctx, env, x, e, adm, bsup, n, fin_x, dec)

def Laws.cardinality_relation_defined(U, s, r, m, ctx, env, x, y, e, adm, bsup, m1, fin_x, m2, fin_y, dec):
  CollectionMeaning.cardinality_relation_defined_of_admissible(U, s, r, m, ctx, env, x, y, e, adm, bsup, m1, fin_x, m2, fin_y, dec)

def Laws.integer_of_singleton_defined(U, s, r, m, ctx, env, v, primitive, e, rv, dom, adm, sup, h1a, h1b):
  CollectionMeaning.integer_of_singleton_defined_of_admissible(U, s, r, m, ctx, env, v, primitive, e, rv, dom, adm, sup, h1a, h1b)

def Laws.all_defined(U, s, r, m, ctx, env, b, fresh, domain, body, adm, sup, body_def, dec):
  CollectionMeaning.all_defined_of_admissible(U, s, r, m, ctx, env, b, fresh, domain, body, adm, sup, body_def, dec)

def Laws.empty_defined(U, s, r, m, ctx, env, k):
  EmptyLaws.empty_defined(U, s, r, m, ctx, env, k)

def Laws.empty_extents_and_maps(s, ctx, k, v, edge):
  EmptyLaws.empty_extents_and_maps(s, ctx, k, v, edge)

def Laws.empty_cardinality_and_multiplicity(U, s, r, m, ctx, env, k):
  EmptyLaws.empty_cardinality_and_multiplicity(U, s, r, m, ctx, env, k)

def Laws.empty_set_identities(U, s, m, ctx, env, k, a):
  EmptyLaws.empty_set_identities(U, s, m, ctx, env, k, a)

def Laws.empty_strict_laws(U, s, r, m, ctx, env, k, a, x, y, z, base, rel_xy, rel_yz):
  EmptyLaws.empty_strict_laws(U, s, r, m, ctx, env, k, a, x, y, z, base, rel_xy, rel_yz)

def Laws.all_empty(U, s, r, m, ctx, env, b, fresh, body):
  EmptyLaws.all_empty(U, s, r, m, ctx, env, b, fresh, body)

def Laws.integer_of_empty(U, s, r, m, ctx, env, v, primitive, enc_live):
  EmptyLaws.integer_of_empty(U, s, r, m, ctx, env, v, primitive, enc_live)

def Laws.defined_combinators(U, s, r, m, ctx, env):
  Defined.defined_combinators(U, s, r, m, ctx, env)

def Laws.version_denote(U, r, m, ctx, env, c, out):
  Defined.version_denote(U, r, m, ctx, env, c, out)

def Laws.display_version_denote(U, r, m, d, out):
  Defined.display_version_denote(U, r, m, d, out)

def Laws.server_version_denote(U, r, m, d, out):
  Defined.server_version_denote(U, r, m, d, out)

def Laws.version_denotation_defined(U, r, m, m_display1, m_display2, m_server1, m_server2, d, hd):
  Defined.version_denotation_defined(U, r, m, m_display1, m_display2, m_server1, m_server2, d, hd)

def Laws.version_comparison_agrees(U, r, m, d, out, dec_disp):
  Defined.version_comparison_agrees(U, r, m, d, out, dec_disp)

def Laws.candidate_typed_and_card_one():
  Fixture.candidate_typed_and_card_one()

def Laws.candidate_q3_intersection_exact():
  {==}

def Laws.observations():
  {==}
