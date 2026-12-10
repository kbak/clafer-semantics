import Base
import ./LAWS.bend as Laws
import ./Invariance.bend as Invariance
import ./Renaming.bend as Renaming
import ./Support.bend as SupportCongr
import ./Predicate.bend as Predicate
import ./Repeated.bend as Repeated
import ./Fixture.bend as Fixture

def Laws.link_equiv_reduction_to(U, q, r, vr, e, x, y, path):
  Invariance.link_equiv_reduction_to(U, q, r, vr, e, x, y, path)

def Laws.link_equiv_reduction_of(U, q, r, vq, e, x, y, path):
  Invariance.link_equiv_reduction_of(U, q, r, vq, e, x, y, path)

def Laws.repeated_map_denotation_to(s, U, m, ctx, env, coh, e, f, vf, ho, hk, x, y, h):
  Invariance.repeated_map_denotation_to(s, U, m, ctx, env, coh, e, f, vf, ho, hk, x, y, h)

def Laws.repeated_map_denotation_of(s, U, m, ctx, env, coh, e, f, ve, ho, hk, x, y, h):
  Invariance.repeated_map_denotation_of(s, U, m, ctx, env, coh, e, f, ve, ho, hk, x, y, h)

def Laws.denote_congr_to(U, s, r1, r2, hr, m1, m2, ctx, env, ty, e, out, sup, h):
  Invariance.denote_congr_to(U, s, r1, r2, hr, m1, m2, ctx, env, ty, e, out, sup, h)

def Laws.denote_congr_of(U, s, r1, r2, hr, m1, m2, ctx, env, ty, e, out, sup, h):
  Invariance.denote_congr_of(U, s, r1, r2, hr, m1, m2, ctx, env, ty, e, out, sup, h)

def Laws.environment_congr_to(U, s, r, m, ctx, env1, env2, ty, e, out, agree, h):
  Invariance.environment_congr_to(U, s, r, m, ctx, env1, env2, ty, e, out, agree, h)

def Laws.environment_congr_of(U, s, r, m, ctx, env1, env2, ty, e, out, agree, h):
  Invariance.environment_congr_of(U, s, r, m, ctx, env1, env2, ty, e, out, agree, h)

def Laws.widening_path_irrelevant(U, s, m, ctx, env, x, y, w1, w2, a):
  Invariance.widening_path_irrelevant(U, s, m, ctx, env, x, y, w1, w2, a)

def Laws.env_rename_lookup(U, s, f, ctx, x, env, v):
  Renaming.env_rename_lookup(U, s, f, ctx, x, env, v)

def Laws.env_rename_push(U, s, f, ctx, b, x, env):
  Renaming.env_rename_push(U, s, f, ctx, b, x, env)

def Laws.denote_rename_to(U, s, f, r, m, ctx, env, ty, e, out, h):
  Renaming.denote_rename_to(U, s, f, r, m, ctx, env, ty, e, out, h)

def Laws.denote_rename_of(U, s, f, r, m, ctx, env, ty, e, out, h):
  Renaming.denote_rename_of(U, s, f, r, m, ctx, env, ty, e, out, h)

def Laws.denote_support_congr_to(U, s, r1, r2, hr, m1, m2, ctx, env, ty, e, out, sup, h):
  SupportCongr.denote_support_congr_to(U, s, r1, r2, hr, m1, m2, ctx, env, ty, e, out, sup, h)

def Laws.denote_support_congr_of(U, s, r1, r2, hr, m1, m2, ctx, env, ty, e, out, sup, h):
  SupportCongr.denote_support_congr_of(U, s, r1, r2, hr, m1, m2, ctx, env, ty, e, out, sup, h)

def Laws.predicate_respects(I, qs, doms, U, r):
  Predicate.predicate_respects(I, qs, doms, U, r)

def Laws.predicate_meaning_to(I, qs, doms, U, r, i, m, cert):
  Predicate.predicate_meaning_to(I, qs, doms, U, r, i, m, cert)

def Laws.predicate_meaning_of(I, qs, doms, U, r, i, m, binding, coherent, holds):
  Predicate.predicate_meaning_of(I, qs, doms, U, r, i, m, binding, coherent, holds)

def Laws.closed_constraint_to(U, s, body, r, m, h):
  Predicate.closed_constraint_to(U, s, body, r, m, h)

def Laws.closed_constraint_of(U, s, body, r, m, h):
  Predicate.closed_constraint_of(U, s, body, r, m, h)

def Laws.repeated_distinct_and_same_id():
  Repeated.repeated_distinct_and_same_id()

def Laws.repeated_same_links_and_meaning(ctx, env):
  Repeated.repeated_same_links_and_meaning(ctx, env)

def Laws.repeated_union_idempotent(ctx, env):
  Repeated.repeated_union(ctx, env)

def Laws.candidate_domains_well_typed():
  Fixture.candidate_domains_well_typed()

def Laws.candidate_predicate_holds():
  Fixture.external_empty_domain_predicate_holds()

def Laws.observations():
  {==}
