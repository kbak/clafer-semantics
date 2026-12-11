import Base
import ./LAWS.bend as Laws
import ./Environment.bend as Environment
import ./Formula.bend as Formula
import ./NormLower.bend as NormLower
import ./Integers.bend as Integers

def Laws.lookup_push_zero(nu, depth, env, s):
  Environment.lookup_push_zero(nu, depth, env, s)

def Laws.lookup_push_succ(nu, depth, env, s, i):
  Environment.lookup_push_succ(nu, depth, env, s, i)

def Laws.double_negation(n, nu, last, ctx, sign, env, f):
  Formula.double_negation(n, nu, last, ctx, sign, env, f)

def Laws.persistent_eventually_consistent(n, nu, last, ctx, env, a, t, hp):
  Formula.persistent_eventually_consistent(n, nu, last, ctx, env, a, t, hp)

def Laws.normalize_agrees(n, nu, last, ctx, sign, env, f):
  NormLower.normalize_agrees(n, nu, last, ctx, sign, env, f)

def Laws.lower_agrees(n, nu, last, ctx, env, f):
  NormLower.lower_agrees(n, nu, last, ctx, env, f)

def Laws.lower_not_agrees(n, nu, last, ctx, env, f):
  NormLower.lower_not_agrees(n, nu, last, ctx, env, f)

def Laws.coerce_empty_zero(nu, tags):
  Integers.coerce_empty_zero(nu, tags)

def Laws.coerce_singleton(nu, tags, u, z, ht):
  Integers.coerce_singleton(nu, tags, u, z, ht)

def Laws.extract_empty_none(nu, tags):
  Integers.extract_empty_none(nu, tags)

def Laws.divide_zero_none(a):
  Integers.divide_zero_none(a)

def Laws.rem_zero_none(a):
  Integers.rem_zero_none(a)

def Laws.add_unbounded_defined(a, b):
  Integers.add_unbounded_defined(a, b)

def Laws.mul_unbounded_defined(a, b):
  Integers.mul_unbounded_defined(a, b)

def Laws.fold_empty_sum_zero():
  Integers.fold_empty_sum_zero()

def Laws.fold_empty_prod_one():
  Integers.fold_empty_prod_one()

def Laws.extreme_empty_none(op, nu, tags):
  Integers.extreme_empty_none(op, nu, tags)

def Laws.signed_tdiv_tmod_identity(a, b, hnz):
  Integers.signed_tdiv_tmod_identity(a, b, hnz)

def Laws.source_eval_normalizes_first():
  {==}

def Laws.observations():
  {==}
