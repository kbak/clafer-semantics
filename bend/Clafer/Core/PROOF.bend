import Base
import ./LAWS.bend as Laws
import ./Syntax.bend as Syntax
import ./MCS.bend as MCS
import ./Groups.bend as Groups
import ./Constraints.bend as Constraints

def Laws.role_endpoints_present(k, p, r, h):
  Syntax.role_endpoints_present(k, p, r, h)

def Laws.root_shape_no_maps(r):
  Syntax.root_shape_no_maps(r)

def Laws.opt_child_default_differs():
  Syntax.opt_child_default_differs()

def Laws.can_extend_basic_only_basic(sup, h):
  Syntax.can_extend_basic_only_basic(sup, h)

def Laws.erase_preserves_shape(a, fam, heq, c):
  MCS.erase_preserves_shape(a, fam, heq, c)

def Laws.ancestor_refl(n, fam, p):
  Groups.ancestor_refl(n, fam, p)

def Laws.empty_group_holds_iff(n, nu, core, cfg, p, hempty):
  Groups.empty_group_holds_iff(n, nu, core, cfg, p, hempty)

def Laws.direct_group_agrees(n, nu, fam, cfg, p, x, hno_inh):
  Groups.direct_group_agrees(n, nu, fam, cfg, p, x, hno_inh)

def Laws.group_holds_sound(n, nu, core, cfg, p, h):
  Groups.group_holds_sound(n, nu, core, cfg, p, h)

def Laws.group_holds_complete(n, nu, core, cfg, p, gh):
  Groups.group_holds_complete(n, nu, core, cfg, p, gh)

def Laws.widen_denote_invariant(nc, nm, nu, b, env, e):
  Constraints.widen_denote_invariant(nc, nm, nu, b, env, e)

def Laws.empty_universal_true(nc, nm, nu, b, env, x, c, body):
  Constraints.empty_universal_true(nc, nm, nu, b, env, x, c, body)

def Laws.nonempty_undefined_universal_none(nc, nm, nu, b, env, x, dom, body, m, u, hdom, hm, hbody):
  Constraints.nonempty_undefined_universal_none(nc, nm, nu, b, env, x, dom, body, m, u, hdom, hm, hbody)

def Laws.extract_encoded_singleton(nu, tags, u, z, ht):
  Constraints.extract_encoded_singleton(nu, tags, u, z, ht)

def Laws.extract_empty_none(nu, tags):
  Constraints.extract_empty_none(nu, tags)

def Laws.extract_wrong_domain_none(nu, tags, u, k, ht):
  Constraints.extract_wrong_domain_none(nu, tags, u, k, ht)

def Laws.compare_versions_not_less(nu, tags, ud, ue, d, e, hd, he):
  Constraints.compare_versions_not_less(nu, tags, ud, ue, d, e, hd, he)

def Laws.group_overlap_counts_once():
  {==}

def Laws.observations():
  {==}
