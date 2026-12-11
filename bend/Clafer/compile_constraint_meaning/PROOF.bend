import Base
import ./LAWS.bend as Laws
import ./Admissible.bend as Adm
import ./Bridge.bend as Bridge
import ./Fixture.bend as Fixture

def Laws.vertex_same_id(ast, hnodup, att, q, v, w, h):
  Adm.vertex_same_id(ast, hnodup, att, q, v, w, h)

def Laws.map_owner_same_id(ast, hnodup, att, q, e, f, h):
  Adm.map_owner_same_id(ast, hnodup, att, q, e, f, h)

def Laws.bound_arrow_same_id(ast, rf, hnodup, att, q, e, f, ho, hk):
  Adm.bound_arrow_same_id(ast, rf, hnodup, att, q, e, f, ho, hk)

def Laws.vertex_integer(ast, hnodup, att, q, v, h):
  Adm.vertex_integer(ast, hnodup, att, q, v, h)

def Laws.inclusion_of_identity(ast, rf, U, r, m, h, a, c, sel, hi):
  Adm.inclusion_of_identity(ast, rf, U, r, m, h, a, c, sel, hi)

def Laws.links_of_identity(ast, rf, U, m, ep, a1, a2, he):
  Adm.links_of_identity(ast, rf, U, m, ep, a1, a2, he)

def Laws.arity_binding(ast, rf, hnodup, att, U, m, ep, q):
  Adm.arity_binding(ast, rf, hnodup, att, U, m, ep, q)

def Laws.context_binding(ast, rf, hnodup, att, U, m, ep, q, ctx_resolved):
  Adm.context_binding(ast, rf, hnodup, att, U, m, ep, q, ctx_resolved)

def Laws.support_coherent(ast, rf, hnodup, att, U, m, ep, q):
  Adm.support_coherent(ast, rf, hnodup, att, U, m, ep, q)

def Laws.admissible_of_local(ast, rf, U, r, m, hm, hi):
  Adm.admissible_of_local(ast, rf, U, r, m, hm, hi)

def Laws.constraint_to(ast, rf, hnodup, att, domains, U, r, m, ep, q, cert):
  Bridge.constraint_to(ast, rf, hnodup, att, domains, U, r, m, ep, q, cert)

def Laws.constraint_of(ast, rf, hnodup, att, domains, U, r, m, ep, q, rv, adm_o, mod_o, holds):
  Bridge.constraint_of(ast, rf, hnodup, att, domains, U, r, m, ep, q, rv, adm_o, mod_o, holds)

def Laws.glued_constraint_declared(ast, rf, hnodup, att, q):
  Bridge.glued_constraint_declared(ast, rf, hnodup, att, q)

def Laws.glued_constraint_to(ast, rf, hnodup, att, domains, U, r, m, ep, q, cert):
  Bridge.glued_constraint_to(ast, rf, hnodup, att, domains, U, r, m, ep, q, cert)

def Laws.glued_constraint_of(ast, rf, hnodup, att, domains, U, r, m, ep, q, rv, adm_o, mod_o, holds):
  Bridge.glued_constraint_of(ast, rf, hnodup, att, domains, U, r, m, ep, q, rv, adm_o, mod_o, holds)

def Laws.compiled_model_to(ast, rf, hnodup, att, domains, U, r, m, ep, hm, certs):
  Bridge.compiled_model_to(ast, rf, hnodup, att, domains, U, r, m, ep, hm, certs)

def Laws.compiled_model_of(ast, rf, hnodup, att, domains, U, r, m, ep, rv, adm_o, mod_o, rhs):
  Bridge.compiled_model_of(ast, rf, hnodup, att, domains, U, r, m, ep, rv, adm_o, mod_o, rhs)

def Laws.authored_to(ast, rf, hnodup, att, domains, U, r, s, certs):
  Bridge.authored_to(ast, rf, hnodup, att, domains, U, r, s, certs)

def Laws.authored_of(ast, rf, hnodup, att, domains, U, r, s, rv, adm_o, mod_o, hs):
  Bridge.authored_of(ast, rf, hnodup, att, domains, U, r, s, rv, adm_o, mod_o, hs)

def Laws.whole_model_to(ast, rf, hnodup, att, domains, U, r, s, selected, typeds_main, typeds_p, typeds_r, adms, bch, bcts, certs_disj, certs_fld, certs_grp, certs_auth, hms_main, hms_p, hms_r, hm_inh, hm_auth, lhs):
  Bridge.whole_model_to(ast, rf, hnodup, att, domains, U, r, s, selected, typeds_main, typeds_p, typeds_r, adms, bch, bcts, certs_disj, certs_fld, certs_grp, certs_auth, hms_main, hms_p, hms_r, hm_inh, hm_auth, lhs)

def Laws.whole_model_of(ast, rf, hnodup, att, domains, U, r, s, selected, rv, adm_o, mod_o, typeds, adms, bch, bdt1, bdt2, bcts, locs_extra, rhs):
  Bridge.whole_model_of(ast, rf, hnodup, att, domains, U, r, s, selected, rv, adm_o, mod_o, typeds, adms, bch, bdt1, bdt2, bcts, locs_extra, rhs)

def Laws.candidate_selected_structural_and_admissible():
  Fixture.selected_structural_and_admissible()

def Laws.candidate_whole_model_exact():
  Fixture.config_true_glued_model()

def Laws.observations():
  {==}
