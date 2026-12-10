import Base
import ./LAWS.bend as Laws
import ./Fan.bend as Fan
import ./Bank.bend as Bank
import ./Semantics.bend as Semantics
import ./Fixture.bend as Fixture

def Laws.fan_binding_valid(n,fam,tab,d):
  Fan.fan_binding_valid(n,fam,tab,d)

def Laws.cover_formula_valid(n,fam,tab,d):
  Fan.cover_formula_valid(n,fam,tab,d)

def Laws.disjoint_formula_valid(n,fam,tab,d):
  Fan.disjoint_formula_valid(n,fam,tab,d)

def Laws.cover_to(n,U,eff,s,d,sat):
  Fan.cover_to(n,U,eff,s,d,sat)

def Laws.cover_of(n,U,eff,s,d,adms,cov):
  Fan.cover_of(n,U,eff,s,d,adms,cov)

def Laws.disjoint_to(n,U,eff,s,d,inh,cert):
  Fan.disjoint_to(n,U,eff,s,d,inh,cert)

def Laws.disjoint_of(n,U,eff,s,d,adms,disj):
  Fan.disjoint_of(n,U,eff,s,d,adms,disj)

def Laws.bank_admitted(ast,rf,hnodup,attachments):
  Bank.realized_bank_admitted(ast,rf,hnodup,attachments)

def Laws.declarations_to(ast,rf,hnodup,attachments,sym,b,mem):
  Bank.declarations_to(ast,rf,hnodup,attachments,sym,b,mem)

def Laws.declarations_of(ast,rf,hnodup,attachments,sym,b,dec):
  Bank.declarations_of(ast,rf,hnodup,attachments,sym,b,dec)

def Laws.cover_declared(ast,rf,hnodup,attachments,p):
  Bank.cover_declared(ast,rf,hnodup,attachments,p)

def Laws.disjoint_declared(ast,rf,hnodup,attachments,p):
  Bank.disjoint_declared(ast,rf,hnodup,attachments,p)

def Laws.field_declared(ast,rf,hnodup,attachments,p):
  Bank.field_declared(ast,rf,hnodup,attachments,p)

def Laws.defaults(ast,rf,hnodup,attachments):
  Bank.defaults(ast,rf,hnodup,attachments)

def Laws.glued_well_formed(ast,rf,attachments,input):
  Bank.glued(ast,rf,attachments,input)

def Laws.glued_declarations_to(ast,rf,hnodup,attachments,sym,b,mem):
  Bank.glued_declarations_to(ast,rf,hnodup,attachments,sym,b,mem)

def Laws.glued_declarations_of(ast,rf,hnodup,attachments,sym,b,dec):
  Bank.glued_declarations_of(ast,rf,hnodup,attachments,sym,b,dec)

def Laws.descend_reduct(ast,rf,U,s):
  Bank.descend_reduct(ast,rf,U,s)

def Laws.original_satisfaction_to(ast,rf,attachments,U,authored,m,f,sat):
  Bank.original_satisfaction_to(ast,rf,attachments,U,authored,m,f,sat)

def Laws.original_satisfaction_of(ast,rf,attachments,U,authored,m,f,sat):
  Bank.original_satisfaction_of(ast,rf,attachments,U,authored,m,f,sat)

def Laws.glued_model_to(ast,rf,hnodup,attachments,OmegaV,OmegaE,meaning,m,hm):
  Bank.glued_model_to(ast,rf,hnodup,attachments,OmegaV,OmegaE,meaning,m,hm)

def Laws.glued_model_of(ast,rf,hnodup,attachments,OmegaV,OmegaE,meaning,ext,m,hm):
  Bank.glued_model_of(ast,rf,hnodup,attachments,OmegaV,OmegaE,meaning,ext,m,hm)

def Laws.field_cert_to(ast,rf,U,s,p,bct,cert):
  Semantics.field_cert_to(ast,rf,U,s,p,bct,cert)

def Laws.field_of(ast,rf,attachments,U,authored,s,p,bct,holds):
  Semantics.field_of(ast,rf,attachments,U,authored,s,p,bct,holds)

def Laws.abstract_to(ast,rf,attachments,U,authored,s,inh,sat_cov,certs_disj):
  Semantics.abstract_to(ast,rf,attachments,U,authored,s,inh,sat_cov,certs_disj)

def Laws.abstract_of(ast,rf,attachments,U,authored,s,adms,abs):
  Semantics.abstract_of(ast,rf,attachments,U,authored,s,adms,abs)

def Laws.bank_model_to(ast,rf,hnodup,attachments,U,authored,s,inh,certs_disj,bcts_fld,certs_fld,hm1,hm2):
  Semantics.bank_model_to(ast,rf,hnodup,attachments,U,authored,s,inh,certs_disj,bcts_fld,certs_fld,hm1,hm2)

def Laws.bank_model_of(ast,rf,hnodup,attachments,U,authored,authored_ext,s,adms_abs,bcts_fld,ho,ha,hf):
  Semantics.bank_model_of(ast,rf,hnodup,attachments,U,authored,authored_ext,s,adms_abs,bcts_fld,ho,ha,hf)

def Laws.correspondence_to(ast,rf,hnodup,attachments,U,authored,s,selected,typeds_main,typeds_p,typeds_r,adms,bch,bcts,certs_disj,certs_fld,certs_grp,hms_main,hms_p,hms_r,hm_inh,hm_auth,hm_cov):
  Semantics.correspondence_to(ast,rf,hnodup,attachments,U,authored,s,selected,typeds_main,typeds_p,typeds_r,adms,bch,bcts,certs_disj,certs_fld,certs_grp,hms_main,hms_p,hms_r,hm_inh,hm_auth,hm_cov)

def Laws.correspondence_of(ast,rf,hnodup,attachments,U,authored,authored_ext,s,selected,typeds,adms,bch,bdt1,bdt2,bcts,locs,hc,ha,hg):
  Semantics.correspondence_of(ast,rf,hnodup,attachments,U,authored,authored_ext,s,selected,typeds,adms,bch,bdt1,bdt2,bcts,locs,hc,ha,hg)

def Laws.whole_model_to(ast,rf,hnodup,attachments,U,authored,s,selected,typeds_main,typeds_p,typeds_r,adms,bch,bcts,certs_disj,certs_fld,certs_grp,hms_main,hms_p,hms_r,hm_inh,hm_auth,lhs):
  Semantics.whole_model_to(ast,rf,hnodup,attachments,U,authored,s,selected,typeds_main,typeds_p,typeds_r,adms,bch,bcts,certs_disj,certs_fld,certs_grp,hms_main,hms_p,hms_r,hm_inh,hm_auth,lhs)

def Laws.whole_model_of(ast,rf,hnodup,attachments,U,authored,authored_ext,s,selected,typeds,adms,bch,bdt1,bdt2,bcts,locs_extra,rhs):
  Semantics.whole_model_of(ast,rf,hnodup,attachments,U,authored,authored_ext,s,selected,typeds,adms,bch,bdt1,bdt2,bcts,locs_extra,rhs)

def Laws.forget_recovers_augmented(ast,rf,input):
  Bank.forget_recovers_augmented(ast,rf,input)

def Laws.candidate_selected_base():
  Fixture.selected_base()

def Laws.candidate_selected_exact():
  Fixture.config_true_glued_model()

def Laws.observations():
  {==}
