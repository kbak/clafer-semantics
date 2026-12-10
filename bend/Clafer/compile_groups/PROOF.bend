import Base
import ./LAWS.bend as Laws
import ./Support.bend as Support
import ./Groups.bend as Groups
import ./Semantics.bend as Semantics
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture

def Laws.child_to(C,family,p,c,ex):
  Support.child_to(C,family,p,c,ex)

def Laws.child_of(C,family,p,c,ex):
  Support.child_of(C,family,p,c,ex)

def Laws.formula_valid(C,family,gid):
  Support.formula_valid(C,family,gid)

def Laws.complete_admitted(ast,root_fallback,hnodup,attachments):
  Groups.complete_admitted(ast,root_fallback,hnodup,attachments)

def Laws.complete_declarations_to(ast,root_fallback,hnodup,attachments,sym,b,mem):
  Groups.complete_declarations_to(ast,root_fallback,hnodup,attachments,sym,b,mem)

def Laws.complete_declarations_of(ast,root_fallback,hnodup,attachments,sym,b,dec):
  Groups.complete_declarations_of(ast,root_fallback,hnodup,attachments,sym,b,dec)

def Laws.group_declared(ast,root_fallback,hnodup,attachments,p):
  Groups.group_declared(ast,root_fallback,hnodup,attachments,p)

def Laws.group_owner_eq(ast,root_fallback,p):
  Groups.group_owner_eq(ast,root_fallback,p)

def Laws.group_context_eq(ast,root_fallback,p):
  Groups.group_context_eq(ast,root_fallback,p)

def Laws.promote_embed(ast,root_fallback,attachments,f):
  Groups.promote_embed(ast,root_fallback,attachments,f)

def Laws.group_label_unlabel(ast,root_fallback):
  Groups.group_label_unlabel(ast,root_fallback)

def Laws.complete_defaults(ast,root_fallback,hnodup,attachments):
  Groups.complete_defaults(ast,root_fallback,hnodup,attachments)

def Laws.glued_groups_well_formed(ast,root_fallback,attachments,input):
  Groups.glued_groups(ast,root_fallback,attachments,input)

def Laws.glued_declarations_to(ast,root_fallback,hnodup,attachments,sym,b,mem):
  Groups.glued_declarations_to(ast,root_fallback,hnodup,attachments,sym,b,mem)

def Laws.glued_declarations_of(ast,root_fallback,hnodup,attachments,sym,b,dec):
  Groups.glued_declarations_of(ast,root_fallback,hnodup,attachments,sym,b,dec)

def Laws.glued_group_declared(ast,root_fallback,hnodup,attachments,p):
  Groups.glued_group_declared(ast,root_fallback,hnodup,attachments,p)

def Laws.original_satisfaction_to(ast,root_fallback,attachments,U,authored,m,f,sat):
  Groups.original_satisfaction_to(ast,root_fallback,attachments,U,authored,m,f,sat)

def Laws.original_satisfaction_of(ast,root_fallback,attachments,U,authored,m,f,sat):
  Groups.original_satisfaction_of(ast,root_fallback,attachments,U,authored,m,f,sat)

def Laws.glued_model_to(ast,root_fallback,hnodup,attachments,OmegaV,OmegaE,meaning,m,hm1,hm2):
  Groups.glued_model_to(ast,root_fallback,hnodup,attachments,OmegaV,OmegaE,meaning,m,hm1,hm2)

def Laws.glued_model_of(ast,root_fallback,hnodup,attachments,OmegaV,OmegaE,meaning,ext,m,sat_orig,sat_grp):
  Groups.glued_model_of(ast,root_fallback,hnodup,attachments,OmegaV,OmegaE,meaning,ext,m,sat_orig,sat_grp)

def Laws.head_relation_to(n,U,m,s,c,present,x,y,e,he,mem):
  Semantics.head_relation_to(n,U,m,s,c,present,x,y,e,he,mem)

def Laws.head_relation_of(n,U,m,s,typed,c,present,x,y,e,he,hcont):
  Semantics.head_relation_of(n,U,m,s,typed,c,present,x,y,e,he,hcont)

def Laws.objects_interpret_to(n,U,m,s,p,x,y,obj):
  Semantics.objects_interpret_to(n,U,m,s,p,x,y,obj)

def Laws.objects_interpret_of(n,U,m,s,typed,p,x,y,ch):
  Semantics.objects_interpret_of(n,U,m,s,typed,p,x,y,ch)

def Laws.raw_satisfies_to(n,U,m,s,gid,bct,raw):
  Semantics.raw_satisfies_to(n,U,m,s,gid,bct,raw)

def Laws.raw_satisfies_of(n,U,m,s,gid,bct,holds):
  Semantics.raw_satisfies_of(n,U,m,s,gid,bct,holds)

def Laws.satisfies_of(n,U,m,s,gid,bct,holds):
  Semantics.satisfies_of(n,U,m,s,gid,bct,holds)

def Laws.cert_satisfies_to(n,U,m,s,gid,bct,cert):
  Semantics.cert_satisfies_to(n,U,m,s,gid,bct,cert)

def Laws.cert_satisfies_of(n,U,m,s,gid,bct,holds):
  Semantics.cert_satisfies_of(n,U,m,s,gid,bct,holds)

def Laws.finite_bounds_to(n,U,m,s,p,holds,x,k,e1,e2,hx):
  Semantics.finite_bounds_to(n,U,m,s,p,holds,x,k,e1,e2,hx)

def Laws.finite_bounds_of(n,U,m,s,p,cnts):
  Semantics.finite_bounds_of(n,U,m,s,p,cnts)

def Laws.direct_child_to(n,U,m,s,p,no_inherited,x,y,ch):
  Semantics.direct_child_to(n,U,m,s,p,no_inherited,x,y,ch)

def Laws.direct_child_of(n,U,m,s,p,x,y,dc):
  Semantics.direct_child_of(n,U,m,s,p,x,y,dc)

def Laws.empty_children(n,U,m,s,p,is_empty,x,y,ch):
  Semantics.empty_children(n,U,m,s,p,is_empty,x,y,ch)

def Laws.empty_holds_to(n,U,m,s,p,is_empty1,is_empty2,holds):
  Semantics.empty_holds_to(n,U,m,s,p,is_empty1,is_empty2,holds)

def Laws.empty_holds_of(n,U,m,s,p,is_empty1,is_empty2,cnts):
  Semantics.empty_holds_of(n,U,m,s,p,is_empty1,is_empty2,cnts)

def Laws.descend_groups_reduct(ast,root_fallback,U,s):
  Semantics.descend_groups_reduct(ast,root_fallback,U,s)

def Laws.generated_group_cert_to(ast,root_fallback,U,s,gid,bct,cert):
  Semantics.generated_group_cert_to(ast,root_fallback,U,s,gid,bct,cert)

def Laws.generated_group_of(ast,root_fallback,attachments,U,authored,s,gid,bct,holds):
  Semantics.generated_group_of(ast,root_fallback,attachments,U,authored,s,gid,bct,holds)

def Laws.glued_group_of(ast,root_fallback,attachments,U,authored,s,m,realizes,gid,bct,holds):
  Semantics.glued_group_of(ast,root_fallback,attachments,U,authored,s,m,realizes,gid,bct,holds)

def Laws.glued_group_cert_to(ast,root_fallback,U,s,m,gid,same,hs_ctx,hs_forth,hs_back,bct,cert):
  Semantics.glued_group_cert_to(ast,root_fallback,U,s,m,gid,same,hs_ctx,hs_forth,hs_back,bct,cert)

def Laws.descended_group_of(ast,root_fallback,attachments,U,authored,s,gid,bct,holds):
  Semantics.descended_group_of(ast,root_fallback,attachments,U,authored,s,gid,bct,holds)

def Laws.descended_group_cert_to(ast,root_fallback,U,s,gid,bct,cert):
  Semantics.descended_group_cert_to(ast,root_fallback,U,s,gid,bct,cert)

def Laws.descended_model_to(ast,root_fallback,hnodup,attachments,U,authored,authored_ext1,authored_ext2,s,hm1,hm2):
  Semantics.descended_model_to(ast,root_fallback,hnodup,attachments,U,authored,authored_ext1,authored_ext2,s,hm1,hm2)

def Laws.descended_model_of(ast,root_fallback,hnodup,attachments,U,authored,authored_ext1,authored_ext2,authored_ext3,s,sat_orig,bcts,holds_grp):
  Semantics.descended_model_of(ast,root_fallback,hnodup,attachments,U,authored,authored_ext1,authored_ext2,authored_ext3,s,sat_orig,bcts,holds_grp)

def Laws.empty_no_support_arrows(gc,e):
  Fixture.empty_no_support_arrows(gc,e)

def Laws.empty_no_role_maps(gc,m):
  Fixture.empty_no_role_maps(gc,m)

def Laws.candidate_selected_optional_fibers():
  Fixture.overlap_optional_fibers_hold(Candidate.preserve_shared_identity())

def Laws.candidate_selected_exact():
  Fixture.overlap_true_glued()

def Laws.observations():
  {==}
