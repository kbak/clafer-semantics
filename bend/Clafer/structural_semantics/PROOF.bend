import Base
import ./LAWS.bend as Laws
import ./Core.bend as Core
import ./Structural.bend as Structural
import ./AbstractMultiplicity.bend as AbstractMultiplicity
import ./Interpret.bend as Interpret
import ./Bridge.bend as Bridge
import ./Normalization.bend as Normalization
import ./Fixture.bend as Fixture

def Laws.ancestor_to_bounded(n,m,d,e,anc):
  Core.ancestor_to_bounded(n,m,d,e,anc)

def Laws.bounded_to_ancestor(n,m,d,e,idx,hk):
  Core.bounded_to_ancestor(n,m,d,e,idx,hk)

def Laws.wf_to_family_wf(n,m,wf):
  Core.wf_to_family_wf(n,m,wf)

def Laws.erase_shape_preserved(ast,root_fallback,hnodup,c,parent_known):
  Core.erase_shape_preserved(ast,root_fallback,hnodup,c,parent_known)

def Laws.erase_well_formed(ast,root_fallback,input):
  Core.erase_well_formed(ast,root_fallback,input)

def Laws.declaration_disjoint_to(n,U,m,s,dd):
  Structural.declaration_disjoint_to(n,U,m,s,dd)

def Laws.declaration_disjoint_of(n,U,m,s,pw):
  Structural.declaration_disjoint_of(n,U,m,s,pw)

def Laws.abstract_cover_to(n,U,m,s,d,cov,x,hx):
  Structural.abstract_cover_to(n,U,m,s,d,cov,x,hx)

def Laws.abstract_cover_of(n,U,m,s,d,cov):
  Structural.abstract_cover_of(n,U,m,s,d,cov)

def Laws.abstract_disjoint_to(n,U,m,s,d,disj):
  Structural.abstract_disjoint_to(n,U,m,s,d,disj)

def Laws.abstract_disjoint_of(n,U,m,s,d,disj):
  Structural.abstract_disjoint_of(n,U,m,s,d,disj)

def Laws.unused_abstract_empty(n,U,m,wf,s,cov_tab,d,hd_abs,unused,x,hx):
  Structural.unused_abstract_empty(n,U,m,wf,s,cov_tab,d,hd_abs,unused,x,hx)

def Laws.structural_reaches(n,U,m,wf,sup,s,rooted,cov_tab,ptab,x):
  Structural.structural_reaches(n,U,m,wf,sup,s,rooted,cov_tab,ptab,x)

def Laws.structural_rename_forward(n,U,V,m,s,bij,root_v,hroot,bvs,sat):
  Structural.structural_rename_forward(n,U,V,m,s,bij,root_v,hroot,bvs,sat)

def Laws.structural_rename_backward(n,U,V,m,s,bij,root_v,hroot,bvs,sat_v):
  Structural.structural_rename_backward(n,U,V,m,s,bij,root_v,hroot,bvs,sat_v)

def Laws.unrestricted_holds(H,I,key):
  AbstractMultiplicity.unrestricted_holds(H,I,key)

def Laws.abstract_multiplicity_omitted(n,U,parents,abstracts,s):
  AbstractMultiplicity.omitted(n,U,parents,abstracts,s)

def Laws.global_fin_to(n,U,s,d,r,k,e1,e2,g):
  AbstractMultiplicity.global_fin_to(n,U,s,d,r,k,e1,e2,g)

def Laws.global_fin_of(n,U,s,d,r,k,e1,e2,c):
  AbstractMultiplicity.global_fin_of(n,U,s,d,r,k,e1,e2,c)

def Laws.per_parent_fin_at_to(n,U,s,d,r,p,k,e1,e2,bounds):
  AbstractMultiplicity.per_parent_fin_at_to(n,U,s,d,r,p,k,e1,e2,bounds)

def Laws.per_parent_fin_at_of(n,U,s,d,r,p,k,e1,e2,c):
  AbstractMultiplicity.per_parent_fin_at_of(n,U,s,d,r,p,k,e1,e2,c)

def Laws.subview_upper(n,U,s,d,a,lo,hi,subset,bound):
  AbstractMultiplicity.subview_upper(n,U,s,d,a,lo,hi,subset,bound)

def Laws.inherited_union_to(n,U,m,wf,s,inh_tab,d,a,path,x,u):
  AbstractMultiplicity.inherited_union_to(n,U,m,wf,s,inh_tab,d,a,path,x,u)

def Laws.inherited_union_of(n,U,s,d,a,x,hax):
  AbstractMultiplicity.inherited_union_of(n,U,s,d,a,x,hax)

def Laws.per_parent_of_multiplicities(n,U,m,s,h,d,p,hpar):
  AbstractMultiplicity.per_parent_of_multiplicities(n,U,m,s,h,d,p,hpar)

def Laws.head_set_valued(n,U,m,s,d):
  Interpret.head_set_valued(n,U,m,s,d)

def Laws.deref_set_valued(n,U,m,s,d):
  Interpret.deref_set_valued(n,U,m,s,d)

def Laws.parent_inverse(n,U,m,s,d):
  Interpret.parent_inverse(n,U,m,s,d)

def Laws.target_commutes(n,U,m,s,d):
  Interpret.target_commutes(n,U,m,s,d)

def Laws.parent_one_to(n,U,m,s,typed1,typed2,d,p,hp,one,xu,hx):
  Interpret.parent_one_to(n,U,m,s,typed1,typed2,d,p,hp,one,xu,hx)

def Laws.parent_one_of(n,U,m,s,typed,adm1,adm2,d,p,hp,parents):
  Interpret.parent_one_of(n,U,m,s,typed,adm1,adm2,d,p,hp,parents)

def Laws.deref_one_to(n,U,m,s,typed1,typed2,d,t,ht,one,xu,hx):
  Interpret.deref_one_to(n,U,m,s,typed1,typed2,d,t,ht,one,xu,hx)

def Laws.deref_one_of(n,U,m,s,typed,adm1,adm2,d,t,ht,refs):
  Interpret.deref_one_of(n,U,m,s,typed,adm1,adm2,d,t,ht,refs)

def Laws.head_multiplicity_to(n,U,m,s,bch,adm1,adm2,d,p,hp,tm,pu,hp_mem):
  Interpret.head_multiplicity_to(n,U,m,s,bch,adm1,adm2,d,p,hp,tm,pu,hp_mem)

def Laws.head_multiplicity_of(n,U,m,s,bch,adm_live,adm_inj1,adm_inj2,d,p,hp,mults):
  Interpret.head_multiplicity_of(n,U,m,s,bch,adm_live,adm_inj1,adm_inj2,d,p,hp,mults)

def Laws.key_local_to_keys(n,U,m,s,typed,ps,rs,adms,d,p,t,hp,ht,key,xu,yu,ant):
  Interpret.key_local_to_keys(n,U,m,s,typed,ps,rs,adms,d,p,t,hp,ht,key,xu,yu,ant)

def Laws.key_local_of_keys(n,U,m,s,typed,adms,parents,refs,keys,d,p,t,hk,hp,ht):
  Interpret.key_local_of_keys(n,U,m,s,typed,adms,parents,refs,keys,d,p,t,hk,hp,ht)

def Laws.structural_split_to(n,U,m,s,sat):
  Bridge.structural_split_to(n,U,m,s,sat)

def Laws.structural_split_of(n,U,m,s,typed,glob,loc):
  Bridge.structural_split_of(n,U,m,s,typed,glob,loc)

def Laws.local_model(n,U,m,s,sup,typeds,adms,locs,bch,bdt1,bdt2):
  Bridge.local_model(n,U,m,s,sup,typeds,adms,locs,bch,bdt1,bdt2)

def Laws.local_model_backward(n,U,m,s,wf,sup,typeds_main,typeds_p,typeds_r,adms,bch,models_main,models_p,models_r):
  Bridge.local_model_backward(n,U,m,s,wf,sup,typeds_main,typeds_p,typeds_r,adms,bch,models_main,models_p,models_r)

def Laws.structural_model_to(n,U,m,s,sup,adms,bch,bdt1,bdt2,sats):
  Bridge.structural_model_to(n,U,m,s,sup,adms,bch,bdt1,bdt2,sats)

def Laws.structural_model_of(n,U,m,s,wf,sup,typed,glob,typeds_main,typeds_p,typeds_r,adms,bch,models_main,models_p,models_r):
  Bridge.structural_model_of(n,U,m,s,wf,sup,typed,glob,typeds_main,typeds_p,typeds_r,adms,bch,models_main,models_p,models_r)

def Laws.compiled_bank_to(ast,root_fallback,hnodup,attachments,h,U,s,model):
  Bridge.compiled_bank_to(ast,root_fallback,hnodup,attachments,h,U,s,model)

def Laws.compiled_bank_of(ast,root_fallback,hnodup,attachments,h,U,s,model):
  Bridge.compiled_bank_of(ast,root_fallback,hnodup,attachments,h,U,s,model)

def Laws.erasure_correspondence_to(ast,root_fallback,hnodup,attachments,input,h,sup,U,s,adms,bch,sat0,sats_ts,sats_ms,sats_p1,sats_p2,sats_r1,sats_r2):
  Bridge.erasure_correspondence_to(ast,root_fallback,hnodup,attachments,input,h,sup,U,s,adms,bch,sat0,sats_ts,sats_ms,sats_p1,sats_p2,sats_r1,sats_r2)

def Laws.erasure_correspondence_of(ast,root_fallback,hnodup,attachments,h,sup,U,s,adms,bch,bdt1,bdt2,sats):
  Bridge.erasure_correspondence_of(ast,root_fallback,hnodup,attachments,h,sup,U,s,adms,bch,bdt1,bdt2,sats)

def Laws.equal_erasure_satisfaction_to(a,rf_a,hnodup_a,att_a,ha,sa,b,rf_b,hnodup_b,att_b,hb,sb,he,U,raw,adms_b,bch_b,bdt1_b,bdt2_b,sats_a_core):
  Bridge.equal_erasure_satisfaction_to(a,rf_a,hnodup_a,att_a,ha,sa,b,rf_b,hnodup_b,att_b,hb,sb,he,U,raw,adms_b,bch_b,bdt1_b,bdt2_b,sats_a_core)

def Laws.equal_erasure_satisfaction_of(a,rf_a,hnodup_a,att_a,ha,sa,b,rf_b,hnodup_b,att_b,hb,sb,he,U,raw,adms_a,bch_a,bdt1_a,bdt2_a,sats_b_core):
  Bridge.equal_erasure_satisfaction_of(a,rf_a,hnodup_a,att_a,ha,sa,b,rf_b,hnodup_b,att_b,hb,sb,he,U,raw,adms_a,bch_a,bdt1_a,bdt2_a,sats_b_core)

def Laws.normalize_typed(n,U,m,g,tab,root,aligned):
  Normalization.normalize_typed(n,U,m,g,tab,root,aligned)

def Laws.normalize_local_conditions(n,U,m,wf,sup,g,tab,root,aligned,adms,bti1,bti2,models,iws):
  Normalization.local_conditions(n,U,m,wf,sup,g,tab,root,aligned,adms,bti1,bti2,models,iws)

def Laws.normalize_satisfies(n,U,m,wf,sup,g,tab,root,aligned,glob,adms,bti1,bti2,models,iws):
  Normalization.normalize_satisfies(n,U,m,wf,sup,g,tab,root,aligned,glob,adms,bti1,bti2,models,iws)

def Laws.fixture_satisfies_true():
  Fixture.satisfies_true()

def Laws.fixture_satisfies_ast_true():
  Fixture.satisfies_ast_true()

def Laws.fixture_equal_erasure_alt_satisfies():
  Fixture.equal_erasure_alt_satisfies()

def Laws.fixture_overlap_compiled_model_accepted():
  Fixture.overlap_compiled_model_accepted()

def Laws.fixture_overlap_satisfies_rejected(bad):
  Fixture.overlap_satisfies_rejected(bad)

def Laws.fixture_overlap_satisfies_ast_rejected(bad):
  Fixture.overlap_satisfies_ast_rejected(bad)

def Laws.fixture_abstract_mult_omitted():
  Fixture.abstract_mult_omitted_holds()

def Laws.fixture_abstract_mult_exact():
  Fixture.abstract_mult_exact_holds()

def Laws.fixture_abstract_mult_tight_rejected(bad):
  Fixture.abstract_mult_tight_rejected(bad)

def Laws.fixture_all_objects_reachable(u):
  Fixture.all_objects_reachable(u)

def Laws.fixture_renamed_satisfies():
  Fixture.renamed_satisfies()

def Laws.fixture_normalized_satisfies():
  Fixture.normalized_satisfies()

def Laws.candidate_selected_exact():
  {==}

def Laws.candidate_selected_compiled_model(keep):
  Fixture.compiled_is_model(keep)

def Laws.observations():
  {==}

def main() -> Nat:
  Zero{}
