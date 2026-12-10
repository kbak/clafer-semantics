import Base
import ./LAWS.bend as Laws
import ./Core.bend as Core
import ./Views.bend as Views
import ./Local.bend as Local
import ./Compatibility.bend as Compatibility
import ./Fixture.bend as Fixture

def Laws.forget_ast(ast,rf):
  Core.forget_ast(ast,rf)

def Laws.explicit_abstract_of_ast_at(ast,rf,c):
  Core.explicit_abstract_of_ast_at(ast,rf,c)

def Laws.abstracts_generic_to(n,U,m,s,abs):
  Core.abstracts_generic_to(n,U,m,s,abs)

def Laws.abstracts_generic_of(n,U,m,s,gen):
  Core.abstracts_generic_of(n,U,m,s,gen)

def Laws.explicit_leaf_empty(n,U,m,s,abs,d,hd,leaf,x,hx):
  Core.explicit_leaf_empty(n,U,m,s,abs,d,hd,leaf,x,hx)

def Laws.ancestor_subset(n,U,m,s,q,p,path,inhs,x,hx):
  Core.ancestor_subset(n,U,m,s,q,p,path,inhs,x,hx)

def Laws.reaches(n,U,m,wf,selected,s,rooted,cov_tab,ptab,x):
  Core.reaches(n,U,m,wf,selected,s,rooted,cov_tab,ptab,x)

def Laws.view_subset(n,U,s,f,q,x,v):
  Views.view_subset(n,U,s,f,q,x,v)

def Laws.view_mono(n,U,s,f,q,p,h,x,v):
  Views.view_mono(n,U,s,f,q,p,h,x,v)

def Laws.same_parent_fiber_to(n,U,s,f,q,p,x,y,hp,c):
  Views.same_parent_fiber_to(n,U,s,f,q,p,x,y,hp,c)

def Laws.same_parent_fiber_of(n,U,s,f,q,p,x,y,hq,c):
  Views.same_parent_fiber_of(n,U,s,f,q,p,x,y,hq,c)

def Laws.disjoint_views(n,U,m,s,parents,f,p,q,r,hf,disj,x,vq,vr):
  Views.disjoint_views(n,U,m,s,parents,f,p,q,r,hf,disj,x,vq,vr)

def Laws.view_cover(n,U,m,s,typed,parents,f,p,hf,I,contexts,cover,x,hx):
  Views.view_cover(n,U,m,s,typed,parents,f,p,hf,I,contexts,cover,x,hx)

def Laws.abstract_parent_cover(n,U,m,s,typed,parents,abs,f,p,hf,hp,x,hx):
  Views.abstract_parent_cover(n,U,m,s,typed,parents,abs,f,p,hf,hp,x,hx)

def Laws.constraint_on_subtype(n,U,m,s,q,p,path,inhs,body,h,x,hx):
  Views.constraint_on_subtype(n,U,m,s,q,p,path,inhs,body,h,x,hx)

def Laws.constraint_on_view(n,U,s,f,q,body,h,x,hx):
  Views.constraint_on_view(n,U,s,f,q,body,h,x,hx)

def Laws.context_parents(n,U,m,s,parents,f,p,q,hf,x,hx):
  Views.context_parents(n,U,m,s,parents,f,p,q,hf,x,hx)

def Laws.context_references(n,U,m,s,refs,f,t,q,hf,x,hx):
  Views.context_references(n,U,m,s,refs,f,t,q,hf,x,hx)

def Laws.context_multiplicity(n,U,m,s,mult,f,p,q,hf,path,inhs,x,hx):
  Views.context_multiplicity(n,U,m,s,mult,f,p,q,hf,path,inhs,x,hx)

def Laws.deref_agrees(n,U,m,s,refs,f,q,t,hf,x,y,z,hv,hz):
  Views.deref_agrees(n,U,m,s,refs,f,q,t,hf,x,y,z,hv,hz)

def Laws.owner_agrees(n,U,m,s,parents,f,p,hf,x,y,z,hx,hy,hz):
  Views.owner_agrees(n,U,m,s,parents,f,p,hf,x,y,z,hx,hy,hz)

def Laws.child_view_to(n,U,m,s,q,x,y,hx,ch):
  Views.child_view_to(n,U,m,s,q,x,y,hx,ch)

def Laws.child_view_of(n,U,m,s,q,x,y,ex):
  Views.child_view_of(n,U,m,s,q,x,y,ex)

def Laws.view_inverse(n,U,m,s,f,q):
  Views.view_inverse(n,U,m,s,f,q)

def Laws.view_commutes(n,U,m,s,f,q):
  Views.view_commutes(n,U,m,s,f,q)

def Laws.head_links_injective(n,U,m,s,f,q,l1,l2,same):
  Views.head_links_injective(n,U,m,s,f,q,l1,l2,same)

def Laws.deref_links_injective(n,U,m,s,f,q,l1,l2,same):
  Views.deref_links_injective(n,U,m,s,f,q,l1,l2,same)

def Laws.target_links_injective(n,U,m,s,f,q,p1,p2,same):
  Views.target_links_injective(n,U,m,s,f,q,p1,p2,same)

def Laws.head_view_relation_to(n,U,m,s,f,q,p_c,pu,op,x_c,red):
  Views.head_view_relation_to(n,U,m,s,f,q,p_c,pu,op,x_c,red)

def Laws.head_view_relation_of(n,U,m,s,typed,f,q,p_c,pu,op,x_c,hcont):
  Views.head_view_relation_of(n,U,m,s,typed,f,q,p_c,pu,op,x_c,hcont)

def Laws.deref_view_relation_to(n,U,m,s,f,q,x_c,t_c,tu,ot,red):
  Views.deref_view_relation_to(n,U,m,s,f,q,x_c,t_c,tu,ot,red)

def Laws.deref_view_relation_of(n,U,m,s,f,q,x_c,t_c,tu,ot,hderef):
  Views.deref_view_relation_of(n,U,m,s,f,q,x_c,t_c,tu,ot,hderef)

def Laws.local_model(n,U,m,s,selected,typeds,adms,locs,bch,bdt1,bdt2):
  Local.local_model(n,U,m,s,selected,typeds,adms,locs,bch,bdt1,bdt2)

def Laws.local_model_to(n,U,m,s,selected,typeds_main,typeds_p,typeds_r,adms,bch,models_main,models_p,models_r):
  Local.local_model_to(n,U,m,s,selected,typeds_main,typeds_p,typeds_r,adms,bch,models_main,models_p,models_r)

def Laws.strict_ancestor_abstract(n,eff,sup,p,a,path,hne):
  Compatibility.strict_ancestor_abstract(n,eff,sup,p,a,path,hne)

def Laws.guarded_flags(n,m,selected,sup,d):
  Compatibility.guarded_flags(n,m,selected,sup,d)

def Laws.guarded_groups_to(n,U,m,s,sup,flags,bounds,grps):
  Compatibility.guarded_groups_to(n,U,m,s,sup,flags,bounds,grps)

def Laws.guarded_groups_of(n,U,m,s,sup,flags,bounds,grps):
  Compatibility.guarded_groups_of(n,U,m,s,sup,flags,bounds,grps)

def Laws.guarded_compatibility_to(n,U,m,s,sup,flags,bounds,sat):
  Compatibility.guarded_compatibility_to(n,U,m,s,sup,flags,bounds,sat)

def Laws.guarded_compatibility_of(n,U,m,s,sup,flags,bounds,sat):
  Compatibility.guarded_compatibility_of(n,U,m,s,sup,flags,bounds,sat)

def Laws.supported_input_compatibility_to(ast,rf,U,s,selected,sup,sat):
  Compatibility.supported_input_compatibility_to(ast,rf,U,s,selected,sup,sat)

def Laws.supported_input_compatibility_of(ast,rf,U,s,selected,sup,sat):
  Compatibility.supported_input_compatibility_of(ast,rf,U,s,selected,sup,sat)

def Laws.candidate_selected_local_and_abstracts():
  Fixture.selected_local_and_abstracts()

def Laws.candidate_selected_exact():
  Fixture.main_true_satisfies()

def Laws.observations():
  {==}
