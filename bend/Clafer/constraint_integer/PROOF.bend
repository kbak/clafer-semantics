import Base
import ./LAWS.bend as Laws
import ./Binding.bend as Binding
import ./Fragment.bend as Fragment
import ./Navigation.bend as Navigation
import ./Compare.bend as Compare
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture

def Laws.binding_graph_valid(s,U,m):
  Binding.graph_valid(s,U,m)

def Laws.binding_to_ambient(s,U,r,m,b):
  Binding.binding_to_ambient_valid(s,U,r,m,b)

def Laws.binding_widen_subset(s,U,m,x,y,w,supply):
  Binding.widen_subset(s,U,m,x,y,w,supply)

def Laws.binding_singleton_defined(s,U,r,m,b,v,hint,x,hx):
  Binding.binding_singleton_defined(s,U,r,m,b,v,hint,x,hx)

def Laws.pred_result_of_vertex(U,r,values,enc_live,val_live1,val_live2,res,valid):
  Navigation.pred_result_of_vertex(U,r,values,enc_live,val_live1,val_live2,res,valid)

def Laws.pred_result_to_vertex(U,r,values,enc_live,val_live1,val_live2,res,valid):
  Navigation.pred_result_to_vertex(U,r,values,enc_live,val_live1,val_live2,res,valid)

def Laws.navigation_singleton_of_one(U,a,valid,one,u,hu):
  Navigation.navigation_singleton_of_one(U,a,valid,one,u,hu)

def Laws.fragment_well_formed():
  Fragment.fragment_well_formed()

def Laws.fragment_default_multiplicities():
  Fragment.default_multiplicities()

def Laws.fragment_support_resolved():
  Fragment.support_resolved()

def Laws.fragment_constraint_input():
  Fragment.constraint_input()

def Laws.not_lt_eq_le(d,e):
  Compare.not_lt_eq_le(d,e)

def Laws.version_singleton(U,r,m,model,x,hx):
  Navigation.version_singleton(U,r,m,model,x,hx)

def Laws.server_singleton(U,r,m,model,d,hd):
  Navigation.server_singleton(U,r,m,model,d,hd)

def Laws.operands_defined(U,r,m,m_display1,m_display2,m_server1,m_server2,d,hd):
  Navigation.operands_defined(U,r,m,m_display1,m_display2,m_server1,m_server2,d,hd)

def Laws.compare_versions_encoded(U,r,displayP,serverP,d,e,hd,he):
  Compare.compare_versions_encoded(U,r,displayP,serverP,d,e,hd,he)

def Laws.compare_versions_not_less(U,r,displayP,serverP,d,e,hd,he):
  Compare.compare_versions_not_less(U,r,displayP,serverP,d,e,hd,he)

def Laws.compare_versions_unique(U,r,displayP,serverP,rv_display,rv_server,r1,r2,h1,h2):
  Compare.compare_versions_unique(U,r,displayP,serverP,rv_display,rv_server,r1,r2,h1,h2)

def Laws.comparison_defined(U,r,m,m_display1,m_display2,m_server1,m_server2,d,hd):
  Compare.comparison_defined(U,r,m,m_display1,m_display2,m_server1,m_server2,d,hd)

def Laws.fixture_comparison_value(e,d):
  (Fixture.model(e,d),Fixture.comparison_value(e,d))

def Laws.fixture_greater_equal_lower():
  (Fixture.greater_true(),(Fixture.equal_true(),Fixture.lower_false()))

def Laws.fixture_negative_unbounded(n):
  (Fixture.negative_unbounded(n),Fixture.negative_five_true())

def Laws.fixture_display_rejections(e,d):
  (Fixture.empty_display_none(),
   (Fixture.empty_navigation_none(e,d),
    (Fixture.multiple_display_none(),Fixture.wrong_domain_display_none())))

def Laws.fixture_server_rejections():
  (Fixture.empty_server_none(),(Fixture.multiple_server_none(),Fixture.wrong_domain_server_none()))

def Laws.fixture_forged_primitive_rejected(r):
  Fixture.forged_primitive_rejected(r)

def Laws.candidate_input_valid():
  Candidate.selected_constraint_input()

def Laws.candidate_equal_agrees():
  Candidate.selected_equal_agrees()

def Laws.candidate_direction_exact():
  {==}

def Laws.observations():
  {==}
