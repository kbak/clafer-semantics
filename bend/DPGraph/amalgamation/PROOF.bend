import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../semantic/Fixture.bend as Logic
import ../restriction/Model.bend as Model
import ../pushout/Bank.bend as Bank
import ../pushout/Union.bend as Union
import ../pushout/Models.bend as Models
import ../pushoutuniversal/Carrier.bend as Carrier
import ../pushoutuniversal/Identity.bend as Identity
import ./Amalgamation.bend as Amalgamation
import ./Restriction.bend as Restriction
import ./Roundtrip.bend as Roundtrip
import ./Satisfaction.bend as Satisfaction
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.satisfaction_image(S,A,R,arity,V,E,U,G,Z,H,J,source,point,target,bank,leg,destination,mediator,meaning,declared,realized,factor,holds,respects,p,b,member):
  Satisfaction.image(S,A,R,arity,V,E,U,G,Z,H,J,source,point,target,bank,leg,destination,mediator,meaning,declared,realized,factor,holds,respects,p,b,member)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.satisfaction_holds(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,mc,meaning,ld,lr,rd,rr,lf,rf,left_holds,right_holds,respects,p,b,declaration):
  Satisfaction.holds(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,mc,meaning,ld,lr,rd,rr,lf,rf,left_holds,right_holds,respects,p,b,declaration)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.amalgamation_from_mediation(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,left_valid,right_valid,left_holds,right_holds,respects,mediation):
  Amalgamation.from_mediation(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,left_valid,right_valid,left_holds,right_holds,respects,mediation)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.amalgamation_build(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,dl,dr,left_valid,right_valid,lv,rv,left_holds,right_holds,agreement,endpoints,respects,universal):
  Amalgamation.build(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,dl,dr,left_valid,right_valid,lv,rv,left_holds,right_holds,agreement,endpoints,respects,universal)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.amalgamation_of_compatible(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,left_valid,right_valid,models,spare_left,spare_right,spare_agreement,endpoints,respects,universal):
  Amalgamation.of_compatible(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,left_valid,right_valid,models,spare_left,spare_right,spare_agreement,endpoints,respects,universal)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.amalgamation_left_factor(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,result):
  Amalgamation.left_factor(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,result)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.amalgamation_right_factor(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,result):
  Amalgamation.right_factor(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,result)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.amalgamation_unique(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,candidate,result,left_factor,right_factor):
  Amalgamation.unique(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,candidate,result,left_factor,right_factor)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.restriction_forward(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc,signatures,left_valid,right_valid,valid,holds,commuting):
  Restriction.forward(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc,signatures,left_valid,right_valid,valid,holds,commuting)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.restriction_left_projection(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc,result):
  Restriction.left_projection(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc,result)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.restriction_right_projection(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc,result):
  Restriction.right_projection(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc,result)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.roundtrip_right_inverse(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original,amalgamated,restricted):
  Roundtrip.right_inverse(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original,amalgamated,restricted)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.roundtrip_left_inverse(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original,restricted,amalgamated):
  Roundtrip.left_inverse(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original,restricted,amalgamated)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.universal():
  Fixture.universal()

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.bank_valid():
  Fixture.bank_valid()

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.respects():
  Fixture.respects()

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.compatible():
  Fixture.compatible()

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.amalgamated():
  Fixture.amalgamated()

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.actual_holds():
  Fixture.actual_holds()

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.wrong_model():
  Fixture.wrong_model()

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.forward():
  Fixture.forward()

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.right_inverse():
  Fixture.right_inverse()

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.left_inverse():
  Fixture.left_inverse()

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.incompatible(same):
  Fixture.incompatible(same)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.nonidentity(same):
  Fixture.nonidentity(same)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.parallel_distinct(same):
  Fixture.parallel_distinct(same)

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.candidate_left_factor():
  Amalgamation.left_factor(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.shape(),Fixture.shape(),Fixture.shape(),Fixture.shape(),Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse(),Fixture.left_map(),Fixture.right_map(),Fixture.Meaning,Fixture.amalgamated())

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.candidate_vertex(n):
  {==}

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.candidate_edge(e):
  {==}

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.restricted_left(n):
  {==}

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.restricted_right(n):
  {==}

# [proof->req~dpgraph-model-amalgamation~1]
def Laws.observations():
  {==}
