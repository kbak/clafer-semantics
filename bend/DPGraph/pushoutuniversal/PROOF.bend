import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../pushout/Bank.bend as Bank
import ../pushout/Union.bend as Union
import ./Carrier.bend as Carrier
import ./Preservation.bend as Preservation
import ./Lift.bend as Lift
import ./Identity.bend as Identity
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~dpgraph-pushout-universal~1]
def Laws.candidate_left_factor_at(x):
  match x:
    case 0n:
      {==}
    case 1n+n:
      {==}

# [proof->req~dpgraph-pushout-universal~1]
def Laws.candidate_left_factor():
  (x => Laws.candidate_left_factor_at(x),e => {==})

# [proof->req~dpgraph-pushout-universal~1]
def Laws.candidate_right_factor():
  (x => Laws.candidate_left_factor_at(x),e => {==})

# [proof->req~dpgraph-pushout-universal~1]
def Laws.candidate_unique():
  Lift.unique(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Unit,Nat,Bool,Nat,Unit,Nat,Unit,Fixture.Indices,Fixture.Indices,Fixture.point(),Fixture.source(),Fixture.point(),Fixture.point(),Fixture.left(),Fixture.right(),Graph.identity(Nat,Unit),Fixture.original(),Fixture.target_left(),Fixture.target_right(),Fixture.Q,Fixture.candidate(),Fixture.mediated(),Laws.candidate_left_factor(),Laws.candidate_right_factor())

# [proof->req~dpgraph-pushout-universal~1]
def Laws.carrier_descend(X,Y,V,E,W,F,U,G,Z,H,ls,rs,point,target,fc,jc,lc,rc,universal):
  Carrier.descend(X,Y,V,E,W,F,U,G,Z,H,ls,rs,point,target,fc,jc,lc,rc,universal)

# [proof->req~dpgraph-pushout-universal~1]
# [proof->req~formula-translation~1]
def Laws.preservation_factor_transport(A,R,V,E,U,G,Z,H,original,binding,leg,destination,mediator,live,factor,same):
  Preservation.factor_transport(A,R,V,E,U,G,Z,H,original,binding,leg,destination,mediator,live,factor,same)

# [proof->req~dpgraph-pushout-universal~1]
# [proof->req~formula-translation~1]
def Laws.preservation_image(S,A,R,arity,V,E,U,G,Z,H,J,source,point,target,bank,leg,destination,mediator,Q,signature,bank_declared,bank_realized,mediator_valid,factor,preserves,respects,p,b,valid,member):
  Preservation.image(S,A,R,arity,V,E,U,G,Z,H,J,source,point,target,bank,leg,destination,mediator,Q,signature,bank_declared,bank_realized,mediator_valid,factor,preserves,respects,p,b,valid,member)

# [proof->req~dpgraph-pushout-universal~1]
# [proof->req~dpgraph-morphisms~1]
def Laws.lift_preserves(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,mc,signature,ld,lr,rd,rr,mv,lf,rf,lp,rp,respects,p,b,dec):
  Lift.preserves(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,mc,signature,ld,lr,rd,rr,mv,lf,rf,lp,rp,respects,p,b,dec)

# [proof->req~dpgraph-pushout-universal~1]
# [proof->req~dpgraph-morphisms~1]
def Laws.lift_from_mediation(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,signature,left_valid,right_valid,lp,rp,respects,mediation):
  Lift.from_mediation(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,signature,left_valid,right_valid,lp,rp,respects,mediation)

# [proof->req~dpgraph-pushout-universal~1]
# [proof->req~dpgraph-morphisms~1]
def Laws.lift_build(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Q,X,Y,fc,jc,signature,left_valid,right_valid,endpoints,respects,first,second,spare_left,spare_right,square,universal):
  Lift.build(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Q,X,Y,fc,jc,signature,left_valid,right_valid,endpoints,respects,first,second,spare_left,spare_right,square,universal)

# [proof->req~dpgraph-pushout-universal~1]
# [proof->req~dpgraph-morphisms~1]
def Laws.lift_for_cocone(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Q,X,Y,common,P,original_left,original_right,signature,left_valid,right_valid,endpoints,respects,first,second,spare_left,spare_right,square,universal):
  Lift.for_cocone(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Q,X,Y,common,P,original_left,original_right,signature,left_valid,right_valid,endpoints,respects,first,second,spare_left,spare_right,square,universal)

# [proof->req~dpgraph-pushout-universal~1]
# [proof->req~dpgraph-morphisms~1]
def Laws.lift_left_factor(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,result):
  Lift.left_factor(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,result)

# [proof->req~dpgraph-pushout-universal~1]
# [proof->req~dpgraph-morphisms~1]
def Laws.lift_right_factor(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,result):
  Lift.right_factor(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,result)

# [proof->req~dpgraph-pushout-universal~1]
# [proof->req~dpgraph-morphisms~1]
def Laws.lift_unique(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,candidate,result,left_factor,right_factor):
  Lift.unique(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,candidate,result,left_factor,right_factor)

# [proof->req~dpgraph-pushout-universal~1]
def Laws.identity_right_factor(X,Y,V,E,Z,H,f,left,right,compatible):
  Identity.right_factor(X,Y,V,E,Z,H,f,left,right,compatible)

# [proof->req~dpgraph-pushout-universal~1]
def Laws.identity_unique(V,E,Z,H,candidate,mediator,factor):
  Identity.unique(V,E,Z,H,candidate,mediator,factor)

# [proof->req~dpgraph-pushout-universal~1]
def Laws.identity_mediation(X,Y,V,E,Z,H,source,point,target,f,left,right,left_valid,right_valid,compatible):
  Identity.mediation(X,Y,V,E,Z,H,source,point,target,f,left,right,left_valid,right_valid,compatible)

# [proof->req~dpgraph-pushout-universal~1]
def Laws.identity_universal(X,Y,V,E,source,point,f,endpoints,valid):
  Identity.universal(X,Y,V,E,source,point,f,endpoints,valid)

# [proof->req~dpgraph-pushout-universal~1]
def Laws.fixture_universal():
  Fixture.universal()

# [proof->req~dpgraph-pushout-universal~1]
def Laws.fixture_mediated():
  Fixture.mediated()

# [proof->req~dpgraph-pushout-universal~1]
def Laws.fixture_input_hom():
  Fixture.input_hom()

# [proof->req~dpgraph-pushout-universal~1]
def Laws.fixture_left_declaration(n):
  Fixture.left_declaration(n)

# [proof->req~dpgraph-pushout-universal~1]
def Laws.fixture_right_declaration(n):
  Fixture.right_declaration(n)

# [proof->req~dpgraph-pushout-universal~1]
def Laws.fixture_bad_rejected(factor):
  Fixture.bad_rejected(factor)

# [proof->req~dpgraph-pushout-universal~1]
def Laws.fixture_missing_right_rejected(compatible):
  Fixture.missing_right_rejected(compatible)

# [proof->req~dpgraph-pushout-universal~1]
def Laws.fixture_edge_noninjective(injective):
  Fixture.edge_noninjective(injective)

# [proof->req~dpgraph-pushout-universal~1]
def Laws.observations():
  {==}
