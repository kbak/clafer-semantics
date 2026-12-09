import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../restriction/Model.bend as Model
import ./Bank.bend as Bank
import ./Union.bend as Union
import ./Cocone.bend as Cocone
import ./Models.bend as Models
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~dpgraph-pushout-data~1]
def Laws.checker_complete(isolated,member):
  Fixture.condition_complete(isolated,member)

# [proof->req~dpgraph-pushout-data~1]
def Laws.checker_sound(isolated,accepted):
  Fixture.condition_sound(isolated,accepted)

# [proof->req~dpgraph-pushout-data~1]
def Laws.bank_extensional(S,A,R,V,E,J,bank,p,b,c,same,member):
  Bank.extensional(S,A,R,V,E,J,bank,p,b,c,same,member)

# [proof->req~dpgraph-pushout-data~1]
def Laws.bank_declared(S,A,R,arity,V,E,J,shape,bank,valid,p,i):
  Bank.declared(S,A,R,arity,V,E,J,shape,bank,valid,p,i)

# [proof->req~dpgraph-pushout-data~1]
# [proof->req~formula-translation~1]
def Laws.bank_translate_binding(S,A,R,V,E,W,F,J,bank,map,p,i):
  Bank.translate_binding(S,A,R,V,E,W,F,J,bank,map,p,i)

# [proof->req~dpgraph-pushout-data~1]
# [proof->req~formula-translation~1]
def Laws.bank_translate_valid(S,A,R,arity,V,E,W,F,J,source,target,bank,map,signature,bank_valid,map_valid):
  Bank.translate_valid(S,A,R,arity,V,E,W,F,J,source,target,bank,map,signature,bank_valid,map_valid)

# [proof->req~dpgraph-pushout-data~1]
def Laws.union_left_member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,p,b,member):
  Union.left_member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,p,b,member)

# [proof->req~dpgraph-pushout-data~1]
def Laws.union_right_member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,p,b,member):
  Union.right_member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,p,b,member)

# [proof->req~dpgraph-pushout-data~1]
def Laws.union_extensional(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,p,b,c,same,member):
  Union.extensional(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,p,b,c,same,member)

# [proof->req~dpgraph-pushout-data~1]
def Laws.union_left_preserves(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,signature,valid,p,b,dec):
  Union.left_preserves(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,signature,valid,p,b,dec)

# [proof->req~dpgraph-pushout-data~1]
def Laws.union_right_preserves(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,signature,valid,p,b,dec):
  Union.right_preserves(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,signature,valid,p,b,dec)

# [proof->req~dpgraph-pushout-data~1]
def Laws.union_inl(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,signature,valid):
  Union.inl(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,signature,valid)

# [proof->req~dpgraph-pushout-data~1]
def Laws.union_inr(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,signature,valid):
  Union.inr(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,signature,valid)

# [proof->req~dpgraph-pushout-data~1]
def Laws.union_object(S,A,R,arity,V,E,W,F,U,G,J,K,ls,rs,point,endpoints,lb,rb,l,r):
  Union.object(S,A,R,arity,V,E,W,F,U,G,J,K,ls,rs,point,endpoints,lb,rb,l,r)

# [proof->req~dpgraph-pushout-data~1]
def Laws.cocone_lift(S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc,source_left,source_right,signatures,carrier):
  Cocone.lift(S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc,source_left,source_right,signatures,carrier)

# [proof->req~dpgraph-pushout-data~1]
def Laws.cocone_object(S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc,lifted):
  Cocone.object(S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc,lifted)

# [proof->req~dpgraph-pushout-data~1]
def Laws.cocone_commutes(S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc,fr,jr,lifted):
  Cocone.commutes(S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc,fr,jr,lifted)

# [proof->req~dpgraph-pushout-data~1]
# [proof->req~dpgraph-model-reduct~1]
def Laws.models_restrict(S,A,R,arity,X,Y,V,E,W,F,U,G,source,ls,rs,omega,D,P,Q,meaning,f,j,models):
  Models.restrict(S,A,R,arity,X,Y,V,E,W,F,U,G,source,ls,rs,omega,D,P,Q,meaning,f,j,models)

# [proof->req~dpgraph-pushout-data~1]
# [proof->req~dpgraph-model-reduct~1]
def Laws.models_restrict_left(S,A,R,arity,X,Y,V,E,W,F,U,G,source,ls,rs,omega,D,P,Q,meaning,f,j,models):
  Models.restrict_left(S,A,R,arity,X,Y,V,E,W,F,U,G,source,ls,rs,omega,D,P,Q,meaning,f,j,models)

# [proof->req~dpgraph-pushout-data~1]
# [proof->req~dpgraph-model-reduct~1]
def Laws.models_restrict_right(S,A,R,arity,X,Y,V,E,W,F,U,G,source,ls,rs,omega,D,P,Q,meaning,f,j,models):
  Models.restrict_right(S,A,R,arity,X,Y,V,E,W,F,U,G,source,ls,rs,omega,D,P,Q,meaning,f,j,models)

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_declared_left():
  Fixture.declared_left()

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_declared_right():
  Fixture.declared_right()

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_isolated_distinct(same):
  Fixture.isolated_distinct(same)

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_square():
  Fixture.square()

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_shared():
  Fixture.shared()

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_shared_left():
  Fixture.shared_left()

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_shared_right():
  Fixture.shared_right()

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_shared_declared_right():
  Fixture.shared_declared_right()

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_natural_declared(n):
  Fixture.natural_declared(n)

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_natural_union(n):
  Fixture.natural_union(n)

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_compatible():
  Fixture.compatible()

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_restricted():
  Fixture.restricted()

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_left_only_rejects(member):
  Fixture.left_only_rejects(member)

# [proof->req~dpgraph-pushout-data~1]
def Laws.fixture_different_models(same):
  Fixture.different_models(same)

# [proof->req~dpgraph-pushout-data~1]
def Laws.observations():
  {==}
