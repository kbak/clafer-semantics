import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../admitted/Composition.bend as Comp
import ../admitted/Fixture.bend as Paths
import ./Core.bend as Core
import ./Relational.bend as Rel
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~span-representation~1]
def Laws.same_refl(H,I,key,x):
  Core.same_refl(H,I,key,x)

# [proof->req~span-representation~1]
def Laws.same_sym(H,I,key,x,y,eq):
  Core.same_sym(H,I,key,x,y,eq)

# [proof->req~span-representation~1]
def Laws.same_trans(H,I,key,x,y,z,xy,yz):
  Core.same_trans(H,I,key,x,y,z,xy,yz)

# [proof->req~span-composition~1]
def Laws.pullback_valid(A,B,C,H,K,I,J,q,r,fi,gi,qv,rv):
  Core.pullback_valid(A,B,C,H,K,I,J,q,r,fi,gi,qv,rv)

# [proof->req~span-composition~1]
def Laws.certificate_independent(A,B,C,H,K,I,J,q,r,fi,gi,h,k,m,m2):
  Core.certificate_independent(A,B,C,H,K,I,J,q,r,fi,gi,h,k,m,m2)

# [proof->req~span-relation-composition~1]
def Laws.injective_of_unique(A,B,C,H,K,I,J,q,r,fi,gi,qv,rv,hq,hr,unique):
  Core.injective_of_unique(A,B,C,H,K,I,J,q,r,fi,gi,qv,rv,hq,hr,unique)

# [proof->req~span-relation-composition~1]
def Laws.unique_of_injective(A,B,C,H,K,I,J,q,r,fi,gi,qv,rv,injective):
  Core.unique_of_injective(A,B,C,H,K,I,J,q,r,fi,gi,qv,rv,injective)

# [proof->req~span-relation-composition~1]
def Laws.paths_to_unique(A,B,C,H,K,q,r,unique,a,c,b,b2,q1,r1,q2,r2):
  Core.paths_to_unique(A,B,C,H,K,q,r,unique,a,c,b,b2,q1,r1,q2,r2)

# [proof->req~span-relation-composition~1]
def Laws.unique_to_paths(A,B,C,H,K,q,r,qv,rv,unique,h,k,h2,k2,m,m2,es,et):
  Core.unique_to_paths(A,B,C,H,K,q,r,qv,rv,unique,h,k,h2,k2,m,m2,es,et)

# [proof->req~span-set-valuedness~1]
def Laws.relation_injective(A,B,H,q,x,y,ends):
  Rel.injective(A,B,H,q,x,y,ends)

# [proof->req~span-set-valuedness~1]
def Laws.relation_respects(A,B,H,q,x,y,eq):
  Rel.respects(A,B,H,q,x,y,eq)

# [proof->req~span-set-valuedness~1]
def Laws.relation_key_live(A,B,H,q,valid):
  Rel.key_live(A,B,H,q,valid)

# [proof->req~span-relation-composition~1]
def Laws.relation_injective_of_unique(A,B,C,H,K,q,r,qv,rv,unique):
  Rel.injective_of_unique(A,B,C,H,K,q,r,qv,rv,unique)

# [proof->req~span-relation-composition~1]
def Laws.relation_unique_of_injective(A,B,C,H,K,q,r,qv,rv,inj):
  Rel.unique_of_injective(A,B,C,H,K,q,r,qv,rv,inj)

# [proof->req~span-relation-composition~1]
def Laws.relation_of_first_single(A,B,C,H,K,q,r,qv,rv,single):
  Rel.of_first_single(A,B,C,H,K,q,r,qv,rv,single)

# [proof->req~span-relation-composition~1]
def Laws.relation_of_converse_second_single(A,B,C,H,K,q,r,qv,rv,single):
  Rel.of_converse_second_single(A,B,C,H,K,q,r,qv,rv,single)

# [proof->req~span-examples~1]
def Laws.same_link():
  Fixture.same_link()

# [proof->req~span-examples~1]
def Laws.inconsistent_key_rejected(valid):
  Fixture.inconsistent_key_rejected(valid)

# [proof->req~span-examples~1]
def Laws.duplicate_valid():
  Fixture.duplicate_valid()

# [proof->req~span-examples~1]
def Laws.parallel_not_injective(h):
  Fixture.parallel_not_injective(h)

# [proof->req~span-examples~1]
def Laws.two_paths_not_unique(h):
  Fixture.two_paths_not_unique(h)

# [proof->req~span-examples~1]
def Laws.second_single():
  Fixture.second_single()

# [proof->req~span-examples~1]
def Laws.one_intermediate():
  Fixture.one_intermediate()

# [proof->req~span-examples~1]
def Laws.parallel_composite_not_injective(h):
  Fixture.parallel_composite_not_injective(h)

# [proof->req~span-examples~1]
def Laws.two_paths_composite_not_injective(h):
  Fixture.two_paths_composite_not_injective(h)

# [proof->req~span-examples~1]
def Laws.nested_same(x,y):
  Fixture.nested_same(x,y)

# [proof->req~span-examples~1]
def Laws.nested_valid():
  Fixture.nested_valid()

# [proof->req~span-examples~1]
def Laws.first_sufficient():
  Fixture.first_sufficient()

# [proof->req~span-examples~1]
def Laws.converse_sufficient():
  Fixture.converse_sufficient()

# [proof->req~span-examples~1]
def Laws.recovered_unique():
  Fixture.recovered_unique()

# [proof->req~span-examples~1]
def Laws.no_true_source(b,red):
  Fixture.no_true_source(b,red)

# [proof->req~span-examples~1]
def Laws.empty_composite(p):
  Fixture.empty_composite(p)

# [proof->req~span-examples~1]
def Laws.infinite_indices(n):
  {==}

# [proof->req~span-composition~1]
def Laws.candidate_indices():
  x => {==}

# [proof->req~span-examples~1]
def Laws.observations():
  {==}

# [proof->req~span-composition~1]
def Laws.keys_forward(A,B,C,H,K,I,J,q,r,fi,gi,p,p2,eq):
  Core.keys_forward(A,B,C,H,K,I,J,q,r,fi,gi,p,p2,eq)

# [proof->req~span-composition~1]
def Laws.keys_backward(A,B,C,H,K,I,J,q,r,fi,gi,p,p2,left,right):
  Core.keys_backward(A,B,C,H,K,I,J,q,r,fi,gi,p,p2,left,right)
