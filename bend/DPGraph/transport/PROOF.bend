import Base
import ./Fixture.bend as Fixture
import ../semantic/Fixture.bend as Infinite
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../restriction/Model.bend as Model
import ./Transport.bend as Transport
import ./LAWS.bend as Laws

# [proof->req~model-reduct-injective~1]
def Laws.injective(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,f,j,split,m,n,same):
  Transport.injective(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,f,j,split,m,n,same)

# [proof->req~model-reduct-surjective~1]
def Laws.surjective(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,f,j,split,m):
  Transport.preimage(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,f,j,split,m)

# [proof->req~model-reduct-injective~1]
def Laws.split():
  Fixture.split()

# [proof->req~model-reduct-surjective~1]
def Laws.reverse_split_fails(eq):
  Fixture.reverse_split_fails(eq)

# [proof->req~model-reduct-injective~1]
def Laws.projection_injective(m,n,eq):
  Fixture.projection_injective(m,n,eq)

# [proof->req~model-reduct-surjective~1]
def Laws.inclusion_surjective(m):
  Fixture.inclusion_surjective(m)

# [proof->req~model-reduct-injective~1]
def Laws.inclusion_not_injective(inj):
  Fixture.inclusion_not_injective(inj)

# [proof->req~model-reduct-surjective~1]
def Laws.projection_no_identity_preimage(m,eq):
  Fixture.projection_no_identity_preimage(m,eq)

# [proof->req~model-reduct-surjective~1]
def Laws.candidate_preimage():
  Graph.refl(Nat,Bool,Nat,Bool,Fixture.map(Bool,Fixture.constant(True{})))

# [proof->req~model-reduct-surjective~1]
def Laws.candidate_restricts():
  Graph.refl(Nat,Unit,Nat,Bool,Fixture.section(True{}))

# [proof->req~model-reduct-surjective~1]
def Laws.infinite_vertices(n):
  {==}

# [proof->req~model-reduct-surjective~1]
def Laws.observations():
  {==}

# [proof->req~model-reduct-injective~1]
def Laws.nonempty_declaration():
  Fixture.declaration()

