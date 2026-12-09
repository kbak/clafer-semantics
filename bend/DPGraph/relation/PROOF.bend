import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Span
import ../admitted/Pair.bend as Pair
import ../admitted/Composition.bend as Comp
import ../admitted/Fixture.bend as Paths
import ./Relation.bend as Relation
import ./Reduction.bend as Reduction
import ./Fiber.bend as Fiber
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~span-set-valuedness~1]
def Laws.of_relation(A,B,R):
  Relation.of_relation(A,B,R)

# [proof->req~span-set-valuedness~1]
def Laws.red_forward(A,B,R,a,b,red):
  Relation.red_forward(A,B,R,a,b,red)

# [proof->req~span-set-valuedness~1]
def Laws.red_backward(A,B,R,a,b,member):
  Relation.red_backward(A,B,R,a,b,member)

# [proof->req~span-set-valuedness~1]
def Laws.injective(A,B,R,x,xm,y,ym,ends):
  Relation.injective(A,B,R,x,xm,y,ym,ends)

# [proof->req~span-set-valuedness~1]
def Laws.injective_respects(A,B,L,P,q,inj,p,p2,red,red2,eq):
  Reduction.injective_respects(A,B,L,P,q,inj,p,p2,red,red2,eq)

# [proof->req~span-set-valuedness~1]
def Laws.respects_injective(A,B,L,P,q,valid,respects):
  Reduction.respects_injective(A,B,L,P,q,valid,respects)

# [proof->req~span-set-valuedness~1]
def Laws.forward_respects(A,B,L,q,x,y,eq):
  Reduction.forward_respects(A,B,L,q,x,y,eq)

# [proof->req~span-set-valuedness~1]
def Laws.inverse_forward(A,B,L,P,q,valid,x):
  Reduction.inverse_forward(A,B,L,P,q,valid,x)

# [proof->req~span-set-valuedness~1]
def Laws.forward_inverse(A,B,L,P,q,valid,y):
  Reduction.forward_inverse(A,B,L,P,q,valid,y)

# [proof->req~span-set-valuedness~1]
def Laws.of_injective(A,B,L,P,q,valid,inj):
  Reduction.of_injective(A,B,L,P,q,valid,inj)

# [proof->req~span-set-valuedness~1]
def Laws.to_injective(A,B,L,P,q,e):
  Reduction.to_injective(A,B,L,P,q,e)

# [proof->req~span-set-valuedness~1]
def Laws.forward_value(A,B,L,P,q,valid,x):
  Reduction.forward_value(A,B,L,P,q,valid,x)

# [proof->req~span-set-valuedness~1]
def Laws.preimage(A,B,L,P,q,y):
  Reduction.preimage(A,B,L,P,q,y)

# [proof->req~span-family-correspondence~1]
def Laws.of_joint(A,B,L,P,q,inj):
  Fiber.of_joint(A,B,L,P,q,inj)

# [proof->req~span-family-correspondence~1]
def Laws.to_joint(A,B,L,P,q,live,inj):
  Fiber.to_joint(A,B,L,P,q,live,inj)

# [proof->req~span-examples~1]
def Laws.no_parallel(e):
  Fixture.no_parallel(e)

# [proof->req~span-examples~1]
def Laws.no_two_paths(e):
  Fixture.no_two_paths(e)

# [proof->req~span-examples~1]
def Laws.subset_iso():
  Fixture.subset_iso()

# [proof->req~span-examples~1]
def Laws.infinite_iso():
  Fixture.infinite_iso()

# [proof->req~span-examples~1]
def Laws.empty_relation(red):
  Fixture.empty_relation(red)

# [proof->req~span-set-valuedness~1]
def Laws.forward_endpoints(A,B,L,P,q,valid,x):
  Reduction.forward_endpoints(A,B,L,P,q,valid,x)

# [proof->req~span-set-valuedness~1]
def Laws.backward_endpoints(A,B,L,P,q,y):
  Reduction.backward_endpoints(A,B,L,P,q,y)

# [proof->req~span-examples~1]
def Laws.infinite_indices(n):
  {==}

# [proof->req~span-set-valuedness~1]
def Laws.candidate_indices():
  x => {==}

# [proof->req~span-examples~1]
def Laws.observations():
  {==}

# [proof->req~span-set-valuedness~1]
def Laws.relation_code(A,B,R):
  {==}
