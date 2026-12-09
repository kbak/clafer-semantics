import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../span/Fixture.bend as Old
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Predicate
import ./Iso.bend as Iso
import ./Unary.bend as Unary
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~span-representation~1]
def Laws.refl(A,B,H,I,q,key):
  Iso.refl(A,B,H,I,q,key)

# [proof->req~span-representation~1]
def Laws.symm(A,B,H,K,I,J,q,r,fi,gi,e):
  Iso.symm(A,B,H,K,I,J,q,r,fi,gi,e)

# [proof->req~span-representation~1]
def Laws.trans(A,B,H,K,M,I,J,N,q,r,s,fi,gi,hi,e,h):
  Iso.trans(A,B,H,K,M,I,J,N,q,r,s,fi,gi,hi,e,h)

# [proof->req~span-representation~1]
def Laws.forward(A,B,H,K,I,J,q,r,fi,gi,e,x):
  Iso.forward(A,B,H,K,I,J,q,r,fi,gi,e,x)

# [proof->req~span-representation~1]
def Laws.backward(A,B,H,K,I,J,q,r,fi,gi,e,y):
  Iso.backward(A,B,H,K,I,J,q,r,fi,gi,e,y)

# [proof->req~span-representation~1]
def Laws.roundtrip_forth(A,B,H,K,I,J,q,r,fi,gi,e,x):
  Iso.roundtrip_forth(A,B,H,K,I,J,q,r,fi,gi,e,x)

# [proof->req~span-representation~1]
def Laws.roundtrip_back(A,B,H,K,I,J,q,r,fi,gi,e,y):
  Iso.roundtrip_back(A,B,H,K,I,J,q,r,fi,gi,e,y)

# [proof->req~span-representation~1]
def Laws.same_out(A,B,H,K,I,J,q,r,fi,gi,e,x,x2,y,y2,same,first,second):
  Iso.same_out(A,B,H,K,I,J,q,r,fi,gi,e,x,x2,y,y2,same,first,second)

# [proof->req~span-representation~1]
def Laws.same_in(A,B,H,K,I,J,q,r,fi,gi,e,x,x2,y,y2,same,first,second):
  Iso.same_in(A,B,H,K,I,J,q,r,fi,gi,e,x,x2,y,y2,same,first,second)

# [proof->req~span-representation~1]
def Laws.red_forward(A,B,H,K,I,J,q,r,fi,gi,e,a,b,red):
  Iso.red_forward(A,B,H,K,I,J,q,r,fi,gi,e,a,b,red)

# [proof->req~span-representation~1]
def Laws.red_backward(A,B,H,K,I,J,q,r,fi,gi,e,a,b,red):
  Iso.red_backward(A,B,H,K,I,J,q,r,fi,gi,e,a,b,red)

# [proof->req~predicate-unary-maps~1]
def Laws.total_forward(A,B,H,K,I,J,q,r,fi,gi,e,total):
  Unary.total_forward(A,B,H,K,I,J,q,r,fi,gi,e,total)

# [proof->req~predicate-unary-maps~1]
def Laws.total_backward(A,B,H,K,I,J,q,r,fi,gi,e,total):
  Unary.total_backward(A,B,H,K,I,J,q,r,fi,gi,e,total)

# [proof->req~predicate-unary-maps~1]
def Laws.single_forward(A,B,H,K,I,J,q,r,fi,gi,e,single):
  Unary.single_forward(A,B,H,K,I,J,q,r,fi,gi,e,single)

# [proof->req~predicate-unary-maps~1]
def Laws.single_backward(A,B,H,K,I,J,q,r,fi,gi,e,single):
  Unary.single_backward(A,B,H,K,I,J,q,r,fi,gi,e,single)

# [proof->req~predicate-unary-maps~1]
def Laws.set_forward(A,B,H,K,I,J,q,r,fi,gi,e,set):
  Unary.set_forward(A,B,H,K,I,J,q,r,fi,gi,e,set)

# [proof->req~predicate-unary-maps~1]
def Laws.set_backward(A,B,H,K,I,J,q,r,fi,gi,e,set):
  Unary.set_backward(A,B,H,K,I,J,q,r,fi,gi,e,set)

# [proof->req~span-examples~1]
def Laws.singleton(H,I,support,key):
  Fixture.singleton(H,I,support,key)

# [proof->req~span-examples~1]
def Laws.duplicate():
  Fixture.duplicate()

# [proof->req~span-examples~1]
def Laws.unused():
  Fixture.unused()

# [proof->req~span-examples~1]
def Laws.swap():
  Fixture.swap()

# [proof->req~span-examples~1]
def Laws.twice():
  Fixture.twice()

# [proof->req~span-examples~1]
def Laws.no_singleton(e):
  Fixture.no_singleton(e)

# [proof->req~span-examples~1]
def Laws.no_duplicate_parallel(e):
  Fixture.no_duplicate_parallel(e)

# [proof->req~span-examples~1]
def Laws.empty():
  Fixture.empty()

# [proof->req~span-examples~1]
def Laws.infinite():
  Fixture.infinite()

# [proof->req~span-examples~1]
def Laws.candidate_live():
  Fixture.candidate_live()

# [proof->req~span-examples~1]
def Laws.candidate_endpoints(x):
  Fixture.candidate_endpoints(x)

# [proof->req~span-representation~1]
def Laws.candidate_reflects(x,y,same):
  Fixture.not_reflect(x,y,same)

# [proof->req~span-representation~1]
def Laws.candidate_roundtrip(x):
  Old.bool_involution(x)

# [proof->req~span-examples~1]
def Laws.infinite_action(n):
  {==}

# [proof->req~span-examples~1]
def Laws.observations():
  {==}
