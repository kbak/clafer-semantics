import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../span/Iso.bend as Iso
import ./Span.bend as Span
import ./Bijection.bend as Bij
import ./Functional.bend as Fun
import ./Pair.bend as Pair
import ./Composition.bend as Comp
import ./Units.bend as Units
import ./Associator.bend as Assoc
import ./Family.bend as Family
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~span-representation~1]
def Laws.iso_identity(A,B,L,q,P):
  Bij.identity(A,B,L,q,P)

# [proof->req~span-representation~1]
def Laws.iso_symm(A,B,L,K,q,r,P,Q,e):
  Bij.symm(A,B,L,K,q,r,P,Q,e)

# [proof->req~span-representation~1]
def Laws.iso_trans(A,B,L,K,M,q,r,s,P,Q,T,e,h):
  Bij.trans(A,B,L,K,M,q,r,s,P,Q,T,e,h)

# [proof->req~span-representation~1]
def Laws.old_iso(A,B,L,K,q,r,e):
  Fun.of_iso(A,B,L,K,q,r,e)

# [proof->req~span-composition~1]
def Laws.compose(A,B,C,L,K,P,Q,q,r,qv,rv):
  Comp.compose(A,B,C,L,K,P,Q,q,r,qv,rv)

# [proof->req~span-relation-composition~1]
def Laws.red_forward(A,B,C,L,K,P,Q,q,r,qt_live,a,c,red):
  Comp.red_forward(A,B,C,L,K,P,Q,q,r,qt_live,a,c,red)

# [proof->req~span-relation-composition~1]
def Laws.red_backward(A,B,C,L,K,P,Q,q,r,a,c,red):
  Comp.red_backward(A,B,C,L,K,P,Q,q,r,a,c,red)

# [proof->req~span-composition~1]
def Laws.certificate_independent(L,K,P,p,h,h2):
  Comp.certificate_independent(L,K,P,p,h,h2)

# [proof->req~span-composition~1]
def Laws.left_unit(A,B,L,P,q,live):
  Units.left_unit(A,B,L,P,q,live)

# [proof->req~span-composition~1]
def Laws.right_unit(A,B,L,P,q,live):
  Units.right_unit(A,B,L,P,q,live)

# [proof->req~span-composition~1]
def Laws.associator(A,B,C,D,L,K,M,P,Q,T,q,r,s):
  Assoc.associator(A,B,C,D,L,K,M,P,Q,T,q,r,s)

# [proof->req~span-composition~1]
def Laws.family_equivalence(A,B,C,L,K,P,Q,q,r,a):
  Family.equivalence(A,B,C,L,K,P,Q,q,r,a)

# [proof->req~span-examples~1]
def Laws.two_paths(x):
  Fixture.two_paths(x)

# [proof->req~span-examples~1]
def Laws.two_paths_distinct(eq):
  Fixture.distinct(eq)

# [proof->req~span-examples~1]
def Laws.parallel_distinct(eq):
  Fixture.parallel_distinct(eq)

# [proof->req~span-examples~1]
def Laws.empty_composite(p,member):
  Fixture.empty_composite(p,member)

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
def Laws.compose_code(A,B,C,L,K,P,Q,q,r,qv,rv):
  {==}

# [proof->req~span-composition~1]
def Laws.associator_action(L,K,M,l,k,m):
  {==}

# [proof->req~span-composition~1]
def Laws.joined_indices(A,B,C,L,K,P,Q,q,r,l,k,member):
  {==}
