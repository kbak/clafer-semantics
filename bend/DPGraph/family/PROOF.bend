import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Span
import ../span/Iso.bend as Iso
import ../span/Fixture.bend as SpanFixture
import ./Family.bend as Family
import ./Equivalence.bend as Equivalence
import ./Dependent.bend as Dependent
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~span-family-correspondence~1]
def Laws.span_roundtrip(A,B,L,q):
  Equivalence.span_roundtrip(A,B,L,q)

# [proof->req~span-family-correspondence~1]
def Laws.family_roundtrip(A,B,L,q):
  Equivalence.family_roundtrip(A,B,L,q)

# [proof->req~span-family-correspondence~1]
def Laws.fibers(A,B,L,K,q,r,e):
  Equivalence.fibers(A,B,L,K,q,r,e)

# [proof->req~span-family-correspondence~1]
def Laws.assemble(A,B,L,K,q,r,oq,orr,e):
  Equivalence.assemble(A,B,L,K,q,r,oq,orr,e)

# [proof->req~span-family-correspondence~1]
def Laws.assemble_families(A,B,L,K,q,r,e):
  Equivalence.assemble_families(A,B,L,K,q,r,e)

# [proof->req~span-family-correspondence~1]
def Laws.red_from_span(A,B,L,q,a,b,red):
  Family.red_from_span(A,B,L,q,a,b,red)

# [proof->req~span-family-correspondence~1]
def Laws.red_to_span(A,B,L,q,a,b,red):
  Family.red_to_span(A,B,L,q,a,b,red)

# [proof->req~span-family-correspondence~1]
def Laws.fiber_refl(A,B,L,q,a,i):
  Family.same_refl(A,B,L,q,a,i)

# [proof->req~span-family-correspondence~1]
def Laws.fiber_sym(A,B,L,q,a,i,j,eq):
  Family.same_sym(A,B,L,q,a,i,j,eq)

# [proof->req~span-family-correspondence~1]
def Laws.fiber_trans(A,B,L,q,a,i,j,k,ij,jk):
  Family.same_trans(A,B,L,q,a,i,j,k,ij,jk)

# [proof->req~span-family-correspondence~1]
def Laws.certificate_independent(A,B,L,q,a,x,p,h):
  {==}

# [proof->req~span-family-correspondence~1]
def Laws.eval_respects(A,B,L,q,a,i,j,eq):
  Family.eval_respects(A,B,L,q,a,i,j,eq)

# [proof->req~span-family-correspondence~1]
def Laws.dependent_sum(A,B,I,f,rf):
  Dependent.embed(A,B,I,f,rf)

# [proof->req~span-family-correspondence~1]
def Laws.dependent_member(A,B,I,f,a,i):
  Dependent.member(A,B,I,f,a,i)

# [proof->req~span-examples~1]
def Laws.parallel_distinct(eq):
  Fixture.parallel_distinct(eq)

# [proof->req~span-examples~1]
def Laws.empty_fiber(i):
  Fixture.no_false_fiber(i)

# [proof->req~span-examples~1]
def Laws.nonconstant_family():
  Fixture.dependent()

# [proof->req~span-examples~1]
def Laws.infinite_indices(n):
  {==}

# [proof->req~span-family-correspondence~1]
def Laws.candidate_indices():
  x => {==}

# [proof->req~span-examples~1]
def Laws.observations():
  {==}

# [proof->req~span-family-correspondence~1]
def Laws.head_actions(A,B,L,K,q,r,oq,orr,e):
  match q r e:
    case Span.Code{Fn.Code{qs},Fn.Code{qt}} Span.Code{Fn.Code{rs},Fn.Code{rt}} Iso.Iso{Fn.Code{f},Fn.Code{g},forth,back}:
      (x => {==},y => {==})

# [proof->req~span-family-correspondence~1]
def Laws.fiber_forward_action(A,B,L,K,q,r,oq,orr,e,a,x,member):
  match q r e:
    case Span.Code{Fn.Code{qs},Fn.Code{qt}} Span.Code{Fn.Code{rs},Fn.Code{rt}} Equivalence.Equivalence{Equivalence.Code{f},Equivalence.Code{g},forth,back}:
      Equal.cong(A,K,a => f(a,x),qs(x),a,member)

# [proof->req~span-family-correspondence~1]
def Laws.fiber_backward_action(A,B,L,K,q,r,oq,orr,e,a,x,member):
  match q r e:
    case Span.Code{Fn.Code{qs},Fn.Code{qt}} Span.Code{Fn.Code{rs},Fn.Code{rt}} Equivalence.Equivalence{Equivalence.Code{f},Equivalence.Code{g},forth,back}:
      Equal.cong(A,L,a => g(a,x),rs(x),a,member)

