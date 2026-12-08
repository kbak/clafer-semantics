import Base
import ../semantic/Function.bend as Fn
import ./Span.bend as Span
import ./Iso.bend as Iso
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~span-representation~1]
def Laws.refl(A,B,L,q):
  Iso.refl(A,B,L,q)

# [proof->req~span-representation~1]
def Laws.symm(A,B,L,K,q,r,e):
  Iso.symm(A,B,L,K,q,r,e)

# [proof->req~span-representation~1]
def Laws.trans(A,B,L,K,M,q,r,s,e,h):
  Iso.trans(A,B,L,K,M,q,r,s,e,h)

# [proof->req~span-representation~1]
def Laws.certified_refl(A,B,L,q):
  Iso.certified_refl(A,B,L,q)

# [proof->req~span-representation~1]
def Laws.red_forward(A,B,L,K,q,r,a,b,e,red):
  Iso.red_forward(A,B,L,K,q,r,a,b,e,red)

# [proof->req~span-representation~1]
def Laws.red_backward(A,B,L,K,q,r,a,b,e,red):
  Iso.red_backward(A,B,L,K,q,r,a,b,e,red)

# [proof->req~span-inversion~1]
def Laws.inverse_inverse(A,B,L,q):
  Span.inverse_inverse(A,B,L,q)

# [proof->req~span-inversion~1]
def Laws.red_inverse(A,B,L,q,a,b,red):
  Span.red_inverse(A,B,L,q,a,b,red)

# [proof->req~span-inversion~1]
def Laws.inverse_red(A,B,L,q,a,b,red):
  Span.inverse_red(A,B,L,q,a,b,red)

# [proof->req~span-inversion~1]
def Laws.inverse_iso(A,B,L,K,q,r,e):
  Iso.inverse(A,B,L,K,q,r,e)

# [proof->req~span-inversion~1]
def Laws.certified_inverse(A,B,L,q):
  Span.inverse_span(A,B,L,q)

# [proof->req~span-representation~1]
def Laws.function_span(A,B,f,rf):
  Span.function_span(A,B,f,rf)

# [proof->req~span-examples~1]
def Laws.parallel_span():
  Fixture.parallel_span(Bool)

# [proof->req~span-examples~1]
def Laws.empty_span():
  Fixture.parallel_span(Empty)

# [proof->req~span-examples~1]
def Laws.parallel_red(x):
  Fixture.parallel_red(x)

# [proof->req~span-examples~1]
def Laws.parallel_not_singleton(e):
  Fixture.no_singleton(e)

# [proof->req~span-examples~1]
def Laws.empty_red(red):
  Fixture.empty_red(red)

# [proof->req~span-examples~1]
def Laws.swap():
  Fixture.swap()

# [proof->req~span-examples~1]
def Laws.twice():
  Fixture.twice()

# [proof->req~span-representation~1]
def Laws.candidate_roundtrip(x):
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

# [proof->req~span-representation~1]
def Laws.candidate_endpoints(x):
  Fixture.candidate_endpoints(x)

# [proof->req~span-examples~1]
def Laws.infinite_head(x):
  {==}

# [proof->req~span-examples~1]
def Laws.observations():
  {==}

# [proof->req~span-inversion~1]
def Laws.inverse_map(A,B,L,q):
  match q:
    case Span.Span{Span.Code{s,t},valid}:
      match valid:
        case (rs,rt):
          {==}
