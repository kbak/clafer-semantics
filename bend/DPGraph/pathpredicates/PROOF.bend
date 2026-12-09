import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../admitted/Composition.bend as Comp
import ../support/Core.bend as Key
import ../isomorphism/Iso.bend as Iso
import ./Inverse.bend as Inv
import ./Composition.bend as Composition
import ./Meaning.bend as Meaning
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~span-inversion~1]
def Laws.inverse_lift(A,B,H,K,I,J,q,r,fi,gi,e):
  Inv.lift(A,B,H,K,I,J,q,r,fi,gi,e)

# [proof->req~span-inversion~1]
def Laws.inverse_valid(A,B,H,I,q,key,validity):
  Inv.valid(A,B,H,I,q,key,validity)

# [proof->req~span-composition~1]
def Laws.composition_lift(A,B,C,H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,qi,ri,qi2,ri2,e,f):
  Composition.lift(A,B,C,H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,qi,ri,qi2,ri2,e,f)

# [proof->req~predicate-inverse~1]
def Laws.inverse_symmetry(A,B,H,K,I,J,q,r,qi,ri,h):
  Meaning.inverse_symmetry(A,B,H,K,I,J,q,r,qi,ri,h)

# [proof->req~predicate-inverse~1]
def Laws.inverse_forward(A,B,H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,qi,ri,qi2,ri2,e,f,h):
  Meaning.inverse_forward(A,B,H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,qi,ri,qi2,ri2,e,f,h)

# [proof->req~predicate-inverse~1]
def Laws.inverse_backward(A,B,H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,qi,ri,qi2,ri2,e,f,h):
  Meaning.inverse_backward(A,B,H,K,H2,K2,I,J,I2,J2,q,r,q2,r2,qi,ri,qi2,ri2,e,f,h)

# [proof->req~predicate-commutation~1]
def Laws.commutation_forward(A,B,C,H,K,M,H2,K2,M2,I,J,N,I2,J2,N2,q,r,s,q2,r2,s2,qi,ri,si,qi2,ri2,si2,e,f,g,h):
  Meaning.commutation_forward(A,B,C,H,K,M,H2,K2,M2,I,J,N,I2,J2,N2,q,r,s,q2,r2,s2,qi,ri,si,qi2,ri2,si2,e,f,g,h)

# [proof->req~predicate-commutation~1]
def Laws.commutation_backward(A,B,C,H,K,M,H2,K2,M2,I,J,N,I2,J2,N2,q,r,s,q2,r2,s2,qi,ri,si,qi2,ri2,si2,e,f,g,h):
  Meaning.commutation_backward(A,B,C,H,K,M,H2,K2,M2,I,J,N,I2,J2,N2,q,r,s,q2,r2,s2,qi,ri,si,qi2,ri2,si2,e,f,g,h)

# [proof->req~predicate-examples~1]
def Laws.triangle(H):
  Fixture.triangle(H)

# [proof->req~predicate-examples~1]
def Laws.empty_triangle():
  Fixture.empty_triangle()

# [proof->req~predicate-examples~1]
def Laws.infinite_triangle():
  Fixture.infinite_triangle()

# [proof->req~predicate-examples~1]
def Laws.relabeled():
  Fixture.relabeled()

# [proof->req~predicate-examples~1]
def Laws.one_direct_rejected(e):
  Fixture.one_direct_rejected(e)

# [proof->req~predicate-examples~1]
def Laws.reductions_forward(a,b,red):
  Fixture.reductions_forward(a,b,red)

# [proof->req~predicate-examples~1]
def Laws.reductions_backward(a,b,red):
  Fixture.reductions_backward(a,b,red)

# [proof->req~predicate-inverse~1]
def Laws.inverse_witness():
  Fixture.inverse_witness()

# [proof->req~predicate-examples~1]
def Laws.inverse_not_categorical(e):
  Fixture.inverse_not_categorical(e)

# [proof->req~predicate-commutation~1]
def Laws.candidate_path_reflects(p,q,same):
  match p q:
    case Key.Pullback{h,k,m} Key.Pullback{h2,k2,m2}:
      Fixture.flip_path_reflect(Key.Pullback{h,k,m},Key.Pullback{h2,k2,m2},same)

# [proof->req~predicate-commutation~1]
def Laws.candidate_lift_action(p):
  match p:
    case Key.Pullback{h,k,m}:
      Fixture.flip_lift_action(Key.Pullback{h,k,m})

# [proof->req~predicate-commutation~1]
def Laws.candidate_endpoints(p):
  Fixture.candidate_endpoints(p)

# [proof->req~predicate-commutation~1]
def Laws.triangle_image(H,h):
  {==}

# [proof->req~predicate-examples~1]
def Laws.observations():
  {==}
