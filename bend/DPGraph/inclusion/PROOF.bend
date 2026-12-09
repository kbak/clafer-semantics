import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Composition.bend as Comp
import ../support/Core.bend as Key
import ../predicates/Unary.bend as Unary
import ../isomorphism/Iso.bend as Iso
import ./Ambient.bend as Ambient
import ./Inclusion.bend as Inclusion
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~predicate-unary-maps~1]
def Laws.ambient_identity(A):
  Ambient.identity(A)

# [proof->req~predicate-unary-maps~1]
def Laws.from_standard(U,A,B,H,I,q,key,fa,fb,target,standard):
  Inclusion.from_standard(U,A,B,H,I,q,key,fa,fb,target,standard)

# [proof->req~predicate-unary-maps~1]
def Laws.to_total(U,A,B,H,I,q,key,fa,fb,inclusion):
  Inclusion.to_total(U,A,B,H,I,q,key,fa,fb,inclusion)

# [proof->req~predicate-unary-maps~1]
def Laws.to_single(U,A,B,H,I,q,key,fa,fb,source,inclusion):
  Inclusion.to_single(U,A,B,H,I,q,key,fa,fb,source,inclusion)

# [proof->req~predicate-unary-maps~1]
def Laws.to_set(U,A,B,H,I,q,key,fa,fb,source,inclusion):
  Inclusion.to_set(U,A,B,H,I,q,key,fa,fb,source,inclusion)

# [proof->req~predicate-unary-maps~1]
def Laws.to_literal(U,A,B,H,I,q,key,fa,fb,source,respect,inclusion):
  Inclusion.to_literal(U,A,B,H,I,q,key,fa,fb,source,respect,inclusion)

# [proof->req~predicate-unary-maps~1]
def Laws.subset(U,A,B,H,I,q,key,fa,fb,inclusion):
  Inclusion.subset(U,A,B,H,I,q,key,fa,fb,inclusion)

# [proof->req~predicate-unary-maps~1]
def Laws.identity(U,A,B,H,I,q,key,fa,fb,inclusion,a):
  Inclusion.identity(U,A,B,H,I,q,key,fa,fb,inclusion,a)

# [proof->req~predicate-unary-maps~1]
def Laws.iso_forward(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,e,inclusion):
  Inclusion.iso_forward(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,e,inclusion)

# [proof->req~predicate-unary-maps~1]
def Laws.iso_backward(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,e,inclusion):
  Inclusion.iso_backward(U,A,B,H,K,I,J,q,r,fi,gi,fa,fb,e,inclusion)

# [proof->req~predicate-examples~1]
def Laws.identity_inclusion(A):
  Fixture.identity(A)

# [proof->req~predicate-examples~1]
def Laws.literal():
  Fixture.literal()

# [proof->req~predicate-examples~1]
def Laws.selected_valid(move):
  Fixture.selected_valid(move)

# [proof->req~predicate-examples~1]
def Laws.moving_rejected(inclusion):
  Fixture.moving_rejected(inclusion)

# [proof->req~predicate-examples~1]
def Laws.duplicate():
  Fixture.duplicate()

# [proof->req~predicate-examples~1]
def Laws.duplicate_valid():
  Fixture.duplicate_valid()

# [proof->req~predicate-examples~1]
def Laws.distinct_rejected(inclusion):
  Fixture.distinct_rejected(inclusion)

# [proof->req~predicate-examples~1]
def Laws.empty():
  Fixture.empty()

# [proof->req~predicate-examples~1]
def Laws.proper_source_valid():
  Fixture.proper_source_valid()

# [proof->req~predicate-examples~1]
def Laws.proper_valid():
  Fixture.proper_valid()

# [proof->req~predicate-examples~1]
def Laws.proper():
  Fixture.proper()

# [proof->req~predicate-unary-maps~1]
def Laws.checker_sound(move,accepted):
  Fixture.checker_sound(move,accepted)

# [proof->req~predicate-unary-maps~1]
def Laws.checker_complete(move,inclusion):
  Fixture.checker_complete(move,inclusion)

# [proof->req~predicate-examples~1]
def Laws.infinite_target(n):
  {==}

# [proof->req~predicate-examples~1]
def Laws.observations():
  {==}
