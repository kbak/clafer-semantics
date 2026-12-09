import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../admitted/Pair.bend as Pair
import ../admitted/Span.bend as Ends
import ../admitted/Composition.bend as Comp
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ../inclusion/Inclusion.bend as Inclusion
import ../inclusion/Fixture.bend as Included
import ../predicates/TwoSupport.bend as Two
import ../signature/Index.bend as Index
import ../isomorphism/Iso.bend as Iso
import ./Family.bend as Family
import ./Meaning.bend as Meaning
import ./Transport.bend as Transport
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~predicate-cover~1]
def Laws.zero_to_empty(B,A,H,I,family,cover):
  Meaning.zero_to_empty(B,A,H,I,family,cover)

# [proof->req~predicate-cover~1]
def Laws.zero_of_empty(B,A,H,I,family,empty):
  Meaning.zero_of_empty(B,A,H,I,family,empty)

# [proof->req~predicate-disjointness~1]
def Laws.zero_disjoint(B,A,H,I,family):
  Meaning.zero_disjoint(B,A,H,I,family)

# [proof->req~span-representation~1]
def Laws.image(N,B,A,H,K,I,J,f,g,i,h,e):
  Transport.image(N,B,A,H,K,I,J,f,g,i,h,e)

# [proof->req~span-representation~1]
def Laws.preimage(N,B,A,H,K,I,J,f,g,i,k,e):
  Transport.preimage(N,B,A,H,K,I,J,f,g,i,k,e)

# [proof->req~predicate-cover~1]
def Laws.cover_forward(N,B,A,H,K,I,J,f,g,isos,cover):
  Transport.cover_forward(N,B,A,H,K,I,J,f,g,isos,cover)

# [proof->req~predicate-cover~1]
def Laws.cover_backward(N,B,A,H,K,I,J,f,g,isos,cover):
  Transport.cover_backward(N,B,A,H,K,I,J,f,g,isos,cover)

# [proof->req~predicate-disjointness~1]
def Laws.disjoint_forward(N,B,A,H,K,I,J,f,g,isos,disjoint):
  Transport.disjoint_forward(N,B,A,H,K,I,J,f,g,isos,disjoint)

# [proof->req~predicate-disjointness~1]
def Laws.disjoint_backward(N,B,A,H,K,I,J,f,g,isos,disjoint):
  Transport.disjoint_backward(N,B,A,H,K,I,J,f,g,isos,disjoint)

# [proof->req~span-representation~1]
def Laws.refl(N,B,A,H,I,f):
  Transport.refl(N,B,A,H,I,f)

# [proof->req~span-representation~1]
def Laws.flip(N,B,A,H,K,I,J,f,g,isos):
  Transport.flip(N,B,A,H,K,I,J,f,g,isos)

# [proof->req~span-representation~1]
def Laws.member(N,B,A,H,K,I,J,f,g,isos,i):
  Transport.member(N,B,A,H,K,I,J,f,g,isos,i)

# [proof->req~predicate-examples~1]
def Laws.partition_valid():
  Fixture.partition_valid()

# [proof->req~predicate-cover~1]
def Laws.partition_cover():
  Fixture.partition_cover()

# [proof->req~predicate-disjointness~1]
def Laws.partition_disjoint():
  Fixture.partition_disjoint()

# [proof->req~predicate-examples~1]
def Laws.partition_bag(i,injective):
  Fixture.partition_bag(i,injective)

# [proof->req~predicate-examples~1]
def Laws.bag_valid():
  Fixture.bag_valid()

# [proof->req~predicate-cover~1]
def Laws.bag_cover_at(b):
  Fixture.bag_cover_at(b)

# [proof->req~predicate-cover~1]
def Laws.bag_cover():
  Fixture.bag_cover()

# [proof->req~predicate-disjointness~1]
def Laws.bag_disjoint():
  Fixture.bag_disjoint()

# [proof->req~predicate-cover~1]
def Laws.transported_bag_cover():
  Fixture.transported_bag_cover()

# [proof->req~predicate-disjointness~1]
def Laws.transported_bag_disjoint():
  Fixture.transported_bag_disjoint()

# [proof->req~predicate-examples~1]
def Laws.bag_not_set(i,n,injective):
  Fixture.bag_not_set(i,n,injective)

# [proof->req~predicate-examples~1]
def Laws.repeated_valid():
  Fixture.repeated_valid()

# [proof->req~predicate-examples~1]
def Laws.repeated_inclusion(i):
  Fixture.repeated_inclusion(i)

# [proof->req~predicate-cover~1]
def Laws.repeated_cover():
  Fixture.repeated_cover()

# [proof->req~predicate-disjointness~1]
def Laws.repeated_rejected(disjoint):
  Fixture.repeated_rejected(disjoint)

# [proof->req~predicate-disjointness~1]
def Laws.empty_disjoint():
  Fixture.empty_disjoint()

# [proof->req~predicate-cover~1]
def Laws.empty_not_cover(cover):
  Fixture.empty_not_cover(cover)

# [proof->req~predicate-disjointness~1]
def Laws.fixture_zero_disjoint():
  Fixture.zero_disjoint()

# [proof->req~predicate-cover~1]
def Laws.zero_not_cover(cover):
  Fixture.zero_not_cover(cover)

# [proof->req~predicate-cover~1]
def Laws.zero_empty_cover():
  Fixture.zero_empty_cover()

# [proof->req~predicate-examples~1]
def Laws.singleton_valid(s0,s1,t0,t1):
  Fixture.singleton_valid(s0,s1,t0,t1)

# [proof->req~predicate-disjointness~1]
def Laws.checker_sound(s0,s1,t0,t1,accepted):
  Fixture.checker_sound(s0,s1,t0,t1,accepted)

# [proof->req~predicate-disjointness~1]
def Laws.checker_complete(s0,s1,t0,t1,disjoint):
  Fixture.checker_complete(s0,s1,t0,t1,disjoint)

# [proof->req~predicate-cover~1]
def Laws.partition_index(b):
  {==}

# [proof->req~predicate-cover~1]
def Laws.infinite_member(n):
  {==}

# [proof->req~predicate-cover~1]
def Laws.infinite_link(n):
  {==}

# [proof->req~predicate-examples~1]
def Laws.observations():
  {==}
