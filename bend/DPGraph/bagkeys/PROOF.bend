import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ../family/Family.bend as Family
import ../isomorphism/Iso.bend as Iso
import ../predicates/TwoSupport.bend as Two
import ../signature/Index.bend as Index
import ./Fiber.bend as Fiber
import ./Lift.bend as Lift
import ./Bag.bend as Bag
import ./Members.bend as Members
import ./Meaning.bend as Meaning
import ./Transport.bend as Transport
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~span-family-correspondence~1]
def Laws.fiber_same_forward(A,B,H,I,q,fi,a,x,y,same):
  Fiber.same_forward(A,B,H,I,q,fi,a,x,y,same)

# [proof->req~span-family-correspondence~1]
def Laws.fiber_same_backward(A,B,H,I,q,fi,a,x,y,same):
  Fiber.same_backward(A,B,H,I,q,fi,a,x,y,same)

# [proof->req~span-representation~1]
def Laws.fiber_valid(A,B,H,I,q,fi,a,validity):
  Fiber.valid(A,B,H,I,q,fi,a,validity)

# [proof->req~span-family-correspondence~1]
def Laws.lift_unrel(A,B,H,K,q,r,original,a,x,y,rel):
  Lift.unrel(A,B,H,K,q,r,original,a,x,y,rel)

# [proof->req~span-family-correspondence~1]
def Laws.lift_forward_at(A,B,H,K,q,r,original,a,x,y,rel):
  Lift.forward_at(A,B,H,K,q,r,original,a,x,y,rel)

# [proof->req~span-family-correspondence~1]
def Laws.lift_backward_at(A,B,H,K,q,r,original,a,x,y,rel):
  Lift.backward_at(A,B,H,K,q,r,original,a,x,y,rel)

# [proof->req~span-family-correspondence~1]
def Laws.lift_out(A,B,H,K,I,J,q,r,fi,gi,original,a,preserves,x,x2,y,y2,same,first,second):
  Lift.out(A,B,H,K,I,J,q,r,fi,gi,original,a,preserves,x,x2,y,y2,same,first,second)

# [proof->req~span-family-correspondence~1]
def Laws.lift_into(A,B,H,K,I,J,q,r,fi,gi,original,a,reflects,x,x2,y,y2,same,first,second):
  Lift.into(A,B,H,K,I,J,q,r,fi,gi,original,a,reflects,x,x2,y,y2,same,first,second)

# [proof->req~span-family-correspondence~1]
def Laws.lift_lift(A,B,H,K,I,J,q,r,fi,gi,a,e):
  Lift.lift(A,B,H,K,I,J,q,r,fi,gi,a,e)

# [proof->req~span-family-correspondence~1]
def Laws.lift_target_action(A,B,H,K,q,r,original,a,x,y,rel):
  Lift.target_action(A,B,H,K,q,r,original,a,x,y,rel)

# [proof->req~predicate-key~1]
def Laws.bag_refl(A,B,H,I,q,fi,a):
  Bag.refl(A,B,H,I,q,fi,a)

# [proof->req~predicate-key~1]
def Laws.bag_symm(A,B,H,K,I,J,q,r,fi,gi,a,b,e):
  Bag.symm(A,B,H,K,I,J,q,r,fi,gi,a,b,e)

# [proof->req~predicate-key~1]
def Laws.bag_trans(A,B,H,K,M,I,J,N,q,r,s,fi,gi,hi,a,b,c,e,f):
  Bag.trans(A,B,H,K,M,I,J,N,q,r,s,fi,gi,hi,a,b,c,e,f)

# [proof->req~predicate-key~1]
def Laws.bag_forward(A,B,H,K,I,J,q,r,fi,gi,a,b,first,second,e):
  Bag.forward(A,B,H,K,I,J,q,r,fi,gi,a,b,first,second,e)

# [proof->req~predicate-key~1]
def Laws.bag_backward(A,B,H,K,I,J,q,r,fi,gi,a,b,first,second,e):
  Bag.backward(A,B,H,K,I,J,q,r,fi,gi,a,b,first,second,e)

# [proof->req~predicate-key~1]
def Laws.meaning_zero_to_subsingleton(A,B,H,I,family,key):
  Meaning.zero_to_subsingleton(A,B,H,I,family,key)

# [proof->req~predicate-key~1]
def Laws.meaning_of_subsingleton(N,A,B,H,I,family,single):
  Meaning.of_subsingleton(N,A,B,H,I,family,single)

# [proof->req~predicate-key~1]
def Laws.meaning_zero_of_subsingleton(A,B,H,I,family,single):
  Meaning.zero_of_subsingleton(A,B,H,I,family,single)

# [proof->req~predicate-key~1]
def Laws.transport_bags_forward(N,A,B,H,K,I,J,f,g,isos,a,b,bags):
  Transport.bags_forward(N,A,B,H,K,I,J,f,g,isos,a,b,bags)

# [proof->req~predicate-key~1]
def Laws.transport_bags_backward(N,A,B,H,K,I,J,f,g,isos,a,b,bags):
  Transport.bags_backward(N,A,B,H,K,I,J,f,g,isos,a,b,bags)

# [proof->req~predicate-key~1]
def Laws.transport_key_forward(N,A,B,H,K,I,J,f,g,isos,key):
  Transport.key_forward(N,A,B,H,K,I,J,f,g,isos,key)

# [proof->req~predicate-key~1]
def Laws.transport_key_backward(N,A,B,H,K,I,J,f,g,isos,key):
  Transport.key_backward(N,A,B,H,K,I,J,f,g,isos,key)

# [proof->req~span-representation~1]
def Laws.transport_refl(N,A,B,H,I,f):
  Transport.refl(N,A,B,H,I,f)

# [proof->req~predicate-examples~1]
def Laws.source_value(c0,c1,h):
  Fixture.source_value(c0,c1,h)

# [proof->req~predicate-examples~1]
def Laws.valid(c0,c1):
  Fixture.valid(c0,c1)

# [proof->req~predicate-examples~1]
def Laws.members_valid(c0,c1):
  Fixture.members_valid(c0,c1)

# [proof->req~predicate-key~1]
def Laws.bags_differ(c0,c1,different,e):
  Fixture.bags_differ(c0,c1,different,e)

# [proof->req~predicate-key~1]
def Laws.key_for(c0,c1,different):
  Fixture.key_for(c0,c1,different)

# [proof->req~predicate-key~1]
def Laws.bag_key():
  Fixture.bag_key()

# [proof->req~predicate-examples~1]
def Laws.false_red():
  Fixture.false_red()

# [proof->req~predicate-examples~1]
def Laws.true_red():
  Fixture.true_red()

# [proof->req~predicate-examples~1]
def Laws.not_set(injective):
  Fixture.not_set(injective)

# [proof->req~predicate-key~1]
def Laws.collapsed_bags():
  Fixture.collapsed_bags()

# [proof->req~predicate-key~1]
def Laws.collapsed_not_key(key):
  Fixture.collapsed_not_key(key)

# [proof->req~predicate-key~1]
def Laws.constant_bags(A,a,b):
  Fixture.constant_bags(A,a,b)

# [proof->req~predicate-examples~1]
def Laws.constant_valid():
  Fixture.constant_valid()

# [proof->req~predicate-key~1]
def Laws.equal_tuple():
  Fixture.equal_tuple()

# [proof->req~predicate-key~1]
def Laws.equal_tuple_rejected(key):
  Fixture.equal_tuple_rejected(key)

# [proof->req~predicate-key~1]
def Laws.zero_unit():
  Fixture.zero_unit()

# [proof->req~predicate-key~1]
def Laws.zero_empty():
  Fixture.zero_empty()

# [proof->req~predicate-key~1]
def Laws.zero_bool_rejected(key):
  Fixture.zero_bool_rejected(key)

# [proof->req~predicate-examples~1]
def Laws.natural_valid():
  Fixture.natural_valid()

# [proof->req~predicate-key~1]
def Laws.natural_key():
  Fixture.natural_key()

# [proof->req~predicate-key~1]
def Laws.transported_natural_key():
  Fixture.transported_natural_key()

# [proof->req~predicate-key~1]
def Laws.empty_key():
  Fixture.empty_key()

# [proof->req~predicate-key~1]
def Laws.empty_bags():
  Fixture.empty_bags()

# [proof->req~predicate-examples~1]
def Laws.empty_missing(red):
  Fixture.empty_missing(red)

# [proof->req~predicate-key~1]
def Laws.candidate_key():
  Fixture.key_for(Fixture.candidate_copy(False{}),Fixture.candidate_copy(True{}),Logic.false_true)

# [proof->req~predicate-key~1]
def Laws.candidate_valid():
  Fixture.candidate_valid()

# [proof->req~predicate-key~1]
def Laws.lifted_copy(a):
  Fixture.lifted_copy(a)

# [proof->req~predicate-key~1]
def Laws.candidate_first_image():
  {==}

# [proof->req~predicate-key~1]
def Laws.candidate_second_image():
  {==}

# [proof->req~predicate-key~1]
def Laws.first_image():
  {==}

# [proof->req~predicate-key~1]
def Laws.constant_image():
  {==}

# [proof->req~predicate-key~1]
def Laws.natural_image(n):
  {==}

# [proof->req~predicate-examples~1]
def Laws.observations():
  {==}
