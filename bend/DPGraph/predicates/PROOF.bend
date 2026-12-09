import Base
import ../semantic/Function.bend as Fn
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Composition.bend as Comp
import ../admitted/Fixture.bend as Paths
import ../family/Family.bend as Family
import ../support/Core.bend as Core
import ../support/Fixture.bend as Support
import ../support/Relational.bend as Relation
import ./Unary.bend as Unary
import ./TwoSupport.bend as Two
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~predicate-unary-maps~1]
def Laws.checker_sound(s0,s1,t0,t1,k0,k1,accepted):
  Fixture.pair_to_single(s0,s1,t0,t1,k0,k1,Two.sound(s0,s1,k0,k1,accepted))

# [proof->req~predicate-unary-maps~1]
def Laws.checker_complete(s0,s1,t0,t1,k0,k1,single):
  Two.complete(s0,s1,k0,k1,Fixture.single_to_pair(s0,s1,t0,t1,k0,k1,single))

# [proof->req~predicate-unary-maps~1]
def Laws.total_to_fibers(A,B,H,q,total):
  Unary.total_to_fibers(A,B,H,q,total)

# [proof->req~predicate-unary-maps~1]
def Laws.total_of_fibers(A,B,H,q,fibers):
  Unary.total_of_fibers(A,B,H,q,fibers)

# [proof->req~predicate-unary-maps~1]
def Laws.single_to_fibers(A,B,H,I,q,key,single):
  Unary.single_to_fibers(A,B,H,I,q,key,single)

# [proof->req~predicate-unary-maps~1]
def Laws.single_of_fibers(A,B,H,I,q,key,source,fibers):
  Unary.single_of_fibers(A,B,H,I,q,key,source,fibers)

# [proof->req~predicate-unary-maps~1]
def Laws.set_to_fibers(A,B,H,I,q,key,set):
  Unary.set_to_fibers(A,B,H,I,q,key,set)

# [proof->req~predicate-unary-maps~1]
def Laws.set_of_fibers(A,B,H,I,q,key,source,fibers):
  Unary.set_of_fibers(A,B,H,I,q,key,source,fibers)

# [proof->req~predicate-unary-maps~1]
def Laws.single_to_set(A,B,H,I,q,key,single):
  Unary.single_to_set(A,B,H,I,q,key,single)

# [proof->req~predicate-unary-maps~1]
def Laws.fiber_eval_respects(A,B,H,I,q,key,respect,a,i,j,same):
  Unary.fiber_eval_respects(A,B,H,I,q,key,respect,a,i,j,same)

# [proof->req~predicate-unary-maps~1]
def Laws.duplicate_single():
  Fixture.duplicate_single()

# [proof->req~predicate-unary-maps~1]
def Laws.unit_total(a):
  Fixture.unit_total(a)

# [proof->req~predicate-unary-maps~1]
def Laws.duplicate_fibers():
  Fixture.duplicate_fibers()

# [proof->req~predicate-unary-maps~1]
def Laws.parallel_not_single(single):
  Fixture.parallel_not_single(single)

# [proof->req~predicate-unary-maps~1]
def Laws.parallel_target_unique():
  Fixture.parallel_target_unique()

# [proof->req~predicate-unary-maps~1]
def Laws.two_targets_set():
  Fixture.two_targets_set()

# [proof->req~predicate-unary-maps~1]
def Laws.two_targets_not_single(single):
  Fixture.two_targets_not_single(single)

# [proof->req~predicate-unary-maps~1]
def Laws.two_targets_fibers():
  Fixture.two_targets_fibers()

# [proof->req~predicate-unary-maps~1]
def Laws.empty_valid():
  Fixture.empty_valid()

# [proof->req~predicate-unary-maps~1]
def Laws.empty_single():
  Fixture.empty_single()

# [proof->req~predicate-unary-maps~1]
def Laws.empty_not_total(total):
  Fixture.empty_not_total(total)

# [proof->req~predicate-unary-maps~1]
def Laws.empty_source_total(a):
  Fixture.empty_source_total(a)

# [proof->req~predicate-unary-maps~1]
def Laws.infinite_total(n):
  Fixture.infinite_total(n)

# [proof->req~predicate-unary-maps~1]
def Laws.infinite_single():
  Fixture.infinite_single()

# [proof->req~predicate-unary-maps~1]
def Laws.infinite_valid():
  Fixture.infinite_valid()

# [proof->req~predicate-unary-maps~1]
def Laws.infinite_single_from_fibers():
  Fixture.infinite_single_from_fibers()

# [proof->req~predicate-unary-maps~1]
def Laws.infinite_set_from_fibers():
  Fixture.infinite_set_from_fibers()

# [proof->req~predicate-unary-maps~1]
def Laws.infinite_indices(n):
  {==}

# [proof->req~predicate-unary-maps~1]
def Laws.observations():
  {==}
