import Base
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ./Candidate.bend as Candidate
import ./Failure.bend as Failure
import ./Fixture.bend as Fixture
import ./Integer.bend as Z
import ./Realization.bend as R
import ./Result.bend as Result
import ./Singleton.bend as S
import ./Uniqueness.bend as Unique
import ./LAWS.bend as Laws

# [proof->req~formalcd-integer-realization~1]
def Laws.candidate_result():
  Result.encoded(Fixture.Object,Fixture.realization(),Z.Negative{4n})

# [proof->req~formalcd-integer-realization~1]
def Laws.realization_injective(U,r,first,second):
  R.injective(U,r,first,second)

# [proof->req~formalcd-integer-realization~1]
def Laws.realization_domain_valid(U,r,valid):
  R.domain_valid(U,r,valid)

# [proof->req~formalcd-integer-realization~1]
def Laws.realization_image_inverse(U,r,x,inverse,member):
  R.image_inverse(U,r,x,inverse,member)

# [proof->req~formalcd-integer-realization~1]
def Laws.realization_domain_roundtrip(U,r,x):
  R.domain_roundtrip(U,r,x)

# [proof->req~formalcd-integer-realization~1]
def Laws.realization_integer_roundtrip(U,r,n):
  R.integer_roundtrip(U,r,n)

# [proof->req~formalcd-integer-realization~1]
def Laws.realization_member_forward(U,r,x,member):
  R.member_forward(U,r,x,member)

# [proof->req~formalcd-integer-realization~1]
def Laws.realization_member_backward(U,r,x,member):
  R.member_backward(U,r,x,member)

# [proof->req~formalcd-integer-realization~1]
def Laws.singleton_single_same(U,r,n,x,at):
  S.single_same(U,r,n,x,at)

# [proof->req~formalcd-integer-realization~1]
def Laws.singleton_extracts(U,r,values,defined):
  S.extracts(U,r,values,defined)

# [proof->req~formalcd-integer-realization~1]
def Laws.singleton_defined(U,r,values,n,live,proof):
  S.defined(U,r,values,n,live,proof)

# [proof->req~formalcd-integer-realization~1]
def Laws.singleton_encoded_extracts(U,r,n):
  S.encoded_extracts(U,r,n)

# [proof->req~formalcd-integer-realization~1]
def Laws.singleton_singleton_valid(U,x):
  S.singleton_valid(U,x)

# [proof->req~formalcd-integer-realization~1]
def Laws.singleton_encoded_valid(U,r,n,live):
  S.encoded_valid(U,r,n,live)

# [proof->req~formalcd-integer-realization~1]
def Laws.uniqueness_unique(U,r,values,m,n,injective,first,second):
  Unique.unique(U,r,values,m,n,injective,first,second)

# [proof->req~formalcd-integer-realization~1]
def Laws.uniqueness_multiple(U,r,values,n,x,y,distinct,proof):
  Unique.multiple(U,r,values,n,x,y,distinct,proof)

# [proof->req~formalcd-integer-realization~1]
def Laws.failure_empty_rejected(U,r,n,proof):
  Failure.empty_rejected(U,r,n,proof)

# [proof->req~formalcd-integer-realization~1]
def Laws.failure_off_domain(U,r,x,n,absent,proof):
  Failure.off_domain(U,r,x,n,absent,proof)

# [proof->req~formalcd-integer-realization~1]
def Laws.failure_empty_valid(U):
  Failure.empty_valid(U)

# [proof->req~formalcd-integer-realization~1]
def Laws.result_success_forward(U,r,values,n,proof):
  Result.success_forward(U,r,values,n,proof)

# [proof->req~formalcd-integer-realization~1]
def Laws.result_success_backward(U,r,values,n,proof):
  Result.success_backward(U,r,values,n,proof)

# [proof->req~formalcd-integer-realization~1]
def Laws.result_failure_forward(U,r,values,live,proof):
  Result.failure_forward(U,r,values,live,proof)

# [proof->req~formalcd-integer-realization~1]
def Laws.result_failure_backward(U,r,values,proof):
  Result.failure_backward(U,r,values,proof)

# [proof->req~formalcd-integer-realization~1]
def Laws.result_unique(U,r,values,live,injective,first,second,a,b):
  Result.unique(U,r,values,live,injective,first,second,a,b)

# [proof->req~formalcd-integer-realization~1]
def Laws.result_encoded(U,r,n):
  Result.encoded(U,r,n)

# [proof->req~formalcd-integer-realization~1]
def Laws.result_empty(U,r):
  Result.empty(U,r)

# [proof->req~formalcd-integer-realization~1]
def Laws.result_multiple(U,r,values,x,y,distinct):
  Result.multiple(U,r,values,x,y,distinct)

# [proof->req~formalcd-integer-realization~1]
def Laws.result_off_domain(U,r,x,absent):
  Result.off_domain(U,r,x,absent)

# [proof->req~formalcd-integer-realization~1]
def Laws.fixture_valid():
  Fixture.valid()

# [proof->req~formalcd-integer-realization~1]
def Laws.fixture_absent(k,member):
  Fixture.absent(k,member)

# [proof->req~formalcd-integer-realization~1]
def Laws.fixture_certified(n):
  Fixture.certified(n)

# [proof->req~formalcd-integer-realization~1]
def Laws.fixture_empty_result():
  Fixture.empty_result()

# [proof->req~formalcd-integer-realization~1]
def Laws.fixture_all_valid():
  Fixture.all_valid()

# [proof->req~formalcd-integer-realization~1]
def Laws.fixture_multiple_result():
  Fixture.multiple_result()

# [proof->req~formalcd-integer-realization~1]
def Laws.fixture_off_result(n):
  Fixture.off_result(n)

# [proof->req~formalcd-integer-realization~1]
def Laws.fixture_wrong_result(extracted):
  Fixture.wrong_result(extracted)

# [proof->req~formalcd-integer-realization~1]
def Laws.certified_value(n):
  {==}

# [proof->req~formalcd-integer-realization~1]
def Laws.decoded_encode(n):
  {==}

# [proof->req~formalcd-integer-realization~1]
def Laws.off_decode(n):
  {==}

# [proof->req~formalcd-integer-realization~1]
def Laws.observations():
  {==}
