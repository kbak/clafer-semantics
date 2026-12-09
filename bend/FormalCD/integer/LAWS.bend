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

law candidate_result:
  (Result.Valid(Fixture.Object,Fixture.realization(),S.encoded(Fixture.Object,Fixture.realization(),Z.Negative{4n}),Candidate.result()))

law realization_injective:
  for -U: Data
  for +r: R.Code<U>
  for first: R.Inverse(U,r)
  for second: R.Inverse(U,r)
  (Ambient.Injective(Z.Integer,U,R.encoding(U,r)))

law realization_domain_valid:
  for -U: Data
  for +r: R.Code<U>
  for valid: R.Valid(U,r)
  (Vertex.Valid(U,R.domain(U,r)))

law realization_image_inverse:
  for -U: Data
  for +r: R.Code<U>
  for -x: U
  for inverse: R.Inverse(U,r)
  for member: R.InDomain(U,r,x)
  (Fn.At(U,U,Fn.compose(U,Z.Integer,U,R.decoding(U,r),R.encoding(U,r)),x,x))

law realization_domain_roundtrip:
  for -U: Data
  for +r: R.Code<U>
  for +x: Vertex.Carrier(U,R.domain(U,r))
  ({R.integer_domain(U,r,R.domain_integer(U,r,x)) == x : Vertex.Carrier(U,R.domain(U,r))})

law realization_integer_roundtrip:
  for -U: Data
  for +r: R.Code<U>
  for +n: Z.Integer
  ({R.domain_integer(U,r,R.integer_domain(U,r,n)) == n : Z.Integer})

law realization_member_forward:
  for -U: Data
  for +r: R.Code<U>
  for -x: U
  for member: Vertex.Contains(U,R.domain(U,r),x)
  (R.InDomain(U,r,x))

law realization_member_backward:
  for -U: Data
  for +r: R.Code<U>
  for -x: U
  for member: R.InDomain(U,r,x)
  (Vertex.Contains(U,R.domain(U,r),x))

law singleton_single_same:
  for -U: Data
  for +r: R.Code<U>
  for +n: Z.Integer
  for +x: U
  for at: Fn.At(Z.Integer,U,R.encoding(U,r),n,x)
  (Vertex.SameExtent(U,S.singleton(U,x),S.encoded(U,r,n)))

law singleton_extracts:
  for -U: Data
  for +r: R.Code<U>
  for +values: Vertex.Code<U>
  for defined: S.WellDefined(U,r,values)
  (&n: Z.Integer -> S.Extracts(U,r,values,n))

law singleton_defined:
  for -U: Data
  for +r: R.Code<U>
  for +values: Vertex.Code<U>
  for +n: Z.Integer
  for live: Fn.Realizes(Z.Integer,U,R.encoding(U,r))
  for proof: S.Extracts(U,r,values,n)
  (S.WellDefined(U,r,values))

law singleton_encoded_extracts:
  for -U: Data
  for +r: R.Code<U>
  for +n: Z.Integer
  (S.Extracts(U,r,S.encoded(U,r,n),n))

law singleton_singleton_valid:
  for -U: Data
  for +x: U
  (Vertex.Valid(U,S.singleton(U,x)))

law singleton_encoded_valid:
  for -U: Data
  for +r: R.Code<U>
  for +n: Z.Integer
  for live: Fn.Realizes(Z.Integer,U,R.encoding(U,r))
  (Vertex.Valid(U,S.encoded(U,r,n)))

law uniqueness_unique:
  for -U: Data
  for +r: R.Code<U>
  for +values: Vertex.Code<U>
  for +m: Z.Integer
  for +n: Z.Integer
  for injective: Ambient.Injective(Z.Integer,U,R.encoding(U,r))
  for first: S.Extracts(U,r,values,m)
  for second: S.Extracts(U,r,values,n)
  ({m == n : Z.Integer})

law uniqueness_multiple:
  for -U: Data
  for +r: R.Code<U>
  for +values: Vertex.Code<U>
  for +n: Z.Integer
  for +x: Vertex.Carrier(U,values)
  for +y: Vertex.Carrier(U,values)
  for distinct: Vertex.Equal(U,values,values,x,y) -> Empty
  for proof: S.Extracts(U,r,values,n)
  (Empty)

law failure_empty_rejected:
  for -U: Data
  for +r: R.Code<U>
  for +n: Z.Integer
  for proof: S.Extracts(U,r,Failure.empty(U),n)
  (Empty)

law failure_off_domain:
  for -U: Data
  for +r: R.Code<U>
  for +x: U
  for +n: Z.Integer
  for absent: R.InDomain(U,r,x) -> Empty
  for proof: S.Extracts(U,r,S.singleton(U,x),n)
  (Empty)

law failure_empty_valid:
  for -U: Data
  (Vertex.Valid(U,Failure.empty(U)))

law result_success_forward:
  for -U: Data
  for +r: R.Code<U>
  for +values: Vertex.Code<U>
  for +n: Z.Integer
  for proof: Result.Valid(U,r,values,Some{n})
  (S.Extracts(U,r,values,n))

law result_success_backward:
  for -U: Data
  for +r: R.Code<U>
  for +values: Vertex.Code<U>
  for +n: Z.Integer
  for proof: S.Extracts(U,r,values,n)
  (Result.Valid(U,r,values,Some{n}))

law result_failure_forward:
  for -U: Data
  for +r: R.Code<U>
  for +values: Vertex.Code<U>
  for live: Fn.Realizes(Z.Integer,U,R.encoding(U,r))
  for proof: Result.Valid(U,r,values,None{})
  (@+n: Z.Integer -> S.Extracts(U,r,values,n) -> Empty)

law result_failure_backward:
  for -U: Data
  for +r: R.Code<U>
  for +values: Vertex.Code<U>
  for proof: @+n: Z.Integer -> S.Extracts(U,r,values,n) -> Empty
  (Result.Valid(U,r,values,None{}))

law result_unique:
  for -U: Data
  for +r: R.Code<U>
  for +values: Vertex.Code<U>
  for live: Fn.Realizes(Z.Integer,U,R.encoding(U,r))
  for injective: Ambient.Injective(Z.Integer,U,R.encoding(U,r))
  for +first: Maybe<&2,Z.Integer>
  for +second: Maybe<&2,Z.Integer>
  for a: Result.Valid(U,r,values,first)
  for b: Result.Valid(U,r,values,second)
  ({first == second : Maybe<&2,Z.Integer>})

law result_encoded:
  for -U: Data
  for +r: R.Code<U>
  for +n: Z.Integer
  (Result.Valid(U,r,S.encoded(U,r,n),Some{n}))

law result_empty:
  for -U: Data
  for +r: R.Code<U>
  (Result.Valid(U,r,Failure.empty(U),None{}))

law result_multiple:
  for -U: Data
  for +r: R.Code<U>
  for +values: Vertex.Code<U>
  for +x: Vertex.Carrier(U,values)
  for +y: Vertex.Carrier(U,values)
  for distinct: Vertex.Equal(U,values,values,x,y) -> Empty
  (Result.Valid(U,r,values,None{}))

law result_off_domain:
  for -U: Data
  for +r: R.Code<U>
  for +x: U
  for absent: R.InDomain(U,r,x) -> Empty
  (Result.Valid(U,r,S.singleton(U,x),None{}))

law fixture_valid:
  (R.Valid(Fixture.Object,Fixture.realization()))

law fixture_absent:
  for +k: Nat
  for member: R.InDomain(Fixture.Object,Fixture.realization(),Fixture.Other{k})
  (Empty)

law fixture_certified:
  for +n: Z.Integer
  (Result.Extraction<Fixture.Object,Fixture.realization(),S.encoded(Fixture.Object,Fixture.realization(),n)>)

law fixture_empty_result:
  (Result.Extraction<Fixture.Object,Fixture.realization(),Failure.empty(Fixture.Object)>)

law fixture_all_valid:
  (Vertex.Valid(Fixture.Object,Fixture.all()))

law fixture_multiple_result:
  (Result.Extraction<Fixture.Object,Fixture.realization(),Fixture.all()>)

law fixture_off_result:
  for +n: Nat
  (Result.Extraction<Fixture.Object,Fixture.realization(),S.singleton(Fixture.Object,Fixture.Other{n})>)

law fixture_wrong_result:
  for extracted: Result.Valid(Fixture.Object,Fixture.realization(),S.encoded(Fixture.Object,Fixture.realization(),Z.Negative{4n}),Some{Z.Nonnegative{0n}})
  (Empty)

law certified_value:
  for +n: Z.Integer
  ({Fixture.read(S.encoded(Fixture.Object,Fixture.realization(),n),Fixture.certified(n)) == Some{n} : Maybe<&2,Z.Integer>})

law decoded_encode:
  for +n: Z.Integer
  ({Fixture.decoded(Fixture.encode(n)) == n : Z.Integer})

law off_decode:
  for +n: Nat
  ({Fixture.decoded(Fixture.Other{n}) == Z.Nonnegative{0n} : Z.Integer})

law observations:
  ({Candidate.main() == [1n,5n,7n,0n,0n,0n,0n] : List<&2,Nat>})
