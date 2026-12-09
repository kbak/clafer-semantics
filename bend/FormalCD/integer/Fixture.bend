import Base
import ./Integer.bend as Z
import ./Realization.bend as R
import ./Singleton.bend as S
import ./Result.bend as Result
import ./Failure.bend as Failure
import ./Uniqueness.bend as Unique
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/ambient/Vertex.bend as Vertex

# An unbounded ambient universe includes integers and independent other objects.
# [impl->req~formalcd-integer-realization~1]
type Object is Data:
  Number{value: Z.Integer}
  Other{value: Nat}

def encode(n: Z.Integer) -> Object:
  Number{n}

def decode(x: Object) -> Z.Integer:
  match x:
    case Number{n}: n
    case Other{n}: Z.Nonnegative{0n}

def realization() -> R.Code<Object>:
  R.Code{Fn.Code{encode},Fn.Code{decode}}

def encoding_live() -> Fn.Realizes(Z.Integer,Object,R.encoding(Object,realization())):
  n => (Number{n},{==})

def decoding_live() -> Fn.Realizes(Object,Z.Integer,R.decoding(Object,realization())):
  x => (decode(x),{==})

# [proof->req~formalcd-integer-realization~1]
def valid() -> R.Valid(Object,realization()):
  ((encoding_live(),R.injective(Object,realization(),n => {==},n => {==})),(decoding_live(),n => {==}))

def is_number(x: Object) -> Bool:
  match x:
    case Number{n}: True{}
    case Other{n}: False{}

def other_not_number(-k: Nat, -n: Z.Integer, same: {Other{k} == Number{n} : Object}) -> Empty:
  Logic.false_true(Equal.cong(Object,Bool,is_number,Other{k},Number{n},same))

# [proof->req~formalcd-integer-realization~1]
def absent(+k: Nat, member: R.InDomain(Object,realization(),Other{k})) -> Empty:
  match member:
    case (n,at): other_not_number(k,n,at)

# A public extraction retains admission of the exact context and collection.
# [proof->req~formalcd-integer-realization~1]
def certified(+n: Z.Integer) -> Result.Extraction<Object,realization(),S.encoded(Object,realization(),n)>:
  Result.Extraction{valid(),S.encoded_valid(Object,realization(),n,encoding_live()),Some{n},Result.encoded(Object,realization(),n)}

# [proof->req~formalcd-integer-realization~1]
def empty_result() -> Result.Extraction<Object,realization(),Failure.empty(Object)>:
  Result.Extraction{valid(),Failure.empty_valid(Object),None{},Result.empty(Object,realization())}

# The entire unbounded ambient carrier is a multiple-object collection.
def all() -> Vertex.Code<Object>:
  Vertex.Code{Object,Fn.identity(Object)}

def all_valid() -> Vertex.Valid(Object,all()):
  Vertex.valid(Object,Object,Fn.identity(Object),(Fn.realize_identity(Object),x => y => same => same))

def distinct(same: Vertex.Equal(Object,all(),all(),Vertex.Box{Other{0n}},Vertex.Box{Number{Z.Nonnegative{0n}}})) -> Empty:
  other_not_number(0n,Z.Nonnegative{0n},same)

# [proof->req~formalcd-integer-realization~1]
def multiple_result() -> Result.Extraction<Object,realization(),all()>:
  Result.Extraction{valid(),all_valid(),None{},Result.multiple(Object,realization(),all(),Vertex.Box{Other{0n}},Vertex.Box{Number{Z.Nonnegative{0n}}},distinct)}

# [proof->req~formalcd-integer-realization~1]
def off_result(+n: Nat) -> Result.Extraction<Object,realization(),S.singleton(Object,Other{n})>:
  Result.Extraction{valid(),S.singleton_valid(Object,Other{n}),None{},Result.off_domain(Object,realization(),Other{n},member => absent(n,member))}

def read(-values: Vertex.Code<Object>, result: Result.Extraction<Object,realization(),values>) -> Maybe<&2,Z.Integer>:
  match result:
    case Result.Extraction{realization,collection,result,proof}: result

def sign_value(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

def sign(value: Maybe<&2,Z.Integer>) -> Nat:
  match value:
    case None{}: 0n
    case Some{n}: sign_value(Z.sign(n))

def magnitude(value: Maybe<&2,Z.Integer>) -> Nat:
  match value:
    case None{}: 0n
    case Some{n}: Z.magnitude(n)

def present(value: Maybe<&2,Z.Integer>) -> Nat:
  match value:
    case None{}: 0n
    case Some{n}: 1n

def decoded(+x: Object) -> Z.Integer:
  Fn.observe(Object,Z.Integer,R.decoding(Object,realization()),x,decoding_live())

# Returning zero for the encoded negative singleton is semantically impossible.
# [proof->req~formalcd-integer-realization~1]
def wrong_result(extracted: Result.Valid(Object,realization(),S.encoded(Object,realization(),Z.Negative{4n}),Some{Z.Nonnegative{0n}})) -> Empty:
  Logic.false_true(Equal.cong(Z.Integer,Bool,Z.sign,Z.Nonnegative{0n},Z.Negative{4n},
    Unique.unique(Object,realization(),S.encoded(Object,realization(),Z.Negative{4n}),Z.Nonnegative{0n},Z.Negative{4n},
      R.injective(Object,realization(),n => {==},n => {==}),extracted,S.encoded_extracts(Object,realization(),Z.Negative{4n}))))
