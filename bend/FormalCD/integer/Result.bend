import Base
import ./Integer.bend as Z
import ./Realization.bend as R
import ./Singleton.bend as S
import ./Uniqueness.bend as Unique
import ./Failure.bend as Failure
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/ambient/Vertex.bend as Vertex

# Exact graph of partial extraction. No decision procedure for arbitrary sets is asserted.
# [impl->req~formalcd-integer-realization~1]
def Valid(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, result: Maybe<&2,Z.Integer>) -> Type:
  match result:
    case None{}: S.WellDefined(U,r,values) -> Empty
    case Some{n}: S.Extracts(U,r,values,n)

# Public results retain the actual admitted context and collection.
# [impl->req~formalcd-integer-realization~1]
type Extraction<-U: Data, -r: R.Code<U>, -values: Vertex.Code<U>> is Type:
  Extraction{realization: R.Valid(U,r), collection: Vertex.Valid(U,values),
             +result: Maybe<&2,Z.Integer>, proof: Valid(U,r,values,result)}

def absurd(-A: Type, value: Empty) -> A:
  match value:

# [proof->req~formalcd-integer-realization~1]
def success_forward(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +n: Z.Integer, proof: Valid(U,r,values,Some{n})) -> S.Extracts(U,r,values,n):
  proof

# [proof->req~formalcd-integer-realization~1]
def success_backward(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +n: Z.Integer, proof: S.Extracts(U,r,values,n)) -> Valid(U,r,values,Some{n}):
  proof

# [proof->req~formalcd-integer-realization~1]
def failure_forward(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, live: Fn.Realizes(Z.Integer,U,R.encoding(U,r)), proof: Valid(U,r,values,None{})) ->
    @+n: Z.Integer -> S.Extracts(U,r,values,n) -> Empty:
  n => extracts => proof(S.defined(U,r,values,n,live,extracts))

def reject_extracted(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, proof: @+n: Z.Integer -> S.Extracts(U,r,values,n) -> Empty,
                     result: &n: Z.Integer -> S.Extracts(U,r,values,n)) -> Empty:
  match result:
    case (n,extracted): proof(n,extracted)

# [proof->req~formalcd-integer-realization~1]
def failure_backward(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, proof: @+n: Z.Integer -> S.Extracts(U,r,values,n) -> Empty) -> Valid(U,r,values,None{}):
  defined => reject_extracted(U,r,values,proof,S.extracts(U,r,values,defined))

# [proof->req~formalcd-integer-realization~1]
def unique(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>,
           live: Fn.Realizes(Z.Integer,U,R.encoding(U,r)), injective: Ambient.Injective(Z.Integer,U,R.encoding(U,r)),
           +first: Maybe<&2,Z.Integer>, +second: Maybe<&2,Z.Integer>,
           a: Valid(U,r,values,first), b: Valid(U,r,values,second)) -> {first == second : Maybe<&2,Z.Integer>}:
  match first second:
    case None{} None{}: {==}
    case None{} Some{n}: absurd({None{} == Some{n} : Maybe<&2,Z.Integer>},a(S.defined(U,r,values,n,live,b)))
    case Some{m} None{}: absurd({Some{m} == None{} : Maybe<&2,Z.Integer>},b(S.defined(U,r,values,m,live,a)))
    case Some{m} Some{n}: Equal.cong(Z.Integer,Maybe<&2,Z.Integer>,x => Some{x},m,n,Unique.unique(U,r,values,m,n,injective,a,b))

# [proof->req~formalcd-integer-realization~1]
def encoded(-U: Data, +r: R.Code<U>, +n: Z.Integer) -> Valid(U,r,S.encoded(U,r,n),Some{n}):
  S.encoded_extracts(U,r,n)

# [proof->req~formalcd-integer-realization~1]
def empty(-U: Data, +r: R.Code<U>) -> Valid(U,r,Failure.empty(U),None{}):
  failure_backward(U,r,Failure.empty(U),n => proof => Failure.empty_rejected(U,r,n,proof))

# [proof->req~formalcd-integer-realization~1]
def multiple(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>,
             +x: Vertex.Carrier(U,values), +y: Vertex.Carrier(U,values), distinct: Vertex.Equal(U,values,values,x,y) -> Empty) -> Valid(U,r,values,None{}):
  failure_backward(U,r,values,n => proof => Unique.multiple(U,r,values,n,x,y,distinct,proof))

# [proof->req~formalcd-integer-realization~1]
def off_domain(-U: Data, +r: R.Code<U>, +x: U, absent: R.InDomain(U,r,x) -> Empty) -> Valid(U,r,S.singleton(U,x),None{}):
  failure_backward(U,r,S.singleton(U,x),n => proof => Failure.off_domain(U,r,x,n,absent,proof))
