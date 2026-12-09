import Base
import ./Integer.bend as Z
import ./Realization.bend as R
import ./Singleton.bend as S
import ./Uniqueness.bend as Unique
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex

def empty_value(-U: Data, value: Empty) -> U:
  match value:

def empty(-U: Data) -> Vertex.Code<U>:
  Vertex.Code{Empty,Fn.Code{empty_value(U)}}

def empty_at(-U: Data, +r: R.Code<U>, +n: Z.Integer,
             result: Vertex.LiftAt(U,S.encoded(U,r,n),empty(U),S.point(U,r,n))) -> Empty:
  match result:
    case (x,eq): Vertex.unbox(Empty,x)

# [proof->req~formalcd-integer-realization~1]
def empty_rejected(-U: Data, +r: R.Code<U>, +n: Z.Integer, proof: S.Extracts(U,r,empty(U),n)) -> Empty:
  match proof:
    case ((forth,back),other): empty_at(U,r,n,back(S.point(U,r,n)))

def domain_at(-U: Data, +r: R.Code<U>, +x: U, +n: Z.Integer,
              result: Vertex.LiftAt(U,S.singleton(U,x),S.encoded(U,r,n),Vertex.Box{Unit{}})) -> R.InDomain(U,r,x):
  match r:
    case R.Code{Fn.Code{encode},decode}:
      match result:
        case (y,eq): (n,eq)

# [proof->req~formalcd-integer-realization~1]
def off_domain(-U: Data, +r: R.Code<U>, +x: U, +n: Z.Integer,
               absent: R.InDomain(U,r,x) -> Empty, proof: S.Extracts(U,r,S.singleton(U,x),n)) -> Empty:
  match proof:
    case ((forth,back),other): absent(domain_at(U,r,x,n,forth(Vertex.Box{Unit{}})))

def absurd(-A: Type, value: Empty) -> A:
  match value:

# [proof->req~formalcd-integer-realization~1]
def empty_valid(-U: Data) -> Vertex.Valid(U,empty(U)):
  Vertex.valid(Empty,U,Fn.Code{empty_value(U)},(x => absurd(Fn.RealizationAt(Empty,U,Fn.Code{empty_value(U)},x),x),x => y => eq => absurd({x == y : Empty},x)))
