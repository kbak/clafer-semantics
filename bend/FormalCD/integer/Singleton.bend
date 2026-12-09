import Base
import ./Integer.bend as Z
import ./Realization.bend as R
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex

# Singleton and image singleton retain actual ambient identities.
def singleton(-U: Data, x: U) -> Vertex.Code<U>:
  Vertex.Code{Unit,Fn.Code{u => x}}

def encoded(-U: Data, r: R.Code<U>, n: Z.Integer) -> Vertex.Code<U>:
  match r:
    case R.Code{Fn.Code{encode},decode}: Vertex.Code{Unit,Fn.Code{u => encode(n)}}

def single_same(-U: Data, +r: R.Code<U>, +n: Z.Integer, +x: U, at: Fn.At(Z.Integer,U,R.encoding(U,r),n,x)) -> Vertex.SameExtent(U,singleton(U,x),encoded(U,r,n)):
  match r:
    case R.Code{Fn.Code{encode},decode}:
      +eq: {x == encode(n) : U} = at
      (u => (Vertex.Box{Unit{}},eq),u => (Vertex.Box{Unit{}},Equal.sym(U,x,encode(n),eq)))

# [impl->req~formalcd-integer-realization~1]
def Extracts(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +n: Z.Integer) -> Type:
  Vertex.SameExtent(U,values,encoded(U,r,n)) & Vertex.SameExtent(U,values,encoded(U,r,n))

# One ambient object and domain membership are independent obligations.
# [impl->req~formalcd-integer-realization~1]
def WellDefined(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>) -> Type:
  &x: U -> (Vertex.SameExtent(U,values,singleton(U,x)) & (Vertex.SameExtent(U,values,singleton(U,x)) & R.InDomain(U,r,x)))

# Independent equal-extent resources allow both observations of a collection.
# They concern the same fixed set and integer; their mathematical meaning is one singleton equality.
def extract_at(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +x: U,
               first: Vertex.SameExtent(U,values,singleton(U,x)), second: Vertex.SameExtent(U,values,singleton(U,x)),
               +n: Z.Integer, at: Fn.At(Z.Integer,U,R.encoding(U,r),n,x)) -> &n: Z.Integer -> Extracts(U,r,values,n):
  match r:
    case R.Code{Fn.Code{encode},decode}:
      +eq: {x == encode(n) : U} = at
      (n,(Vertex.trans(U,values,singleton(U,x),encoded(U,r,n),first,single_same(U,r,n,x,eq)),
          Vertex.trans(U,values,singleton(U,x),encoded(U,r,n),second,single_same(U,r,n,x,eq))))

# [proof->req~formalcd-integer-realization~1]
def extracts(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, defined: WellDefined(U,r,values)) ->
    &n: Z.Integer -> Extracts(U,r,values,n):
  match defined:
    case (x,(first,(second,(n,at)))): extract_at(U,r,values,x,first,second,n,at)

def defined_at(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +n: Z.Integer, proof: Extracts(U,r,values,n), result: Fn.RealizationAt(Z.Integer,U,R.encoding(U,r),n)) -> WellDefined(U,r,values):
  match r:
    case R.Code{Fn.Code{encode},decode}:
      match proof:
        case (first,second):
          match result:
            case (x,at):
              +x: U = x
              +at: {x == encode(n) : U} = at
              (x,(Vertex.trans(U,values,encoded(U,r,n),singleton(U,x),first,Vertex.symm(U,singleton(U,x),encoded(U,r,n),single_same(U,r,n,x,at))),
                  (Vertex.trans(U,values,encoded(U,r,n),singleton(U,x),second,Vertex.symm(U,singleton(U,x),encoded(U,r,n),single_same(U,r,n,x,at))),(n,at))))

# [proof->req~formalcd-integer-realization~1]
def defined(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +n: Z.Integer,
            live: Fn.Realizes(Z.Integer,U,R.encoding(U,r)), proof: Extracts(U,r,values,n)) -> WellDefined(U,r,values):
  defined_at(U,r,values,n,proof,live(n))

# [proof->req~formalcd-integer-realization~1]
def encoded_extracts(-U: Data, +r: R.Code<U>, +n: Z.Integer) -> Extracts(U,r,encoded(U,r,n),n):
  (Vertex.refl(U,encoded(U,r,n)),Vertex.refl(U,encoded(U,r,n)))

def point(-U: Data, +r: R.Code<U>, +n: Z.Integer) -> Vertex.Carrier(U,encoded(U,r,n)):
  match r:
    case R.Code{Fn.Code{encode},decode}: Vertex.Box{Unit{}}

def unit_equal(+x: Unit, +y: Unit) -> {x == y : Unit}:
  match x y:
    case Unit{} Unit{}: {==}

# [proof->req~formalcd-integer-realization~1]
def singleton_valid(-U: Data, +x: U) -> Vertex.Valid(U,singleton(U,x)):
  Vertex.valid(Unit,U,Fn.Code{u => x},(u => (x,{==}),a => b => same => unit_equal(a,b)))

# [proof->req~formalcd-integer-realization~1]
def encoded_valid(-U: Data, +r: R.Code<U>, +n: Z.Integer, live: Fn.Realizes(Z.Integer,U,R.encoding(U,r))) -> Vertex.Valid(U,encoded(U,r,n)):
  match r:
    case R.Code{Fn.Code{encode},decode}:
      Vertex.valid(Unit,U,Fn.Code{u => encode(n)},(u => live(n),a => b => same => unit_equal(a,b)))
