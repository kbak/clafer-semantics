import Base
import ./Integer.bend as Z
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/ambient/Vertex.bend as Vertex

# The registry does not supply this data or impose its domain automatically.
# [impl->req~formalcd-integer-realization~1]
type Code<-U: Data> is Data:
  Code{+encode: Fn.Code<Z.Integer,U>, +decode: Fn.Code<U,Z.Integer>}

def encoding(-U: Data, r: Code<U>) -> Fn.Code<Z.Integer,U>:
  match r:
    case Code{encode,decode}: encode

def decoding(-U: Data, r: Code<U>) -> Fn.Code<U,Z.Integer>:
  match r:
    case Code{encode,decode}: decode

def Inverse(-U: Data, r: Code<U>) -> Type:
  match r:
    case Code{Fn.Code{encode},Fn.Code{decode}}:
      @+n: Z.Integer -> {decode(encode(n)) == n : Z.Integer}

# Live evidence describes precisely the fixed embedding and decoder.
# [impl->req~formalcd-integer-realization~1]
def Valid(-U: Data, +r: Code<U>) -> Type:
  Ambient.Valid(Z.Integer,U,encoding(U,r)) & (Fn.Realizes(U,Z.Integer,decoding(U,r)) & Inverse(U,r))

# Two independent inverse witnesses concern the same fixed functions.
# [proof->req~formalcd-integer-realization~1]
def injective(-U: Data, +r: Code<U>, first: Inverse(U,r), second: Inverse(U,r)) -> Ambient.Injective(Z.Integer,U,encoding(U,r)):
  match r:
    case Code{Fn.Code{encode},Fn.Code{decode}}:
      m => n => same => Equal.trans(Z.Integer,m,decode(encode(m)),n,Equal.sym(Z.Integer,decode(encode(m)),m,first(m)),
        Equal.trans(Z.Integer,decode(encode(m)),decode(encode(n)),n,Equal.cong(U,Z.Integer,decode,encode(m),encode(n),same),second(n)))

# [impl->req~formalcd-integer-realization~1]
def domain(-U: Data, +r: Code<U>) -> Vertex.Code<U>:
  Vertex.Code{Z.Integer,encoding(U,r)}

# [proof->req~formalcd-integer-realization~1]
def domain_valid(-U: Data, +r: Code<U>, valid: Valid(U,r)) -> Vertex.Valid(U,domain(U,r)):
  match valid:
    case (embedding,rest): Vertex.valid(Z.Integer,U,encoding(U,r),embedding)

# Image membership retains the represented integer; it does not decide membership.
def InDomain(-U: Data, +r: Code<U>, -x: U) -> Type:
  &n: Z.Integer -> Fn.At(Z.Integer,U,encoding(U,r),n,x)

def image_inverse(-U: Data, +r: Code<U>, -x: U, inverse: Inverse(U,r), member: InDomain(U,r,x)) ->
    Fn.At(U,U,Fn.compose(U,Z.Integer,U,decoding(U,r),encoding(U,r)),x,x):
  match r:
    case Code{Fn.Code{encode},Fn.Code{decode}}:
      match member:
        case (n,at):
          +at: {x == encode(n) : U} = at
          Equal.trans(U,x,encode(n),encode(decode(x)),at,
            Equal.cong(Z.Integer,U,encode,n,decode(x),Equal.trans(Z.Integer,n,decode(encode(n)),decode(x),
              Equal.sym(Z.Integer,decode(encode(n)),n,inverse(n)),Equal.cong(U,Z.Integer,decode,encode(n),x,Equal.sym(U,x,encode(n),at)))))

# All integers occur, rather than just a candidate list.
# [proof->req~formalcd-integer-realization~1]
def domain_integer(-U: Data, +r: Code<U>, x: Vertex.Carrier(U,domain(U,r))) -> Z.Integer:
  Vertex.unbox(Z.Integer,x)

def integer_domain(-U: Data, +r: Code<U>, n: Z.Integer) -> Vertex.Carrier(U,domain(U,r)):
  Vertex.Box{n}

def domain_roundtrip(-U: Data, +r: Code<U>, +x: Vertex.Carrier(U,domain(U,r))) -> {integer_domain(U,r,domain_integer(U,r,x)) == x : Vertex.Carrier(U,domain(U,r))}:
  match x:
    case Vertex.Box{n}: {==}

def integer_roundtrip(-U: Data, +r: Code<U>, +n: Z.Integer) -> {domain_integer(U,r,integer_domain(U,r,n)) == n : Z.Integer}:
  {==}

# Image carrier membership and the explicit integer witness agree in both directions.
# [proof->req~formalcd-integer-realization~1]
def member_forward(-U: Data, +r: Code<U>, -x: U, member: Vertex.Contains(U,domain(U,r),x)) -> InDomain(U,r,x):
  match r:
    case Code{Fn.Code{encode},decode}:
      match member:
        case (n,eq): (Vertex.unbox(Z.Integer,n),Equal.sym(U,encode(Vertex.unbox(Z.Integer,n)),x,eq))

# [proof->req~formalcd-integer-realization~1]
def member_backward(-U: Data, +r: Code<U>, -x: U, member: InDomain(U,r,x)) -> Vertex.Contains(U,domain(U,r),x):
  match r:
    case Code{Fn.Code{encode},decode}:
      match member:
        case (n,eq):
          +n: Z.Integer = n
          (Vertex.Box{n},Equal.sym(U,x,encode(n),eq))
