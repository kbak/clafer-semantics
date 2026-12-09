import Base
import ./Integer.bend as Z
import ./Realization.bend as R
import ./Singleton.bend as S
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/ambient/Vertex.bend as Vertex

def encoded_at(-U: Data, +r: R.Code<U>, +m: Z.Integer, +n: Z.Integer,
               result: Vertex.LiftAt(U,S.encoded(U,r,m),S.encoded(U,r,n),S.point(U,r,m))) ->
    Ambient.Equal(Z.Integer,Z.Integer,U,R.encoding(U,r),R.encoding(U,r),m,n):
  match r:
    case R.Code{Fn.Code{encode},decode}:
      match result:
        case (x,eq): eq

def encoded_equal(-U: Data, +r: R.Code<U>, +m: Z.Integer, +n: Z.Integer,
                  same: Vertex.SameExtent(U,S.encoded(U,r,m),S.encoded(U,r,n))) ->
    Ambient.Equal(Z.Integer,Z.Integer,U,R.encoding(U,r),R.encoding(U,r),m,n):
  match same:
    case (forth,back): encoded_at(U,r,m,n,forth(S.point(U,r,m)))

# [proof->req~formalcd-integer-realization~1]
def unique(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +m: Z.Integer, +n: Z.Integer,
           injective: Ambient.Injective(Z.Integer,U,R.encoding(U,r)), first: S.Extracts(U,r,values,m), second: S.Extracts(U,r,values,n)) -> {m == n : Z.Integer}:
  match first:
    case (first,unused):
      match second:
        case (second,unused2):
          injective(m,n,encoded_equal(U,r,m,n,Vertex.trans(U,S.encoded(U,r,m),values,S.encoded(U,r,n),Vertex.symm(U,values,S.encoded(U,r,m),first),second)))

def point_at(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +n: Z.Integer, -x: Vertex.Carrier(U,values),
             result: Vertex.LiftAt(U,values,S.encoded(U,r,n),x)) ->
    Ambient.Equal(Vertex.Carrier(U,values),Z.Integer,U,Vertex.embedding(U,values),R.encoding(U,r),x,n):
  match r values:
    case R.Code{Fn.Code{encode},decode} Vertex.Code{A,Fn.Code{value}}:
      match result:
        case (y,eq): eq

def distinct_finish(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +n: Z.Integer,
                    +x: Vertex.Carrier(U,values), +y: Vertex.Carrier(U,values),
                    distinct: Vertex.Equal(U,values,values,x,y) -> Empty,
                    first: Ambient.Equal(Vertex.Carrier(U,values),Z.Integer,U,Vertex.embedding(U,values),R.encoding(U,r),x,n),
                    second: Ambient.Equal(Vertex.Carrier(U,values),Z.Integer,U,Vertex.embedding(U,values),R.encoding(U,r),y,n)) -> Empty:
  match r values:
    case R.Code{Fn.Code{encode},decode} Vertex.Code{A,Fn.Code{value}}:
      distinct(Equal.trans(U,value(Vertex.unbox(A,x)),encode(n),value(Vertex.unbox(A,y)),first,
        Equal.sym(U,value(Vertex.unbox(A,y)),encode(n),second)))

# Two observations of the same singleton certificate rule out two ambient values.
# Support representatives and ambient identity remain separate.
# [proof->req~formalcd-integer-realization~1]
def multiple(-U: Data, +r: R.Code<U>, +values: Vertex.Code<U>, +n: Z.Integer,
             +x: Vertex.Carrier(U,values), +y: Vertex.Carrier(U,values),
             distinct: Vertex.Equal(U,values,values,x,y) -> Empty, proof: S.Extracts(U,r,values,n)) -> Empty:
  match proof:
    case ((first,back),(second,back2)):
      distinct_finish(U,r,values,n,x,y,distinct,point_at(U,r,values,n,x,first(x)),point_at(U,r,values,n,y,second(y)))
