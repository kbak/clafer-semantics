import Base
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/semantic/Function.bend as Fn

# Equality of descriptions transports actual owned values. No equality of
# arbitrary paths or function extensionality is used.
def cast(-U: Data, -s: Vertex.Code<U>, -t: Vertex.Code<U>, +path: {s == t : Vertex.Code<U>}, x: Vertex.Carrier(U,s)) -> Vertex.Carrier(U,t):
  %path : Vertex.Carrier(U,_)
  x

def image(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +path: {s == t : Vertex.Code<U>}, +x: Vertex.Carrier(U,s)) ->
    Vertex.Equal(U,t,s,cast(U,s,t,path,x),x):
  %h@path : Vertex.Equal(U,_,s,cast(U,s,_,h,x),x)
  Vertex.equal_refl(U,s,x)

def align(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +first: {s == t : Vertex.Code<U>}, +second: {s == t : Vertex.Code<U>},
    +x: Vertex.Carrier(U,s), injective: Ambient.Injective(Vertex.Carrier(U,t),U,Vertex.embedding(U,t))) ->
    {cast(U,s,t,first,x) == cast(U,s,t,second,x) : Vertex.Carrier(U,t)}:
  injective(cast(U,s,t,first,x),cast(U,s,t,second,x),
    Vertex.equal_trans(U,t,s,t,cast(U,s,t,first,x),x,cast(U,s,t,second,x),image(U,s,t,first,x),Vertex.equal_sym(U,t,s,cast(U,s,t,second,x),x,image(U,s,t,second,x))))

def roundtrip(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +path: {s == t : Vertex.Code<U>}, +x: Vertex.Carrier(U,s)) ->
    {cast(U,t,s,Equal.sym(Vertex.Code<U>,s,t,path),cast(U,s,t,path,x)) == x : Vertex.Carrier(U,s)}:
  %h@path : {cast(U,_,s,Equal.sym(Vertex.Code<U>,s,_,h),cast(U,s,_,h,x)) == x : Vertex.Carrier(U,s)}
  {==}

def injective(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +path: {s == t : Vertex.Code<U>}, +x: Vertex.Carrier(U,s), +y: Vertex.Carrier(U,s)) ->
    {cast(U,s,t,path,x) == cast(U,s,t,path,y) : Vertex.Carrier(U,t)} -> {x == y : Vertex.Carrier(U,s)}:
  %h@path : {cast(U,s,_,h,x) == cast(U,s,_,h,y) : Vertex.Carrier(U,_)} -> {x == y : Vertex.Carrier(U,s)}
  eq => eq
