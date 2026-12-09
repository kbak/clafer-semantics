import Base
import ./Bag.bend as Bag
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/semantic/Function.bend as Fn

# This only wraps original occurrences; it neither changes their identities
# nor chooses or normalizes their mapped arrows.
def relation(-L: Data,-K: Data,code: Relation.Code<L,K>) -> Relation.Code<Box.Box<L>,Box.Box<K>>:
  Relation.Code{x => y => Relation.Core(L,K,code,Box.unbox(L,x),Box.unbox(K,y))}

def forward_result(-L: Data,-K: Data,-code: Relation.Code<L,K>,-x: L,value: &y: K -> Relation.Core(L,K,code,x,y)) -> &y: Box.Box<K> -> Relation.Core(Box.Box<L>,Box.Box<K>,relation(L,K,code),Box.Box{x},y):
  match value:
    case (y,proof): (Box.Box{y},Relation.Witness{proof})

def forward(-L: Data,-K: Data,-code: Relation.Code<L,K>,+x: Box.Box<L>,step: @+x: L -> &y: K -> Relation.Core(L,K,code,x,y)) -> &y: Box.Box<K> -> Relation.Core(Box.Box<L>,Box.Box<K>,relation(L,K,code),x,y):
  match x:
    case Box.Box{x}: forward_result(L,K,code,x,step(x))

def backward_result(-L: Data,-K: Data,-code: Relation.Code<L,K>,-y: K,value: &x: L -> Relation.Core(L,K,code,x,y)) -> &x: Box.Box<L> -> Relation.Core(Box.Box<L>,Box.Box<K>,relation(L,K,code),x,Box.Box{y}):
  match value:
    case (x,proof): (Box.Box{x},Relation.Witness{proof})

def backward(-L: Data,-K: Data,-code: Relation.Code<L,K>,+y: Box.Box<K>,step: @+y: K -> &x: L -> Relation.Core(L,K,code,x,y)) -> &x: Box.Box<L> -> Relation.Core(Box.Box<L>,Box.Box<K>,relation(L,K,code),x,y):
  match y:
    case Box.Box{y}: backward_result(L,K,code,y,step(y))

def out(-L: Data,-K: Data,-code: Relation.Code<L,K>,+x: Box.Box<L>,+y: Box.Box<K>,+z: Box.Box<K>,first: Relation.Core(Box.Box<L>,Box.Box<K>,relation(L,K,code),x,y),second: Relation.Core(Box.Box<L>,Box.Box<K>,relation(L,K,code),x,z),proof: Bag.Out(L,K,code)) -> {y == z : Box.Box<K>}:
  match x y z first second:
    case Box.Box{x} Box.Box{y} Box.Box{z} Relation.Witness{first} Relation.Witness{second}:
      Equal.cong(K,Box.Box<K>,v => Box.Box{v},y,z,proof(x,y,z,first,second))

def into(-L: Data,-K: Data,-code: Relation.Code<L,K>,+x: Box.Box<L>,+y: Box.Box<L>,+z: Box.Box<K>,first: Relation.Core(Box.Box<L>,Box.Box<K>,relation(L,K,code),x,z),second: Relation.Core(Box.Box<L>,Box.Box<K>,relation(L,K,code),y,z),proof: Bag.Into(L,K,code)) -> {x == y : Box.Box<L>}:
  match x y z first second:
    case Box.Box{x} Box.Box{y} Box.Box{z} Relation.Witness{first} Relation.Witness{second}:
      Equal.cong(L,Box.Box<L>,v => Box.Box{v},x,y,proof(x,y,z,first,second))

def lift(-L: Data,-E: Data,code: Fn.Code<L,E>) -> Fn.Code<Box.Box<L>,E>:
  match code:
    case Fn.Code{f}: Fn.Code{x => f(Box.unbox(L,x))}

def preserves(-L: Data,-K: Data,-E: Data,+left: Fn.Code<L,E>,+right: Fn.Code<K,E>,-code: Relation.Code<L,K>,+x: Box.Box<L>,+y: Box.Box<K>,related: Relation.Core(Box.Box<L>,Box.Box<K>,relation(L,K,code),x,y),proof: Bag.Preserves(L,K,E,left,right,code)) -> Bag.PreservesAt(Box.Box<L>,Box.Box<K>,E,lift(L,E,left),lift(K,E,right),x,y):
  match left right x y related:
    case Fn.Code{l} Fn.Code{r} Box.Box{x} Box.Box{y} Relation.Witness{related}: proof(x,y,related)

# [proof->req~clafer-mcs-formulas~1]
def box(-L: Data,-K: Data,-E: Data,+left: Fn.Code<L,E>,+right: Fn.Code<K,E>,proof: Bag.Bijection<L,K,E,left,right>) -> Bag.Bijection<Box.Box<L>,Box.Box<K>,E,lift(L,E,left),lift(K,E,right)>:
  match left right proof:
    case Fn.Code{l} Fn.Code{r} Bag.Bijection{code,forth,back,unique,injective,targets}:
      Bag.Bijection{relation(L,K,code),x => forward(L,K,code,x,forth),y => backward(L,K,code,y,back),
        x => y => z => first => second => out(L,K,code,x,y,z,first,second,unique),
        x => y => z => first => second => into(L,K,code,x,y,z,first,second,injective),
        x => y => related => preserves(L,K,E,Fn.Code{l},Fn.Code{r},code,x,y,related,targets)}
