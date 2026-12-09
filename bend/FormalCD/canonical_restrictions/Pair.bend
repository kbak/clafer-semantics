import Base
import ./Choice.bend as Choice
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/bagkeys/Members.bend as Members
import ../../DPGraph/bagkeys/Meaning.bend as Meaning
import ../../DPGraph/bagkeys/Bag.bend as Bag
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Figure 21c: args and pred are two distinct components of the literal key.
def member(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, i: Index.At(2n)) -> Vertex.Code<U>:
  match i:
    case Index.ZeroIndex{}: left
    case Index.NextIndex{j}: right

def Choice(H: Data, K: Data, i: Index.At(2n)) -> Data:
  match i:
    case Index.ZeroIndex{}: H
    case Index.NextIndex{j}: K

def source(-A: Data, -H: Data, -K: Data, s: H -> A, t: K -> A, i: Index.At(2n), h: Choice(H,K,i)) -> A:
  match i:
    case Index.ZeroIndex{}: s(h)
    case Index.NextIndex{j}: t(h)

def target(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data,
    t: H -> Vertex.Carrier(U,left), v: K -> Vertex.Carrier(U,right), i: Index.At(2n), h: Choice(H,K,i)) -> Vertex.Carrier(U,member(U,left,right,i)):
  match i:
    case Index.ZeroIndex{}: t(h)
    case Index.NextIndex{j}: v(h)

def identity(-H: Data, -K: Data, -I: Data, -J: Data, k: H -> I, l: K -> J, i: Index.At(2n), h: Choice(H,K,i)) -> Choice(I,J,i):
  match i:
    case Index.ZeroIndex{}: k(h)
    case Index.NextIndex{j}: l(h)

def family(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>, +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>) ->
    Members.Code<Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J)>:
  match q r fi gi:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Raw.Code{Fn.Code{u},Fn.Code{v}} Fn.Code{k} Fn.Code{l}:
      Members.Code{source(Vertex.Carrier(U,center),H,K,s,u),target(U,left,right,H,K,t,v),identity(H,K,I,J,k,l)}

# [impl->req~predicate-key~1]
def packet(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>, +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>) -> Packet.FanOut<U,2n>:
  Packet.FanOut{center,member(U,left,right),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)}

def Bags(-A: Data, -B: Data, -H: Data, -I: Data, +q: Raw.Code<A,B,H>, +fi: Fn.Code<H,I>, -x: A, -y: A) -> Type:
  Bag.BagEquiv(A,B,Vertex.Box<H>,Vertex.Box<H>,Vertex.Box<I>,Vertex.Box<I>,Arrow.wrap_span(A,B,H,q),Arrow.wrap_span(A,B,H,q),Arrow.wrap_key(H,I,fi),Arrow.wrap_key(H,I,fi),x,y)

def Both(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>, +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -x: Vertex.Carrier(U,center), -y: Vertex.Carrier(U,center)) -> Type:
  Meaning.AllBags(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Packet.Boxes(Index.At(2n),Choice(H,K)),Packet.Boxes(Index.At(2n),Choice(I,J)),
    Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)),x,y)

# The law consumes the two component bag witnesses separately.
# [impl->req~predicate-key~1]
def Separated(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>, +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>) -> Type:
  @+x: Vertex.Carrier(U,center) -> @+y: Vertex.Carrier(U,center) ->
    Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,left),H,I,q,fi,x,y) ->
    Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,right),K,J,r,gi,x,y) -> {x == y : Vertex.Carrier(U,center)}

def choose(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>, +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -x: Vertex.Carrier(U,center), -y: Vertex.Carrier(U,center), +i: Index.At(2n),
    first: Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,left),H,I,q,fi,x,y),
    second: Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,right),K,J,r,gi,x,y)) -> Bag.BagEquiv(Vertex.Carrier(U,center),Vertex.Carrier(U,member(U,left,right,i)),Vertex.Box<Choice(H,K,i)>,Vertex.Box<Choice(H,K,i)>,Vertex.Box<Choice(I,J,i)>,Vertex.Box<Choice(I,J,i)>,Members.member(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Packet.Boxes(Index.At(2n),Choice(H,K)),Packet.Boxes(Index.At(2n),Choice(I,J)),Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)),i),Members.member(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Packet.Boxes(Index.At(2n),Choice(H,K)),Packet.Boxes(Index.At(2n),Choice(I,J)),Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)),i),Members.key(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Packet.Boxes(Index.At(2n),Choice(H,K)),Packet.Boxes(Index.At(2n),Choice(I,J)),Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)),i),Members.key(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Packet.Boxes(Index.At(2n),Choice(H,K)),Packet.Boxes(Index.At(2n),Choice(I,J)),Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)),i),x,y):
  match q r fi gi:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Raw.Code{Fn.Code{u},Fn.Code{v}} Fn.Code{k} Fn.Code{l}:
      match i:
        case Index.ZeroIndex{}: first
        case Index.NextIndex{j}: second

# [proof->req~predicate-key~1]
def to_pair(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>, +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, key: Dispatch.key(U,2n,packet(U,center,left,right,H,K,I,J,q,r,fi,gi))) -> Separated(U,center,left,right,H,K,I,J,q,r,fi,gi):
  x => y => first => second => key(x,y,i => choose(U,center,left,right,H,K,I,J,q,r,fi,gi,x,y,i,first,second))

# Choice bridge: the generic literal KeyLaw remains unchanged.
def to_bags_at(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>, +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -x: Vertex.Carrier(U,center), -y: Vertex.Carrier(U,center), +i: Index.At(2n), value: Choice.Branch(Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,left),H,I,q,fi,x,y),Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,right),K,J,r,gi,x,y),i)) -> Bag.BagEquiv(Vertex.Carrier(U,center),Vertex.Carrier(U,member(U,left,right,i)),Vertex.Box<Choice(H,K,i)>,Vertex.Box<Choice(H,K,i)>,Vertex.Box<Choice(I,J,i)>,Vertex.Box<Choice(I,J,i)>,Members.member(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Packet.Boxes(Index.At(2n),Choice(H,K)),Packet.Boxes(Index.At(2n),Choice(I,J)),Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)),i),Members.member(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Packet.Boxes(Index.At(2n),Choice(H,K)),Packet.Boxes(Index.At(2n),Choice(I,J)),Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)),i),Members.key(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Packet.Boxes(Index.At(2n),Choice(H,K)),Packet.Boxes(Index.At(2n),Choice(I,J)),Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)),i),Members.key(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Packet.Boxes(Index.At(2n),Choice(H,K)),Packet.Boxes(Index.At(2n),Choice(I,J)),Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)),i),x,y):
  match q r fi gi:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Raw.Code{Fn.Code{u},Fn.Code{v}} Fn.Code{k} Fn.Code{l}:
      match i:
        case Index.ZeroIndex{}: value
        case Index.NextIndex{j}: value

def from_bags_at(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>, +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -x: Vertex.Carrier(U,center), -y: Vertex.Carrier(U,center), +i: Index.At(2n), value: Bag.BagEquiv(Vertex.Carrier(U,center),Vertex.Carrier(U,member(U,left,right,i)),Vertex.Box<Choice(H,K,i)>,Vertex.Box<Choice(H,K,i)>,Vertex.Box<Choice(I,J,i)>,Vertex.Box<Choice(I,J,i)>,Members.member(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Packet.Boxes(Index.At(2n),Choice(H,K)),Packet.Boxes(Index.At(2n),Choice(I,J)),Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)),i),Members.member(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Packet.Boxes(Index.At(2n),Choice(H,K)),Packet.Boxes(Index.At(2n),Choice(I,J)),Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)),i),Members.key(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Packet.Boxes(Index.At(2n),Choice(H,K)),Packet.Boxes(Index.At(2n),Choice(I,J)),Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)),i),Members.key(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Packet.Boxes(Index.At(2n),Choice(H,K)),Packet.Boxes(Index.At(2n),Choice(I,J)),Packet.wrap_out(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Choice(H,K),Choice(I,J),family(U,center,left,right,H,K,I,J,q,r,fi,gi)),i),x,y)) -> Choice.Branch(Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,left),H,I,q,fi,x,y),Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,right),K,J,r,gi,x,y),i):
  match q r fi gi:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Raw.Code{Fn.Code{u},Fn.Code{v}} Fn.Code{k} Fn.Code{l}:
      match i:
        case Index.ZeroIndex{}: value
        case Index.NextIndex{j}: value

# [proof->req~predicate-key~1]
def to_bags(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>, +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -x: Vertex.Carrier(U,center), -y: Vertex.Carrier(U,center), values: Choice.Select(Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,left),H,I,q,fi,x,y),Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,right),K,J,r,gi,x,y))) -> Both(U,center,left,right,H,K,I,J,q,r,fi,gi,x,y):
  i => to_bags_at(U,center,left,right,H,K,I,J,q,r,fi,gi,x,y,i,values(i))

# [proof->req~predicate-key~1]
def from_bags(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>, +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, -x: Vertex.Carrier(U,center), -y: Vertex.Carrier(U,center), values: Both(U,center,left,right,H,K,I,J,q,r,fi,gi,x,y)) -> Choice.Select(Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,left),H,I,q,fi,x,y),Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,right),K,J,r,gi,x,y)):
  i => from_bags_at(U,center,left,right,H,K,I,J,q,r,fi,gi,x,y,i,values(i))

# [impl->req~predicate-key~1]
def ChoiceSeparated(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>, +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>) -> Type:
  @+x: Vertex.Carrier(U,center) -> @+y: Vertex.Carrier(U,center) -> Choice.Select(Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,left),H,I,q,fi,x,y),Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,right),K,J,r,gi,x,y)) -> {x == y : Vertex.Carrier(U,center)}

# [proof->req~predicate-key~1]
def key_of_choice(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>, +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, separate: ChoiceSeparated(U,center,left,right,H,K,I,J,q,r,fi,gi)) -> Dispatch.key(U,2n,packet(U,center,left,right,H,K,I,J,q,r,fi,gi)):
  x => y => bags => separate(x,y,from_bags(U,center,left,right,H,K,I,J,q,r,fi,gi,x,y,bags))

# [proof->req~predicate-key~1]
def choice_of_key(-U: Data, +center: Vertex.Code<U>, +left: Vertex.Code<U>, +right: Vertex.Code<U>, -H: Data, -K: Data, -I: Data, -J: Data,
    +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>, +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>, +fi: Fn.Code<H,I>, +gi: Fn.Code<K,J>, key: Dispatch.key(U,2n,packet(U,center,left,right,H,K,I,J,q,r,fi,gi))) -> ChoiceSeparated(U,center,left,right,H,K,I,J,q,r,fi,gi):
  x => y => selected => key(x,y,to_bags(U,center,left,right,H,K,I,J,q,r,fi,gi,x,y,selected))
