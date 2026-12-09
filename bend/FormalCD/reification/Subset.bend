import Base
import ./BooleanPaths.bend as Boolean
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/inclusion/Ambient.bend as Ambient

# Boolean membership certificates carry no additional semantic identity.
# The predicate is arbitrary; no decision procedure for arbitrary sets is assumed.
type Member<-A: Data, -predicate: A -> Bool> is Data:
  Member{+value: A, +admitted: {predicate(value) == True{} : Bool}}

def value(-A: Data, -predicate: A -> Bool, x: Member<A,predicate>) -> A:
  match x:
    case Member{a,proof}: a

def same_value(-A: Data, -predicate: A -> Bool, +a: A,
               +first: {predicate(a) == True{} : Bool}, +second: {predicate(a) == True{} : Bool}) ->
    {Member{a,first} == Member{a,second} : Member<A,predicate>}:
  Equal.cong({predicate(a) == True{} : Bool},Member<A,predicate>,p => Member{a,p},first,second,
    Boolean.true_unique(predicate(a),first,second))

def equal_at(-A: Data, -predicate: A -> Bool, +a: A, +first: {predicate(a) == True{} : Bool},
             -b: A, same: {a == b : A}) -> @+second: {predicate(b) == True{} : Bool} ->
    {Member{a,first} == Member{b,second} : Member<A,predicate>}:
  %same : @+second: {predicate(_) == True{} : Bool} -> {Member{a,first} == Member{_,second} : Member<A,predicate>}
  second => same_value(A,predicate,a,first,second)

# [proof->req~setmap-semantic-graph~1]
def injective(-A: Data, -predicate: A -> Bool, +x: Member<A,predicate>, +y: Member<A,predicate>,
              same: {value(A,predicate,x) == value(A,predicate,y) : A}) -> {x == y : Member<A,predicate>}:
  match x y:
    case Member{a,first} Member{b,second}:
      equal_at(A,predicate,a,first,b,same)(second)

# [proof->req~setmap-semantic-graph~1]
def embedding(-A: Data, -predicate: A -> Bool) -> Ambient.Valid(Member<A,predicate>,A,Fn.Code{value(A,predicate)}):
  (x => (value(A,predicate,x),{==}),x => y => same => injective(A,predicate,x,y,same))

def Carrier(-A: Data, predicate: Fn.Code<A,Bool>) -> Data:
  match predicate:
    case Fn.Code{p}: Member<A,p>

def underlying(-A: Data, predicate: Fn.Code<A,Bool>, x: Carrier(A,predicate)) -> A:
  match predicate:
    case Fn.Code{p}: value(A,p,x)

def make(-A: Data, +predicate: Fn.Code<A,Bool>, +x: A, proof: Fn.At(A,Bool,predicate,x,True{})) -> Carrier(A,predicate):
  match predicate:
    case Fn.Code{p}: Member{x,Equal.sym(Bool,True{},p(x),proof)}

# [proof->req~setmap-semantic-graph~1]
def admitted(-A: Data, +predicate: Fn.Code<A,Bool>, +x: Carrier(A,predicate)) -> Fn.At(A,Bool,predicate,underlying(A,predicate,x),True{}):
  match predicate:
    case Fn.Code{p}:
      match x:
        case Member{a,proof}: Equal.sym(Bool,p(a),True{},proof)

# [proof->req~setmap-semantic-graph~1]
def projection_injective(-A: Data, +predicate: Fn.Code<A,Bool>, +x: Carrier(A,predicate), +y: Carrier(A,predicate),
                         same: {underlying(A,predicate,x) == underlying(A,predicate,y) : A}) -> {x == y : Carrier(A,predicate)}:
  match predicate:
    case Fn.Code{p}: injective(A,p,x,y,same)

# [proof->req~setmap-semantic-graph~1]
def projection_valid(-A: Data, +predicate: Fn.Code<A,Bool>) -> Ambient.Valid(Carrier(A,predicate),A,Fn.Code{underlying(A,predicate)}):
  match predicate:
    case Fn.Code{p}: embedding(A,p)

# [proof->req~setmap-semantic-graph~1]
def make_underlying(-A: Data, +predicate: Fn.Code<A,Bool>, +x: A, proof: Fn.At(A,Bool,predicate,x,True{})) ->
    {underlying(A,predicate,make(A,predicate,x,proof)) == x : A}:
  match predicate:
    case Fn.Code{p}: {==}
