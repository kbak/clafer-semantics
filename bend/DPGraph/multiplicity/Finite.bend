import Base
import ../signature/Index.bend as Index

# Structural finite tables hold actual values, not an erased evaluator.
type Cell<-A: Data, -Tail: Data> is Data:
  Cell{+head: A, +tail: Tail}

def Vec(-H: Data, n: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Cell<H,Vec(H,p)>

def nil(-H: Data) -> Vec(H,0n):
  Unit{}

def cons(-H: Data, -n: Nat, head: H, tail: Vec(H,n)) -> Vec(H,1n+n):
  Cell{head,tail}

def head(-H: Data, -n: Nat, values: Vec(H,1n+n)) -> H:
  match values:
    case Cell{first,rest}:
      first

def tail(-H: Data, -n: Nat, values: Vec(H,1n+n)) -> Vec(H,n):
  match values:
    case Cell{first,rest}:
      rest

def pair(-H: Data, first: H, second: H) -> Vec(H,2n):
  Cell{first,Cell{second,Unit{}}}

def get(-H: Data, +n: Nat, +values: Vec(H,n), index: Index.At(n)) -> H:
  match n:
    case 0n:
      Index.absurd(H,index)
    case 1n+p:
      match values:
        case Cell{first,rest}:
          match index:
            case Index.ZeroIndex{}:
              first
            case Index.NextIndex{i}:
              get(H,p,rest,i)

def fallback(-A: Data, +value: A, step: Index.Step<A>) -> A:
  match step:
    case Index.ZeroIndex{}:
      value
    case Index.NextIndex{x}:
      x

def next_injective(-n: Nat, -i: Index.At(n), -j: Index.At(n),
                     same: {Index.next(n,i) == Index.next(n,j) : Index.At(1n+n)}) -> {i == j : Index.At(n)}:
  Equal.cong(Index.At(1n+n),Index.At(n),x => fallback(Index.At(n),i,x),Index.next(n,i),Index.next(n,j),same)

def ZeroOnly(-A: Data, x: Index.Step<A>) -> Type:
  match x:
    case Index.ZeroIndex{}:
      Unit
    case Index.NextIndex{value}:
      Empty

def zero_next(-n: Nat, -j: Index.At(n), same: {Index.zero(n) == Index.next(n,j) : Index.At(1n+n)}) -> Empty:
  %same : ZeroOnly(Index.At(n),_)
  Unit{}

# Insert every smaller index around one omitted position.
def skip(+n: Nat, +pivot: Index.At(1n+n), index: Index.At(n)) -> Index.At(1n+n):
  match n:
    case 0n:
      Index.absurd(Index.At(1n),index)
    case 1n+p:
      match pivot:
        case Index.ZeroIndex{}:
          Index.next(1n+p,index)
        case Index.NextIndex{chosen}:
          match index:
            case Index.ZeroIndex{}:
              Index.zero(1n+p)
            case Index.NextIndex{i}:
              Index.next(1n+p,skip(p,chosen,i))

type Removed<-n: Nat, -pivot: Index.At(1n+n), -value: Index.At(1n+n)> is Data:
  Hit{+same: {value == pivot : Index.At(1n+n)}}
  Miss{+index: Index.At(n), +same: {skip(n,pivot,index) == value : Index.At(1n+n)}}

def remove_step(+p: Nat, +chosen: Index.At(1n+p), +i: Index.At(1n+p), result: Removed<p,chosen,i>) ->
    Removed<1n+p,Index.next(1n+p,chosen),Index.next(1n+p,i)>:
  match result:
    case Hit{same}:
      Hit{Equal.cong(Index.At(1n+p),Index.At(2n+p),Index.next(1n+p),i,chosen,same)}
    case Miss{j,same}:
      Miss{Index.next(p,j),Equal.cong(Index.At(1n+p),Index.At(2n+p),Index.next(1n+p),skip(p,chosen,j),i,same)}

def remove(+n: Nat, +pivot: Index.At(1n+n), +value: Index.At(1n+n)) -> Removed<n,pivot,value>:
  match n:
    case 0n:
      match pivot:
        case Index.ZeroIndex{}:
          match value:
            case Index.ZeroIndex{}:
              Hit{{==}}
            case Index.NextIndex{i}:
              Index.absurd(Removed<0n,pivot,value>,i)
        case Index.NextIndex{i}:
          Index.absurd(Removed<0n,pivot,value>,i)
    case 1n+p:
      match pivot:
        case Index.ZeroIndex{}:
          match value:
            case Index.ZeroIndex{}:
              Hit{{==}}
            case Index.NextIndex{i}:
              Miss{i,{==}}
        case Index.NextIndex{chosen}:
          match value:
            case Index.ZeroIndex{}:
              Miss{Index.zero(p),{==}}
            case Index.NextIndex{i}:
              remove_step(p,chosen,i,remove(p,chosen,i))

def inflate(+n: Nat, +m: Nat, +pivot: Index.At(1n+n), values: Vec(Index.At(n),m)) -> Vec(Index.At(1n+n),m):
  match m:
    case 0n:
      Unit{}
    case 1n+p:
      match values:
        case Cell{first,rest}:
          Cell{skip(n,pivot,first),inflate(n,p,pivot,rest)}

def cell_equal(-A: Data, -T: Data, -x: A, -y: A, -xs: T, -ys: T,
                 first: {x == y : A}, rest: {xs == ys : T}) -> {Cell{x,xs} == Cell{y,ys} : Cell<A,T>}:
  Equal.trans(Cell<A,T>,Cell{x,xs},Cell{y,xs},Cell{y,ys},
    Equal.cong(A,Cell<A,T>,a => Cell{a,xs},x,y,first),
    Equal.cong(T,Cell<A,T>,tail => Cell{y,tail},xs,ys,rest))

type Compressed<-n: Nat, -m: Nat, -pivot: Index.At(1n+n), -values: Vec(Index.At(1n+n),m)> is Data:
  Found{+index: Index.At(m), +same: {get(Index.At(1n+n),m,values,index) == pivot : Index.At(1n+n)}}
  Clear{+smaller: Vec(Index.At(n),m), +same: {inflate(n,m,pivot,smaller) == values : Vec(Index.At(1n+n),m)}}

def compress_tail(+n: Nat, +p: Nat, +pivot: Index.At(1n+n), +first: Index.At(1n+n), +rest: Vec(Index.At(1n+n),p), +item: Index.At(n),
                    same: {skip(n,pivot,item) == first : Index.At(1n+n)}, result: Compressed<n,p,pivot,rest>) ->
    Compressed<n,1n+p,pivot,Cell{first,rest}>:
  match result:
    case Found{i,hit}:
      Found{Index.next(p,i),hit}
    case Clear{smaller,back}:
      Clear{Cell{item,smaller},
        cell_equal(Index.At(1n+n),Vec(Index.At(1n+n),p),skip(n,pivot,item),first,inflate(n,p,pivot,smaller),rest,same,back)}

def compress_head(+n: Nat, +p: Nat, +pivot: Index.At(1n+n), +first: Index.At(1n+n), +rest: Vec(Index.At(1n+n),p), result: Removed<n,pivot,first>, remaining: Compressed<n,p,pivot,rest>) ->
    Compressed<n,1n+p,pivot,Cell{first,rest}>:
  match result:
    case Hit{same}:
      Found{Index.zero(p),same}
    case Miss{item,same}:
      compress_tail(n,p,pivot,first,rest,item,same,remaining)

def compress(+n: Nat, +m: Nat, +pivot: Index.At(1n+n), +values: Vec(Index.At(1n+n),m)) -> Compressed<n,m,pivot,values>:
  match m:
    case 0n:
      match values:
        case Unit{}:
          Clear{Unit{},{==}}
    case 1n+p:
      match values:
        case Cell{first,rest}:
          compress_head(n,p,pivot,first,rest,remove(n,pivot,first),compress(n,p,pivot,rest))

def get_inflate(+n: Nat, +m: Nat, +pivot: Index.At(1n+n), +values: Vec(Index.At(n),m), +index: Index.At(m)) ->
    {get(Index.At(1n+n),m,inflate(n,m,pivot,values),index) == skip(n,pivot,get(Index.At(n),m,values,index)) : Index.At(1n+n)}:
  match m:
    case 0n:
      Index.absurd({get(Index.At(1n+n),m,inflate(n,m,pivot,values),index) == skip(n,pivot,get(Index.At(n),m,values,index)) : Index.At(1n+n)},index)
    case 1n+p:
      match values:
        case Cell{first,rest}:
          match index:
            case Index.ZeroIndex{}:
              {==}
            case Index.NextIndex{i}:
              get_inflate(n,p,pivot,rest,i)

def reconstruct(+n: Nat, +m: Nat, +pivot: Index.At(1n+n), +small: Vec(Index.At(n),m), +large: Vec(Index.At(1n+n),m), +index: Index.At(m),
                  same: {inflate(n,m,pivot,small) == large : Vec(Index.At(1n+n),m)}) ->
    {skip(n,pivot,get(Index.At(n),m,small,index)) == get(Index.At(1n+n),m,large,index) : Index.At(1n+n)}:
  Equal.trans(Index.At(1n+n),skip(n,pivot,get(Index.At(n),m,small,index)),get(Index.At(1n+n),m,inflate(n,m,pivot,small),index),get(Index.At(1n+n),m,large,index),
    Equal.sym(Index.At(1n+n),get(Index.At(1n+n),m,inflate(n,m,pivot,small),index),skip(n,pivot,get(Index.At(n),m,small,index)),get_inflate(n,m,pivot,small,index)),
    Equal.cong(Vec(Index.At(1n+n),m),Index.At(1n+n),xs => get(Index.At(1n+n),m,xs,index),inflate(n,m,pivot,small),large,same))

def equal_originals(+n: Nat, +m: Nat, +pivot: Index.At(1n+n), +small: Vec(Index.At(n),m), +large: Vec(Index.At(1n+n),m), +i: Index.At(m), +j: Index.At(m),
                      +back: {inflate(n,m,pivot,small) == large : Vec(Index.At(1n+n),m)},
                      same: {get(Index.At(n),m,small,i) == get(Index.At(n),m,small,j) : Index.At(n)}) ->
    {get(Index.At(1n+n),m,large,i) == get(Index.At(1n+n),m,large,j) : Index.At(1n+n)}:
  Equal.trans(Index.At(1n+n),get(Index.At(1n+n),m,large,i),skip(n,pivot,get(Index.At(n),m,small,i)),get(Index.At(1n+n),m,large,j),
    Equal.sym(Index.At(1n+n),skip(n,pivot,get(Index.At(n),m,small,i)),get(Index.At(1n+n),m,large,i),reconstruct(n,m,pivot,small,large,i,back)),
    Equal.trans(Index.At(1n+n),skip(n,pivot,get(Index.At(n),m,small,i)),skip(n,pivot,get(Index.At(n),m,small,j)),get(Index.At(1n+n),m,large,j),
      Equal.cong(Index.At(n),Index.At(1n+n),skip(n,pivot),get(Index.At(n),m,small,i),get(Index.At(n),m,small,j),same),
      reconstruct(n,m,pivot,small,large,j,back)))

type Collision<-m: Nat, -n: Nat, -values: Vec(Index.At(n),m)> is Type:
  Collision{+left: Index.At(m), +right: Index.At(m),
    same: {get(Index.At(n),m,values,left) == get(Index.At(n),m,values,right) : Index.At(n)},
    apart: {left == right : Index.At(m)} -> Empty}

def collision_smaller(+p: Nat, +first: Index.At(1n+p), +rest: Vec(Index.At(1n+p),1n+p), +smaller: Vec(Index.At(p),1n+p),
                        +back: {inflate(p,1n+p,first,smaller) == rest : Vec(Index.At(1n+p),1n+p)}, result: Collision<1n+p,p,smaller>) ->
    Collision<2n+p,1n+p,Cell{first,rest}>:
  match result:
    case Collision{i,j,same,apart}:
      Collision{Index.next(1n+p,i),Index.next(1n+p,j),equal_originals(p,1n+p,first,smaller,rest,i,j,back,same),
        equal => apart(next_injective(1n+p,i,j,equal))}

def collision_compressed(+p: Nat, +first: Index.At(1n+p), +rest: Vec(Index.At(1n+p),1n+p), recurse: @+smaller: Vec(Index.At(p),1n+p) -> Collision<1n+p,p,smaller>, result: Compressed<p,1n+p,first,rest>) ->
    Collision<2n+p,1n+p,Cell{first,rest}>:
  match result:
    case Found{i,same}:
      Collision{Index.zero(1n+p),Index.next(1n+p,i),Equal.sym(Index.At(1n+p),get(Index.At(1n+p),1n+p,rest,i),first,same),
        equal => zero_next(1n+p,i,equal)}
    case Clear{smaller,back}:
      collision_smaller(p,first,rest,smaller,back,recurse(smaller))

# A table with n+1 positions and n possible values always repeats a value.
# [proof->req~predicate-multiplicity~1]
def collision(+n: Nat, +values: Vec(Index.At(n),1n+n)) -> Collision<1n+n,n,values>:
  match n:
    case 0n:
      match values:
        case Cell{first,rest}:
          Index.absurd(Collision<1n,0n,values>,first)
    case 1n+p:
      match values:
        case Cell{first,rest}:
          collision_compressed(p,first,rest,collision(p),compress(p,1n+p,first,rest))

def no_injection_at(+n: Nat, +values: Vec(Index.At(n),1n+n),
                      injective: @+i: Index.At(1n+n) -> @+j: Index.At(1n+n) ->
                        {get(Index.At(n),1n+n,values,i) == get(Index.At(n),1n+n,values,j) : Index.At(n)} -> {i == j : Index.At(1n+n)}, result: Collision<1n+n,n,values>) -> Empty:
  match result:
    case Collision{i,j,same,apart}:
      apart(injective(i,j,same))
# Only one application of injectivity is needed after the live collision is found.
# [proof->req~predicate-multiplicity~1]
def no_injection(+n: Nat, +values: Vec(Index.At(n),1n+n),
                   injective: @+i: Index.At(1n+n) -> @+j: Index.At(1n+n) ->
                     {get(Index.At(n),1n+n,values,i) == get(Index.At(n),1n+n,values,j) : Index.At(n)} -> {i == j : Index.At(1n+n)}) -> Empty:
  no_injection_at(n,values,injective,collision(n,values))


# Enumerate actual distinct natural numbers for the batch obstruction.
def succ_all(+n: Nat, values: Vec(Nat,n)) -> Vec(Nat,n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      match values:
        case Cell{first,rest}:
          Cell{1n+first,succ_all(p,rest)}

def naturals(+n: Nat) -> Vec(Nat,n):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      Cell{0n,succ_all(p,naturals(p))}

def get_succ_all(+n: Nat, +values: Vec(Nat,n), +i: Index.At(n)) ->
    {get(Nat,n,succ_all(n,values),i) == 1n+get(Nat,n,values,i) : Nat}:
  match n:
    case 0n:
      Index.absurd({get(Nat,n,succ_all(n,values),i) == 1n+get(Nat,n,values,i) : Nat},i)
    case 1n+p:
      match values:
        case Cell{first,rest}:
          match i:
            case Index.ZeroIndex{}:
              {==}
            case Index.NextIndex{j}:
              get_succ_all(p,rest,j)

def get_naturals(+n: Nat, +i: Index.At(n)) ->
    {get(Nat,n,naturals(n),i) == Index.value(n,i) : Nat}:
  match n:
    case 0n:
      Index.absurd({get(Nat,n,naturals(n),i) == Index.value(n,i) : Nat},i)
    case 1n+p:
      match i:
        case Index.ZeroIndex{}:
          {==}
        case Index.NextIndex{j}:
          Equal.trans(Nat,get(Nat,p,succ_all(p,naturals(p)),j),1n+get(Nat,p,naturals(p),j),1n+Index.value(p,j),
            get_succ_all(p,naturals(p),j),
            Equal.cong(Nat,Nat,k => 1n+k,get(Nat,p,naturals(p),j),Index.value(p,j),get_naturals(p,j)))

def predecessor(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def NatZeroOnly(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Empty

def nat_zero_succ(-n: Nat, same: {0n == 1n+n : Nat}) -> Empty:
  %same : NatZeroOnly(_)
  Unit{}

def nat_succ_injective(-x: Nat, -y: Nat, same: {1n+x == 1n+y : Nat}) -> {x == y : Nat}:
  Equal.cong(Nat,Nat,predecessor,1n+x,1n+y,same)

def index_value_injective(+n: Nat, +i: Index.At(n), +j: Index.At(n), same: {Index.value(n,i) == Index.value(n,j) : Nat}) -> {i == j : Index.At(n)}:
  match n:
    case 0n:
      Index.absurd({i == j : Index.At(n)},i)
    case 1n+p:
      match i:
        case Index.ZeroIndex{}:
          match j:
            case Index.ZeroIndex{}:
              {==}
            case Index.NextIndex{b}:
              Index.absurd({i == j : Index.At(1n+p)},nat_zero_succ(Index.value(p,b),same))
        case Index.NextIndex{a}:
          match j:
            case Index.ZeroIndex{}:
              Index.absurd({i == j : Index.At(1n+p)},nat_zero_succ(Index.value(p,a),Equal.sym(Nat,1n+Index.value(p,a),0n,same)))
            case Index.NextIndex{b}:
              Equal.cong(Index.At(p),Index.At(1n+p),Index.next(p),a,b,index_value_injective(p,a,b,nat_succ_injective(Index.value(p,a),Index.value(p,b),same)))

def naturals_injective(+n: Nat, +i: Index.At(n), +j: Index.At(n), same: {get(Nat,n,naturals(n),i) == get(Nat,n,naturals(n),j) : Nat}) -> {i == j : Index.At(n)}:
  index_value_injective(n,i,j,
    Equal.trans(Nat,Index.value(n,i),get(Nat,n,naturals(n),i),Index.value(n,j),
      Equal.sym(Nat,get(Nat,n,naturals(n),i),Index.value(n,i),get_naturals(n,i)),
      Equal.trans(Nat,get(Nat,n,naturals(n),i),get(Nat,n,naturals(n),j),Index.value(n,j),same,get_naturals(n,j))))
