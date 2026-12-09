import Base
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/coverage/Family.bend as Family
import ../encoding/Spans.bend as Spans

def first() -> Index.At(2n):
  Index.ZeroIndex{}

def second() -> Index.At(2n):
  Index.NextIndex{Index.ZeroIndex{}}

def member(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, i: Index.At(2n)) -> Vertex.Code<U>:
  match i:
    case Index.ZeroIndex{}: left
    case Index.NextIndex{j}: right

def Carriers(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, i: Index.At(2n)) -> Data:
  Vertex.Carrier(U,member(U,left,right,i))

def action(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center),
    g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center), +i: Index.At(2n), x: Carriers(U,left,right,i)) -> Vertex.Carrier(U,center):
  match i:
    case Index.ZeroIndex{}: f(x)
    case Index.NextIndex{j}: g(x)

def family(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center),
    -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center)) ->
    Family.Code<Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Carriers(U,left,right),Carriers(U,left,right)>:
  Family.Code{i => x => x,i => x => action(U,left,right,center,f,g,i,x),i => x => x}

# Each link and key remains the original source object of the encoded function span.
# [impl->req~predicate-interpretation~1]
def packet(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center),
    -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center)) -> Packet.FanIn<U,2n>:
  Packet.FanIn{center,member(U,left,right),Carriers(U,left,right),Carriers(U,left,right),family(U,left,right,center,f,g)}

def Preimages(-A: Data, -B: Data, -C: Data, -f: A -> C, -g: B -> C, -c: C) -> Type:
  Either<(&a: A -> {f(a) == c : C}),(&b: B -> {g(b) == c : C})>

def cover_at(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center),
    -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center), -c: Vertex.Carrier(U,center),
    found: Preimages(Vertex.Carrier(U,left),Vertex.Carrier(U,right),Vertex.Carrier(U,center),f,g,c)) ->
    (&i: Index.At(2n) -> (&h: Vertex.Box<Carriers(U,left,right,i)> ->
      {action(U,left,right,center,f,g,i,Vertex.unbox(Carriers(U,left,right,i),h)) == c : Vertex.Carrier(U,center)})):
  match found:
    case Inl{a}:
      match a:
        case (a,same): (first(),(Vertex.Box{a},same))
    case Inr{b}:
      match b:
        case (b,same): (second(),(Vertex.Box{b},same))

# [proof->req~predicate-cover~1]
def cover(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center),
    -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center),
    preimages: @+c: Vertex.Carrier(U,center) -> Preimages(Vertex.Carrier(U,left),Vertex.Carrier(U,right),Vertex.Carrier(U,center),f,g,c)) ->
    Dispatch.cover(U,2n,packet(U,left,right,center,f,g)):
  c => cover_at(U,left,right,center,f,g,c,preimages(c))

def one_same(+i: Index.At(1n), +j: Index.At(1n)) -> {i == j : Index.At(1n)}:
  match i j:
    case Index.ZeroIndex{} Index.ZeroIndex{}: {==}
    case Index.ZeroIndex{} Index.NextIndex{j}: Index.absurd({Index.ZeroIndex{} == Index.NextIndex{j} : Index.At(1n)},Index.empty(j))
    case Index.NextIndex{i} j: Index.absurd({Index.NextIndex{i} == j : Index.At(1n)},Index.empty(i))

def separate(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center),
    -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center),
    apart: @+a: Vertex.Carrier(U,left) -> @+b: Vertex.Carrier(U,right) ->
      {f(a) == g(b) : Vertex.Carrier(U,center)} -> Empty,
    +i: Index.At(2n), +j: Index.At(2n), +x: Vertex.Box<Carriers(U,left,right,i)>, +y: Vertex.Box<Carriers(U,left,right,j)>,
    same: {action(U,left,right,center,f,g,i,Vertex.unbox(Carriers(U,left,right,i),x)) ==
      action(U,left,right,center,f,g,j,Vertex.unbox(Carriers(U,left,right,j),y)) : Vertex.Carrier(U,center)}) -> {i == j : Index.At(2n)}:
  match i j:
    case Index.ZeroIndex{} Index.ZeroIndex{}: {==}
    case Index.ZeroIndex{} Index.NextIndex{j}:
      Logic.absurd({Index.ZeroIndex{} == Index.NextIndex{j} : Index.At(2n)},apart(Vertex.unbox(Vertex.Carrier(U,left),x),Vertex.unbox(Vertex.Carrier(U,right),y),same))
    case Index.NextIndex{i} Index.ZeroIndex{}:
      Logic.absurd({Index.NextIndex{i} == Index.ZeroIndex{} : Index.At(2n)},apart(Vertex.unbox(Vertex.Carrier(U,left),y),Vertex.unbox(Vertex.Carrier(U,right),x),Equal.sym(Vertex.Carrier(U,center),g(Vertex.unbox(Vertex.Carrier(U,right),x)),f(Vertex.unbox(Vertex.Carrier(U,left),y)),same)))
    case Index.NextIndex{i} Index.NextIndex{j}:
      Equal.cong(Index.At(1n),Index.At(2n),i => Index.NextIndex{i},i,j,one_same(i,j))

# [proof->req~predicate-disjointness~1]
def disjoint(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center),
    -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center),
    apart: @+a: Vertex.Carrier(U,left) -> @+b: Vertex.Carrier(U,right) ->
      {f(a) == g(b) : Vertex.Carrier(U,center)} -> Empty) ->
    Dispatch.disjoint(U,2n,packet(U,left,right,center,f,g)):
  i => j => x => y => same => separate(U,left,right,center,f,g,apart,i,j,x,y,same)

def code(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center), -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center)) ->
    Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>>:
  Packet.fan_in_code(U,2n,packet(U,left,right,center,f,g))

def arrow(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center), -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center), i: Index.At(2n)) -> Arrow.Code<U>:
  Arrow.Code{member(U,left,right,i),center,Carriers(U,left,right,i),Carriers(U,left,right,i),
    Family.member(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Carriers(U,left,right),Carriers(U,left,right),family(U,left,right,center,f,g),i),
    Family.key(Index.At(2n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(2n),member(U,left,right)),Carriers(U,left,right),Carriers(U,left,right),family(U,left,right,center,f,g),i)}

def source_exact(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center), -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center), +i: Index.At(2n)) ->
    {Arrow.source(U,arrow(U,left,right,center,f,g,i)) == Packet.fan_vertex(U,Index.At(2n),center,member(U,left,right),Arity.fan_in_source(2n,i)) : Vertex.Code<U>}:
  {==}

def target_exact(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center), -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center), +i: Index.At(2n)) ->
    {Arrow.target(U,arrow(U,left,right,center,f,g,i)) == Packet.fan_vertex(U,Index.At(2n),center,member(U,left,right),Arity.fan_in_target(2n,i)) : Vertex.Code<U>}:
  {==}

# [proof->req~predicate-interpretation~1]
def admitted(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center), -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center),
    vertices: @+v: Arity.Fan<Index.At(2n)> -> Vertex.Valid(U,Packet.fan_vertex(U,Index.At(2n),center,member(U,left,right),v)),
    arrows: @+i: Index.At(2n) -> Arrow.Valid(U,arrow(U,left,right,center,f,g,i))) ->
    Ambient.Valid(U,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_in(2n),code(U,left,right,center,f,g)):
  ((v => (Packet.fan_vertex(U,Index.At(2n),center,member(U,left,right),v),{==}),
    i => (arrow(U,left,right,center,f,g,i),({==},(source_exact(U,left,right,center,f,g,i),target_exact(U,left,right,center,f,g,i))))),
   (v => (Packet.fan_vertex(U,Index.At(2n),center,member(U,left,right),v),({==},vertices(v))),
    i => (arrow(U,left,right,center,f,g,i),({==},arrows(i)))))

def packet_codes(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    f: Fn.Code<Vertex.Carrier(U,left),Vertex.Carrier(U,center)>, g: Fn.Code<Vertex.Carrier(U,right),Vertex.Carrier(U,center)>) -> Packet.FanIn<U,2n>:
  match f g:
    case Fn.Code{f} Fn.Code{g}: packet(U,left,right,center,f,g)

def PreimagesCodes(-A: Data, -B: Data, -C: Data, f: Fn.Code<A,C>, g: Fn.Code<B,C>, -c: C) -> Type:
  match f g:
    case Fn.Code{f} Fn.Code{g}: Preimages(A,B,C,f,g,c)

def arrow_codes(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    f: Fn.Code<Vertex.Carrier(U,left),Vertex.Carrier(U,center)>, g: Fn.Code<Vertex.Carrier(U,right),Vertex.Carrier(U,center)>, i: Index.At(2n)) -> Arrow.Code<U>:
  match f g:
    case Fn.Code{f} Fn.Code{g}: arrow(U,left,right,center,f,g,i)

def admitted_codes(-U: Data, +left: Vertex.Code<U>, +right: Vertex.Code<U>, +center: Vertex.Code<U>,
    +f: Fn.Code<Vertex.Carrier(U,left),Vertex.Carrier(U,center)>, +g: Fn.Code<Vertex.Carrier(U,right),Vertex.Carrier(U,center)>,
    vertices: @+v: Arity.Fan<Index.At(2n)> -> Vertex.Valid(U,Packet.fan_vertex(U,Index.At(2n),center,member(U,left,right),v)),
    arrows: @+i: Index.At(2n) -> Arrow.Valid(U,arrow_codes(U,left,right,center,f,g,i))) ->
    Ambient.Valid(U,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_in(2n),Packet.fan_in_code(U,2n,packet_codes(U,left,right,center,f,g))):
  match f g:
    case Fn.Code{f} Fn.Code{g}: admitted(U,left,right,center,f,g,vertices,arrows)
