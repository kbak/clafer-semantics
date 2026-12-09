import Base
import ../encoding/Arguments.bend as Arguments
import ../disciplines/DescriptorIndex.bend as Index
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/family/Occurrence.bend as Occurrence
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/semantic/Function.bend as Fn

# Figure 21c args retains the original dependent occurrence through the ambient
# arrow wrappers. Neither boxes nor ownership evidence create extra identities.
def source(-F: Data, -I: @f: F -> Data, h: Vertex.Box<Dependent.Head<F,I>>) -> Vertex.Box<F>:
  Arguments.source(F,I,Vertex.unbox(Dependent.Head<F,I>,h))

def target(-F: Data, -E: Data, -I: @f: F -> Data, eval: @f: F -> I(f) -> E,
    h: Vertex.Box<Dependent.Head<F,I>>) -> Vertex.Box<E>:
  Arguments.target(F,E,I,eval,Vertex.unbox(Dependent.Head<F,I>,h))

def span(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E) ->
    Raw.Code<Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>>:
  Raw.Code{Fn.Code{source(F,I)},Fn.Code{target(F,E,I,eval)}}

def Fiber(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, -f: Vertex.Box<F>) -> Data:
  Family.Fiber<Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,span(F,E,I,eval),f>

def Indices(-F: Data, -I: @f: F -> Data, -f: Vertex.Box<F>) -> Data:
  Vertex.Box<I(Vertex.unbox(F,f))>

def Output(-F: Data, -I: @f: F -> Data) -> Data:
  Dependent.Head<Vertex.Box<F>,f => Indices(F,I,f)>

# [impl->req~formalcd-metamodel-realization~1]
def pack(-F: Data, -I: @f: F -> Data, h: Dependent.Head<F,I>) -> Output(F,I):
  match h:
    case Dependent.Head{f,i}: Dependent.Head{Vertex.Box{f},Vertex.Box{i}}

def unpack(-F: Data, -I: @f: F -> Data, h: Output(F,I)) -> Dependent.Head<F,I>:
  match h:
    case Dependent.Head{f,i}:
      match f:
        case Vertex.Box{x}:
          match i:
            case Vertex.Box{e}: Dependent.Head{x,e}

# [proof->req~span-representation~1]
def unpack_pack(-F: Data, -I: @f: F -> Data, +h: Dependent.Head<F,I>) ->
    {unpack(F,I,pack(F,I,h)) == h : Dependent.Head<F,I>}:
  match h:
    case Dependent.Head{f,i}: {==}

# [proof->req~span-representation~1]
def pack_unpack(-F: Data, -I: @f: F -> Data, +h: Output(F,I)) ->
    {pack(F,I,unpack(F,I,h)) == h : Output(F,I)}:
  match h:
    case Dependent.Head{f,i}:
      match f:
        case Vertex.Box{x}:
          match i:
            case Vertex.Box{e}: {==}

def pack_box(-F: Data, -I: @f: F -> Data, h: Vertex.Box<Dependent.Head<F,I>>) -> Output(F,I):
  pack(F,I,Vertex.unbox(Dependent.Head<F,I>,h))

def unpack_box(-F: Data, -I: @f: F -> Data, h: Output(F,I)) -> Vertex.Box<Dependent.Head<F,I>>:
  Vertex.Box{unpack(F,I,h)}

# [proof->req~span-representation~1]
def unpack_pack_box(-F: Data, -I: @f: F -> Data, +h: Vertex.Box<Dependent.Head<F,I>>) ->
    {unpack_box(F,I,pack_box(F,I,h)) == h : Vertex.Box<Dependent.Head<F,I>>}:
  Vertex.box_equal(Dependent.Head<F,I>,unpack_box(F,I,pack_box(F,I,h)),h,
    unpack_pack(F,I,Vertex.unbox(Dependent.Head<F,I>,h)))

# [proof->req~span-representation~1]
def pack_unpack_box(-F: Data, -I: @f: F -> Data, +h: Output(F,I)) ->
    {pack_box(F,I,unpack_box(F,I,h)) == h : Output(F,I)}:
  pack_unpack(F,I,h)

def index_at(-F: Data, -I: @f: F -> Data, -f: Vertex.Box<F>, +h: Vertex.Box<Dependent.Head<F,I>>,
    owned: {Arguments.source(F,I,Vertex.unbox(Dependent.Head<F,I>,h)) == f : Vertex.Box<F>}) -> Indices(F,I,f):
  Vertex.Box{Occurrence.index_at(F,I,Vertex.unbox(F,f),Vertex.unbox(Dependent.Head<F,I>,h),
    Equal.cong(Vertex.Box<F>,F,Vertex.unbox(F),Vertex.Box{Dependent.source(F,I,Vertex.unbox(Dependent.Head<F,I>,h))},f,owned))}

# [impl->req~formalcd-metamodel-realization~1]
def index(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, -f: Vertex.Box<F>, fiber: Fiber(F,E,I,eval,f)) -> Indices(F,I,f):
  match fiber:
    case Family.Fiber{h,owned}: index_at(F,I,f,h,owned)

def head(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, -f: Vertex.Box<F>, fiber: Fiber(F,E,I,eval,f)) -> Vertex.Box<Dependent.Head<F,I>>:
  Family.index(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,span(F,E,I,eval),f,fiber)

def key(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, +f: Vertex.Box<F>, fiber: Fiber(F,E,I,eval,f)) -> Output(F,I):
  Dependent.Head{f,index(F,E,I,eval,f,fiber)}

# [proof->req~span-representation~1]
def occurrence_at(-F: Data, -I: @f: F -> Data, +f: Vertex.Box<F>, +h: Vertex.Box<Dependent.Head<F,I>>,
    +owned: {Arguments.source(F,I,Vertex.unbox(Dependent.Head<F,I>,h)) == f : Vertex.Box<F>}) ->
    {h == unpack_box(F,I,Dependent.Head{f,index_at(F,I,f,h,owned)}) : Vertex.Box<Dependent.Head<F,I>>}:
  match f:
    case Vertex.Box{x}:
      Vertex.box_equal(Dependent.Head<F,I>,h,unpack_box(F,I,Dependent.Head{f,index_at(F,I,f,h,owned)}),
        Occurrence.occurrence_at(F,I,Vertex.unbox(F,f),Vertex.unbox(Dependent.Head<F,I>,h),
          Equal.cong(Vertex.Box<F>,F,Vertex.unbox(F),Vertex.Box{Dependent.source(F,I,Vertex.unbox(Dependent.Head<F,I>,h))},f,owned)))

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~span-representation~1]
def occurrence(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, +f: Vertex.Box<F>, +fiber: Fiber(F,E,I,eval,f)) ->
    {head(F,E,I,eval,f,fiber) == unpack_box(F,I,key(F,E,I,eval,f,fiber)) : Vertex.Box<Dependent.Head<F,I>>}:
  match fiber:
    case Family.Fiber{h,owned}: occurrence_at(F,I,f,h,owned)

# The named functions make kernel annotations explicit; the span is still the
# actual encoded args span, not a replacement representation.
# [proof->req~formalcd-metamodel-realization~1]
def span_exact(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E) ->
    {span(F,E,I,eval) == Arrow.wrap_span(Vertex.Box<F>,Vertex.Box<E>,Dependent.Head<F,I>,Arguments.span(F,E,I,eval)) : Raw.Code<Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>>}:
  {==}

# [proof->req~span-representation~1]
def forward_occurrence(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +fiber: Fiber(F,E,I,eval,f)) ->
    {pack_box(F,I,head(F,E,I,eval,f,fiber)) == key(F,E,I,eval,f,fiber) : Output(F,I)}:
  Equal.trans(Output(F,I),pack_box(F,I,head(F,E,I,eval,f,fiber)),pack_box(F,I,unpack_box(F,I,key(F,E,I,eval,f,fiber))),key(F,E,I,eval,f,fiber),
    Equal.cong(Vertex.Box<Dependent.Head<F,I>>,Output(F,I),pack_box(F,I),head(F,E,I,eval,f,fiber),unpack_box(F,I,key(F,E,I,eval,f,fiber)),occurrence(F,E,I,eval,f,fiber)),
    pack_unpack_box(F,I,key(F,E,I,eval,f,fiber)))

# [proof->req~span-representation~1]
def coherent(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +l: Fiber(F,E,I,eval,f), +m: Fiber(F,E,I,eval,f),
    same: {head(F,E,I,eval,f,l) == head(F,E,I,eval,f,m) : Vertex.Box<Dependent.Head<F,I>>}) ->
    {key(F,E,I,eval,f,l) == key(F,E,I,eval,f,m) : Output(F,I)}:
  Equal.trans(Output(F,I),key(F,E,I,eval,f,l),pack_box(F,I,head(F,E,I,eval,f,l)),key(F,E,I,eval,f,m),
    Equal.sym(Output(F,I),pack_box(F,I,head(F,E,I,eval,f,l)),key(F,E,I,eval,f,l),forward_occurrence(F,E,I,eval,f,l)),
    Equal.trans(Output(F,I),pack_box(F,I,head(F,E,I,eval,f,l)),pack_box(F,I,head(F,E,I,eval,f,m)),key(F,E,I,eval,f,m),
      Equal.cong(Vertex.Box<Dependent.Head<F,I>>,Output(F,I),pack_box(F,I),head(F,E,I,eval,f,l),head(F,E,I,eval,f,m),same),
      forward_occurrence(F,E,I,eval,f,m)))

# [proof->req~span-representation~1]
def injective(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +l: Fiber(F,E,I,eval,f), +m: Fiber(F,E,I,eval,f),
    same: {key(F,E,I,eval,f,l) == key(F,E,I,eval,f,m) : Output(F,I)}) ->
    {head(F,E,I,eval,f,l) == head(F,E,I,eval,f,m) : Vertex.Box<Dependent.Head<F,I>>}:
  Equal.trans(Vertex.Box<Dependent.Head<F,I>>,head(F,E,I,eval,f,l),unpack_box(F,I,key(F,E,I,eval,f,l)),head(F,E,I,eval,f,m),occurrence(F,E,I,eval,f,l),
    Equal.trans(Vertex.Box<Dependent.Head<F,I>>,unpack_box(F,I,key(F,E,I,eval,f,l)),unpack_box(F,I,key(F,E,I,eval,f,m)),head(F,E,I,eval,f,m),
      Equal.cong(Output(F,I),Vertex.Box<Dependent.Head<F,I>>,unpack_box(F,I),key(F,E,I,eval,f,l),key(F,E,I,eval,f,m),same),
      Equal.sym(Vertex.Box<Dependent.Head<F,I>>,head(F,E,I,eval,f,m),unpack_box(F,I,key(F,E,I,eval,f,m)),occurrence(F,E,I,eval,f,m))))

# Every original arity arrow supplies its own actual argument occurrence.
# [impl->req~formalcd-metamodel-realization~1]
def backward(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +i: Indices(F,I,f)) -> Fiber(F,E,I,eval,f):
  match f:
    case Vertex.Box{x}:
      match i:
        case Vertex.Box{e}: Family.Fiber{Vertex.Box{Dependent.Head{x,e}},{==}}

# [proof->req~span-family-correspondence~1]
def backward_index(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +i: Indices(F,I,f)) ->
    {index(F,E,I,eval,f,backward(F,E,I,eval,f,i)) == i : Indices(F,I,f)}:
  match f:
    case Vertex.Box{x}:
      match i:
        case Vertex.Box{e}: {==}

# [proof->req~span-family-correspondence~1]
def backward_head(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +i: Indices(F,I,f)) ->
    {head(F,E,I,eval,f,backward(F,E,I,eval,f,i)) == unpack_box(F,I,Dependent.Head{f,i}) : Vertex.Box<Dependent.Head<F,I>>}:
  match f:
    case Vertex.Box{x}:
      match i:
        case Vertex.Box{e}: {==}

# [proof->req~span-family-correspondence~1]
def roundtrip(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +fiber: Fiber(F,E,I,eval,f)) ->
    {head(F,E,I,eval,f,backward(F,E,I,eval,f,index(F,E,I,eval,f,fiber))) == head(F,E,I,eval,f,fiber) : Vertex.Box<Dependent.Head<F,I>>}:
  Equal.trans(Vertex.Box<Dependent.Head<F,I>>,head(F,E,I,eval,f,backward(F,E,I,eval,f,index(F,E,I,eval,f,fiber))),unpack_box(F,I,key(F,E,I,eval,f,fiber)),head(F,E,I,eval,f,fiber),
    backward_head(F,E,I,eval,f,index(F,E,I,eval,f,fiber)),
    Equal.sym(Vertex.Box<Dependent.Head<F,I>>,head(F,E,I,eval,f,fiber),unpack_box(F,I,key(F,E,I,eval,f,fiber)),occurrence(F,E,I,eval,f,fiber)))

def unpack_evaluation(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +i: Indices(F,I,f)) ->
    {Dependent.apply(F,E,I,eval,unpack(F,I,Dependent.Head{f,i})) == eval(Vertex.unbox(F,f),Vertex.unbox(I(Vertex.unbox(F,f)),i)) : E}:
  match f:
    case Vertex.Box{x}:
      match i:
        case Vertex.Box{e}: {==}

# No target-set reduction is used: evaluation follows the same original link.
# [proof->req~formalcd-metamodel-realization~1]
def target_action(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +fiber: Fiber(F,E,I,eval,f)) ->
    {eval(Vertex.unbox(F,f),Vertex.unbox(I(Vertex.unbox(F,f)),index(F,E,I,eval,f,fiber))) ==
      Dependent.apply(F,E,I,eval,Vertex.unbox(Dependent.Head<F,I>,head(F,E,I,eval,f,fiber))) : E}:
  Equal.trans(E,eval(Vertex.unbox(F,f),Vertex.unbox(I(Vertex.unbox(F,f)),index(F,E,I,eval,f,fiber))),Dependent.apply(F,E,I,eval,unpack(F,I,key(F,E,I,eval,f,fiber))),Dependent.apply(F,E,I,eval,Vertex.unbox(Dependent.Head<F,I>,head(F,E,I,eval,f,fiber))),
    Equal.sym(E,Dependent.apply(F,E,I,eval,unpack(F,I,key(F,E,I,eval,f,fiber))),eval(Vertex.unbox(F,f),Vertex.unbox(I(Vertex.unbox(F,f)),index(F,E,I,eval,f,fiber))),unpack_evaluation(F,E,I,eval,f,index(F,E,I,eval,f,fiber))),
    Equal.cong(Dependent.Head<F,I>,E,Dependent.apply(F,E,I,eval),unpack(F,I,key(F,E,I,eval,f,fiber)),Vertex.unbox(Dependent.Head<F,I>,head(F,E,I,eval,f,fiber)),
      Equal.cong(Vertex.Box<Dependent.Head<F,I>>,Dependent.Head<F,I>,Vertex.unbox(Dependent.Head<F,I>),unpack_box(F,I,key(F,E,I,eval,f,fiber)),head(F,E,I,eval,f,fiber),
        Equal.sym(Vertex.Box<Dependent.Head<F,I>>,head(F,E,I,eval,f,fiber),unpack_box(F,I,key(F,E,I,eval,f,fiber)),occurrence(F,E,I,eval,f,fiber)))))

def packed(-F: Data, -I: @f: F -> Data, +f: Vertex.Box<F>, i: Indices(F,I,f)) -> Output(F,I):
  Dependent.Head{f,i}

def some_map(-X: Data, -Y: Data, -map: X -> Y, -x: X, -y: X,
    at: {Some{x} == Some{y} : Maybe<&2,X>}) -> {map(x) == map(y) : Y}:
  Equal.cong(X,Y,map,x,y,Index.some_injective(X,x,y,at))

# Optional index certificates determine the same fixed packed occurrence key.
# Keeping the dependent family explicit avoids rebuilding it inside equality.
# [proof->req~formalcd-metamodel-realization~1]
def index_key(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +l: Fiber(F,E,I,eval,f), +e: Indices(F,I,f),
    at: {Some{index(F,E,I,eval,f,l)} == Some{e} : Maybe<&2,Indices(F,I,f)>}) ->
    {key(F,E,I,eval,f,l) == packed(F,I,f,e) : Output(F,I)}:
  match f:
    case Vertex.Box{x}:
      match e:
        case Vertex.Box{j}:
          some_map(Indices(F,I,f),Output(F,I),packed(F,I,f),index(F,E,I,eval,f,l),e,at)

# [proof->req~span-family-correspondence~1]
def backward_at(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +i: Indices(F,I,f)) ->
    {Some{index(F,E,I,eval,f,backward(F,E,I,eval,f,i))} == Some{i} : Maybe<&2,Indices(F,I,f)>}:
  match f:
    case Vertex.Box{x}:
      match i:
        case Vertex.Box{e}: {==}

# [proof->req~span-representation~1]
def indexed_injective(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +l: Fiber(F,E,I,eval,f), +m: Fiber(F,E,I,eval,f), +e: Indices(F,I,f), +e2: Indices(F,I,f),
    first: {Some{index(F,E,I,eval,f,l)} == Some{e} : Maybe<&2,Indices(F,I,f)>},
    second: {Some{index(F,E,I,eval,f,m)} == Some{e2} : Maybe<&2,Indices(F,I,f)>},
    same: {packed(F,I,f,e) == packed(F,I,f,e2) : Output(F,I)}) ->
    {head(F,E,I,eval,f,l) == head(F,E,I,eval,f,m) : Vertex.Box<Dependent.Head<F,I>>}:
  match f:
    case Vertex.Box{x}:
      match e e2:
        case Vertex.Box{i} Vertex.Box{j}:
          injective(F,E,I,eval,f,l,m,
            Equal.trans(Output(F,I),key(F,E,I,eval,f,l),packed(F,I,f,e),key(F,E,I,eval,f,m),index_key(F,E,I,eval,f,l,e,first),
              Equal.trans(Output(F,I),packed(F,I,f,e),packed(F,I,f,e2),key(F,E,I,eval,f,m),same,
                Equal.sym(Output(F,I),key(F,E,I,eval,f,m),packed(F,I,f,e2),index_key(F,E,I,eval,f,m,e2,second)))))

# [proof->req~span-representation~1]
def indexed_coherent(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +l: Fiber(F,E,I,eval,f), +m: Fiber(F,E,I,eval,f), +e: Indices(F,I,f), +e2: Indices(F,I,f),
    first: {Some{index(F,E,I,eval,f,l)} == Some{e} : Maybe<&2,Indices(F,I,f)>},
    second: {Some{index(F,E,I,eval,f,m)} == Some{e2} : Maybe<&2,Indices(F,I,f)>},
    same: {head(F,E,I,eval,f,l) == head(F,E,I,eval,f,m) : Vertex.Box<Dependent.Head<F,I>>}) ->
    {packed(F,I,f,e) == packed(F,I,f,e2) : Output(F,I)}:
  match f:
    case Vertex.Box{x}:
      match e e2:
        case Vertex.Box{i} Vertex.Box{j}:
          Equal.trans(Output(F,I),packed(F,I,f,e),key(F,E,I,eval,f,l),packed(F,I,f,e2),
            Equal.sym(Output(F,I),key(F,E,I,eval,f,l),packed(F,I,f,e),index_key(F,E,I,eval,f,l,e,first)),
            Equal.trans(Output(F,I),key(F,E,I,eval,f,l),key(F,E,I,eval,f,m),packed(F,I,f,e2),
              coherent(F,E,I,eval,f,l,m,same),index_key(F,E,I,eval,f,m,e2,second)))
# The selected original occurrence and its successful optional index are one
# live packet, so callers need not reconstruct a dependent witness type.
# [proof->req~formalcd-metamodel-realization~1]
def backward_pair(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>, +i: Indices(F,I,f)) ->
    &l: Fiber(F,E,I,eval,f) -> {Some{index(F,E,I,eval,f,l)} == Some{i} : Maybe<&2,Indices(F,I,f)>}:
  match f:
    case Vertex.Box{x}:
      match i:
        case Vertex.Box{e}: (backward(F,E,I,eval,f,i),backward_at(F,E,I,eval,f,i))

# [proof->req~formalcd-metamodel-realization~1]
def backward_all(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    +f: Vertex.Box<F>) ->
    @+i: Vertex.Box<I(Vertex.unbox(F,f))> -> (&l: Fiber(F,E,I,eval,f) -> {Some{index(F,E,I,eval,f,l)} == Some{i} : Maybe<&2,Vertex.Box<I(Vertex.unbox(F,f))>>}):
  match f:
    case Vertex.Box{x}: i => backward_pair(F,E,I,eval,f,i)
