import Base
import ../../DPGraph/semantic/Graph.bend as Graph
import ../reification/Basic.bend as Basic
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex

# A function span changes its endpoint carrier view without changing its value.
def boxed(-A: Data, -B: Data, code: Fn.Code<A,B>) -> Fn.Code<Vertex.Box<A>,Vertex.Box<B>>:
  match code:
    case Fn.Code{f}: Fn.Code{x => Vertex.Box{f(Vertex.unbox(A,x))}}

def boxed_at(-A: Data, -B: Data, +code: Fn.Code<A,B>, -x: Vertex.Box<A>,
    result: Fn.RealizationAt(A,B,code,Vertex.unbox(A,x))) -> Fn.RealizationAt(Vertex.Box<A>,Vertex.Box<B>,boxed(A,B,code),x):
  match code:
    case Fn.Code{f}:
      match result:
        case (b,same): (Vertex.Box{b},Equal.cong(B,Vertex.Box<B>,b => Vertex.Box{b},b,f(Vertex.unbox(A,x)),same))

# [proof->req~formalcd-metamodel-realization~1]
def boxed_live(-A: Data, -B: Data, +code: Fn.Code<A,B>, live: Fn.Realizes(A,B,code)) -> Fn.Realizes(Vertex.Box<A>,Vertex.Box<B>,boxed(A,B,code)):
  x => boxed_at(A,B,code,x,live(Vertex.unbox(A,x)))

def name(-V: Data, -E: Data, classes: V -> Name.Name, maps: E -> Name.Name, x: Basic.Classifier<V,E>) -> Name.Name:
  match x:
    case Basic.Class{v}: classes(v)
    case Basic.Map{e}: maps(e)

# [impl->req~formalcd-metamodel-realization~1]
def names(-V: Data, -E: Data, -Id: Data, metadata: Metadata.Code<V,E,Id>) -> Fn.Code<Basic.Classifier<V,E>,Name.Name>:
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},p,mode}: Fn.Code{name(V,E,cn,mn)}

def name_at(-V: Data, -E: Data, -Id: Data, +metadata: Metadata.Code<V,E,Id>,
    live: Metadata.Live(V,E,Id,metadata), +x: Basic.Classifier<V,E>) -> Fn.RealizationAt(Basic.Classifier<V,E>,Name.Name,names(V,E,Id,metadata),x):
  match metadata:
    case Metadata.Code{Fn.Code{cn},Fn.Code{mn},p,mode}:
      match live:
        case ((classes,maps),(annotations,modes)):
          match x:
            case Basic.Class{v}: classes(v)
            case Basic.Map{e}: maps(e)

# [proof->req~formalcd-metamodel-realization~1]
def names_live(-V: Data, -E: Data, -Id: Data, +metadata: Metadata.Code<V,E,Id>,
    live: Metadata.Live(V,E,Id,metadata)) -> Fn.Realizes(Basic.Classifier<V,E>,Name.Name,names(V,E,Id,metadata)):
  x => name_at(V,E,Id,metadata,live,x)

# The predicate action reads the actual decoded full formula.
# [impl->req~formalcd-metamodel-realization~1]
def predicate(-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    -decode: F -> Formula.Code<S,A,R,V,E>) -> Fn.Code<F,S>:
  Fn.Code{f => Formula.symbol(S,A,R,V,E,decode(f))}

def predicate_at(-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    -decode: F -> Formula.Code<S,A,R,V,E>, -f: F,
    result: &c: Formula.Code<S,A,R,V,E> -> {c == decode(f) : Formula.Code<S,A,R,V,E>}) ->
    Fn.RealizationAt(F,S,predicate(F,S,A,R,V,E,decode),f):
  match result:
    case (c,same): (Formula.symbol(S,A,R,V,E,c),Equal.cong(Formula.Code<S,A,R,V,E>,S,Formula.symbol(S,A,R,V,E),c,decode(f),same))

# [proof->req~formalcd-metamodel-realization~1]
def predicate_live(-F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    -decode: F -> Formula.Code<S,A,R,V,E>,
    live: @+f: F -> (&c: Formula.Code<S,A,R,V,E> -> {c == decode(f) : Formula.Code<S,A,R,V,E>})) ->
    Fn.Realizes(F,S,predicate(F,S,A,R,V,E,decode)):
  f => predicate_at(F,S,A,R,V,E,decode,f,live(f))

# Source graph endpoints retain the original total-arrow identities.
def source(-V: Data, -E: Data, shape: Graph.Shape<V,E>) -> Fn.Code<E,V>:
  match shape:
    case Graph.Shape{s,t}: s

def target(-V: Data, -E: Data, shape: Graph.Shape<V,E>) -> Fn.Code<E,V>:
  match shape:
    case Graph.Shape{s,t}: t
