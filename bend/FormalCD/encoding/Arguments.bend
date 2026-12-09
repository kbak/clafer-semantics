import Base
import ./Spans.bend as Spans
import ../reification/Basic.bend as Basic
import ../reification/Tags.bend as Tags
import ../realization/Arguments.bend as Original
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Span.bend as Span
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow

# Every occurrence of the original arity-arrow family supplies a separate link.
def source(-F: Data, -I: @f: F -> Data, h: Dependent.Head<F,I>) -> Vertex.Box<F>:
  Vertex.Box{Dependent.source(F,I,h)}

def target(-F: Data, -E: Data, -I: @f: F -> Data, eval: @f: F -> I(f) -> E,
    h: Dependent.Head<F,I>) -> Vertex.Box<E>:
  Vertex.Box{Dependent.apply(F,E,I,eval,h)}

def span(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E) ->
    Span.Code<Vertex.Box<F>,Vertex.Box<E>,Dependent.Head<F,I>>:
  Span.Code{Fn.Code{source(F,I)},Fn.Code{target(F,E,I,eval)}}

def source_at(-F: Data, -I: @f: F -> Data, +h: Dependent.Head<F,I>) ->
    Fn.RealizationAt(Dependent.Head<F,I>,Vertex.Box<F>,Fn.Code{source(F,I)},h):
  (source(F,I,h),{==})

def target_finish(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E, -f: F, -i: I(f),
    result: &e: E -> {e == eval(f,i) : E}) ->
    &e: Vertex.Box<E> -> {e == target(F,E,I,eval,Dependent.Head{f,i}) : Vertex.Box<E>}:
  match result:
    case (e,same): (Vertex.Box{e},Equal.cong(E,Vertex.Box<E>,e => Vertex.Box{e},e,eval(f,i),same))

def target_at(-F: Data, -E: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    live: Dependent.Realizes(F,E,I,Dependent.Code{eval}), +h: Dependent.Head<F,I>) ->
    Fn.RealizationAt(Dependent.Head<F,I>,Vertex.Box<E>,Fn.Code{target(F,E,I,eval)},h):
  match h:
    case Dependent.Head{f,i}: target_finish(F,E,I,eval,f,i,live(f,i))

# [impl->req~formalcd-metamodel-realization~1]
def arrow(-V: Data, -E: Data, -F: Data, -S: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E) -> Arrow.Code<Tags.Object<V,E,F,S>>:
  Spans.original(Tags.Object<V,E,F,S>,Basic.formulas(V,E,F,S),Basic.maps(V,E,F,S),Dependent.Head<F,I>,span(F,E,I,eval))

# [proof->req~span-representation~1]
def valid(-V: Data, -E: Data, -F: Data, -S: Data, -I: @f: F -> Data, -eval: @f: F -> I(f) -> E,
    live: Dependent.Realizes(F,E,I,Dependent.Code{eval})) -> Arrow.Valid(Tags.Object<V,E,F,S>,arrow(V,E,F,S,I,eval)):
  Spans.original_valid(Tags.Object<V,E,F,S>,Basic.formulas(V,E,F,S),Basic.maps(V,E,F,S),Dependent.Head<F,I>,span(F,E,I,eval),
    Basic.formulas_valid(V,E,F,S),Basic.maps_valid(V,E,F,S),
    (h => source_at(F,I,h),h => target_at(F,E,I,eval,live,h)))

# Admission uses the actual full-binding argument action from the exact bank.
# [proof->req~formalcd-metamodel-realization~1]
def exact_valid(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    exact: Original.Exact<F,S,A,R,V,E,decode,evaluate>) ->
    Arrow.Valid(Tags.Object<V,E,F,S>,arrow(V,E,F,S,f => R(Formula.symbol(S,A,R,V,E,decode(f))),evaluate)):
  match exact:
    case Original.Exact{live,target}: valid(V,E,F,S,f => R(Formula.symbol(S,A,R,V,E,decode(f))),evaluate,live)

# [proof->req~formalcd-metamodel-realization~1]
def binding_target(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E,
    exact: Original.Exact<F,S,A,R,V,E,decode,evaluate>, +f: F, +i: R(Formula.symbol(S,A,R,V,E,decode(f)))) ->
    Fn.At(R(Formula.symbol(S,A,R,V,E,decode(f))),E,
      Graph.edge_code(A(Formula.symbol(S,A,R,V,E,decode(f))),R(Formula.symbol(S,A,R,V,E,decode(f))),V,E,Formula.binding(S,A,R,V,E,decode(f))),
      i,Vertex.unbox(E,target(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,Dependent.Head{f,i}))):
  Original.target_exact(F,S,A,R,V,E,decode,evaluate,exact,f,i)
