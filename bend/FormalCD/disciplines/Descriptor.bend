import Base
import ./DescriptorIndex.bend as Index
import ../../DPGraph/predicates/Unary.bend as Unary
import ./ArityPacket.bend as Packet
import ./ArityContext.bend as Context
import ../metamodel/Shape.bend as Shape
import ../vocabulary/Formula.bend as Formula
import ../binding/Admission.bend as Admission
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/support/Core.bend as Key
import ../../DPGraph/semantic/Fixture.bend as Logic

# Data may be absent, malformed or duplicated. Index functions inspect semantic
# link keys, so different support copies never become different occurrences.
# [impl->req~formalcd-formula-identity~1]
type Code<-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -p: Packet.Code<U>> is Data:
  Code{+candidate: Fn.Code<Packet.Formulas(U,p),Maybe<&2,Formula.Code<S,A,R,V,E>>>, -index: @f: Packet.Formulas(U,p) -> @c: Formula.Code<S,A,R,V,E> -> Packet.args_Identity(U,p) -> Maybe<&2,R(Formula.symbol(S,A,R,V,E,c))>}

def candidates(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, d: Code<U,S,A,R,V,E,p>) -> Fn.Code<Packet.Formulas(U,p),Maybe<&2,Formula.Code<S,A,R,V,E>>>:
  match d:
    case Code{candidate,index}: candidate

def SomeAt(-X: Data, -Y: Data, code: Fn.Code<X,Maybe<&2,Y>>, -x: X, -y: Y) -> Data:
  match code:
    case Fn.Code{run}: {run(x) == Some{y} : Maybe<&2,Y>}

def Selected(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), -c: Formula.Code<S,A,R,V,E>) -> Data:
  SomeAt(Packet.Formulas(U,p),Formula.Code<S,A,R,V,E>,candidates(U,S,A,R,V,E,p,d),f,c)

def index_code(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), -c: Formula.Code<S,A,R,V,E>) -> Fn.Code<Packet.args_Identity(U,p),Maybe<&2,R(Formula.symbol(S,A,R,V,E,c))>>:
  match d:
    case Code{candidate,index}: Fn.Code{index(f,c)}

def IndexAt(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), +c: Formula.Code<S,A,R,V,E>, -l: Packet.args_Fiber(U,p,f), -e: R(Formula.symbol(S,A,R,V,E,c))) -> Data:
  Index.At(Packet.args_Head(U,p),Packet.args_Identity(U,p),R(Formula.symbol(S,A,R,V,E,c)),Packet.args_key(U,p),index_code(U,S,A,R,V,E,p,d,f,c),
    Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,l),e)


def ArgumentValue(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, -f: Packet.Formulas(U,p), +c: Formula.Code<S,A,R,V,E>, -l: Packet.args_Fiber(U,p,f), -e: R(Formula.symbol(S,A,R,V,E,c))) -> Data:
  Ambient.Equal(Packet.args_Head(U,p),R(Formula.symbol(S,A,R,V,E,c)),U,
    Fn.compose(Packet.args_Head(U,p),Packet.Maps(U,p),U,Raw.target(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p)),Vertex.embedding(U,Packet.vertex(U,p,Shape.AMap{}))),
    Fn.compose(R(Formula.symbol(S,A,R,V,E,c)),E,U,Graph.edge_code(A(Formula.symbol(S,A,R,V,E,c)),R(Formula.symbol(S,A,R,V,E,c)),V,E,Formula.binding(S,A,R,V,E,c)),Context.arrows(U,S,V,E,context)),
    Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,l),e)

def PredValue(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, -f: Packet.Formulas(U,p), +c: Formula.Code<S,A,R,V,E>, -l: Packet.pred_Fiber(U,p,f)) -> Data:
  Ambient.Equal(Packet.pred_Head(U,p),S,U,
    Fn.compose(Packet.pred_Head(U,p),Packet.Symbols(U,p),U,Raw.target(Packet.Formulas(U,p),Packet.Symbols(U,p),Packet.pred_Head(U,p),Packet.pred_span(U,p)),Vertex.embedding(U,Packet.vertex(U,p,Shape.ASignature{}))),
    Context.symbols(U,S,V,E,context),Family.index(Packet.Formulas(U,p),Packet.Symbols(U,p),Packet.pred_Head(U,p),Packet.pred_span(U,p),f,l),Formula.symbol(S,A,R,V,E,c))

def Forward(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), +c: Formula.Code<S,A,R,V,E>) -> Type:
  @+l: Packet.args_Fiber(U,p,f) -> (&e: R(Formula.symbol(S,A,R,V,E,c)) -> (IndexAt(U,S,A,R,V,E,p,d,f,c,l,e) & ArgumentValue(U,S,A,R,V,E,context,p,f,c,l,e)))

def Backward(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), +c: Formula.Code<S,A,R,V,E>) -> Type:
  @+e: R(Formula.symbol(S,A,R,V,E,c)) -> (&l: Packet.args_Fiber(U,p,f) -> IndexAt(U,S,A,R,V,E,p,d,f,c,l,e))

def Injective(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), +c: Formula.Code<S,A,R,V,E>) -> Type:
  @+l: Packet.args_Fiber(U,p,f) -> @+m: Packet.args_Fiber(U,p,f) -> @+e: R(Formula.symbol(S,A,R,V,E,c)) -> IndexAt(U,S,A,R,V,E,p,d,f,c,l,e) -> IndexAt(U,S,A,R,V,E,p,d,f,c,m,e) ->
    Key.Same(Packet.args_Head(U,p),Packet.args_Identity(U,p),Packet.args_key(U,p),Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,l),Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,m))

# Complete indexing checks all semantic occurrences and all arity arrows.
# It neither identifies repeated argument values nor assumes a nonempty args fiber.
# [impl->req~formalcd-metamodel-disciplines~1]
type ValidAt<-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, -target: Graph.Shape<V,E>,
             -context: Context.Code<U,S,V,E>, -p: Packet.Code<U>, -d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p)> is Type:
  ValidAt{+candidate: Formula.Code<S,A,R,V,E>, +selected: Selected(U,S,A,R,V,E,p,d,f,candidate),
    admitted: Formula.Valid(S,A,R,arity,V,E,target,candidate),
    forward: Forward(U,S,A,R,V,E,context,p,d,f,candidate), backward: Backward(U,S,A,R,V,E,p,d,f,candidate), injective: Injective(U,S,A,R,V,E,p,d,f,candidate),
    +pred_nonempty: Packet.pred_Fiber(U,p,f), pred_values: @+l: Packet.pred_Fiber(U,p,f) -> PredValue(U,S,A,R,V,E,context,p,f,candidate,l)}

# [proof->req~formalcd-formula-identity~1]
def represented(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
                +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), valid: ValidAt<U,S,A,R,V,E,arity,target,context,p,d,f>) ->
    &c: Formula.Code<S,A,R,V,E> -> (Selected(U,S,A,R,V,E,p,d,f,c) & Admission.Represents<S,A,R,arity,V,E,target,c>):
  match valid:
    case ValidAt{candidate,selected,admitted,forward,backward,injective,pred_nonempty,pred_values}:
      (candidate,(selected,Admission.represents(S,A,R,arity,V,E,target,candidate,admitted)))

# [proof->req~formalcd-metamodel-disciplines~1]
def index_coherent(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), +c: Formula.Code<S,A,R,V,E>, -l: Packet.args_Fiber(U,p,f), -m: Packet.args_Fiber(U,p,f), -e: R(Formula.symbol(S,A,R,V,E,c)), -e2: R(Formula.symbol(S,A,R,V,E,c)),
    same: Key.Same(Packet.args_Head(U,p),Packet.args_Identity(U,p),Packet.args_key(U,p),Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,l),Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,m)),
    first: IndexAt(U,S,A,R,V,E,p,d,f,c,l,e), second: IndexAt(U,S,A,R,V,E,p,d,f,c,m,e2)) -> {e == e2 : R(Formula.symbol(S,A,R,V,E,c))}:
  Index.coherent(Packet.args_Head(U,p),Packet.args_Identity(U,p),R(Formula.symbol(S,A,R,V,E,c)),Packet.args_key(U,p),index_code(U,S,A,R,V,E,p,d,f,c),Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,l),Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,m),e,e2,same,first,second)

# Missing descriptors are legal data, but cannot be accepted.
def missing(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>) -> Code<U,S,A,R,V,E,p>:
  Code{Fn.Code{f => None{}},f => c => i => None{}}

def is_some(-X: Data, value: Maybe<&2,X>) -> Bool:
  match value:
    case None{}: False{}
    case Some{x}: True{}

# [proof->req~formalcd-metamodel-examples~1]
def missing_rejected(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>, +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, -f: Packet.Formulas(U,p),
    valid: ValidAt<U,S,A,R,V,E,arity,target,context,p,missing(U,S,A,R,V,E,p),f>) -> Empty:
  match valid:
    case ValidAt{candidate,selected,admitted,forward,backward,injective,pred_nonempty,pred_values}:
      Logic.false_true(Equal.cong(Maybe<&2,Formula.Code<S,A,R,V,E>>,Bool,is_some(Formula.Code<S,A,R,V,E>),None{},Some{candidate},selected))

def empty_forward_result(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), +c: Formula.Code<S,A,R,V,E>, -l: Packet.args_Fiber(U,p,f),
    empty: @+e: R(Formula.symbol(S,A,R,V,E,c)) -> Empty,
    result: &e: R(Formula.symbol(S,A,R,V,E,c)) -> (IndexAt(U,S,A,R,V,E,p,d,f,c,l,e) & ArgumentValue(U,S,A,R,V,E,context,p,f,c,l,e))) -> Empty:
  match result:
    case (e,evidence): empty(e)

def empty_selected(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), +c: Formula.Code<S,A,R,V,E>,
    empty: @+e: R(Formula.symbol(S,A,R,V,E,c)) -> Empty, forward: Forward(U,S,A,R,V,E,context,p,d,f,c),
    selected: &h: Packet.args_Head(U,p) -> Family.Member(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,h)) -> Empty:
  match selected:
    case (h,member): empty_forward_result(U,S,A,R,V,E,context,p,d,f,c,Family.Fiber{h,member},empty,forward(Family.Fiber{h,member}))

# Total args is a separate annotation. Complete indexing alone permits emptiness.
# [proof->req~formalcd-metamodel-disciplines~1]
def zero_arrow_not_total(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, +f: Packet.Formulas(U,p), +c: Formula.Code<S,A,R,V,E>,
    empty: @+e: R(Formula.symbol(S,A,R,V,E,c)) -> Empty, forward: Forward(U,S,A,R,V,E,context,p,d,f,c),
    total: Unary.Total(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p))) -> Empty:
  empty_selected(U,S,A,R,V,E,context,p,d,f,c,empty,forward,total(f))
