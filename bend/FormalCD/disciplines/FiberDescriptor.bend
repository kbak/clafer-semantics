import Base
import ./ArityPacket.bend as Packet
import ./ArityContext.bend as Context
import ./Descriptor.bend as Original
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../metamodel/Shape.bend as Shape
import ../binding/Admission.bend as Admission
import ../../DPGraph/semantic/Fixture.bend as Logic

# The selected candidate determines its own arrow family. Unselected candidates
# are never queried; absent candidates remain ordinary, rejectable data.
# [impl->req~formalcd-formula-identity~1]
def Edges(-S: Data, -A: @s: S -> Data, R: @s: S -> Data, -V: Data, -E: Data, slot: Maybe<&2,Formula.Code<S,A,R,V,E>>) -> Data:
  match slot:
    case None{}: Empty
    case Some{c}: R(Formula.symbol(S,A,R,V,E,c))

# A fiber index may be missing or malformed. Its output identity is fixed by
# the candidate family and formula object, independently of the index function.
# [impl->req~formalcd-metamodel-disciplines~1]
type Code<-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, -p: Packet.Code<U>> is Data:
  Code{-candidate: Packet.Formulas(U,p) -> Maybe<&2,Formula.Code<S,A,R,V,E>>,
       -index: @f: Packet.Formulas(U,p) -> Packet.args_Fiber(U,p,f) -> Maybe<&2,Vertex.Box<Edges(S,A,R,V,E,candidate(f))>>}

def candidates(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, d: Code<U,S,A,R,V,E,p>) -> Fn.Code<Packet.Formulas(U,p),Maybe<&2,Formula.Code<S,A,R,V,E>>>:
  match d:
    case Code{candidate,index}: Fn.Code{candidate}

def Indices(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p)) -> Data:
  match d:
    case Code{candidate,index}: Vertex.Box<Edges(S,A,R,V,E,candidate(f))>

def Selected(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), -c: Formula.Code<S,A,R,V,E>) -> Data:
  Original.SomeAt(Packet.Formulas(U,p),Formula.Code<S,A,R,V,E>,candidates(U,S,A,R,V,E,p,d),f,c)

def IndexAt(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), -l: Packet.args_Fiber(U,p,f), -e: Indices(U,S,A,R,V,E,p,d,f)) -> Data:
  match d:
    case Code{candidate,index}: {index(f,l) == Some{e} : Maybe<&2,Vertex.Box<Edges(S,A,R,V,E,candidate(f))>>}

# This is semantic occurrence equality, not a claim of arbitrary native UIP.
# At a fixed formula it is exactly original arrow equality in the set model.
# [impl->req~span-family-correspondence~1]
def Same(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), -e: Indices(U,S,A,R,V,E,p,d,f), -e2: Indices(U,S,A,R,V,E,p,d,f)) -> Data:
  {Dependent.Head{f,e} == Dependent.Head{f,e2} : Dependent.Head<Packet.Formulas(U,p),x => Indices(U,S,A,R,V,E,p,d,x)>}

def argument_at(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, -L: Data,
    +context: Context.Code<U,S,V,E>, +target: Fn.Code<L,U>, +slot: Maybe<&2,Formula.Code<S,A,R,V,E>>, -l: L, -e: Vertex.Box<Edges(S,A,R,V,E,slot)>) -> Data:
  match slot:
    case None{}: Empty
    case Some{c}:
      Ambient.Equal(L,R(Formula.symbol(S,A,R,V,E,c)),U,target,
        Fn.compose(R(Formula.symbol(S,A,R,V,E,c)),E,U,Graph.edge_code(A(Formula.symbol(S,A,R,V,E,c)),R(Formula.symbol(S,A,R,V,E,c)),V,E,Formula.binding(S,A,R,V,E,c)),Context.arrows(U,S,V,E,context)),l,Vertex.unbox(R(Formula.symbol(S,A,R,V,E,c)),e))

# The proof box permits a fixed erased candidate description in the type;
# its field remains live evidence of the actual selected binding's target.
def ArgumentValue(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, +context: Context.Code<U,S,V,E>, -f: Packet.Formulas(U,p), -l: Packet.args_Fiber(U,p,f), -e: Indices(U,S,A,R,V,E,p,d,f)) -> Data:
  match d:
    case Code{candidate,index}:
      Vertex.Box<argument_at(U,S,A,R,V,E,Packet.args_Head(U,p),context,
        Fn.compose(Packet.args_Head(U,p),Packet.Maps(U,p),U,Raw.target(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p)),Vertex.embedding(U,Packet.vertex(U,p,Shape.AMap{}))),
        candidate(f),Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,l),e)>

def Forward(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, +context: Context.Code<U,S,V,E>, -f: Packet.Formulas(U,p)) -> Type:
  @+l: Packet.args_Fiber(U,p,f) -> (&e: Indices(U,S,A,R,V,E,p,d,f) -> (IndexAt(U,S,A,R,V,E,p,d,f,l,e) & ArgumentValue(U,S,A,R,V,E,p,d,context,f,l,e)))

def Backward(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p)) -> Type:
  @+e: Indices(U,S,A,R,V,E,p,d,f) -> (&l: Packet.args_Fiber(U,p,f) -> IndexAt(U,S,A,R,V,E,p,d,f,l,e))

def Injective(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p)) -> Type:
  @+l: Packet.args_Fiber(U,p,f) -> @+m: Packet.args_Fiber(U,p,f) -> @+e: Indices(U,S,A,R,V,E,p,d,f) -> @+e2: Indices(U,S,A,R,V,E,p,d,f) ->
    IndexAt(U,S,A,R,V,E,p,d,f,l,e) -> IndexAt(U,S,A,R,V,E,p,d,f,m,e2) -> Same(U,S,A,R,V,E,p,d,f,e,e2) ->
    Key.Same(Packet.args_Head(U,p),Packet.args_Identity(U,p),Packet.args_key(U,p),
      Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,l),
      Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,m))

def Coherent(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p)) -> Type:
  @+l: Packet.args_Fiber(U,p,f) -> @+m: Packet.args_Fiber(U,p,f) -> @+e: Indices(U,S,A,R,V,E,p,d,f) -> @+e2: Indices(U,S,A,R,V,E,p,d,f) ->
    IndexAt(U,S,A,R,V,E,p,d,f,l,e) -> IndexAt(U,S,A,R,V,E,p,d,f,m,e2) ->
    Key.Same(Packet.args_Head(U,p),Packet.args_Identity(U,p),Packet.args_key(U,p),
      Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,l),
      Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,m)) -> Same(U,S,A,R,V,E,p,d,f,e,e2)

# Six arity obligations still include full candidate validity, every original
# occurrence and arity arrow, exact targets, and a nonempty predicate fiber.
# [impl->req~formalcd-metamodel-disciplines~1]
type ValidAt<-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, -arity: @s: S -> Graph.Shape<A(s),R(s)>, -target: Graph.Shape<V,E>,
    -context: Context.Code<U,S,V,E>, -p: Packet.Code<U>, -d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p)> is Type:
  ValidAt{+candidate: Formula.Code<S,A,R,V,E>, +selected: Selected(U,S,A,R,V,E,p,d,f,candidate),
    admitted: Formula.Valid(S,A,R,arity,V,E,target,candidate),
    forward: Forward(U,S,A,R,V,E,p,d,context,f), backward: Backward(U,S,A,R,V,E,p,d,f),
    injective: Injective(U,S,A,R,V,E,p,d,f), coherent: Coherent(U,S,A,R,V,E,p,d,f),
    +pred_nonempty: Packet.pred_Fiber(U,p,f),
    pred_values: @+l: Packet.pred_Fiber(U,p,f) -> Original.PredValue(U,S,A,R,V,E,context,p,f,candidate,l)}

def missing(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data, +p: Packet.Code<U>) -> Code<U,S,A,R,V,E,p>:
  Code{f => None{},f => l => None{}}

# [proof->req~formalcd-formula-identity~1]
def represented(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>,
                +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, +d: Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), valid: ValidAt<U,S,A,R,V,E,arity,target,context,p,d,f>) ->
    &c: Formula.Code<S,A,R,V,E> -> (Selected(U,S,A,R,V,E,p,d,f,c) & Admission.Represents<S,A,R,arity,V,E,target,c>):
  match valid:
    case ValidAt{candidate,selected,admitted,forward,backward,injective,coherent,pred_nonempty,pred_values}:
      (candidate,(selected,Admission.represents(S,A,R,arity,V,E,target,candidate,admitted)))

# [proof->req~formalcd-metamodel-examples~1]
def missing_rejected(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +target: Graph.Shape<V,E>, +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, -f: Packet.Formulas(U,p),
    valid: ValidAt<U,S,A,R,V,E,arity,target,context,p,missing(U,S,A,R,V,E,p),f>) -> Empty:
  match valid:
    case ValidAt{candidate,selected,admitted,forward,backward,injective,coherent,pred_nonempty,pred_values}:
      Logic.false_true(Equal.cong(Maybe<&2,Formula.Code<S,A,R,V,E>>,Bool,Original.is_some(Formula.Code<S,A,R,V,E>),None{},Some{candidate},selected))

