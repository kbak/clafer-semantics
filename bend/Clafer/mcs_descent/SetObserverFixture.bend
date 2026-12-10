import Base
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/vocabulary/Formula.bend as Formula

# A complete-formula equality invariant; it observes the actual SetValued edge.
def at(-V: Data,-E: Data,-test: E -> Bool,p: Symbol.Symbol,b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>) -> Fn.Code<Unit,Bool>:
  match p:
    case Symbol.Inverse{}: Fn.Code{x => False{}}
    case Symbol.Commutation{}: Fn.Code{x => False{}}
    case Symbol.KeyFamily{n}: Fn.Code{x => False{}}
    case Symbol.Cover{n}: Fn.Code{x => False{}}
    case Symbol.Disjoint{n}: Fn.Code{x => False{}}
    case Symbol.SetValued{}: 
      match b:
        case Graph.Code{v,Fn.Code{e}}: Fn.Code{x => test(e(Unit{}))}
    case Symbol.Total{}: Fn.Code{x => False{}}
    case Symbol.SingleValued{}: Fn.Code{x => False{}}
    case Symbol.Inclusion{}: Fn.Code{x => False{}}
    case Symbol.TargetMultiplicity{r}: Fn.Code{x => False{}}
    case Symbol.SourceMultiplicity{r}: Fn.Code{x => False{}}

def observe(-V: Data,-E: Data,-test: E -> Bool,f: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>) -> Fn.Code<Unit,Bool>:
  match f:
    case Formula.Formula{p,b}: at(V,E,test,p,b)

def same_symbol(-V: Data,-E: Data,-test: E -> Bool,+p: Symbol.Symbol,+b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>,+c: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>,same: Graph.Same(Arity.vertices(p),Arity.edges(p),V,E,b,c)) -> Fn.Same(Unit,Bool,at(V,E,test,p,b),at(V,E,test,p,c)):
  match p:
    case Symbol.Inverse{}: x => {==}
    case Symbol.Commutation{}: x => {==}
    case Symbol.KeyFamily{n}: x => {==}
    case Symbol.Cover{n}: x => {==}
    case Symbol.Disjoint{n}: x => {==}
    case Symbol.SetValued{}: 
      match b c:
        case Graph.Code{bv,Fn.Code{be}} Graph.Code{cv,Fn.Code{ce}}:
          match same:
            case (vertices,edges): x => Equal.cong(E,Bool,test,be(Unit{}),ce(Unit{}),edges(Unit{}))
    case Symbol.Total{}: x => {==}
    case Symbol.SingleValued{}: x => {==}
    case Symbol.Inclusion{}: x => {==}
    case Symbol.TargetMultiplicity{r}: x => {==}
    case Symbol.SourceMultiplicity{r}: x => {==}

def path(-V: Data,-E: Data,-test: E -> Bool,+p: Symbol.Symbol,+q: Symbol.Symbol,+eq: {p == q : Symbol.Symbol},+b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>) ->
    @+c: Graph.Code<Arity.vertices(q),Arity.edges(q),V,E> -> Graph.Same(Arity.vertices(q),Arity.edges(q),V,E,Formula.cast(Symbol.Symbol,Arity.vertices,Arity.edges,V,E,p,q,eq,b),c) ->
    Fn.Same(Unit,Bool,at(V,E,test,p,b),at(V,E,test,q,c)):
  %h@eq : @+c: Graph.Code<Arity.vertices(_),Arity.edges(_),V,E> -> Graph.Same(Arity.vertices(_),Arity.edges(_),V,E,Formula.cast(Symbol.Symbol,Arity.vertices,Arity.edges,V,E,p,_,h,b),c) ->
    Fn.Same(Unit,Bool,at(V,E,test,p,b),at(V,E,test,_,c))
  c => same => same_symbol(V,E,test,p,b,c,same)

# [proof->req~clafer-gluing-examples~1]
def respects(-V: Data,-E: Data,-test: E -> Bool,+f: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>,+g: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>,same: Formula.Same(Symbol.Symbol,Arity.vertices,Arity.edges,V,E,f,g)) -> Fn.Same(Unit,Bool,observe(V,E,test,f),observe(V,E,test,g)):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (eq,maps): path(V,E,test,p,q,eq,b,c,maps)

def Value(code: Fn.Code<Unit,Bool>,-value: Bool) -> Data:
  match code:
    case Fn.Code{f}: {f(Unit{}) == value : Bool}

def impossible(+a: Fn.Code<Unit,Bool>,+b: Fn.Code<Unit,Bool>,zero: Value(a,False{}),one: Value(b,True{}),same: Fn.Same(Unit,Bool,a,b)) -> Empty:
  match a b:
    case Fn.Code{f} Fn.Code{g}: Logic.false_true(Equal.trans(Bool,False{},f(Unit{}),True{},Equal.sym(Bool,f(Unit{}),False{},zero),Equal.trans(Bool,f(Unit{}),g(Unit{}),True{},same(Unit{}),one)))

# [proof->req~clafer-gluing-examples~1]
def refute(-V: Data,-E: Data,-test: E -> Bool,+f: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>,+g: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>,zero: Value(observe(V,E,test,f),False{}),one: Value(observe(V,E,test,g),True{}),same: Formula.Same(Symbol.Symbol,Arity.vertices,Arity.edges,V,E,f,g)) -> Empty:
  impossible(observe(V,E,test,f),observe(V,E,test,g),zero,one,respects(V,E,test,f,g,same))
