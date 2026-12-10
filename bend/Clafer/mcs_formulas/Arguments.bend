import Base
import ./Bag.bend as Bag
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Box

# Every original arity arrow is an occurrence, even when its image repeats.
# The wrapper adds no ownership or proof certificate to its identity.
# [impl->req~clafer-mcs-formulas~1]
def Args(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,formula: Formula.Code<S,A,R,V,E>) -> Data:
  match formula:
    case Formula.Formula{p,b}: Box.Box<R(p)>

def lift(-I: Data,-E: Data,code: Fn.Code<I,E>) -> Fn.Code<Box.Box<I>,E>:
  match code:
    case Fn.Code{f}: Fn.Code{x => f(Box.unbox(I,x))}

# [impl->req~clafer-mcs-formulas~1]
def evaluation(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,+formula: Formula.Code<S,A,R,V,E>) -> Fn.Code<Args(S,A,R,V,E,formula),E>:
  match formula:
    case Formula.Formula{p,b}: lift(R(p),E,Graph.edge_code(A(p),R(p),V,E,b))

# [impl->req~clafer-mcs-formulas~1]
def SameBag(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,+f: Formula.Code<S,A,R,V,E>,+g: Formula.Code<S,A,R,V,E>) -> Type:
  Bag.Bijection<Args(S,A,R,V,E,f),Args(S,A,R,V,E,g),E,evaluation(S,A,R,V,E,f),evaluation(S,A,R,V,E,g)>

# [proof->req~clafer-mcs-formulas~1]
def refl(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,+formula: Formula.Code<S,A,R,V,E>) -> SameBag(S,A,R,V,E,formula,formula):
  Bag.refl(Args(S,A,R,V,E,formula),E,evaluation(S,A,R,V,E,formula))

def same_binding(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,+p: S,+b: Graph.Code<A(p),R(p),V,E>,+c: Graph.Code<A(p),R(p),V,E>,same: Graph.Same(A(p),R(p),V,E,b,c)) ->
    SameBag(S,A,R,V,E,Formula.Formula{p,b},Formula.Formula{p,c}):
  match b c:
    case Graph.Code{bv,Fn.Code{be}} Graph.Code{cv,Fn.Code{ce}}:
      match same:
        case (vertices,edges):
          Bag.same_targets(Box.Box<R(p)>,E,lift(R(p),E,Fn.Code{be}),lift(R(p),E,Fn.Code{ce}),x => edges(Box.unbox(R(p),x)))

def along_symbol(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,+p: S,-q: S,+path: {p == q : S},+b: Graph.Code<A(p),R(p),V,E>) ->
    @+c: Graph.Code<A(q),R(q),V,E> -> Graph.Same(A(q),R(q),V,E,Formula.cast(S,A,R,V,E,p,q,path,b),c) -> SameBag(S,A,R,V,E,Formula.Formula{p,b},Formula.Formula{q,c}):
  %h@path : @+c: Graph.Code<A(_),R(_),V,E> -> Graph.Same(A(_),R(_),V,E,Formula.cast(S,A,R,V,E,p,_,h,b),c) -> SameBag(S,A,R,V,E,Formula.Formula{p,b},Formula.Formula{_,c})
  c => same => same_binding(S,A,R,V,E,p,b,c,same)

# Complete equality yields the literal bag without identifying different
# formula IDs or assuming uniqueness of a symbol equality path.
# [proof->req~clafer-mcs-formulas~1]
def of_formula_same(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-V: Data,-E: Data,+f: Formula.Code<S,A,R,V,E>,+g: Formula.Code<S,A,R,V,E>,same: Formula.Same(S,A,R,V,E,f,g)) ->
    ({Formula.symbol(S,A,R,V,E,f) == Formula.symbol(S,A,R,V,E,g) : S} & SameBag(S,A,R,V,E,f,g)):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (path,maps):
          +path: {p == q : S} = path
          (path,along_symbol(S,A,R,V,E,p,q,path,b,c,maps))

def lift_live(-I: Data,-E: Data,+code: Fn.Code<I,E>,live: Fn.Realizes(I,E,code)) -> Fn.Realizes(Box.Box<I>,E,lift(I,E,code)):
  match code:
    case Fn.Code{run}: box => live(Box.unbox(I,box))

# Full map certification already supplies the actual mapped-arrow values.
# [proof->req~clafer-mcs-formulas~1]
def realizes(-S: Data,-A: @s: S -> Data,-R: @s: S -> Data,-arity: @s: S -> Graph.Shape<A(s),R(s)>,-V: Data,-E: Data,+shape: Graph.Shape<V,E>,+formula: Formula.Code<S,A,R,V,E>,valid: Formula.Valid(S,A,R,arity,V,E,shape,formula)) ->
    Fn.Realizes(Args(S,A,R,V,E,formula),E,evaluation(S,A,R,V,E,formula)):
  match formula:
    case Formula.Formula{p,b}:
      match valid:
        case (vertices,edges):
          lift_live(R(p),E,Graph.edge_code(A(p),R(p),V,E,b),e => Graph.edge_value(A(p),R(p),V,E,arity(p),shape,b,e,edges(e)))
