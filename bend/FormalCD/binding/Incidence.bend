import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# Candidate descriptions alone need not preserve endpoints. This is precisely
# the independent source/target law of Appendix 2 Definition 8.
# [impl->req~formalcd-metamodel-disciplines~1]
def Incidence(-A: Data, -R: Data, -V: Data, -E: Data,
              arity: Graph.Shape<A,R>, target: Graph.Shape<V,E>, code: Graph.Code<A,R,V,E>) -> Type:
  match arity target code:
    case Graph.Shape{Fn.Code{src},Fn.Code{trg}} Graph.Shape{Fn.Code{hs},Fn.Code{ht}} Graph.Code{Fn.Code{v},Fn.Code{e}}:
      @+x: R -> ({hs(e(x)) == v(src(x)) : V} & {ht(e(x)) == v(trg(x)) : V})

def Actions(-A: Data, -R: Data, -V: Data, -E: Data, code: Graph.Code<A,R,V,E>) -> Type:
  match code:
    case Graph.Code{v,e}: Fn.Realizes(A,V,v) & Fn.Realizes(R,E,e)

def finish(-V: Data, -E: Data, -hs: E -> V, -ht: E -> V, -expected: E, -source: V, -target: V,
           equations: {hs(expected) == source : V} & {ht(expected) == target : V},
           actual: &y: E -> {y == expected : E}) ->
    &y: E -> ({y == expected : E} & ({hs(y) == source : V} & {ht(y) == target : V})):
  match equations:
    case (from,to):
      match actual:
        case (y,at):
          +at: {y == expected : E} = at
          (y,(at,(Equal.trans(V,hs(y),hs(expected),source,Equal.cong(E,V,hs,y,expected,at),from),
                  Equal.trans(V,ht(y),ht(expected),target,Equal.cong(E,V,ht,y,expected,at),to))))

# [proof->req~formalcd-metamodel-disciplines~1]
def admit(-A: Data, -R: Data, -V: Data, -E: Data,
          +arity: Graph.Shape<A,R>, +target: Graph.Shape<V,E>, +code: Graph.Code<A,R,V,E>,
          actions: Actions(A,R,V,E,code), incidence: Incidence(A,R,V,E,arity,target,code)) ->
    Graph.Valid(A,R,V,E,arity,target,code):
  match arity target code:
    case Graph.Shape{Fn.Code{src},Fn.Code{trg}} Graph.Shape{Fn.Code{hs},Fn.Code{ht}} Graph.Code{Fn.Code{v},Fn.Code{e}}:
      match actions:
        case (vertices,edges):
          (vertices,x => finish(V,E,hs,ht,e(x),v(src(x)),v(trg(x)),incidence(x),edges(x)))

def extract(-V: Data, -E: Data, -hs: E -> V, -ht: E -> V, -expected: E, -source: V, -target: V,
            actual: &y: E -> ({y == expected : E} & ({hs(y) == source : V} & {ht(y) == target : V}))) ->
    {hs(expected) == source : V} & {ht(expected) == target : V}:
  match actual:
    case (y,(at,(from,to))):
      +at: {y == expected : E} = at
      (Equal.trans(V,hs(expected),hs(y),source,Equal.cong(E,V,hs,expected,y,Equal.sym(E,y,expected,at)),from),
       Equal.trans(V,ht(expected),ht(y),target,Equal.cong(E,V,ht,expected,y,Equal.sym(E,y,expected,at)),to))

# [proof->req~formalcd-metamodel-disciplines~1]
def incidence(-A: Data, -R: Data, -V: Data, -E: Data,
              +arity: Graph.Shape<A,R>, +target: Graph.Shape<V,E>, +code: Graph.Code<A,R,V,E>,
              valid: Graph.Valid(A,R,V,E,arity,target,code)) -> Incidence(A,R,V,E,arity,target,code):
  match arity target code:
    case Graph.Shape{Fn.Code{src},Fn.Code{trg}} Graph.Shape{Fn.Code{hs},Fn.Code{ht}} Graph.Code{Fn.Code{v},Fn.Code{e}}:
      match valid:
        case (vertices,edges): x => extract(V,E,hs,ht,e(x),v(src(x)),v(trg(x)),edges(x))

# [proof->req~formalcd-metamodel-disciplines~1]
def actions(-A: Data, -R: Data, -V: Data, -E: Data,
            +arity: Graph.Shape<A,R>, +target: Graph.Shape<V,E>, +code: Graph.Code<A,R,V,E>,
            valid: Graph.Valid(A,R,V,E,arity,target,code)) -> Actions(A,R,V,E,code):
  match code:
    case Graph.Code{v,e}:
      match valid:
        case (vertices,edges):
          (vertices,x => Graph.edge_value(A,R,V,E,arity,target,Graph.Code{v,e},x,edges(x)))
