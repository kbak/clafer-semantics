import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# The three comparisons concern the same fixed maps: vertex evaluation and
# the source/target incidence queries. No affine callback is copied.
# [impl->req~formalcd-formula-identity~1]
def Comparisons(-A: Data, -R: Data, -V: Data, -E: Data,
                +f: Graph.Code<A,R,V,E>, +g: Graph.Code<A,R,V,E>) -> Type:
  Graph.Same(A,R,V,E,f,g) & (Graph.Same(A,R,V,E,f,g) & Graph.Same(A,R,V,E,f,g))

def refl(-A: Data, -R: Data, -V: Data, -E: Data, +f: Graph.Code<A,R,V,E>) -> Comparisons(A,R,V,E,f,f):
  (Graph.refl(A,R,V,E,f),(Graph.refl(A,R,V,E,f),Graph.refl(A,R,V,E,f)))

def realize_at(-V: Data, -old: V, -new: V, same: {old == new : V}, actual: &v: V -> {v == old : V}) ->
    &v: V -> {v == new : V}:
  match actual:
    case (v,at): (v,Equal.trans(V,v,old,new,at,same))

def realize(-A: Data, -V: Data, +f: Fn.Code<A,V>, +g: Fn.Code<A,V>,
            old: Fn.Realizes(A,V,f), same: Fn.Same(A,V,f,g)) -> Fn.Realizes(A,V,g):
  match f g:
    case Fn.Code{ff} Fn.Code{gg}: x => realize_at(V,ff(x),gg(x),same(x),old(x))

def edge_finish(-A: Data, -R: Data, -V: Data, -E: Data,
                -source: R -> A, -target: R -> A, -hs: E -> V, -ht: E -> V,
                -fv: A -> V, -fe: R -> E, -gv: A -> V, -ge: R -> E, -x: R,
                edge_same: {fe(x) == ge(x) : E}, source_same: {fv(source(x)) == gv(source(x)) : V},
                target_same: {fv(target(x)) == gv(target(x)) : V},
                actual: &y: E -> ({y == fe(x) : E} & ({hs(y) == fv(source(x)) : V} & {ht(y) == fv(target(x)) : V}))) ->
    &y: E -> ({y == ge(x) : E} & ({hs(y) == gv(source(x)) : V} & {ht(y) == gv(target(x)) : V})):
  match actual:
    case (y,(at,(from,to))):
      (y,(Equal.trans(E,y,fe(x),ge(x),at,edge_same),
        (Equal.trans(V,hs(y),fv(source(x)),gv(source(x)),from,source_same),
         Equal.trans(V,ht(y),fv(target(x)),gv(target(x)),to,target_same))))

# SoSyM Appendix 2 Definition 8: admission is invariant under the complete
# vertex/edge action, including isolated vertices and parallel edge identities.
# [proof->req~formalcd-formula-identity~1]
# [proof->req~formalcd-metamodel-disciplines~1]
def valid(-A: Data, -R: Data, -V: Data, -E: Data,
          +arity: Graph.Shape<A,R>, +target: Graph.Shape<V,E>,
          +f: Graph.Code<A,R,V,E>, +g: Graph.Code<A,R,V,E>,
          endpoints: Graph.ShapeValid(A,R,arity), same: Comparisons(A,R,V,E,f,g),
          old: Graph.Valid(A,R,V,E,arity,target,f)) -> Graph.Valid(A,R,V,E,arity,target,g):
  match arity target f g:
    case Graph.Shape{Fn.Code{asrc},Fn.Code{atgt}} Graph.Shape{Fn.Code{gs},Fn.Code{gt}}
         Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}}:
      match endpoints:
        case (src,trg):
          match same:
            case ((vertices,edges),((sv,se),(tv,te))):
              match old:
                case (live,arrows):
                  (realize(A,V,Fn.Code{fv},Fn.Code{gv},live,vertices),
                   x => edge_finish(A,R,V,E,asrc,atgt,gs,gt,fv,fe,gv,ge,x,edges(x),
                     Fn.cong_step(R,A,V,asrc,asrc,fv,gv,x,{==},sv,src(x)),
                     Fn.cong_step(R,A,V,atgt,atgt,fv,gv,x,{==},tv,trg(x)),arrows(x)))
