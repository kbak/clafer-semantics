import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# Precomposition by an arity projection is injective because its supplied lift
# is a left inverse. Only actual live lift values are queried.
def at(-X: Data, -Y: Data, -Z: Data, -l: X -> Y, -r: Y -> X, -f: X -> Z, -g: X -> Z, -x: X,
       +inverse: {r(l(x)) == x : X}, same: @+y: Y -> {f(r(y)) == g(r(y)) : Z},
       result: &y: Y -> {y == l(x) : Y}) -> {f(x) == g(x) : Z}:
  match result:
    case (+y,hy):
      +at_x: {r(y) == x : X} = Equal.trans(X,r(y),r(l(x)),x,Equal.cong(Y,X,r,y,l(x),hy),inverse)
      Equal.trans(Z,f(x),f(r(y)),g(x),Equal.cong(X,Z,f,x,r(y),Equal.sym(X,r(y),x,at_x)),
        Equal.trans(Z,f(r(y)),g(r(y)),g(x),same(y),Equal.cong(X,Z,g,r(y),x,at_x)))

# [proof->req~formalcd-signature-extension~1]
def functions(-X: Data, -Y: Data, -Z: Data,
              +lift: Fn.Code<X,Y>, +project: Fn.Code<Y,X>, +f: Fn.Code<X,Z>, +g: Fn.Code<X,Z>,
              live: Fn.Realizes(X,Y,lift), inverse: Fn.Same(X,X,Fn.compose(X,Y,X,lift,project),Fn.identity(X)),
              same: Fn.Same(Y,Z,Fn.compose(Y,X,Z,project,f),Fn.compose(Y,X,Z,project,g))) -> Fn.Same(X,Z,f,g):
  match lift project f g:
    case Fn.Code{l} Fn.Code{r} Fn.Code{f} Fn.Code{g}:
      x => at(X,Y,Z,l,r,f,g,x,inverse(x),same,live(x))

# [proof->req~formalcd-signature-extension~1]
def maps(-A: Data, -R: Data, -B: Data, -Q: Data, -V: Data, -E: Data,
         +lift: Graph.Code<A,R,B,Q>, +project: Graph.Code<B,Q,A,R>, +f: Graph.Code<A,R,V,E>, +g: Graph.Code<A,R,V,E>,
         live: Graph.Realizes(A,R,B,Q,lift),
         inverse: Graph.Same(A,R,A,R,Graph.compose(A,R,B,Q,A,R,lift,project),Graph.identity(A,R)),
         same: Graph.Same(B,Q,V,E,Graph.compose(B,Q,A,R,V,E,project,f),Graph.compose(B,Q,A,R,V,E,project,g))) -> Graph.Same(A,R,V,E,f,g):
  match lift project f g:
    case Graph.Code{lv,le} Graph.Code{pv,pe} Graph.Code{fv,fe} Graph.Code{gv,ge}:
      match live:
        case (vl,el):
          match inverse:
            case (vi,ei):
              match same:
                case (vs,es):
                  (functions(A,B,V,lv,pv,fv,gv,vl,vi,vs),functions(R,Q,E,le,pe,fe,ge,el,ei,es))
