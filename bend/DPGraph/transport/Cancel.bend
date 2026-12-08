import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph

# Cancel precomposition using a live section. The split equality is consumed
# once per input; only its Data equality result is copied.
def step(-A: Data, -B: Data, -C: Data, -f: A -> B, -j: B -> A,
         -m: B -> C, -n: B -> C, -x: B,
         split: {f(j(x)) == x : B},
         same: @+y: A -> {m(f(y)) == n(f(y)) : C},
         r: &y: A -> {y == j(x) : A}) -> {m(x) == n(x) : C}:
  match r:
    case (y,hy):
      +eq: {f(y) == x : B} = Equal.trans(B,f(y),f(j(x)),x,Equal.cong(A,B,f,y,j(x),hy),split)
      Equal.trans(C,m(x),m(f(y)),n(x),
        Equal.sym(C,m(f(y)),m(x),Equal.cong(B,C,m,f(y),x,eq)),
        Equal.trans(C,m(f(y)),n(f(y)),n(x),same(y),Equal.cong(B,C,n,f(y),x,eq)))

def function(-A: Data, -B: Data, -C: Data,
             +f: Fn.Code<A,B>, +j: Fn.Code<B,A>, +m: Fn.Code<B,C>, +n: Fn.Code<B,C>,
             rj: Fn.Realizes(B,A,j), split: Fn.Same(B,B,Fn.compose(B,A,B,j,f),Fn.identity(B)),
             same: Fn.Same(A,C,Fn.compose(A,B,C,f,m),Fn.compose(A,B,C,f,n))) -> Fn.Same(B,C,m,n):
  match f j m n:
    case Fn.Code{ff} Fn.Code{jj} Fn.Code{mm} Fn.Code{nn}:
      x => step(A,B,C,ff,jj,mm,nn,x,split(x),same,rj(x))

def graph(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
          +f: Graph.Code<V,E,W,F>, +j: Graph.Code<W,F,V,E>,
          +m: Graph.Code<W,F,U,G>, +n: Graph.Code<W,F,U,G>,
          rj: Graph.Realizes(W,F,V,E,j),
          split: Graph.Same(W,F,W,F,Graph.compose(W,F,V,E,W,F,j,f),Graph.identity(W,F)),
          same: Graph.Same(V,E,U,G,Graph.compose(V,E,W,F,U,G,f,m),Graph.compose(V,E,W,F,U,G,f,n))) ->
    Graph.Same(W,F,U,G,m,n):
  match f j m n:
    case Graph.Code{fv,fe} Graph.Code{jv,je} Graph.Code{mv,me} Graph.Code{nv,ne}:
      match rj:
        case (rv,re):
          match split:
            case (sv,se):
              match same:
                case (ev,ee):
                  (function(V,W,U,fv,jv,mv,nv,rv,sv,ev),function(E,F,G,fe,je,me,ne,re,se,ee))
