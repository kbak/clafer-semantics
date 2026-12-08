import Base
import ./Function.bend as Fn
import ./Graph.bend as Graph

# SoSyM Appendix 2 Definitions 7–9. A typed formula is indexed by its symbol
# and retains its entire arity binding, including isolated vertices and edges.
def Extensional(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
                -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type) -> Type:
  @+p: S -> @+b: Graph.Code<A(p),R(p),V,E> -> @+c: Graph.Code<A(p),R(p),V,E> ->
    Graph.Same(A(p),R(p),V,E,b,c) -> P(p,b) -> P(p,c)

# [impl->req~dpgraph-core~1]
type Object<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data> is Type:
  Object{shape: Graph.Shape<V,E>, endpoints: Graph.ShapeValid(V,E,shape),
         -declares: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         respects: Extensional(S,A,R,V,E,declares)}

# Membership is restricted to well-formed full bindings. Erased descriptions
# and predicate annotations alone cannot supply a declaration certificate.
def Declared(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data,
             -shape: Graph.Shape<V,E>, -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
             -p: S, -b: Graph.Code<A(p),R(p),V,E>) -> Type:
  Graph.Valid(A(p),R(p),V,E,arity(p),shape,b) & P(p,b)

# [impl->req~dpgraph-morphisms~1]
type Hom<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>,
         -V: Data, -E: Data, -W: Data, -F: Data,
         -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type> is Type:
  Hom{+code: Graph.Code<V,E,W,F>, valid: Graph.Valid(V,E,W,F,source,target,code),
      preserves: @+p: S -> @+b: Graph.Code<A(p),R(p),V,E> ->
        Declared(S,A,R,arity,V,E,source,P,p,b) ->
        Declared(S,A,R,arity,W,F,target,Q,p,Graph.compose(A(p),R(p),V,E,W,F,b,code))}

def Same(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>,
         -V: Data, -E: Data, -W: Data, -F: Data,
         -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
         f: Hom<S,A,R,arity,V,E,W,F,source,target,P,Q>,
         g: Hom<S,A,R,arity,V,E,W,F,source,target,P,Q>) -> Type:
  match f g:
    case Hom{fc,fv,fp} Hom{gc,gv,gp}:
      Graph.Same(V,E,W,F,fc,gc)

def identity_preserves(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                       -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data,
                       -shape: Graph.Shape<V,E>, -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
                       +p: S, +b: Graph.Code<A(p),R(p),V,E>, dec: Declared(S,A,R,arity,V,E,shape,P,p,b)) ->
    Declared(S,A,R,arity,V,E,shape,P,p,Graph.compose(A(p),R(p),V,E,V,E,b,Graph.identity(V,E))):
  match b:
    case Graph.Code{Fn.Code{v},Fn.Code{e}}:
      dec

def identity(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data,
             +shape: Graph.Shape<V,E>, -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type) ->
    Hom<S,A,R,arity,V,E,V,E,shape,shape,P,P>:
  Hom{Graph.identity(V,E),Graph.valid_identity(V,E,shape),
      p => b => dec => identity_preserves(S,A,R,arity,V,E,shape,P,p,b,dec)}

def compose_preserves(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                      -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                      -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                      -source: Graph.Shape<V,E>, -middle: Graph.Shape<W,F>, -target: Graph.Shape<U,G>,
                      -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
                      -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
                      -T: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                      +fc: Graph.Code<V,E,W,F>, +gc: Graph.Code<W,F,U,G>,
                      fp: @+p: S -> @+b: Graph.Code<A(p),R(p),V,E> -> Declared(S,A,R,arity,V,E,source,P,p,b) ->
                        Declared(S,A,R,arity,W,F,middle,Q,p,Graph.compose(A(p),R(p),V,E,W,F,b,fc)),
                      gp: @+p: S -> @+b: Graph.Code<A(p),R(p),W,F> -> Declared(S,A,R,arity,W,F,middle,Q,p,b) ->
                        Declared(S,A,R,arity,U,G,target,T,p,Graph.compose(A(p),R(p),W,F,U,G,b,gc)),
                      +p: S, +b: Graph.Code<A(p),R(p),V,E>, dec: Declared(S,A,R,arity,V,E,source,P,p,b)) ->
    Declared(S,A,R,arity,U,G,target,T,p,Graph.compose(A(p),R(p),V,E,U,G,b,Graph.compose(V,E,W,F,U,G,fc,gc))):
  match fc gc b:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{gv},Fn.Code{ge}} Graph.Code{Fn.Code{bv},Fn.Code{be}}:
      gp(p,Graph.compose(A(p),R(p),V,E,W,F,b,fc),fp(p,b,dec))

# [impl->req~dpgraph-category~1]
def compose(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
            -arity: @p: S -> Graph.Shape<A(p),R(p)>,
            -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
            +source: Graph.Shape<V,E>, +middle: Graph.Shape<W,F>, +target: Graph.Shape<U,G>,
            -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
            -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
            -T: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
            f: Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>,
            g: Hom<S,A,R,arity,W,F,U,G,middle,target,Q,T>) ->
    Hom<S,A,R,arity,V,E,U,G,source,target,P,T>:
  match f g:
    case Hom{fc,fv,fp} Hom{gc,gv,gp}:
      Hom{Graph.compose(V,E,W,F,U,G,fc,gc),Graph.valid_compose(V,E,W,F,U,G,source,middle,target,fc,gc,fv,gv),
          p => b => dec => compose_preserves(S,A,R,arity,V,E,W,F,U,G,source,middle,target,P,Q,T,fc,gc,fp,gp,p,b,dec)}

# Type of the declaration obtained through a bundled morphism.
def Preserved(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
              -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data,
              -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>,
              -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
              -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
              f: Hom<S,A,R,arity,V,E,W,F,source,target,P,Q>, -p: S, -b: Graph.Code<A(p),R(p),V,E>) -> Type:
  match f:
    case Hom{fc,fv,fp}:
      Declared(S,A,R,arity,W,F,target,Q,p,Graph.compose(A(p),R(p),V,E,W,F,b,fc))

# A fixed signature also certifies the endpoint functions of every arity.
type Signature<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
               -arity: @p: S -> Graph.Shape<A(p),R(p)>> is Type:
  Signature{arities: @+p: S -> (&shape: Graph.Shape<A(p),R(p)> ->
    ({shape == arity(p) : Graph.Shape<A(p),R(p)>} & Graph.ShapeValid(A(p),R(p),shape)))}

def underlying(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
               -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data,
               -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>,
               -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
               -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
               f: Hom<S,A,R,arity,V,E,W,F,source,target,P,Q>) -> Graph.Code<V,E,W,F>:
  match f:
    case Hom{code,valid,preserves}:
      code

# Object-level interface: the unbundled laws above instantiate at precisely
# these certified graphs and extensional declaration predicates.
def Between(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
            -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -W: Data, -F: Data,
            source: Object<S,A,R,V,E>, target: Object<S,A,R,W,F>) -> Type:
  match source target:
    case Object{ss,sv,P,pe} Object{ts,tv,Q,qe}:
      Hom<S,A,R,arity,V,E,W,F,ss,ts,P,Q>
