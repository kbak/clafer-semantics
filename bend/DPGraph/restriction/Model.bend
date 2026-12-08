import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics

# SoSyM Appendix 2 (legacy B.5), satisfaction and Theorem 3, PDF p.31.
# All declared full bindings are quantified; no enumeration is involved.
# [impl->req~dpgraph-interpretation~1]
def IsModel(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
            -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -U: Data, -G: Data,
            -source: Graph.Shape<V,E>,
            -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
            -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
            +m: Graph.Code<V,E,U,G>) -> Type:
  @+p: S -> @+b: Graph.Code<A(p),R(p),V,E> ->
    Diagram.Declared(S,A,R,arity,V,E,source,P,p,b) ->
    Semantics.CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b,m)

# [impl->req~dpgraph-model-reduct~1]
type Model<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
           -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -U: Data, -G: Data,
           -source: Graph.Shape<V,E>, -omega: Graph.Shape<U,G>,
           -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
           -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type> is Type:
  Model{+code: Graph.Code<V,E,U,G>, valid: Graph.Valid(V,E,U,G,source,omega,code),
        holds: IsModel(S,A,R,arity,V,E,U,G,source,P,meaning,code)}

def underlying(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
               -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -U: Data, -G: Data,
               -source: Graph.Shape<V,E>, -omega: Graph.Shape<U,G>,
               -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
               -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
               m: Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>) -> Graph.Code<V,E,U,G>:
  match m:
    case Model{code,valid,holds}:
      code

def Same(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -U: Data, -G: Data,
         -source: Graph.Shape<V,E>, -omega: Graph.Shape<U,G>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
         m: Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>,
         n: Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>) -> Type:
  match m n:
    case Model{mc,mv,mh} Model{nc,nv,nh}:
      Graph.Same(V,E,U,G,mc,nc)

# Preservation supplies the translated declaration; target satisfaction and
# associativity then give satisfaction of the original source declaration.
# [proof->req~dpgraph-model-reduct~1]
def restrict_holds(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                   -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                   -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                   -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>,
                   -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
                   -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
                   -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                   +fc: Graph.Code<V,E,W,F>, +mc: Graph.Code<W,F,U,G>,
                   fp: @+p: S -> @+b: Graph.Code<A(p),R(p),V,E> ->
                     Diagram.Declared(S,A,R,arity,V,E,source,P,p,b) ->
                     Diagram.Declared(S,A,R,arity,W,F,target,Q,p,Graph.compose(A(p),R(p),V,E,W,F,b,fc)),
                   hm: IsModel(S,A,R,arity,W,F,U,G,target,Q,meaning,mc)) ->
    IsModel(S,A,R,arity,V,E,U,G,source,P,meaning,Graph.compose(V,E,W,F,U,G,fc,mc)):
  p => b => dec => Semantics.translate_forward(S,A,R,V,E,W,F,U,G,meaning,p,b,fc,mc,
    hm(p,Graph.compose(A(p),R(p),V,E,W,F,b,fc),fp(p,b,dec)))

# [impl->req~dpgraph-model-reduct~1]
def reduct(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
           -arity: @p: S -> Graph.Shape<A(p),R(p)>,
           -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
           +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>, +omega: Graph.Shape<U,G>,
           -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
           -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
           -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
           f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,target,P,Q>,
           m: Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning>) ->
    Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>:
  match f m:
    case Diagram.Hom{fc,fv,fp} Model{mc,mv,mh}:
      Model{Graph.compose(V,E,W,F,U,G,fc,mc),
        Graph.valid_compose(V,E,W,F,U,G,source,target,omega,fc,mc,fv,mv),
        restrict_holds(S,A,R,arity,V,E,W,F,U,G,source,target,P,Q,meaning,fc,mc,fp,mh)}
