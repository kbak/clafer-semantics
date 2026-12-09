import Base
import ../semantic/Graph.bend as Graph

# Supplied carrier universal property, over every vertex and edge action.
# The two live uses certify the same mediator; the two factorization uses
# assert the same equations. No affine evidence is implicitly copied.
# [impl->req~dpgraph-pushout-universal~1]
type Mediation<-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data,
               -point: Graph.Shape<U,G>, -target: Graph.Shape<Z,H>,
               -lc: Graph.Code<V,E,U,G>, -rc: Graph.Code<W,F,U,G>,
               -dl: Graph.Code<V,E,Z,H>, -dr: Graph.Code<W,F,Z,H>> is Type:
  Mediation{+code: Graph.Code<U,G,Z,H>,
    retained: Graph.Valid(U,G,Z,H,point,target,code),
    translated: Graph.Valid(U,G,Z,H,point,target,code),
    left: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,code),dl),
    right: Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,code),dr),
    left_transport: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,code),dl),
    right_transport: Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,code),dr),
    unique: @+candidate: Graph.Code<U,G,Z,H> -> Graph.Valid(U,G,Z,H,point,target,candidate) ->
      Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,candidate),dl) ->
      Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,candidate),dr) ->
      Graph.Same(U,G,Z,H,candidate,code)}

# Derived from SoSyM B.4 Definitions 9–10: the target graph is arbitrary;
# the universal property of this particular carrier is an explicit premise.
def UniversalAt(-X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data,
                  +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
                  +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>,
                  +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>) -> Type:
  Graph.ShapeValid(Z,H,target) ->
  @+dl: Graph.Code<V,E,Z,H> -> @+dr: Graph.Code<W,F,Z,H> ->
  (Graph.Valid(V,E,Z,H,ls,target,dl) & Graph.Valid(V,E,Z,H,ls,target,dl)) ->
  (Graph.Valid(W,F,Z,H,rs,target,dr) & Graph.Valid(W,F,Z,H,rs,target,dr)) ->
  (Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,fc,dl),Graph.compose(X,Y,W,F,Z,H,jc,dr)) &
   Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,fc,dl),Graph.compose(X,Y,W,F,Z,H,jc,dr))) ->
  Mediation<V,E,W,F,U,G,Z,H,point,target,lc,rc,dl,dr>

# A supplied, certified carrier cocone together with its complete property.
# [impl->req~dpgraph-pushout-universal~1]
type Universal<-X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
               -ls: Graph.Shape<V,E>, -rs: Graph.Shape<W,F>, -point: Graph.Shape<U,G>,
               -fc: Graph.Code<X,Y,V,E>, -jc: Graph.Code<X,Y,W,F>,
               -lc: Graph.Code<V,E,U,G>, -rc: Graph.Code<W,F,U,G>> is Type:
  Universal{endpoints: Graph.ShapeValid(U,G,point),
    left_valid: Graph.Valid(V,E,U,G,ls,point,lc), right_valid: Graph.Valid(W,F,U,G,rs,point,rc),
    square: Graph.Same(X,Y,U,G,Graph.compose(X,Y,V,E,U,G,fc,lc),Graph.compose(X,Y,W,F,U,G,jc,rc)),
    descend: @-Z: Data -> @-H: Data -> @+target: Graph.Shape<Z,H> ->
      UniversalAt(X,Y,V,E,W,F,U,G,Z,H,ls,rs,point,target,fc,jc,lc,rc)}

# [proof->req~dpgraph-pushout-universal~1]
def descend(-X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data,
               +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
               +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>,
               +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
               universal: Universal<X,Y,V,E,W,F,U,G,ls,rs,point,fc,jc,lc,rc>) -> UniversalAt(X,Y,V,E,W,F,U,G,Z,H,ls,rs,point,target,fc,jc,lc,rc):
  match universal:
    case Universal{endpoints,lv,rv,square,descend}:
      descend(Z,H,target)
