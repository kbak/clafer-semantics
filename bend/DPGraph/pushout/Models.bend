import Base
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../restriction/Model.bend as Model

# Abstract B.5 model restriction: agreement compares every retained action,
# never merely reductions, declaration indices, or satisfaction certificates.
# Semantic carriers are independent of the syntax/carrier types.
# [impl->req~dpgraph-pushout-data~1]
# [impl->req~dpgraph-model-reduct~1]
type Compatible<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                -X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                -ls: Graph.Shape<V,E>, -rs: Graph.Shape<W,F>, -omega: Graph.Shape<U,G>,
                -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
                -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
                -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                -fc: Graph.Code<X,Y,V,E>, -jc: Graph.Code<X,Y,W,F>> is Type:
  Compatible{left: Model.Model<S,A,R,arity,V,E,U,G,ls,omega,P,meaning>,
             right: Model.Model<S,A,R,arity,W,F,U,G,rs,omega,Q,meaning>,
             agreement: Graph.Same(X,Y,U,G,
               Graph.compose(X,Y,V,E,U,G,fc,Model.underlying(S,A,R,arity,V,E,U,G,ls,omega,P,meaning,left)),
               Graph.compose(X,Y,W,F,U,G,jc,Model.underlying(S,A,R,arity,W,F,U,G,rs,omega,Q,meaning,right)))}

# The actual whole reduct models, with equality of their full map actions.
type Restricted<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                -X: Data, -Y: Data, -U: Data, -G: Data, -source: Graph.Shape<X,Y>, -omega: Graph.Shape<U,G>,
                -P: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type,
                -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type> is Type:
  Restricted{left: Model.Model<S,A,R,arity,X,Y,U,G,source,omega,P,meaning>,
             right: Model.Model<S,A,R,arity,X,Y,U,G,source,omega,P,meaning>,
             same: Model.Same(S,A,R,arity,X,Y,U,G,source,omega,P,meaning,left,right)}

# [proof->req~dpgraph-pushout-data~1]
# [proof->req~dpgraph-model-reduct~1]
def restrict(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                -X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                +source: Graph.Shape<X,Y>, +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +omega: Graph.Shape<U,G>,
                -D: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type,
                -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
                -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
                -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                f: Diagram.Hom<S,A,R,arity,X,Y,V,E,source,ls,D,P>,
                j: Diagram.Hom<S,A,R,arity,X,Y,W,F,source,rs,D,Q>,
                models: Compatible<S,A,R,arity,X,Y,V,E,W,F,U,G,ls,rs,omega,P,Q,meaning,
                  Diagram.underlying(S,A,R,arity,X,Y,V,E,source,ls,D,P,f),
                  Diagram.underlying(S,A,R,arity,X,Y,W,F,source,rs,D,Q,j)>) ->
    Restricted<S,A,R,arity,X,Y,U,G,source,omega,D,meaning>:
  match f j models:
    case Diagram.Hom{fc,fv,fp} Diagram.Hom{jc,jv,jp} Compatible{left,right,agreement}:
      match left right:
        case Model.Model{lc,lv,lh} Model.Model{rc,rv,rh}:
          Restricted{
            Model.Model{Graph.compose(X,Y,V,E,U,G,fc,lc),
              Graph.valid_compose(X,Y,V,E,U,G,source,ls,omega,fc,lc,fv,lv),
              Model.restrict_holds(S,A,R,arity,X,Y,V,E,U,G,source,ls,D,P,meaning,fc,lc,fp,lh)},
            Model.Model{Graph.compose(X,Y,W,F,U,G,jc,rc),
              Graph.valid_compose(X,Y,W,F,U,G,source,rs,omega,jc,rc,jv,rv),
              Model.restrict_holds(S,A,R,arity,X,Y,W,F,U,G,source,rs,D,Q,meaning,jc,rc,jp,rh)},
            agreement}

def left_code(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                -X: Data, -Y: Data, -U: Data, -G: Data, -source: Graph.Shape<X,Y>, -omega: Graph.Shape<U,G>,
                -P: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type,
                -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                pair: Restricted<S,A,R,arity,X,Y,U,G,source,omega,P,meaning>) -> Graph.Code<X,Y,U,G>:
  match pair:
    case Restricted{left,right,same}:
      Model.underlying(S,A,R,arity,X,Y,U,G,source,omega,P,meaning,left)

def right_code(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                -X: Data, -Y: Data, -U: Data, -G: Data, -source: Graph.Shape<X,Y>, -omega: Graph.Shape<U,G>,
                -P: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type,
                -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                pair: Restricted<S,A,R,arity,X,Y,U,G,source,omega,P,meaning>) -> Graph.Code<X,Y,U,G>:
  match pair:
    case Restricted{left,right,same}:
      Model.underlying(S,A,R,arity,X,Y,U,G,source,omega,P,meaning,right)

def left_expected(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                -X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                -ls: Graph.Shape<V,E>, -rs: Graph.Shape<W,F>, -omega: Graph.Shape<U,G>,
                -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
                -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
                -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, models: Compatible<S,A,R,arity,X,Y,V,E,W,F,U,G,ls,rs,omega,P,Q,meaning,fc,jc>) -> Graph.Code<X,Y,U,G>:
  match models:
    case Compatible{left,right,agreement}:
      Graph.compose(X,Y,V,E,U,G,fc,Model.underlying(S,A,R,arity,V,E,U,G,ls,omega,P,meaning,left))

def right_expected(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                -X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                -ls: Graph.Shape<V,E>, -rs: Graph.Shape<W,F>, -omega: Graph.Shape<U,G>,
                -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
                -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
                -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, models: Compatible<S,A,R,arity,X,Y,V,E,W,F,U,G,ls,rs,omega,P,Q,meaning,fc,jc>) -> Graph.Code<X,Y,U,G>:
  match models:
    case Compatible{left,right,agreement}:
      Graph.compose(X,Y,W,F,U,G,jc,Model.underlying(S,A,R,arity,W,F,U,G,rs,omega,Q,meaning,right))

# [proof->req~dpgraph-model-reduct~1]
def restrict_left(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                -X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                +source: Graph.Shape<X,Y>, +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +omega: Graph.Shape<U,G>,
                -D: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type,
                -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
                -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
                -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                f: Diagram.Hom<S,A,R,arity,X,Y,V,E,source,ls,D,P>,
                j: Diagram.Hom<S,A,R,arity,X,Y,W,F,source,rs,D,Q>,
                models: Compatible<S,A,R,arity,X,Y,V,E,W,F,U,G,ls,rs,omega,P,Q,meaning,
                  Diagram.underlying(S,A,R,arity,X,Y,V,E,source,ls,D,P,f),
                  Diagram.underlying(S,A,R,arity,X,Y,W,F,source,rs,D,Q,j)>) -> Graph.Same(X,Y,U,G,
    left_code(S,A,R,arity,X,Y,U,G,source,omega,D,meaning,restrict(S,A,R,arity,X,Y,V,E,W,F,U,G,source,ls,rs,omega,D,P,Q,meaning,f,j,models)),
    left_expected(S,A,R,arity,X,Y,V,E,W,F,U,G,ls,rs,omega,P,Q,meaning,Diagram.underlying(S,A,R,arity,X,Y,V,E,source,ls,D,P,f),Diagram.underlying(S,A,R,arity,X,Y,W,F,source,rs,D,Q,j),models)):
  match f j models:
    case Diagram.Hom{fc,fv,fp} Diagram.Hom{jc,jv,jp} Compatible{left,right,agreement}:
      match left right:
        case Model.Model{lc,lv,lh} Model.Model{rc,rv,rh}:
          Graph.refl(X,Y,U,G,Graph.compose(X,Y,V,E,U,G,fc,lc))

# [proof->req~dpgraph-model-reduct~1]
def restrict_right(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                -X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                +source: Graph.Shape<X,Y>, +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +omega: Graph.Shape<U,G>,
                -D: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type,
                -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
                -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
                -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                f: Diagram.Hom<S,A,R,arity,X,Y,V,E,source,ls,D,P>,
                j: Diagram.Hom<S,A,R,arity,X,Y,W,F,source,rs,D,Q>,
                models: Compatible<S,A,R,arity,X,Y,V,E,W,F,U,G,ls,rs,omega,P,Q,meaning,
                  Diagram.underlying(S,A,R,arity,X,Y,V,E,source,ls,D,P,f),
                  Diagram.underlying(S,A,R,arity,X,Y,W,F,source,rs,D,Q,j)>) -> Graph.Same(X,Y,U,G,
    right_code(S,A,R,arity,X,Y,U,G,source,omega,D,meaning,restrict(S,A,R,arity,X,Y,V,E,W,F,U,G,source,ls,rs,omega,D,P,Q,meaning,f,j,models)),
    right_expected(S,A,R,arity,X,Y,V,E,W,F,U,G,ls,rs,omega,P,Q,meaning,Diagram.underlying(S,A,R,arity,X,Y,V,E,source,ls,D,P,f),Diagram.underlying(S,A,R,arity,X,Y,W,F,source,rs,D,Q,j),models)):
  match f j models:
    case Diagram.Hom{fc,fv,fp} Diagram.Hom{jc,jv,jp} Compatible{left,right,agreement}:
      match left right:
        case Model.Model{lc,lv,lh} Model.Model{rc,rv,rh}:
          Graph.refl(X,Y,U,G,Graph.compose(X,Y,W,F,U,G,jc,rc))
