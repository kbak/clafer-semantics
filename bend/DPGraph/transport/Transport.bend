import Base
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../restriction/Model.bend as Model
import ./Cancel.bend as Cancel

# Derived from SoSyM Appendix 2 Definitions 9–10 and Theorem 3.
# Semantic equality compares complete maps, independently of certificates.
# [impl->req~model-reduct-injective~1]
# [proof->req~model-reduct-injective~1]
def injective(-S: Data,
              -A: @p: S -> Data,
              -R: @p: S -> Data,
              -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -V: Data,
              -E: Data,
              -W: Data,
              -F: Data,
              -U: Data,
              -G: Data,
              +source: Graph.Shape<V,E>,
              +target: Graph.Shape<W,F>,
              +omega: Graph.Shape<U,G>,
              -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
              -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
              -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
              f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,target,P,Q>,
              j: Diagram.Hom<S,A,R,arity,W,F,V,E,target,source,Q,P>,
              split: Graph.Same(W,F,W,F,Graph.compose(W,F,V,E,W,F,Diagram.underlying(S,A,R,arity,W,F,V,E,target,source,Q,P,j),Diagram.underlying(S,A,R,arity,V,E,W,F,source,target,P,Q,f)),Graph.identity(W,F)),
              m: Model.Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning>,
              n: Model.Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning>,
              same: Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,Model.reduct(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,f,m),Model.reduct(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,f,n))) ->
    Model.Same(S,A,R,arity,W,F,U,G,target,omega,Q,meaning,m,n):
  match f j m n:
    case Diagram.Hom{fc,fv,fp} Diagram.Hom{jc,jv,jp} Model.Model{mc,mv,mh} Model.Model{nc,nv,nh}:
      Cancel.graph(V,E,W,F,U,G,fc,jc,mc,nc,Graph.realizes(W,F,V,E,target,source,jc,jv),split,same)

# [impl->req~model-reduct-surjective~1]
# [proof->req~model-reduct-surjective~1]
def preimage(-S: Data,
             -A: @p: S -> Data,
             -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>,
             -V: Data,
             -E: Data,
             -W: Data,
             -F: Data,
             -U: Data,
             -G: Data,
             +source: Graph.Shape<V,E>,
             +target: Graph.Shape<W,F>,
             +omega: Graph.Shape<U,G>,
             -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
             -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
             -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
             f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,target,P,Q>,
             j: Diagram.Hom<S,A,R,arity,W,F,V,E,target,source,Q,P>,
             split: Graph.Same(V,E,V,E,Graph.compose(V,E,W,F,V,E,Diagram.underlying(S,A,R,arity,V,E,W,F,source,target,P,Q,f),Diagram.underlying(S,A,R,arity,W,F,V,E,target,source,Q,P,j)),Graph.identity(V,E)),
             m: Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>) ->
    &n: Model.Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning> -> Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,Model.reduct(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,f,n),m):
  match f j m:
    case Diagram.Hom{fc,fv,fp} Diagram.Hom{jc,jv,jp} Model.Model{mc,mv,mh}:
      (Model.reduct(S,A,R,arity,W,F,V,E,U,G,target,source,omega,Q,P,meaning,Diagram.Hom{jc,jv,jp},Model.Model{mc,mv,mh}),
       Graph.trans(V,E,U,G,
         Graph.compose(V,E,W,F,U,G,fc,Graph.compose(W,F,V,E,U,G,jc,mc)),
         Graph.compose(V,E,V,E,U,G,Graph.compose(V,E,W,F,V,E,fc,jc),mc),mc,
         Graph.sym(V,E,U,G,
           Graph.compose(V,E,V,E,U,G,Graph.compose(V,E,W,F,V,E,fc,jc),mc),
           Graph.compose(V,E,W,F,U,G,fc,Graph.compose(W,F,V,E,U,G,jc,mc)),
           Graph.associative(V,E,W,F,V,E,U,G,fc,jc,mc)),
         Graph.trans(V,E,U,G,
           Graph.compose(V,E,V,E,U,G,Graph.compose(V,E,W,F,V,E,fc,jc),mc),
           Graph.compose(V,E,V,E,U,G,Graph.identity(V,E),mc),mc,
           Graph.post_cong(V,E,V,E,U,G,Graph.compose(V,E,W,F,V,E,fc,jc),Graph.identity(V,E),mc,split),
           Graph.identity_left(V,E,U,G,mc))))
