import Base
import ./Hom.bend as Hom
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/restriction/Model.bend as Model

# B.5 restriction, after forgetting the adopted metadata-preserving structure.
# This is the existing DP reduct, including its declaration/satisfaction proof.
# [impl->req~formalcd-morphisms~1]
# [impl->req~dpgraph-model-reduct~1]
def reduct(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
           -arity: @p: S -> Graph.Shape<A(p),R(p)>,
           -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Id: Data,
           +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>, +omega: Graph.Shape<U,G>,
           -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
           -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
           -source_metadata: Metadata.Code<V,E,Id>, -target_metadata: Metadata.Code<W,F,Id>,
           -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
           f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata>,
           m: Model.Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning>) ->
    Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>:
  Model.reduct(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,
    Hom.forget(S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata,f),m)

# [impl->req~formalcd-morphisms~1]
def Models(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
           -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -U: Data, -G: Data,
           -source: Graph.Shape<V,E>, -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
           interpretation: Semantics.Interpretation<S,A,R,U,G>) -> Type:
  match interpretation:
    case Semantics.Interpretation{omega,endpoints,meaning,respects}:
      Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>

# An explicit interpretation supplies the same semantic graph and meanings to
# both model spaces; no class-diagram validity proof is used as satisfaction.
# [proof->req~formalcd-morphisms~1]
# [proof->req~dpgraph-model-reduct~1]
def interpreted(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Id: Data,
                +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>,
                -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
                -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
                -source_metadata: Metadata.Code<V,E,Id>, -target_metadata: Metadata.Code<W,F,Id>,
                f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata>,
                interpretation: Semantics.Interpretation<S,A,R,U,G>,
                m: Models(S,A,R,arity,W,F,U,G,target,Q,interpretation)) -> Models(S,A,R,arity,V,E,U,G,source,P,interpretation):
  match interpretation:
    case Semantics.Interpretation{omega,endpoints,meaning,respects}:
      reduct(S,A,R,arity,V,E,W,F,U,G,Id,source,target,omega,P,Q,source_metadata,target_metadata,meaning,f,m)

# [proof->req~formalcd-morphisms~1]
def map(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
        -arity: @p: S -> Graph.Shape<A(p),R(p)>,
        -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Id: Data,
        +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>, +omega: Graph.Shape<U,G>,
        -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
        -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
        -source_metadata: Metadata.Code<V,E,Id>, -target_metadata: Metadata.Code<W,F,Id>,
        -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
        f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata>,
        m: Model.Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning>) ->
    Graph.Same(V,E,U,G,
      Model.underlying(S,A,R,arity,V,E,U,G,source,omega,P,meaning,reduct(S,A,R,arity,V,E,W,F,U,G,Id,source,target,omega,P,Q,source_metadata,target_metadata,meaning,f,m)),
      Graph.compose(V,E,W,F,U,G,Hom.code(S,A,R,arity,V,E,W,F,Id,source,target,P,Q,source_metadata,target_metadata,f),
        Model.underlying(S,A,R,arity,W,F,U,G,target,omega,Q,meaning,m))):
  match f m:
    case Hom.Hom{Diagram.Hom{fc,fv,fp},fm} Model.Model{mc,mv,mh}:
      Graph.refl(V,E,U,G,Graph.compose(V,E,W,F,U,G,fc,mc))

# [proof->req~formalcd-morphisms~1]
def identity(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
             -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -U: Data, -G: Data, -Id: Data,
             +source: Graph.Shape<V,E>, +omega: Graph.Shape<U,G>,
             -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
             +metadata: Metadata.Code<V,E,Id>, -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
             m: Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>) ->
    Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,
      reduct(S,A,R,arity,V,E,V,E,U,G,Id,source,source,omega,P,P,metadata,metadata,meaning,Hom.identity(S,A,R,arity,V,E,Id,source,P,metadata),m),m):
  match m:
    case Model.Model{mc,mv,mh}: Graph.identity_left(V,E,U,G,mc)

# [proof->req~formalcd-morphisms~1]
def composition(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                -arity: @p: S -> Graph.Shape<A(p),R(p)>,
                -V: Data, -E: Data, -W: Data, -F: Data, -X: Data, -Y: Data, -U: Data, -G: Data, -Id: Data,
                +source: Graph.Shape<V,E>, +middle: Graph.Shape<W,F>, +target: Graph.Shape<X,Y>, +omega: Graph.Shape<U,G>,
                -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
                -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
                -T: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type,
                +sm: Metadata.Code<V,E,Id>, +mm: Metadata.Code<W,F,Id>, +tm: Metadata.Code<X,Y,Id>,
                -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
                f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>,
                g: Hom.Hom<S,A,R,arity,W,F,X,Y,Id,middle,target,Q,T,mm,tm>,
                m: Model.Model<S,A,R,arity,X,Y,U,G,target,omega,T,meaning>) ->
    Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,
      reduct(S,A,R,arity,V,E,X,Y,U,G,Id,source,target,omega,P,T,sm,tm,meaning,
        Hom.compose(S,A,R,arity,V,E,W,F,X,Y,Id,source,middle,target,P,Q,T,sm,mm,tm,f,g),m),
      reduct(S,A,R,arity,V,E,W,F,U,G,Id,source,middle,omega,P,Q,sm,mm,meaning,f,
        reduct(S,A,R,arity,W,F,X,Y,U,G,Id,middle,target,omega,Q,T,mm,tm,meaning,g,m))):
  match f g m:
    case Hom.Hom{Diagram.Hom{fc,fv,fp},fm} Hom.Hom{Diagram.Hom{gc,gv,gp},gm} Model.Model{mc,mv,mh}:
      Graph.associative(V,E,W,F,X,Y,U,G,fc,gc,mc)
