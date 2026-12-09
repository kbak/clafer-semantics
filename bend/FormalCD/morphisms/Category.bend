import Base
import ./Hom.bend as Hom
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# [proof->req~formalcd-morphisms~1]
def refl(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>,
         -V: Data, -E: Data,
         -W: Data, -F: Data,
         -Id: Data,
         +source: Graph.Shape<V,E>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         +sm: Metadata.Code<V,E,Id>,
         +middle: Graph.Shape<W,F>,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
         +mm: Metadata.Code<W,F,Id>,
         f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>) ->
    Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f,f):
  match f:
    case Hom.Hom{Diagram.Hom{fc,fv,fp},fm}: Graph.refl(V,E,W,F,fc)

# [proof->req~formalcd-morphisms~1]
def sym(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>,
         -V: Data, -E: Data,
         -W: Data, -F: Data,
         -Id: Data,
         +source: Graph.Shape<V,E>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         +sm: Metadata.Code<V,E,Id>,
         +middle: Graph.Shape<W,F>,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
         +mm: Metadata.Code<W,F,Id>,
         f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>,
         g: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>,
         eq: Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f,g)) ->
    Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,g,f):
  match f g:
    case Hom.Hom{Diagram.Hom{fc,fv,fp},fm} Hom.Hom{Diagram.Hom{gc,gv,gp},gm}: Graph.sym(V,E,W,F,fc,gc,eq)

# [proof->req~formalcd-morphisms~1]
def trans(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>,
         -V: Data, -E: Data,
         -W: Data, -F: Data,
         -Id: Data,
         +source: Graph.Shape<V,E>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         +sm: Metadata.Code<V,E,Id>,
         +middle: Graph.Shape<W,F>,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
         +mm: Metadata.Code<W,F,Id>,
         f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>,
         g: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>,
         h: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>,
         fg: Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f,g),
         gh: Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,g,h)) ->
    Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f,h):
  match f g h:
    case Hom.Hom{Diagram.Hom{fc,fv,fp},fm} Hom.Hom{Diagram.Hom{gc,gv,gp},gm} Hom.Hom{Diagram.Hom{hc,hv,hp},hm}: Graph.trans(V,E,W,F,fc,gc,hc,fg,gh)

# [proof->req~formalcd-morphisms~1]
def ext_map(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>,
         -V: Data, -E: Data,
         -W: Data, -F: Data,
         -Id: Data,
         +source: Graph.Shape<V,E>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         +sm: Metadata.Code<V,E,Id>,
         +middle: Graph.Shape<W,F>,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
         +mm: Metadata.Code<W,F,Id>,
         f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>,
         g: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>,
         eq: Graph.Same(V,E,W,F,Hom.code(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f),Hom.code(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,g))) ->
    Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f,g):
  eq

# [proof->req~formalcd-morphisms~1]
def ext_dp(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>,
         -V: Data, -E: Data,
         -W: Data, -F: Data,
         -Id: Data,
         +source: Graph.Shape<V,E>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         +sm: Metadata.Code<V,E,Id>,
         +middle: Graph.Shape<W,F>,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
         +mm: Metadata.Code<W,F,Id>,
         f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>,
         g: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>,
         eq: Diagram.Same(S,A,R,arity,V,E,W,F,source,middle,P,Q,Hom.forget(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f),Hom.forget(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,g))) ->
    Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f,g):
  match f g:
    case Hom.Hom{Diagram.Hom{fc,fv,fp},fm} Hom.Hom{Diagram.Hom{gc,gv,gp},gm}: eq

# [proof->req~formalcd-morphisms~1]
def identity_left(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>,
         -V: Data, -E: Data,
         -W: Data, -F: Data,
         -Id: Data,
         +source: Graph.Shape<V,E>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         +sm: Metadata.Code<V,E,Id>,
         +middle: Graph.Shape<W,F>,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
         +mm: Metadata.Code<W,F,Id>,
         f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>) ->
    Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,Hom.compose(S,A,R,arity,V,E,V,E,W,F,Id,source,source,middle,P,P,Q,sm,sm,mm,Hom.identity(S,A,R,arity,V,E,Id,source,P,sm),f),f):
  match f:
    case Hom.Hom{Diagram.Hom{fc,fv,fp},fm}: Graph.identity_left(V,E,W,F,fc)

# [proof->req~formalcd-morphisms~1]
def identity_right(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>,
         -V: Data, -E: Data,
         -W: Data, -F: Data,
         -Id: Data,
         +source: Graph.Shape<V,E>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         +sm: Metadata.Code<V,E,Id>,
         +middle: Graph.Shape<W,F>,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
         +mm: Metadata.Code<W,F,Id>,
         f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>) ->
    Hom.Same(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,Hom.compose(S,A,R,arity,V,E,W,F,W,F,Id,source,middle,middle,P,Q,Q,sm,mm,mm,f,Hom.identity(S,A,R,arity,W,F,Id,middle,Q,mm)),f):
  match f:
    case Hom.Hom{Diagram.Hom{fc,fv,fp},fm}: Graph.identity_right(V,E,W,F,fc)

# [proof->req~formalcd-morphisms~1]
def associative(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>,
         -V: Data, -E: Data,
         -W: Data, -F: Data,
         -U: Data, -G: Data,
         -X: Data, -Y: Data,
         -Id: Data,
         +source: Graph.Shape<V,E>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         +sm: Metadata.Code<V,E,Id>,
         +middle: Graph.Shape<W,F>,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
         +mm: Metadata.Code<W,F,Id>,
         +target: Graph.Shape<U,G>,
         -T: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
         +tm: Metadata.Code<U,G,Id>,
         +last: Graph.Shape<X,Y>,
         -L: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type,
         +lm: Metadata.Code<X,Y,Id>,
         f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>,
         g: Hom.Hom<S,A,R,arity,W,F,U,G,Id,middle,target,Q,T,mm,tm>,
         h: Hom.Hom<S,A,R,arity,U,G,X,Y,Id,target,last,T,L,tm,lm>) ->
    Hom.Same(S,A,R,arity,V,E,X,Y,Id,source,last,P,L,sm,lm,Hom.compose(S,A,R,arity,V,E,U,G,X,Y,Id,source,target,last,P,T,L,sm,tm,lm,Hom.compose(S,A,R,arity,V,E,W,F,U,G,Id,source,middle,target,P,Q,T,sm,mm,tm,f,g),h),Hom.compose(S,A,R,arity,V,E,W,F,X,Y,Id,source,middle,last,P,Q,L,sm,mm,lm,f,Hom.compose(S,A,R,arity,W,F,U,G,X,Y,Id,middle,target,last,Q,T,L,mm,tm,lm,g,h))):
  match f g h:
    case Hom.Hom{Diagram.Hom{fc,fv,fp},fm} Hom.Hom{Diagram.Hom{gc,gv,gp},gm} Hom.Hom{Diagram.Hom{hc,hv,hp},hm}: Graph.associative(V,E,W,F,U,G,X,Y,fc,gc,hc)

# [proof->req~formalcd-morphisms~1]
def forget_identity(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>,
         -V: Data, -E: Data,
         -Id: Data,
         +source: Graph.Shape<V,E>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         +sm: Metadata.Code<V,E,Id>) ->
    Diagram.Same(S,A,R,arity,V,E,V,E,source,source,P,P,Hom.forget(S,A,R,arity,V,E,V,E,Id,source,source,P,P,sm,sm,Hom.identity(S,A,R,arity,V,E,Id,source,P,sm)),Diagram.identity(S,A,R,arity,V,E,source,P)):
  Graph.refl(V,E,V,E,Graph.identity(V,E))

# [proof->req~formalcd-morphisms~1]
def forget_compose(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
         -arity: @p: S -> Graph.Shape<A(p),R(p)>,
         -V: Data, -E: Data,
         -W: Data, -F: Data,
         -U: Data, -G: Data,
         -Id: Data,
         +source: Graph.Shape<V,E>,
         -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
         +sm: Metadata.Code<V,E,Id>,
         +middle: Graph.Shape<W,F>,
         -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type,
         +mm: Metadata.Code<W,F,Id>,
         +target: Graph.Shape<U,G>,
         -T: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type,
         +tm: Metadata.Code<U,G,Id>,
         f: Hom.Hom<S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm>,
         g: Hom.Hom<S,A,R,arity,W,F,U,G,Id,middle,target,Q,T,mm,tm>) ->
    Diagram.Same(S,A,R,arity,V,E,U,G,source,target,P,T,Hom.forget(S,A,R,arity,V,E,U,G,Id,source,target,P,T,sm,tm,Hom.compose(S,A,R,arity,V,E,W,F,U,G,Id,source,middle,target,P,Q,T,sm,mm,tm,f,g)),Diagram.compose(S,A,R,arity,V,E,W,F,U,G,source,middle,target,P,Q,T,Hom.forget(S,A,R,arity,V,E,W,F,Id,source,middle,P,Q,sm,mm,f),Hom.forget(S,A,R,arity,W,F,U,G,Id,middle,target,Q,T,mm,tm,g))):
  match f g:
    case Hom.Hom{Diagram.Hom{fc,fv,fp},fm} Hom.Hom{Diagram.Hom{gc,gv,gp},gm}: Graph.refl(V,E,U,G,Graph.compose(V,E,W,F,U,G,fc,gc))

