import Base
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ./Bank.bend as Bank
import ./Union.bend as Union

# The carrier cocone is supplied. Neither its maps nor the two source maps
# are required to be injective. The full square includes isolated vertices.
# [impl->req~dpgraph-pushout-data~1]
type Carrier<-X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
             -ls: Graph.Shape<V,E>, -rs: Graph.Shape<W,F>, -fc: Graph.Code<X,Y,V,E>, -jc: Graph.Code<X,Y,W,F>> is Type:
  Carrier{+point: Graph.Shape<U,G>, endpoints: Graph.ShapeValid(U,G,point),
          +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
          lv: Graph.Valid(V,E,U,G,ls,point,lc) & Graph.Valid(V,E,U,G,ls,point,lc),
          rv: Graph.Valid(W,F,U,G,rs,point,rc) & Graph.Valid(W,F,U,G,rs,point,rc),
          condition: Graph.Same(X,Y,U,G,Graph.compose(X,Y,V,E,U,G,fc,lc),Graph.compose(X,Y,W,F,U,G,jc,rc))}

# A lifted cocone retains the actual declaration-preserving maps and explicit
# agreement with the supplied legs, rather than just their existence.
# [impl->req~dpgraph-pushout-data~1]
type Lifted<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
              -J: @p: S -> Data, -K: @p: S -> Data,
              -ls: Graph.Shape<V,E>, -rs: Graph.Shape<W,F>,
              -left: Bank.Code<S,A,R,V,E,J>, -right: Bank.Code<S,A,R,W,F,K>,
              -fc: Graph.Code<X,Y,V,E>, -jc: Graph.Code<X,Y,W,F>> is Type:
  Lifted{+point: Graph.Shape<U,G>, endpoints: Graph.ShapeValid(U,G,point),
         +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
         inl: Diagram.Hom<S,A,R,arity,V,E,U,G,ls,point,Bank.Member(S,A,R,V,E,J,left),Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)>,
         left_action: Graph.Same(V,E,U,G,Diagram.underlying(S,A,R,arity,V,E,U,G,ls,point,Bank.Member(S,A,R,V,E,J,left),Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),inl),lc),
         inr: Diagram.Hom<S,A,R,arity,W,F,U,G,rs,point,Bank.Member(S,A,R,W,F,K,right),Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)>,
         right_action: Graph.Same(W,F,U,G,Diagram.underlying(S,A,R,arity,W,F,U,G,rs,point,Bank.Member(S,A,R,W,F,K,right),Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),inr),rc),
         condition: Graph.Same(X,Y,U,G,Graph.compose(X,Y,V,E,U,G,fc,lc),Graph.compose(X,Y,W,F,U,G,jc,rc))}

# [proof->req~dpgraph-pushout-data~1]
def lift(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
              -J: @p: S -> Data, -K: @p: S -> Data,
              +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>,
              +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
              -fc: Graph.Code<X,Y,V,E>, -jc: Graph.Code<X,Y,W,F>,
            source_left: Bank.Valid(S,A,R,arity,V,E,J,ls,left), source_right: Bank.Valid(S,A,R,arity,W,F,K,rs,right),
            signatures: Diagram.Signature<S,A,R,arity> & Diagram.Signature<S,A,R,arity>,
            carrier: Carrier<X,Y,V,E,W,F,U,G,ls,rs,fc,jc>) -> Lifted<S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc>:
  match signatures:
    case (sl,sr):
      match carrier:
        case Carrier{+point,endpoints,+lc,+rc,lv,rv,condition}:
          match lv:
            case (ld,lp):
              match rv:
                case (rd,rp):
                  Lifted{point,endpoints,lc,rc,
                    Diagram.Hom{lc,ld,p => b => dec => Union.left_preserves(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,sl,lp,p,b,dec)},
                    Graph.refl(V,E,U,G,lc),
                    Diagram.Hom{rc,rd,p => b => dec => Union.right_preserves(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,sr,rp,p,b,dec)},
                    Graph.refl(W,F,U,G,rc),condition}

# [proof->req~dpgraph-pushout-data~1]
def object(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
              -J: @p: S -> Data, -K: @p: S -> Data,
              -ls: Graph.Shape<V,E>, -rs: Graph.Shape<W,F>,
              +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
              -fc: Graph.Code<X,Y,V,E>, -jc: Graph.Code<X,Y,W,F>, lifted: Lifted<S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc>) -> Diagram.Object<S,A,R,U,G>:
  match lifted:
    case Lifted{point,endpoints,lc,rc,inl,la,inr,ra,condition}:
      Diagram.Object{point,endpoints,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),p => b => c => same => member => Union.extensional(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,p,b,c,same,member)}

# This is the complete DP square of the actual returned injections.
def Commutes(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
              -J: @p: S -> Data, -K: @p: S -> Data,
              -ls: Graph.Shape<V,E>, -rs: Graph.Shape<W,F>,
              -left: Bank.Code<S,A,R,V,E,J>, -right: Bank.Code<S,A,R,W,F,K>,
              +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, lifted: Lifted<S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc>) -> Type:
  match lifted:
    case Lifted{point,endpoints,lc,rc,inl,la,inr,ra,condition}:
      Graph.Same(X,Y,U,G,Graph.compose(X,Y,V,E,U,G,fc,Diagram.underlying(S,A,R,arity,V,E,U,G,ls,point,Bank.Member(S,A,R,V,E,J,left),Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),inl)),Graph.compose(X,Y,W,F,U,G,jc,Diagram.underlying(S,A,R,arity,W,F,U,G,rs,point,Bank.Member(S,A,R,W,F,K,right),Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),inr)))

# [proof->req~dpgraph-pushout-data~1]
def commutes(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
              -J: @p: S -> Data, -K: @p: S -> Data,
              -ls: Graph.Shape<V,E>, -rs: Graph.Shape<W,F>,
              -left: Bank.Code<S,A,R,V,E,J>, -right: Bank.Code<S,A,R,W,F,K>,
              +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>,
                fr: Graph.Realizes(X,Y,V,E,fc), jr: Graph.Realizes(X,Y,W,F,jc),
                lifted: Lifted<S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc>) -> Commutes(S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc,lifted):
  match lifted:
    case Lifted{point,endpoints,lc,rc,inl,la,inr,ra,condition}:
      match inl:
        case Diagram.Hom{+ic,iv,ip}:
          match inr:
            case Diagram.Hom{+jc2,jv,jp}:
              Graph.trans(X,Y,U,G,Graph.compose(X,Y,V,E,U,G,fc,ic),Graph.compose(X,Y,V,E,U,G,fc,lc),Graph.compose(X,Y,W,F,U,G,jc,jc2),
                Graph.compose_cong(X,Y,V,E,U,G,fc,fc,ic,lc,fr,Graph.refl(X,Y,V,E,fc),la),
                Graph.trans(X,Y,U,G,Graph.compose(X,Y,V,E,U,G,fc,lc),Graph.compose(X,Y,W,F,U,G,jc,rc),Graph.compose(X,Y,W,F,U,G,jc,jc2),condition,
                  Graph.compose_cong(X,Y,W,F,U,G,jc,jc,rc,jc2,jr,Graph.refl(X,Y,W,F,jc),Graph.sym(W,F,U,G,jc2,rc,ra))))
