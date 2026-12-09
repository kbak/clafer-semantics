import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../restriction/Model.bend as Model
import ../pushout/Bank.bend as Bank
import ../pushout/Union.bend as Union
import ../pushout/Models.bend as Models
import ../pushoutuniversal/Carrier.bend as Carrier
import ../pushoutuniversal/Preservation.bend as Preservation
import ./Amalgamation.bend as Amalgamation
import ./Restriction.bend as Restriction

# Both inverse laws compare the complete maps of actual returned models.
# No equality of satisfaction certificates, native funext, or extra universal
# model-amalgamation assumption is used.
# [proof->req~dpgraph-model-amalgamation~1]
def right_inverse(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, original: Models.Compatible<S,A,R,arity,X,Y,V,E,W,F,Z,H,ls,rs,target,Bank.Member(S,A,R,V,E,J,left),Bank.Member(S,A,R,W,F,K,right),meaning,fc,jc>,
    amalgamated: Amalgamation.Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),meaning>, restricted: Restriction.Restricted<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Amalgamation.code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),meaning,amalgamated)>) ->
    (Graph.Same(V,E,Z,H,Restriction.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Amalgamation.code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),meaning,amalgamated),restricted),Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original)) &
     Graph.Same(W,F,Z,H,Restriction.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Amalgamation.code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),meaning,amalgamated),restricted),Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original))):
  match original amalgamated restricted:
    case Models.Compatible{Model.Model{+dl,lv,lh},Model.Model{+dr,rv,rh},agreement} Amalgamation.Amalgamated{Model.Model{+mc,mv,mh},lf,rf,unique} Restriction.Restricted{Models.Compatible{Model.Model{+al,av,ah},Model.Model{+ar,arv,arh},ae},la,ra}:
      (Graph.trans(V,E,Z,H,al,Graph.compose(V,E,U,G,Z,H,lc,mc),dl,la,lf),
       Graph.trans(W,F,Z,H,ar,Graph.compose(W,F,U,G,Z,H,rc,mc),dr,ra,rf))

# Restrict an actual whole model, then use the supplied carrier mediator.
# Its uniqueness forces the actual reconstructed model to have the same map.
# [proof->req~dpgraph-model-amalgamation~1]
def left_inverse(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, original: Model.Model<S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning>,
    restricted: Restriction.Restricted<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,original)>, amalgamated: Amalgamation.Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Restriction.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,original),restricted),Restriction.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,original),restricted),meaning>) ->
    Model.Same(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,original,Amalgamation.model(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Restriction.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,original),restricted),Restriction.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,original),restricted),meaning,amalgamated)):
  match original restricted:
    case Model.Model{+mc,mv,mh} Restriction.Restricted{Models.Compatible{Model.Model{+dl,lv,lh},Model.Model{+dr,rv,rh},agreement},la,ra}:
      Amalgamation.unique(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,Model.Model{mc,mv,mh},amalgamated,
        Graph.sym(V,E,Z,H,dl,Graph.compose(V,E,U,G,Z,H,lc,mc),la),
        Graph.sym(W,F,Z,H,dr,Graph.compose(W,F,U,G,Z,H,rc,mc),ra))
