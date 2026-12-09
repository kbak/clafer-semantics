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

# Derived B.5 satisfaction under translation, for any extensional meaning.
# Independent canonical-declaration and observation certificates concern one bank.
# [proof->req~dpgraph-model-amalgamation~1]
def image(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data,
    +source: Graph.Shape<V,E>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +bank: Bank.Code<S,A,R,V,E,J>, +leg: Graph.Code<V,E,U,G>,
    +destination: Graph.Code<V,E,Z,H>, +mediator: Graph.Code<U,G,Z,H>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type,
    declared: Bank.Valid(S,A,R,arity,V,E,J,source,bank), realized: Bank.Valid(S,A,R,arity,V,E,J,source,bank),
    factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,leg,mediator),destination),
    holds: Model.IsModel(S,A,R,arity,V,E,Z,H,source,Bank.Member(S,A,R,V,E,J,bank),meaning,destination),
    respects: Diagram.Extensional(S,A,R,Z,H,meaning), +p: S, +b: Graph.Code<A(p),R(p),U,G>,
    member: Bank.Member(S,A,R,U,G,J,Bank.translate(S,A,R,V,E,U,G,J,bank,leg),p,b)) ->
    Semantics.CodeSatisfies(S,A,R,U,G,Z,H,meaning,p,b,mediator):
  match bank leg:
    case Bank.Code{bv,be} Graph.Code{Fn.Code{lv},Fn.Code{le}}:
      match member:
        case (+i,same):
          respects(p,Graph.compose(A(p),R(p),V,E,Z,H,Bank.binding(S,A,R,V,E,J,bank,p,i),destination),Graph.compose(A(p),R(p),U,G,Z,H,b,mediator),
            Preservation.factor_transport(A(p),R(p),V,E,U,G,Z,H,Bank.binding(S,A,R,V,E,J,bank,p,i),b,leg,destination,mediator,
              Graph.realizes(A(p),R(p),V,E,arity(p),source,Bank.binding(S,A,R,V,E,J,bank,p,i),realized(p,i)),factor,same),
            holds(p,Bank.binding(S,A,R,V,E,J,bank,p,i),Bank.declared(S,A,R,arity,V,E,J,source,bank,declared,p,i)))

# Both translated images are discharged by their component model.
# [proof->req~dpgraph-model-amalgamation~1]
def holds(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>, +mc: Graph.Code<U,G,Z,H>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type,
    ld: Bank.Valid(S,A,R,arity,V,E,J,ls,left), lr: Bank.Valid(S,A,R,arity,V,E,J,ls,left), rd: Bank.Valid(S,A,R,arity,W,F,K,rs,right), rr: Bank.Valid(S,A,R,arity,W,F,K,rs,right),
    lf: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,mc),dl), rf: Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,mc),dr),
    left_holds: Model.IsModel(S,A,R,arity,V,E,Z,H,ls,Bank.Member(S,A,R,V,E,J,left),meaning,dl), right_holds: Model.IsModel(S,A,R,arity,W,F,Z,H,rs,Bank.Member(S,A,R,W,F,K,right),meaning,dr),
    respects: Diagram.Extensional(S,A,R,Z,H,meaning), +p: S, +b: Graph.Code<A(p),R(p),U,G>,
    declaration: Diagram.Declared(S,A,R,arity,U,G,point,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),p,b)) -> Semantics.CodeSatisfies(S,A,R,U,G,Z,H,meaning,p,b,mc):
  match declaration:
    case (valid,member):
      match member:
        case Union.Left{value}:
          image(S,A,R,arity,V,E,U,G,Z,H,J,ls,point,target,left,lc,dl,mc,meaning,ld,lr,lf,left_holds,respects,p,b,value)
        case Union.Right{value}:
          image(S,A,R,arity,W,F,U,G,Z,H,K,rs,point,target,right,rc,dr,mc,meaning,rd,rr,rf,right_holds,respects,p,b,value)
