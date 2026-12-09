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

# A forward result retains actual whole reduct models and their complete actions.
# [impl->req~dpgraph-model-amalgamation~1]
type Restricted<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    -ls: Graph.Shape<V,E>, -rs: Graph.Shape<W,F>, -point: Graph.Shape<U,G>, -target: Graph.Shape<Z,H>,
    -left: Bank.Code<S,A,R,V,E,J>, -right: Bank.Code<S,A,R,W,F,K>,
    -lc: Graph.Code<V,E,U,G>, -rc: Graph.Code<W,F,U,G>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, -fc: Graph.Code<X,Y,V,E>, -jc: Graph.Code<X,Y,W,F>, -mc: Graph.Code<U,G,Z,H>> is Type:
  Restricted{models: Models.Compatible<S,A,R,arity,X,Y,V,E,W,F,Z,H,ls,rs,target,Bank.Member(S,A,R,V,E,J,left),Bank.Member(S,A,R,W,F,K,right),meaning,fc,jc>,
    left_action: Graph.Same(V,E,Z,H,Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models),Graph.compose(V,E,U,G,Z,H,lc,mc)),
    right_action: Graph.Same(W,F,Z,H,Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models),Graph.compose(W,F,U,G,Z,H,rc,mc))}

def square(-X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data,
    +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>, +mc: Graph.Code<U,G,Z,H>,
    commuting: Graph.Same(X,Y,U,G,Graph.compose(X,Y,V,E,U,G,fc,lc),Graph.compose(X,Y,W,F,U,G,jc,rc))) ->
    Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,fc,Graph.compose(V,E,U,G,Z,H,lc,mc)),Graph.compose(X,Y,W,F,Z,H,jc,Graph.compose(W,F,U,G,Z,H,rc,mc))):
  match fc jc lc rc mc:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{jv},Fn.Code{je}} Graph.Code{Fn.Code{lv},Fn.Code{le}} Graph.Code{Fn.Code{rv},Fn.Code{re}} Graph.Code{Fn.Code{mv},Fn.Code{me}}:
      Graph.post_cong(X,Y,U,G,Z,H,Graph.compose(X,Y,V,E,U,G,fc,lc),Graph.compose(X,Y,W,F,U,G,jc,rc),mc,commuting)

# Two proof resources certify one fixed mc; neither map nor model meaning changes.
# The returned components are exactly the canonical whole-model reducts.
# [proof->req~dpgraph-model-amalgamation~1]
def forward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, +mc: Graph.Code<U,G,Z,H>,
    signatures: Diagram.Signature<S,A,R,arity> & Diagram.Signature<S,A,R,arity>,
    left_valid: Graph.Valid(V,E,U,G,ls,point,lc) & Graph.Valid(V,E,U,G,ls,point,lc), right_valid: Graph.Valid(W,F,U,G,rs,point,rc) & Graph.Valid(W,F,U,G,rs,point,rc),
    valid: Graph.Valid(U,G,Z,H,point,target,mc) & Graph.Valid(U,G,Z,H,point,target,mc), holds: Model.IsModel(S,A,R,arity,U,G,Z,H,point,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,mc) & Model.IsModel(S,A,R,arity,U,G,Z,H,point,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,mc),
    commuting: Graph.Same(X,Y,U,G,Graph.compose(X,Y,V,E,U,G,fc,lc),Graph.compose(X,Y,W,F,U,G,jc,rc))) -> Restricted<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc>:
  match signatures:
    case (sl,sr):
      match left_valid:
        case (lv,lp):
          match right_valid:
            case (rv,rp):
              match valid:
                case (mv,mv2):
                  match holds:
                    case (mh,mh2):
                      Restricted{Models.Compatible{Model.reduct(S,A,R,arity,V,E,U,G,Z,H,ls,point,target,Bank.Member(S,A,R,V,E,J,left),Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,Union.inl(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,sl,(lv,lp)),Model.Model{mc,mv,mh}),Model.reduct(S,A,R,arity,W,F,U,G,Z,H,rs,point,target,Bank.Member(S,A,R,W,F,K,right),Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,Union.inr(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc,arity,ls,rs,point,sr,(rv,rp)),Model.Model{mc,mv2,mh2}),square(X,Y,V,E,W,F,U,G,Z,H,fc,jc,lc,rc,mc,commuting)},
                        Graph.refl(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,mc)),Graph.refl(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,mc))}

def pair(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, +mc: Graph.Code<U,G,Z,H>, result: Restricted<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc>) -> Models.Compatible<S,A,R,arity,X,Y,V,E,W,F,Z,H,ls,rs,target,Bank.Member(S,A,R,V,E,J,left),Bank.Member(S,A,R,W,F,K,right),meaning,fc,jc>:
  match result:
    case Restricted{models,left_action,right_action}:
      models

def left_code(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, +mc: Graph.Code<U,G,Z,H>, result: Restricted<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc>) -> Graph.Code<V,E,Z,H>:
  match result:
    case Restricted{models,left_action,right_action}:
      Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models)

def right_code(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, +mc: Graph.Code<U,G,Z,H>, result: Restricted<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc>) -> Graph.Code<W,F,Z,H>:
  match result:
    case Restricted{models,left_action,right_action}:
      Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models)

# [proof->req~dpgraph-model-amalgamation~1]
def left_projection(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, +mc: Graph.Code<U,G,Z,H>, result: Restricted<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc>) -> Graph.Same(V,E,Z,H,left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc,result),Graph.compose(V,E,U,G,Z,H,lc,mc)):
  match result:
    case Restricted{models,left_action,right_action}:
      left_action

# [proof->req~dpgraph-model-amalgamation~1]
def right_projection(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, +mc: Graph.Code<U,G,Z,H>, result: Restricted<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc>) -> Graph.Same(W,F,Z,H,right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc,result),Graph.compose(W,F,U,G,Z,H,rc,mc)):
  match result:
    case Restricted{models,left_action,right_action}:
      right_action
