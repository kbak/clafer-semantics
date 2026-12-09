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
import ./Satisfaction.bend as Satisfaction

# Models on a supplied carrier pushout; semantic and carrier universes stay fixed.
# The carrier universal property is the only amalgamation premise.
# [impl->req~dpgraph-model-amalgamation~1]
type Amalgamated<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    -ls: Graph.Shape<V,E>, -rs: Graph.Shape<W,F>, -point: Graph.Shape<U,G>, -target: Graph.Shape<Z,H>,
    -left: Bank.Code<S,A,R,V,E,J>, -right: Bank.Code<S,A,R,W,F,K>,
    -lc: Graph.Code<V,E,U,G>, -rc: Graph.Code<W,F,U,G>,
    -dl: Graph.Code<V,E,Z,H>, -dr: Graph.Code<W,F,Z,H>, -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type> is Type:
  Amalgamated{model: Model.Model<S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning>,
    left_factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,model)),dl),
    right_factor: Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,model)),dr),
    unique: @+candidate: Graph.Code<U,G,Z,H> -> Graph.Valid(U,G,Z,H,point,target,candidate) ->
      Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,candidate),dl) ->
      Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,candidate),dr) ->
      Graph.Same(U,G,Z,H,candidate,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,model))}

# [proof->req~dpgraph-model-amalgamation~1]
def from_mediation(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>, -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type,
    left_valid: Bank.Valid(S,A,R,arity,V,E,J,ls,left) & Bank.Valid(S,A,R,arity,V,E,J,ls,left), right_valid: Bank.Valid(S,A,R,arity,W,F,K,rs,right) & Bank.Valid(S,A,R,arity,W,F,K,rs,right),
    left_holds: Model.IsModel(S,A,R,arity,V,E,Z,H,ls,Bank.Member(S,A,R,V,E,J,left),meaning,dl), right_holds: Model.IsModel(S,A,R,arity,W,F,Z,H,rs,Bank.Member(S,A,R,W,F,K,right),meaning,dr), respects: Diagram.Extensional(S,A,R,Z,H,meaning),
    mediation: Carrier.Mediation<V,E,W,F,U,G,Z,H,point,target,lc,rc,dl,dr>) -> Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning>:
  match left_valid:
    case (ld,lr):
      match right_valid:
        case (rd,rr):
          match mediation:
            case Carrier.Mediation{+mc,retained,translated,lf,rf,lt,rt,unique}:
              Amalgamated{Model.Model{mc,retained,p => b => declaration => Satisfaction.holds(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,mc,meaning,ld,lr,rd,rr,lt,rt,left_holds,right_holds,respects,p,b,declaration)},lf,rf,unique}

# Resources concern the same fixed component maps. Their exact ordinary meaning
# is validity, satisfaction, and agreement, never an extra semantic law.
# [impl->req~dpgraph-model-amalgamation~1]
def build(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>,
    +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>,
    left_valid: Bank.Valid(S,A,R,arity,V,E,J,ls,left) & Bank.Valid(S,A,R,arity,V,E,J,ls,left), right_valid: Bank.Valid(S,A,R,arity,W,F,K,rs,right) & Bank.Valid(S,A,R,arity,W,F,K,rs,right),
    lv: Graph.Valid(V,E,Z,H,ls,target,dl) & Graph.Valid(V,E,Z,H,ls,target,dl),
    rv: Graph.Valid(W,F,Z,H,rs,target,dr) & Graph.Valid(W,F,Z,H,rs,target,dr),
    left_holds: Model.IsModel(S,A,R,arity,V,E,Z,H,ls,Bank.Member(S,A,R,V,E,J,left),meaning,dl), right_holds: Model.IsModel(S,A,R,arity,W,F,Z,H,rs,Bank.Member(S,A,R,W,F,K,right),meaning,dr),
    agreement: Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,fc,dl),Graph.compose(X,Y,W,F,Z,H,jc,dr)) &
      Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,fc,dl),Graph.compose(X,Y,W,F,Z,H,jc,dr)),
    endpoints: Graph.ShapeValid(Z,H,target), respects: Diagram.Extensional(S,A,R,Z,H,meaning),
    universal: Carrier.Universal<X,Y,V,E,W,F,U,G,ls,rs,point,fc,jc,lc,rc>) -> Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning>:
  from_mediation(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,left_valid,right_valid,left_holds,right_holds,respects,
    Carrier.descend(X,Y,V,E,W,F,U,G,Z,H,ls,rs,point,target,fc,jc,lc,rc,universal)(endpoints,dl,dr,lv,rv,agreement))

def model(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>, -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, result: Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning>) -> Model.Model<S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning>:
  match result:
    case Amalgamated{model,left_factor,right_factor,unique}:
      model

def code(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>, -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, result: Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning>) -> Graph.Code<U,G,Z,H>:
  match result:
    case Amalgamated{model,left_factor,right_factor,unique}:
      Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,model)

# [proof->req~dpgraph-model-amalgamation~1]
def left_factor(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>, -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, result: Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning>) -> Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,result)),dl):
  match result:
    case Amalgamated{model,left_factor,right_factor,unique}:
      left_factor

# [proof->req~dpgraph-model-amalgamation~1]
def right_factor(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>, -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, result: Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning>) -> Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,result)),dr):
  match result:
    case Amalgamated{model,left_factor,right_factor,unique}:
      right_factor

# Uniqueness compares the returned model against an actual whole union model.
# Specializing component maps to its two reducts is the left inverse law.
# [proof->req~dpgraph-model-amalgamation~1]
def unique(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>, -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, candidate: Model.Model<S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning>, result: Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning>,
    left_factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,candidate)),dl),
    right_factor: Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,candidate)),dr)) ->
    Model.Same(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,candidate,model(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,result)):
  match candidate result:
    case Model.Model{+cc,cv,ch} Amalgamated{Model.Model{mc,mv,mh},lf,rf,uniqueness}:
      uniqueness(cc,cv,left_factor,right_factor)

def left_code(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, models: Models.Compatible<S,A,R,arity,X,Y,V,E,W,F,Z,H,ls,rs,target,Bank.Member(S,A,R,V,E,J,left),Bank.Member(S,A,R,W,F,K,right),meaning,fc,jc>) -> Graph.Code<V,E,Z,H>:
  match models:
    case Models.Compatible{left_model,right_model,agreement}:
      Model.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),meaning,left_model)

def right_code(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>, models: Models.Compatible<S,A,R,arity,X,Y,V,E,W,F,Z,H,ls,rs,target,Bank.Member(S,A,R,V,E,J,left),Bank.Member(S,A,R,W,F,K,right),meaning,fc,jc>) -> Graph.Code<W,F,Z,H>:
  match models:
    case Models.Compatible{left_model,right_model,agreement}:
      Model.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),meaning,right_model)

# The inverse consumes actual compatible whole models and same-map spare evidence.
# [proof->req~dpgraph-model-amalgamation~1]
def of_compatible(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
    -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
    +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
    +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
    +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>,
    left_valid: Bank.Valid(S,A,R,arity,V,E,J,ls,left) & Bank.Valid(S,A,R,arity,V,E,J,ls,left), right_valid: Bank.Valid(S,A,R,arity,W,F,K,rs,right) & Bank.Valid(S,A,R,arity,W,F,K,rs,right),
    models: Models.Compatible<S,A,R,arity,X,Y,V,E,W,F,Z,H,ls,rs,target,Bank.Member(S,A,R,V,E,J,left),Bank.Member(S,A,R,W,F,K,right),meaning,fc,jc>,
    spare_left: Graph.Valid(V,E,Z,H,ls,target,left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models)), spare_right: Graph.Valid(W,F,Z,H,rs,target,right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models)),
    spare_agreement: Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,fc,left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models)),Graph.compose(X,Y,W,F,Z,H,jc,right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models))),
    endpoints: Graph.ShapeValid(Z,H,target), respects: Diagram.Extensional(S,A,R,Z,H,meaning),
    universal: Carrier.Universal<X,Y,V,E,W,F,U,G,ls,rs,point,fc,jc,lc,rc>) ->
    Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models),right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models),meaning>:
  match models:
    case Models.Compatible{Model.Model{+dl,lv,lh},Model.Model{+dr,rv,rh},agreement}:
      build(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,dl,dr,left_valid,right_valid,(lv,spare_left),(rv,spare_right),lh,rh,(agreement,spare_agreement),endpoints,respects,universal)
