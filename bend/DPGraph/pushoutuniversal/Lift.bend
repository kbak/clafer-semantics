import Base
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../pushout/Bank.bend as Bank
import ../pushout/Union.bend as Union
import ./Carrier.bend as Carrier
import ./Preservation.bend as Preservation

# Exact lifting of a supplied carrier universal property. No pushout existence
# theorem or interpretation-invariance hypothesis is built into this contract.
# [impl->req~dpgraph-pushout-universal~1]
type Mediated<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
              -ls: Graph.Shape<V,E>, -rs: Graph.Shape<W,F>, -point: Graph.Shape<U,G>, -target: Graph.Shape<Z,H>,
              -left: Bank.Code<S,A,R,V,E,J>, -right: Bank.Code<S,A,R,W,F,K>,
              -lc: Graph.Code<V,E,U,G>, -rc: Graph.Code<W,F,U,G>,
              -dl: Graph.Code<V,E,Z,H>, -dr: Graph.Code<W,F,Z,H>,
              -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type> is Type:
  Mediated{mediator: Diagram.Hom<S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q>,
    left_factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,Diagram.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q,mediator)),dl),
    right_factor: Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,Diagram.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q,mediator)),dr),
    unique: @+candidate: Graph.Code<U,G,Z,H> -> Graph.Valid(U,G,Z,H,point,target,candidate) ->
      Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,candidate),dl) ->
      Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,candidate),dr) ->
      Graph.Same(U,G,Z,H,candidate,Diagram.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q,mediator))}

# [proof->req~dpgraph-pushout-universal~1]
def preserves(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
              +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
              +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
              +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
              +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>,
              -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, +mc: Graph.Code<U,G,Z,H>, signature: Diagram.Signature<S,A,R,arity>,
                 ld: Bank.Valid(S,A,R,arity,V,E,J,ls,left), lr: Bank.Valid(S,A,R,arity,V,E,J,ls,left),
                 rd: Bank.Valid(S,A,R,arity,W,F,K,rs,right), rr: Bank.Valid(S,A,R,arity,W,F,K,rs,right),
                 mv: Graph.Valid(U,G,Z,H,point,target,mc),
                 lf: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,mc),dl),
                 rf: Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,mc),dr),
                 lp: @+p: S -> @+b: Graph.Code<A(p),R(p),V,E> -> Diagram.Declared(S,A,R,arity,V,E,ls,Bank.Member(S,A,R,V,E,J,left),p,b) -> Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),V,E,Z,H,b,dl)), rp: @+p: S -> @+b: Graph.Code<A(p),R(p),W,F> -> Diagram.Declared(S,A,R,arity,W,F,rs,Bank.Member(S,A,R,W,F,K,right),p,b) -> Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),W,F,Z,H,b,dr)), respects: Diagram.Extensional(S,A,R,Z,H,Q),
                 +p: S, +b: Graph.Code<A(p),R(p),U,G>, dec: Diagram.Declared(S,A,R,arity,U,G,point,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),p,b)) ->
    Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),U,G,Z,H,b,mc)):
  match dec:
    case (valid,member):
      match member:
        case Union.Left{value}:
          Preservation.image(S,A,R,arity,V,E,U,G,Z,H,J,ls,point,target,left,lc,dl,mc,Q,signature,ld,lr,mv,lf,lp,respects,p,b,valid,value)
        case Union.Right{value}:
          Preservation.image(S,A,R,arity,W,F,U,G,Z,H,K,rs,point,target,right,rc,dr,mc,Q,signature,rd,rr,mv,rf,rp,respects,p,b,valid,value)

# [proof->req~dpgraph-pushout-universal~1]
def from_mediation(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
              +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
              +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
              +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
              +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>,
              -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, signature: Diagram.Signature<S,A,R,arity>,
                     left_valid: Bank.Valid(S,A,R,arity,V,E,J,ls,left) & Bank.Valid(S,A,R,arity,V,E,J,ls,left),
                     right_valid: Bank.Valid(S,A,R,arity,W,F,K,rs,right) & Bank.Valid(S,A,R,arity,W,F,K,rs,right),
                     lp: @+p: S -> @+b: Graph.Code<A(p),R(p),V,E> -> Diagram.Declared(S,A,R,arity,V,E,ls,Bank.Member(S,A,R,V,E,J,left),p,b) -> Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),V,E,Z,H,b,dl)), rp: @+p: S -> @+b: Graph.Code<A(p),R(p),W,F> -> Diagram.Declared(S,A,R,arity,W,F,rs,Bank.Member(S,A,R,W,F,K,right),p,b) -> Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),W,F,Z,H,b,dr)), respects: Diagram.Extensional(S,A,R,Z,H,Q),
                     mediation: Carrier.Mediation<V,E,W,F,U,G,Z,H,point,target,lc,rc,dl,dr>) -> Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q>:
  match left_valid:
    case (ld,lr):
      match right_valid:
        case (rd,rr):
          match mediation:
            case Carrier.Mediation{+mc,retained,translated,left_factor,right_factor,left_transport,right_transport,unique}:
              Mediated{Diagram.Hom{mc,retained,p => b => dec => preserves(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,mc,signature,ld,lr,rd,rr,translated,left_transport,right_transport,lp,rp,respects,p,b,dec)},left_factor,right_factor,unique}

# [proof->req~dpgraph-pushout-universal~1]
def build(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
              +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
              +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
              +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
              -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +fc: Graph.Code<X,Y,V,E>, +jc: Graph.Code<X,Y,W,F>,
             signature: Diagram.Signature<S,A,R,arity>,
             left_valid: Bank.Valid(S,A,R,arity,V,E,J,ls,left) & Bank.Valid(S,A,R,arity,V,E,J,ls,left),
             right_valid: Bank.Valid(S,A,R,arity,W,F,K,rs,right) & Bank.Valid(S,A,R,arity,W,F,K,rs,right),
             endpoints: Graph.ShapeValid(Z,H,target), respects: Diagram.Extensional(S,A,R,Z,H,Q),
             first: Diagram.Hom<S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q>, second: Diagram.Hom<S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q>,
             spare_left: Graph.Valid(V,E,Z,H,ls,target,Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first)), spare_right: Graph.Valid(W,F,Z,H,rs,target,Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second)),
             square: Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,fc,Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first)),Graph.compose(X,Y,W,F,Z,H,jc,Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second))) &
               Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,fc,Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first)),Graph.compose(X,Y,W,F,Z,H,jc,Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second))),
             universal: Carrier.Universal<X,Y,V,E,W,F,U,G,ls,rs,point,fc,jc,lc,rc>) ->
    Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first),Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second),Q>:
  match first second:
    case Diagram.Hom{+dl,dv,dp} Diagram.Hom{+dr,rv,rp}:
      from_mediation(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,signature,left_valid,right_valid,dp,rp,respects,
        Carrier.descend(X,Y,V,E,W,F,U,G,Z,H,ls,rs,point,target,fc,jc,lc,rc,universal)(endpoints,dl,dr,(dv,spare_left),(rv,spare_right),square))

# The actual mediator and complete action are retained in the universal result.
def hom(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
              +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
              +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
              +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
              +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>,
              -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, result: Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q>) -> Diagram.Hom<S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q>:
  match result:
    case Mediated{mediator,left_factor,right_factor,unique}:
      mediator

def code(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
              +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
              +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
              +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
              +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>,
              -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, result: Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q>) -> Graph.Code<U,G,Z,H>:
  match result:
    case Mediated{mediator,left_factor,right_factor,unique}:
      Diagram.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q,mediator)

# [proof->req~dpgraph-pushout-universal~1]
def left_factor(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
              +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
              +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
              +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
              +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>,
              -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, result: Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q>) ->
    Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,result)),dl):
  match result:
    case Mediated{mediator,left_factor,right_factor,unique}:
      left_factor

# [proof->req~dpgraph-pushout-universal~1]
def right_factor(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
              +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
              +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
              +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
              +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>,
              -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, result: Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q>) ->
    Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,result)),dr):
  match result:
    case Mediated{mediator,left_factor,right_factor,unique}:
      right_factor

# Uniqueness accepts an arbitrary actual DP morphism; declaration-preservation
# certificates do not participate in equality of its full graph action.
# [proof->req~dpgraph-pushout-universal~1]
def unique(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
              +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
              +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
              +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
              +dl: Graph.Code<V,E,Z,H>, +dr: Graph.Code<W,F,Z,H>,
              -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, candidate: Diagram.Hom<S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q>, result: Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q>,
              left_factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,Diagram.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q,candidate)),dl),
              right_factor: Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,Diagram.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q,candidate)),dr)) ->
    Graph.Same(U,G,Z,H,Diagram.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q,candidate),code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,result)):
  match candidate result:
    case Diagram.Hom{cc,cv,cp} Mediated{mediator,lf,rf,uniq}:
      uniq(cc,cv,left_factor,right_factor)

# Public DP-cocone boundary: the fixed input descriptions come from actual
# declaration-preserving morphisms. The algebraic build helper above need not
# consume their preservation certificates to construct the mediator.
# [proof->req~dpgraph-pushout-universal~1]
def for_cocone(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -arity: @p: S -> Graph.Shape<A(p),R(p)>,
              -V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data, -J: @p: S -> Data, -K: @p: S -> Data,
              +ls: Graph.Shape<V,E>, +rs: Graph.Shape<W,F>, +point: Graph.Shape<U,G>, +target: Graph.Shape<Z,H>,
              +left: Bank.Code<S,A,R,V,E,J>, +right: Bank.Code<S,A,R,W,F,K>,
              +lc: Graph.Code<V,E,U,G>, +rc: Graph.Code<W,F,U,G>,
              -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type, -X: Data, -Y: Data, +common: Graph.Shape<X,Y>,
                  -P: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type,
                  original_left: Diagram.Hom<S,A,R,arity,X,Y,V,E,common,ls,P,Bank.Member(S,A,R,V,E,J,left)>,
                  original_right: Diagram.Hom<S,A,R,arity,X,Y,W,F,common,rs,P,Bank.Member(S,A,R,W,F,K,right)>,
                  signature: Diagram.Signature<S,A,R,arity>,
                  left_valid: Bank.Valid(S,A,R,arity,V,E,J,ls,left) & Bank.Valid(S,A,R,arity,V,E,J,ls,left),
                  right_valid: Bank.Valid(S,A,R,arity,W,F,K,rs,right) & Bank.Valid(S,A,R,arity,W,F,K,rs,right),
                  endpoints: Graph.ShapeValid(Z,H,target), respects: Diagram.Extensional(S,A,R,Z,H,Q),
                  first: Diagram.Hom<S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q>, second: Diagram.Hom<S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q>,
                  spare_left: Graph.Valid(V,E,Z,H,ls,target,Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first)), spare_right: Graph.Valid(W,F,Z,H,rs,target,Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second)),
                  square: Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,Diagram.underlying(S,A,R,arity,X,Y,V,E,common,ls,P,Bank.Member(S,A,R,V,E,J,left),original_left),Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first)),Graph.compose(X,Y,W,F,Z,H,Diagram.underlying(S,A,R,arity,X,Y,W,F,common,rs,P,Bank.Member(S,A,R,W,F,K,right),original_right),Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second))) &
                    Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,Diagram.underlying(S,A,R,arity,X,Y,V,E,common,ls,P,Bank.Member(S,A,R,V,E,J,left),original_left),Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first)),Graph.compose(X,Y,W,F,Z,H,Diagram.underlying(S,A,R,arity,X,Y,W,F,common,rs,P,Bank.Member(S,A,R,W,F,K,right),original_right),Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second))),
                  universal: Carrier.Universal<X,Y,V,E,W,F,U,G,ls,rs,point,Diagram.underlying(S,A,R,arity,X,Y,V,E,common,ls,P,Bank.Member(S,A,R,V,E,J,left),original_left),Diagram.underlying(S,A,R,arity,X,Y,W,F,common,rs,P,Bank.Member(S,A,R,W,F,K,right),original_right),lc,rc>) ->
    Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first),Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second),Q>:
  match original_left original_right:
    case Diagram.Hom{+fc,fv,fp} Diagram.Hom{+jc,jv,jp}:
      build(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Q,X,Y,fc,jc,signature,left_valid,right_valid,endpoints,respects,first,second,spare_left,spare_right,square,universal)
