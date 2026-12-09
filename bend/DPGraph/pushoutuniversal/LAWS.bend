import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../pushout/Bank.bend as Bank
import ../pushout/Union.bend as Union
import ./Carrier.bend as Carrier
import ./Preservation.bend as Preservation
import ./Lift.bend as Lift
import ./Identity.bend as Identity
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture

law candidate_left_factor_at:
  for +x: Nat
  {Candidate.vertex(x) == Fixture.desired(x) : Nat}

law candidate_left_factor:
  Graph.Same(Nat,Unit,Nat,Unit,Graph.compose(Nat,Unit,Nat,Unit,Nat,Unit,Graph.identity(Nat,Unit),Candidate.code()),Fixture.target_left())

law candidate_right_factor:
  Graph.Same(Nat,Bool,Nat,Unit,Graph.compose(Nat,Bool,Nat,Unit,Nat,Unit,Fixture.original(),Candidate.code()),Fixture.target_right())

law candidate_unique:
  Graph.Same(Nat,Unit,Nat,Unit,Candidate.code(),Lift.code(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Unit,Nat,Bool,Nat,Unit,Nat,Unit,Fixture.Indices,Fixture.Indices,Fixture.point(),Fixture.source(),Fixture.point(),Fixture.point(),Fixture.left(),Fixture.right(),Graph.identity(Nat,Unit),Fixture.original(),Fixture.target_left(),Fixture.target_right(),Fixture.Q,Fixture.mediated()))

law carrier_descend:
  for -X: Data
  for -Y: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Z: Data
  for -H: Data
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +point: Graph.Shape<U,G>
  for +target: Graph.Shape<Z,H>
  for +fc: Graph.Code<X,Y,V,E>
  for +jc: Graph.Code<X,Y,W,F>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for universal: Carrier.Universal<X,Y,V,E,W,F,U,G,ls,rs,point,fc,jc,lc,rc>
  Carrier.UniversalAt(X,Y,V,E,W,F,U,G,Z,H,ls,rs,point,target,fc,jc,lc,rc)

law preservation_factor_transport:
  for -A: Data
  for -R: Data
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for -Z: Data
  for -H: Data
  for +original: Graph.Code<A,R,V,E>
  for +binding: Graph.Code<A,R,U,G>
  for +leg: Graph.Code<V,E,U,G>
  for +destination: Graph.Code<V,E,Z,H>
  for +mediator: Graph.Code<U,G,Z,H>
  for live: Graph.Realizes(A,R,V,E,original)
  for factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,leg,mediator),destination)
  for same: Graph.Same(A,R,U,G,Graph.compose(A,R,V,E,U,G,original,leg),binding)
  Graph.Same(A,R,Z,H,Graph.compose(A,R,V,E,Z,H,original,destination),Graph.compose(A,R,U,G,Z,H,binding,mediator))

law preservation_image:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for -Z: Data
  for -H: Data
  for -J: @p: S -> Data
  for +source: Graph.Shape<V,E>
  for +point: Graph.Shape<U,G>
  for +target: Graph.Shape<Z,H>
  for +bank: Bank.Code<S,A,R,V,E,J>
  for +leg: Graph.Code<V,E,U,G>
  for +destination: Graph.Code<V,E,Z,H>
  for +mediator: Graph.Code<U,G,Z,H>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for signature: Diagram.Signature<S,A,R,arity>
  for bank_declared: Bank.Valid(S,A,R,arity,V,E,J,source,bank)
  for bank_realized: Bank.Valid(S,A,R,arity,V,E,J,source,bank)
  for mediator_valid: Graph.Valid(U,G,Z,H,point,target,mediator)
  for factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,leg,mediator),destination)
  for preserves: @+p: S -> @+b: Graph.Code<A(p),R(p),V,E> ->
               Diagram.Declared(S,A,R,arity,V,E,source,Bank.Member(S,A,R,V,E,J,bank),p,b) ->
               Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),V,E,Z,H,b,destination))
  for respects: Diagram.Extensional(S,A,R,Z,H,Q)
  for +p: S
  for +b: Graph.Code<A(p),R(p),U,G>
  for valid: Graph.Valid(A(p),R(p),U,G,arity(p),point,b)
  for member: Bank.Member(S,A,R,U,G,J,Bank.translate(S,A,R,V,E,U,G,J,bank,leg),p,b)
  Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),U,G,Z,H,b,mediator))

law lift_preserves:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Z: Data
  for -H: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +point: Graph.Shape<U,G>
  for +target: Graph.Shape<Z,H>
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for +dl: Graph.Code<V,E,Z,H>
  for +dr: Graph.Code<W,F,Z,H>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for +mc: Graph.Code<U,G,Z,H>
  for signature: Diagram.Signature<S,A,R,arity>
  for ld: Bank.Valid(S,A,R,arity,V,E,J,ls,left)
  for lr: Bank.Valid(S,A,R,arity,V,E,J,ls,left)
  for rd: Bank.Valid(S,A,R,arity,W,F,K,rs,right)
  for rr: Bank.Valid(S,A,R,arity,W,F,K,rs,right)
  for mv: Graph.Valid(U,G,Z,H,point,target,mc)
  for lf: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,mc),dl)
  for rf: Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,mc),dr)
  for lp: @+p: S -> @+b: Graph.Code<A(p),R(p),V,E> -> Diagram.Declared(S,A,R,arity,V,E,ls,Bank.Member(S,A,R,V,E,J,left),p,b) -> Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),V,E,Z,H,b,dl))
  for rp: @+p: S -> @+b: Graph.Code<A(p),R(p),W,F> -> Diagram.Declared(S,A,R,arity,W,F,rs,Bank.Member(S,A,R,W,F,K,right),p,b) -> Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),W,F,Z,H,b,dr))
  for respects: Diagram.Extensional(S,A,R,Z,H,Q)
  for +p: S
  for +b: Graph.Code<A(p),R(p),U,G>
  for dec: Diagram.Declared(S,A,R,arity,U,G,point,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),p,b)
  Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),U,G,Z,H,b,mc))

law lift_from_mediation:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Z: Data
  for -H: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +point: Graph.Shape<U,G>
  for +target: Graph.Shape<Z,H>
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for +dl: Graph.Code<V,E,Z,H>
  for +dr: Graph.Code<W,F,Z,H>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for signature: Diagram.Signature<S,A,R,arity>
  for left_valid: Bank.Valid(S,A,R,arity,V,E,J,ls,left) & Bank.Valid(S,A,R,arity,V,E,J,ls,left)
  for right_valid: Bank.Valid(S,A,R,arity,W,F,K,rs,right) & Bank.Valid(S,A,R,arity,W,F,K,rs,right)
  for lp: @+p: S -> @+b: Graph.Code<A(p),R(p),V,E> -> Diagram.Declared(S,A,R,arity,V,E,ls,Bank.Member(S,A,R,V,E,J,left),p,b) -> Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),V,E,Z,H,b,dl))
  for rp: @+p: S -> @+b: Graph.Code<A(p),R(p),W,F> -> Diagram.Declared(S,A,R,arity,W,F,rs,Bank.Member(S,A,R,W,F,K,right),p,b) -> Diagram.Declared(S,A,R,arity,Z,H,target,Q,p,Graph.compose(A(p),R(p),W,F,Z,H,b,dr))
  for respects: Diagram.Extensional(S,A,R,Z,H,Q)
  for mediation: Carrier.Mediation<V,E,W,F,U,G,Z,H,point,target,lc,rc,dl,dr>
  Lift.Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q>

law lift_build:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Z: Data
  for -H: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +point: Graph.Shape<U,G>
  for +target: Graph.Shape<Z,H>
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for -X: Data
  for -Y: Data
  for +fc: Graph.Code<X,Y,V,E>
  for +jc: Graph.Code<X,Y,W,F>
  for signature: Diagram.Signature<S,A,R,arity>
  for left_valid: Bank.Valid(S,A,R,arity,V,E,J,ls,left) & Bank.Valid(S,A,R,arity,V,E,J,ls,left)
  for right_valid: Bank.Valid(S,A,R,arity,W,F,K,rs,right) & Bank.Valid(S,A,R,arity,W,F,K,rs,right)
  for endpoints: Graph.ShapeValid(Z,H,target)
  for respects: Diagram.Extensional(S,A,R,Z,H,Q)
  for first: Diagram.Hom<S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q>
  for second: Diagram.Hom<S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q>
  for spare_left: Graph.Valid(V,E,Z,H,ls,target,Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first))
  for spare_right: Graph.Valid(W,F,Z,H,rs,target,Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second))
  for square: Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,fc,Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first)),Graph.compose(X,Y,W,F,Z,H,jc,Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second))) &
               Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,fc,Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first)),Graph.compose(X,Y,W,F,Z,H,jc,Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second)))
  for universal: Carrier.Universal<X,Y,V,E,W,F,U,G,ls,rs,point,fc,jc,lc,rc>
  Lift.Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first),Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second),Q>

law lift_for_cocone:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Z: Data
  for -H: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +point: Graph.Shape<U,G>
  for +target: Graph.Shape<Z,H>
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for -X: Data
  for -Y: Data
  for +common: Graph.Shape<X,Y>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type
  for original_left: Diagram.Hom<S,A,R,arity,X,Y,V,E,common,ls,P,Bank.Member(S,A,R,V,E,J,left)>
  for original_right: Diagram.Hom<S,A,R,arity,X,Y,W,F,common,rs,P,Bank.Member(S,A,R,W,F,K,right)>
  for signature: Diagram.Signature<S,A,R,arity>
  for left_valid: Bank.Valid(S,A,R,arity,V,E,J,ls,left) & Bank.Valid(S,A,R,arity,V,E,J,ls,left)
  for right_valid: Bank.Valid(S,A,R,arity,W,F,K,rs,right) & Bank.Valid(S,A,R,arity,W,F,K,rs,right)
  for endpoints: Graph.ShapeValid(Z,H,target)
  for respects: Diagram.Extensional(S,A,R,Z,H,Q)
  for first: Diagram.Hom<S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q>
  for second: Diagram.Hom<S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q>
  for spare_left: Graph.Valid(V,E,Z,H,ls,target,Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first))
  for spare_right: Graph.Valid(W,F,Z,H,rs,target,Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second))
  for square: Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,Diagram.underlying(S,A,R,arity,X,Y,V,E,common,ls,P,Bank.Member(S,A,R,V,E,J,left),original_left),Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first)),Graph.compose(X,Y,W,F,Z,H,Diagram.underlying(S,A,R,arity,X,Y,W,F,common,rs,P,Bank.Member(S,A,R,W,F,K,right),original_right),Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second))) &
                    Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,Diagram.underlying(S,A,R,arity,X,Y,V,E,common,ls,P,Bank.Member(S,A,R,V,E,J,left),original_left),Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first)),Graph.compose(X,Y,W,F,Z,H,Diagram.underlying(S,A,R,arity,X,Y,W,F,common,rs,P,Bank.Member(S,A,R,W,F,K,right),original_right),Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second)))
  for universal: Carrier.Universal<X,Y,V,E,W,F,U,G,ls,rs,point,Diagram.underlying(S,A,R,arity,X,Y,V,E,common,ls,P,Bank.Member(S,A,R,V,E,J,left),original_left),Diagram.underlying(S,A,R,arity,X,Y,W,F,common,rs,P,Bank.Member(S,A,R,W,F,K,right),original_right),lc,rc>
  Lift.Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Diagram.underlying(S,A,R,arity,V,E,Z,H,ls,target,Bank.Member(S,A,R,V,E,J,left),Q,first),Diagram.underlying(S,A,R,arity,W,F,Z,H,rs,target,Bank.Member(S,A,R,W,F,K,right),Q,second),Q>

law lift_left_factor:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Z: Data
  for -H: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +point: Graph.Shape<U,G>
  for +target: Graph.Shape<Z,H>
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for +dl: Graph.Code<V,E,Z,H>
  for +dr: Graph.Code<W,F,Z,H>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for result: Lift.Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q>
  Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,Lift.code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,result)),dl)

law lift_right_factor:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Z: Data
  for -H: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +point: Graph.Shape<U,G>
  for +target: Graph.Shape<Z,H>
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for +dl: Graph.Code<V,E,Z,H>
  for +dr: Graph.Code<W,F,Z,H>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for result: Lift.Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q>
  Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,Lift.code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,result)),dr)

law lift_unique:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Z: Data
  for -H: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +point: Graph.Shape<U,G>
  for +target: Graph.Shape<Z,H>
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for +dl: Graph.Code<V,E,Z,H>
  for +dr: Graph.Code<W,F,Z,H>
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for candidate: Diagram.Hom<S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q>
  for result: Lift.Mediated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q>
  for left_factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,Diagram.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q,candidate)),dl)
  for right_factor: Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,Diagram.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q,candidate)),dr)
  Graph.Same(U,G,Z,H,Diagram.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),Q,candidate),Lift.code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,Q,result))

law identity_right_factor:
  for -X: Data
  for -Y: Data
  for -V: Data
  for -E: Data
  for -Z: Data
  for -H: Data
  for +f: Graph.Code<X,Y,V,E>
  for +left: Graph.Code<V,E,Z,H>
  for +right: Graph.Code<X,Y,Z,H>
  for compatible: Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,f,left),Graph.compose(X,Y,X,Y,Z,H,Graph.identity(X,Y),right))
  Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,f,left),right)

law identity_unique:
  for -V: Data
  for -E: Data
  for -Z: Data
  for -H: Data
  for +candidate: Graph.Code<V,E,Z,H>
  for +mediator: Graph.Code<V,E,Z,H>
  for factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,V,E,Z,H,Graph.identity(V,E),candidate),mediator)
  Graph.Same(V,E,Z,H,candidate,mediator)

law identity_mediation:
  for -X: Data
  for -Y: Data
  for -V: Data
  for -E: Data
  for -Z: Data
  for -H: Data
  for +source: Graph.Shape<X,Y>
  for +point: Graph.Shape<V,E>
  for +target: Graph.Shape<Z,H>
  for +f: Graph.Code<X,Y,V,E>
  for +left: Graph.Code<V,E,Z,H>
  for +right: Graph.Code<X,Y,Z,H>
  for left_valid: Graph.Valid(V,E,Z,H,point,target,left) & Graph.Valid(V,E,Z,H,point,target,left)
  for right_valid: Graph.Valid(X,Y,Z,H,source,target,right) & Graph.Valid(X,Y,Z,H,source,target,right)
  for compatible: Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,f,left),Graph.compose(X,Y,X,Y,Z,H,Graph.identity(X,Y),right)) &
                   Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,f,left),Graph.compose(X,Y,X,Y,Z,H,Graph.identity(X,Y),right))
  Carrier.Mediation<V,E,X,Y,V,E,Z,H,point,target,Graph.identity(V,E),f,left,right>

law identity_universal:
  for -X: Data
  for -Y: Data
  for -V: Data
  for -E: Data
  for +source: Graph.Shape<X,Y>
  for +point: Graph.Shape<V,E>
  for +f: Graph.Code<X,Y,V,E>
  for endpoints: Graph.ShapeValid(V,E,point)
  for valid: Graph.Valid(X,Y,V,E,source,point,f)
  Carrier.Universal<X,Y,V,E,X,Y,V,E,point,source,point,f,Graph.identity(X,Y),Graph.identity(V,E),f>

law fixture_universal:
  Carrier.Universal<Nat,Bool,Nat,Unit,Nat,Bool,Nat,Unit,Fixture.point(),Fixture.source(),Fixture.point(),Fixture.original(),Graph.identity(Nat,Bool),Graph.identity(Nat,Unit),Fixture.original()>

law fixture_mediated:
  Lift.Mediated<Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Unit,Nat,Bool,Nat,Unit,Nat,Unit,Fixture.Indices,Fixture.Indices,Fixture.point(),Fixture.source(),Fixture.point(),Fixture.point(),Fixture.left(),Fixture.right(),Graph.identity(Nat,Unit),Fixture.original(),Fixture.target_left(),Fixture.target_right(),Fixture.Q>

law fixture_input_hom:
  Diagram.Hom<Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Bool,Nat,Unit,Fixture.source(),Fixture.point(),Bank.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Bool,Fixture.Indices,Fixture.right()),Bank.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Unit,Fixture.Indices,Fixture.left())>

law fixture_left_declaration:
  for +n: Nat
  Diagram.Declared(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Unit,Fixture.point(), Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Unit,Nat,Bool,Nat,Unit,Fixture.Indices,Fixture.Indices,Fixture.left(),Fixture.right(),Graph.identity(Nat,Unit),Fixture.original()), Unit{},Bank.binding(Unit,Fixture.Vertices,Fixture.Edges,Nat,Unit,Fixture.Indices,Fixture.left(),Unit{},n))

law fixture_right_declaration:
  for +n: Nat
  Diagram.Declared(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Unit,Fixture.point(), Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Unit,Nat,Bool,Nat,Unit,Fixture.Indices,Fixture.Indices,Fixture.left(),Fixture.right(),Graph.identity(Nat,Unit),Fixture.original()), Unit{},Bank.binding(Unit,Fixture.Vertices,Fixture.Edges,Nat,Unit,Fixture.Indices,Fixture.left(),Unit{},n))

law fixture_bad_rejected:
  for factor: Graph.Same(Nat,Unit,Nat,Unit,
    Graph.compose(Nat,Unit,Nat,Unit,Nat,Unit,Graph.identity(Nat,Unit),Fixture.bad()),Fixture.target_left())
  Empty

law fixture_missing_right_rejected:
  for compatible: Graph.Same(Nat,Bool,Nat,Unit,
    Graph.compose(Nat,Bool,Nat,Unit,Nat,Unit,Fixture.original(),Fixture.target_left()),
    Graph.compose(Nat,Bool,Nat,Unit,Nat,Unit,Fixture.original(),Fixture.bad()))
  Empty

law fixture_edge_noninjective:
  for injective: @+x: Bool -> @+y: Bool ->
    Fn.At(Bool,Unit,Graph.edge_code(Nat,Bool,Nat,Unit,Fixture.original()),x,Unit{}) ->
    Fn.At(Bool,Unit,Graph.edge_code(Nat,Bool,Nat,Unit,Fixture.original()),y,Unit{}) -> {x == y : Bool}
  Empty

law observations:
  {Fixture.main() == [3n,3n,0n,5n] : List<&2,Nat>}
