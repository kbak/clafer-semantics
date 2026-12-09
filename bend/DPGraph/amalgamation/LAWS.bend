import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../semantic/Fixture.bend as Logic
import ../restriction/Model.bend as Model
import ../pushout/Bank.bend as Bank
import ../pushout/Union.bend as Union
import ../pushout/Models.bend as Models
import ../pushoutuniversal/Carrier.bend as Carrier
import ../pushoutuniversal/Identity.bend as Identity
import ./Amalgamation.bend as Amalgamation
import ./Restriction.bend as Restriction
import ./Roundtrip.bend as Roundtrip
import ./Satisfaction.bend as Satisfaction
import ./Fixture.bend as Fixture

law satisfaction_image:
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
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for declared: Bank.Valid(S,A,R,arity,V,E,J,source,bank)
  for realized: Bank.Valid(S,A,R,arity,V,E,J,source,bank)
  for factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,leg,mediator),destination)
  for holds: Model.IsModel(S,A,R,arity,V,E,Z,H,source,Bank.Member(S,A,R,V,E,J,bank),meaning,destination)
  for respects: Diagram.Extensional(S,A,R,Z,H,meaning)
  for +p: S
  for +b: Graph.Code<A(p),R(p),U,G>
  for member: Bank.Member(S,A,R,U,G,J,Bank.translate(S,A,R,V,E,U,G,J,bank,leg),p,b)
  Semantics.CodeSatisfies(S,A,R,U,G,Z,H,meaning,p,b,mediator)

law satisfaction_holds:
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
  for +mc: Graph.Code<U,G,Z,H>
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for ld: Bank.Valid(S,A,R,arity,V,E,J,ls,left)
  for lr: Bank.Valid(S,A,R,arity,V,E,J,ls,left)
  for rd: Bank.Valid(S,A,R,arity,W,F,K,rs,right)
  for rr: Bank.Valid(S,A,R,arity,W,F,K,rs,right)
  for lf: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,mc),dl)
  for rf: Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,mc),dr)
  for left_holds: Model.IsModel(S,A,R,arity,V,E,Z,H,ls,Bank.Member(S,A,R,V,E,J,left),meaning,dl)
  for right_holds: Model.IsModel(S,A,R,arity,W,F,Z,H,rs,Bank.Member(S,A,R,W,F,K,right),meaning,dr)
  for respects: Diagram.Extensional(S,A,R,Z,H,meaning)
  for +p: S
  for +b: Graph.Code<A(p),R(p),U,G>
  for declaration: Diagram.Declared(S,A,R,arity,U,G,point,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),p,b)
  Semantics.CodeSatisfies(S,A,R,U,G,Z,H,meaning,p,b,mc)

law amalgamation_from_mediation:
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
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for left_valid: Bank.Valid(S,A,R,arity,V,E,J,ls,left) & Bank.Valid(S,A,R,arity,V,E,J,ls,left)
  for right_valid: Bank.Valid(S,A,R,arity,W,F,K,rs,right) & Bank.Valid(S,A,R,arity,W,F,K,rs,right)
  for left_holds: Model.IsModel(S,A,R,arity,V,E,Z,H,ls,Bank.Member(S,A,R,V,E,J,left),meaning,dl)
  for right_holds: Model.IsModel(S,A,R,arity,W,F,Z,H,rs,Bank.Member(S,A,R,W,F,K,right),meaning,dr)
  for respects: Diagram.Extensional(S,A,R,Z,H,meaning)
  for mediation: Carrier.Mediation<V,E,W,F,U,G,Z,H,point,target,lc,rc,dl,dr>
  Amalgamation.Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning>

law amalgamation_build:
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
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for -X: Data
  for -Y: Data
  for +fc: Graph.Code<X,Y,V,E>
  for +jc: Graph.Code<X,Y,W,F>
  for +dl: Graph.Code<V,E,Z,H>
  for +dr: Graph.Code<W,F,Z,H>
  for left_valid: Bank.Valid(S,A,R,arity,V,E,J,ls,left) & Bank.Valid(S,A,R,arity,V,E,J,ls,left)
  for right_valid: Bank.Valid(S,A,R,arity,W,F,K,rs,right) & Bank.Valid(S,A,R,arity,W,F,K,rs,right)
  for lv: Graph.Valid(V,E,Z,H,ls,target,dl) & Graph.Valid(V,E,Z,H,ls,target,dl)
  for rv: Graph.Valid(W,F,Z,H,rs,target,dr) & Graph.Valid(W,F,Z,H,rs,target,dr)
  for left_holds: Model.IsModel(S,A,R,arity,V,E,Z,H,ls,Bank.Member(S,A,R,V,E,J,left),meaning,dl)
  for right_holds: Model.IsModel(S,A,R,arity,W,F,Z,H,rs,Bank.Member(S,A,R,W,F,K,right),meaning,dr)
  for agreement: Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,fc,dl),Graph.compose(X,Y,W,F,Z,H,jc,dr)) & Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,fc,dl),Graph.compose(X,Y,W,F,Z,H,jc,dr))
  for endpoints: Graph.ShapeValid(Z,H,target)
  for respects: Diagram.Extensional(S,A,R,Z,H,meaning)
  for universal: Carrier.Universal<X,Y,V,E,W,F,U,G,ls,rs,point,fc,jc,lc,rc>
  Amalgamation.Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning>

law amalgamation_of_compatible:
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
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for -X: Data
  for -Y: Data
  for +fc: Graph.Code<X,Y,V,E>
  for +jc: Graph.Code<X,Y,W,F>
  for left_valid: Bank.Valid(S,A,R,arity,V,E,J,ls,left) & Bank.Valid(S,A,R,arity,V,E,J,ls,left)
  for right_valid: Bank.Valid(S,A,R,arity,W,F,K,rs,right) & Bank.Valid(S,A,R,arity,W,F,K,rs,right)
  for models: Models.Compatible<S,A,R,arity,X,Y,V,E,W,F,Z,H,ls,rs,target,Bank.Member(S,A,R,V,E,J,left),Bank.Member(S,A,R,W,F,K,right),meaning,fc,jc>
  for spare_left: Graph.Valid(V,E,Z,H,ls,target,Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models))
  for spare_right: Graph.Valid(W,F,Z,H,rs,target,Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models))
  for spare_agreement: Graph.Same(X,Y,Z,H,Graph.compose(X,Y,V,E,Z,H,fc,Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models)),Graph.compose(X,Y,W,F,Z,H,jc,Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models)))
  for endpoints: Graph.ShapeValid(Z,H,target)
  for respects: Diagram.Extensional(S,A,R,Z,H,meaning)
  for universal: Carrier.Universal<X,Y,V,E,W,F,U,G,ls,rs,point,fc,jc,lc,rc>
  Amalgamation.Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models),Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,models),meaning>

law amalgamation_left_factor:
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
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for result: Amalgamation.Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning>
  Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,Amalgamation.code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,result)),dl)

law amalgamation_right_factor:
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
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for result: Amalgamation.Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning>
  Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,Amalgamation.code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,result)),dr)

law amalgamation_unique:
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
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for candidate: Model.Model<S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning>
  for result: Amalgamation.Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning>
  for left_factor: Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,lc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,candidate)),dl)
  for right_factor: Graph.Same(W,F,Z,H,Graph.compose(W,F,U,G,Z,H,rc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,candidate)),dr)
  Model.Same(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,candidate,Amalgamation.model(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,dl,dr,meaning,result))

law restriction_forward:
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
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for -X: Data
  for -Y: Data
  for +fc: Graph.Code<X,Y,V,E>
  for +jc: Graph.Code<X,Y,W,F>
  for +mc: Graph.Code<U,G,Z,H>
  for signatures: Diagram.Signature<S,A,R,arity> & Diagram.Signature<S,A,R,arity>
  for left_valid: Graph.Valid(V,E,U,G,ls,point,lc) & Graph.Valid(V,E,U,G,ls,point,lc)
  for right_valid: Graph.Valid(W,F,U,G,rs,point,rc) & Graph.Valid(W,F,U,G,rs,point,rc)
  for valid: Graph.Valid(U,G,Z,H,point,target,mc) & Graph.Valid(U,G,Z,H,point,target,mc)
  for holds: Model.IsModel(S,A,R,arity,U,G,Z,H,point,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,mc) & Model.IsModel(S,A,R,arity,U,G,Z,H,point,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,mc)
  for commuting: Graph.Same(X,Y,U,G,Graph.compose(X,Y,V,E,U,G,fc,lc),Graph.compose(X,Y,W,F,U,G,jc,rc))
  Restriction.Restricted<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc>

law restriction_left_projection:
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
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for -X: Data
  for -Y: Data
  for +fc: Graph.Code<X,Y,V,E>
  for +jc: Graph.Code<X,Y,W,F>
  for +mc: Graph.Code<U,G,Z,H>
  for result: Restriction.Restricted<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc>
  Graph.Same(V,E,Z,H,Restriction.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc,result),Graph.compose(V,E,U,G,Z,H,lc,mc))

law restriction_right_projection:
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
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for -X: Data
  for -Y: Data
  for +fc: Graph.Code<X,Y,V,E>
  for +jc: Graph.Code<X,Y,W,F>
  for +mc: Graph.Code<U,G,Z,H>
  for result: Restriction.Restricted<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc>
  Graph.Same(W,F,Z,H,Restriction.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,mc,result),Graph.compose(W,F,U,G,Z,H,rc,mc))

law roundtrip_right_inverse:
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
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for -X: Data
  for -Y: Data
  for +fc: Graph.Code<X,Y,V,E>
  for +jc: Graph.Code<X,Y,W,F>
  for original: Models.Compatible<S,A,R,arity,X,Y,V,E,W,F,Z,H,ls,rs,target,Bank.Member(S,A,R,V,E,J,left),Bank.Member(S,A,R,W,F,K,right),meaning,fc,jc>
  for amalgamated: Amalgamation.Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),meaning>
  for restricted: Restriction.Restricted<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Amalgamation.code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),meaning,amalgamated)>
  (Graph.Same(V,E,Z,H,Restriction.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Amalgamation.code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),meaning,amalgamated),restricted),Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original)) &
     Graph.Same(W,F,Z,H,Restriction.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Amalgamation.code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Amalgamation.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original),meaning,amalgamated),restricted),Amalgamation.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,original)))

law roundtrip_left_inverse:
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
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for -X: Data
  for -Y: Data
  for +fc: Graph.Code<X,Y,V,E>
  for +jc: Graph.Code<X,Y,W,F>
  for original: Model.Model<S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning>
  for restricted: Restriction.Restricted<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,original)>
  for amalgamated: Amalgamation.Amalgamated<S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Restriction.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,original),restricted),Restriction.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,original),restricted),meaning>
  Model.Same(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,original,Amalgamation.model(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,Restriction.left_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,original),restricted),Restriction.right_code(S,A,R,arity,V,E,W,F,U,G,Z,H,J,K,ls,rs,point,target,left,right,lc,rc,meaning,X,Y,fc,jc,Model.underlying(S,A,R,arity,U,G,Z,H,point,target,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),meaning,original),restricted),meaning,amalgamated))

law universal:
  Carrier.Universal<Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.shape(),Fixture.shape(),Fixture.shape(),Fixture.collapse(),Fixture.identity(),Fixture.identity(),Fixture.collapse()>

law bank_valid:
  Bank.Valid(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Bool,Fixture.Indices,Fixture.shape(),Fixture.bank())

law respects:
  Diagram.Extensional(Unit,Fixture.Vertices,Fixture.Edges,Nat,Bool,Fixture.Meaning)

law compatible:
  Models.Compatible<Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.shape(),Fixture.shape(),Fixture.shape(),Bank.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Bool,Fixture.Indices,Fixture.bank()),Bank.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Bool,Fixture.Indices,Fixture.bank()),Fixture.Meaning,Fixture.collapse(),Fixture.identity()>

law amalgamated:
  Amalgamation.Amalgamated<Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.shape(),Fixture.shape(),Fixture.shape(),Fixture.shape(),Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse(),Fixture.left_map(),Fixture.right_map(),Fixture.Meaning>

law actual_holds:
  Model.IsModel(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Bool,Nat,Bool,Fixture.shape(),Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse()),Fixture.Meaning,Fixture.actual_code())

law wrong_model:
  Model.Model<Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Bool,Nat,Bool,Fixture.shape(),Fixture.shape(),Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse()),Fixture.Meaning>

law forward:
  Restriction.Restricted<Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.shape(),Fixture.shape(),Fixture.shape(),Fixture.shape(),Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse(),Fixture.Meaning,Nat,Bool,Fixture.collapse(),Fixture.identity(),Fixture.actual_code()>

law right_inverse:
  (Graph.Same(Nat,Bool,Nat,Bool,Restriction.left_code(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.shape(),Fixture.shape(),Fixture.shape(),Fixture.shape(),Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse(),Fixture.Meaning,Nat,Bool,Fixture.collapse(),Fixture.identity(),Fixture.actual_code(),Fixture.forward()),Fixture.left_map()) &
     Graph.Same(Nat,Bool,Nat,Bool,Restriction.right_code(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.shape(),Fixture.shape(),Fixture.shape(),Fixture.shape(),Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse(),Fixture.Meaning,Nat,Bool,Fixture.collapse(),Fixture.identity(),Fixture.actual_code(),Fixture.forward()),Fixture.right_map()))

law left_inverse:
  Model.Same(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Bool,Nat,Bool,Fixture.shape(),Fixture.shape(),Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse()),Fixture.Meaning,Fixture.amalgamated_model(),Amalgamation.model(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.shape(),Fixture.shape(),Fixture.shape(),Fixture.shape(),Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse(),Fixture.left_map(),Fixture.right_map(),Fixture.Meaning,Fixture.reconstructed()))

law incompatible:
  for same: Graph.Same(Nat,Bool,Nat,Bool,Graph.compose(Nat,Bool,Nat,Bool,Nat,Bool,Fixture.collapse(),Fixture.left_map()),Graph.compose(Nat,Bool,Nat,Bool,Nat,Bool,Fixture.identity(),Fixture.left_map()))
  Empty

law nonidentity:
  for same: Graph.Same(Nat,Bool,Nat,Bool,Fixture.collapse(),Fixture.identity())
  Empty

law parallel_distinct:
  for same: {Fixture.read_edge(Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse()),False{},Fixture.amalgamated_model()) == Fixture.read_edge(Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse()),True{},Fixture.amalgamated_model()) : Bool}
  Empty

law candidate_left_factor:
  Graph.Same(Nat,Bool,Nat,Bool,Graph.compose(Nat,Bool,Nat,Bool,Nat,Bool,Fixture.identity(),Model.underlying(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Bool,Nat,Bool,Fixture.shape(),Fixture.shape(),Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse()),Fixture.Meaning,Fixture.candidate())),Fixture.left_map())

law candidate_vertex:
  for +n: Nat
  {Fixture.read_vertex(Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse()),n,Fixture.candidate()) == n : Nat}

law candidate_edge:
  for +e: Bool
  {Fixture.read_edge(Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Bool,Nat,Bool,Nat,Bool,Fixture.Indices,Fixture.Indices,Fixture.bank(),Fixture.bank(),Fixture.identity(),Fixture.collapse()),e,Fixture.candidate()) == Bool.not(e) : Bool}

law restricted_left:
  for +n: Nat
  {Fixture.restricted_left(n) == n : Nat}

law restricted_right:
  for +n: Nat
  {Fixture.restricted_right(n) == 0n : Nat}

law observations:
  {Fixture.main() == [5n,1n,0n,5n,0n] : List<&2,Nat>}
