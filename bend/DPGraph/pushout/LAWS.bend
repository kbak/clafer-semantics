import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../restriction/Model.bend as Model
import ./Bank.bend as Bank
import ./Union.bend as Union
import ./Cocone.bend as Cocone
import ./Models.bend as Models
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture

law checker_complete:
  for +isolated: Bool
  for member: Diagram.Declared(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Bool,Unit,Fixture.shape(),Fixture.Member,Unit{},Fixture.binding(isolated))
  {Candidate.check(isolated) == True{} : Bool}

law checker_sound:
  for +isolated: Bool
  for accepted: {Candidate.check(isolated) == True{} : Bool}
  Diagram.Declared(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Bool,Unit,Fixture.shape(),Fixture.Member,Unit{},Fixture.binding(isolated))

law bank_extensional:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -J: @p: S -> Data
  for +bank: Bank.Code<S,A,R,V,E,J>
  for +p: S
  for +b: Graph.Code<A(p),R(p),V,E>
  for +c: Graph.Code<A(p),R(p),V,E>
  for same: Graph.Same(A(p),R(p),V,E,b,c)
  for member: Bank.Member(S,A,R,V,E,J,bank,p,b)
  Bank.Member(S,A,R,V,E,J,bank,p,c)

law bank_declared:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -J: @p: S -> Data
  for -shape: Graph.Shape<V,E>
  for +bank: Bank.Code<S,A,R,V,E,J>
  for valid: Bank.Valid(S,A,R,arity,V,E,J,shape,bank)
  for +p: S
  for +i: J(p)
  Diagram.Declared(S,A,R,arity,V,E,shape,Bank.Member(S,A,R,V,E,J,bank),p,Bank.binding(S,A,R,V,E,J,bank,p,i))

law bank_translate_binding:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -J: @p: S -> Data
  for +bank: Bank.Code<S,A,R,V,E,J>
  for +map: Graph.Code<V,E,W,F>
  for +p: S
  for +i: J(p)
  Graph.Same(A(p),R(p),W,F,Bank.binding(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map),p,i),Graph.compose(A(p),R(p),V,E,W,F,Bank.binding(S,A,R,V,E,J,bank,p,i),map))

law bank_translate_valid:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -J: @p: S -> Data
  for +source: Graph.Shape<V,E>
  for +target: Graph.Shape<W,F>
  for +bank: Bank.Code<S,A,R,V,E,J>
  for +map: Graph.Code<V,E,W,F>
  for signature: Diagram.Signature<S,A,R,arity>
  for bank_valid: Bank.Valid(S,A,R,arity,V,E,J,source,bank)
  for map_valid: Graph.Valid(V,E,W,F,source,target,map)
  Bank.Valid(S,A,R,arity,W,F,J,target,Bank.translate(S,A,R,V,E,W,F,J,bank,map))

law union_left_member:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for +p: S
  for +b: Graph.Code<A(p),R(p),V,E>
  for member: Bank.Member(S,A,R,V,E,J,left,p,b)
  Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)(p,Graph.compose(A(p),R(p),V,E,U,G,b,lc))

law union_right_member:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for +p: S
  for +b: Graph.Code<A(p),R(p),W,F>
  for member: Bank.Member(S,A,R,W,F,K,right,p,b)
  Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)(p,Graph.compose(A(p),R(p),W,F,U,G,b,rc))

law union_extensional:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for +p: S
  for +b: Graph.Code<A(p),R(p),U,G>
  for +c: Graph.Code<A(p),R(p),U,G>
  for same: Graph.Same(A(p),R(p),U,G,b,c)
  for member: Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)(p,b)
  Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)(p,c)

law union_left_preserves:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +point: Graph.Shape<U,G>
  for signature: Diagram.Signature<S,A,R,arity>
  for valid: Graph.Valid(V,E,U,G,ls,point,lc)
  for +p: S
  for +b: Graph.Code<A(p),R(p),V,E>
  for dec: Diagram.Declared(S,A,R,arity,V,E,ls,Bank.Member(S,A,R,V,E,J,left),p,b)
  Diagram.Declared(S,A,R,arity,U,G,point,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),p,Graph.compose(A(p),R(p),V,E,U,G,b,lc))

law union_right_preserves:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +point: Graph.Shape<U,G>
  for signature: Diagram.Signature<S,A,R,arity>
  for valid: Graph.Valid(W,F,U,G,rs,point,rc)
  for +p: S
  for +b: Graph.Code<A(p),R(p),W,F>
  for dec: Diagram.Declared(S,A,R,arity,W,F,rs,Bank.Member(S,A,R,W,F,K,right),p,b)
  Diagram.Declared(S,A,R,arity,U,G,point,Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc),p,Graph.compose(A(p),R(p),W,F,U,G,b,rc))

law union_inl:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +point: Graph.Shape<U,G>
  for signature: Diagram.Signature<S,A,R,arity>
  for valid: Graph.Valid(V,E,U,G,ls,point,lc) & Graph.Valid(V,E,U,G,ls,point,lc)
  Diagram.Hom<S,A,R,arity,V,E,U,G,ls,point,Bank.Member(S,A,R,V,E,J,left),Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)>

law union_inr:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for +lc: Graph.Code<V,E,U,G>
  for +rc: Graph.Code<W,F,U,G>
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +point: Graph.Shape<U,G>
  for signature: Diagram.Signature<S,A,R,arity>
  for valid: Graph.Valid(W,F,U,G,rs,point,rc) & Graph.Valid(W,F,U,G,rs,point,rc)
  Diagram.Hom<S,A,R,arity,W,F,U,G,rs,point,Bank.Member(S,A,R,W,F,K,right),Union.Member(S,A,R,V,E,W,F,U,G,J,K,left,right,lc,rc)>

law union_object:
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
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +point: Graph.Shape<U,G>
  for endpoints: Graph.ShapeValid(U,G,point)
  for lb: Bank.Certified<S,A,R,arity,V,E,J,ls>
  for rb: Bank.Certified<S,A,R,arity,W,F,K,rs>
  for l: Graph.CertifiedMap<V,E,U,G,ls,point>
  for r: Graph.CertifiedMap<W,F,U,G,rs,point>
  Diagram.Object<S,A,R,U,G>

law cocone_lift:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -X: Data
  for -Y: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for -fc: Graph.Code<X,Y,V,E>
  for -jc: Graph.Code<X,Y,W,F>
  for source_left: Bank.Valid(S,A,R,arity,V,E,J,ls,left)
  for source_right: Bank.Valid(S,A,R,arity,W,F,K,rs,right)
  for signatures: Diagram.Signature<S,A,R,arity> & Diagram.Signature<S,A,R,arity>
  for carrier: Cocone.Carrier<X,Y,V,E,W,F,U,G,ls,rs,fc,jc>
  Cocone.Lifted<S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc>

law cocone_object:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -X: Data
  for -Y: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for -ls: Graph.Shape<V,E>
  for -rs: Graph.Shape<W,F>
  for +left: Bank.Code<S,A,R,V,E,J>
  for +right: Bank.Code<S,A,R,W,F,K>
  for -fc: Graph.Code<X,Y,V,E>
  for -jc: Graph.Code<X,Y,W,F>
  for lifted: Cocone.Lifted<S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc>
  Diagram.Object<S,A,R,U,G>

law cocone_commutes:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -X: Data
  for -Y: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -J: @p: S -> Data
  for -K: @p: S -> Data
  for -ls: Graph.Shape<V,E>
  for -rs: Graph.Shape<W,F>
  for -left: Bank.Code<S,A,R,V,E,J>
  for -right: Bank.Code<S,A,R,W,F,K>
  for +fc: Graph.Code<X,Y,V,E>
  for +jc: Graph.Code<X,Y,W,F>
  for fr: Graph.Realizes(X,Y,V,E,fc)
  for jr: Graph.Realizes(X,Y,W,F,jc)
  for lifted: Cocone.Lifted<S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc>
  Cocone.Commutes(S,A,R,arity,X,Y,V,E,W,F,U,G,J,K,ls,rs,left,right,fc,jc,lifted)

law models_restrict:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -X: Data
  for -Y: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for +source: Graph.Shape<X,Y>
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +omega: Graph.Shape<U,G>
  for -D: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for f: Diagram.Hom<S,A,R,arity,X,Y,V,E,source,ls,D,P>
  for j: Diagram.Hom<S,A,R,arity,X,Y,W,F,source,rs,D,Q>
  for models: Models.Compatible<S,A,R,arity,X,Y,V,E,W,F,U,G,ls,rs,omega,P,Q,meaning,
                  Diagram.underlying(S,A,R,arity,X,Y,V,E,source,ls,D,P,f),
                  Diagram.underlying(S,A,R,arity,X,Y,W,F,source,rs,D,Q,j)>
  Models.Restricted<S,A,R,arity,X,Y,U,G,source,omega,D,meaning>

law models_restrict_left:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -X: Data
  for -Y: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for +source: Graph.Shape<X,Y>
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +omega: Graph.Shape<U,G>
  for -D: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for f: Diagram.Hom<S,A,R,arity,X,Y,V,E,source,ls,D,P>
  for j: Diagram.Hom<S,A,R,arity,X,Y,W,F,source,rs,D,Q>
  for models: Models.Compatible<S,A,R,arity,X,Y,V,E,W,F,U,G,ls,rs,omega,P,Q,meaning,
                  Diagram.underlying(S,A,R,arity,X,Y,V,E,source,ls,D,P,f),
                  Diagram.underlying(S,A,R,arity,X,Y,W,F,source,rs,D,Q,j)>
  Graph.Same(X,Y,U,G, Models.left_code(S,A,R,arity,X,Y,U,G,source,omega,D,meaning,Models.restrict(S,A,R,arity,X,Y,V,E,W,F,U,G,source,ls,rs,omega,D,P,Q,meaning,f,j,models)), Models.left_expected(S,A,R,arity,X,Y,V,E,W,F,U,G,ls,rs,omega,P,Q,meaning,Diagram.underlying(S,A,R,arity,X,Y,V,E,source,ls,D,P,f),Diagram.underlying(S,A,R,arity,X,Y,W,F,source,rs,D,Q,j),models))

law models_restrict_right:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -X: Data
  for -Y: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for +source: Graph.Shape<X,Y>
  for +ls: Graph.Shape<V,E>
  for +rs: Graph.Shape<W,F>
  for +omega: Graph.Shape<U,G>
  for -D: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for f: Diagram.Hom<S,A,R,arity,X,Y,V,E,source,ls,D,P>
  for j: Diagram.Hom<S,A,R,arity,X,Y,W,F,source,rs,D,Q>
  for models: Models.Compatible<S,A,R,arity,X,Y,V,E,W,F,U,G,ls,rs,omega,P,Q,meaning,
                  Diagram.underlying(S,A,R,arity,X,Y,V,E,source,ls,D,P,f),
                  Diagram.underlying(S,A,R,arity,X,Y,W,F,source,rs,D,Q,j)>
  Graph.Same(X,Y,U,G, Models.right_code(S,A,R,arity,X,Y,U,G,source,omega,D,meaning,Models.restrict(S,A,R,arity,X,Y,V,E,W,F,U,G,source,ls,rs,omega,D,P,Q,meaning,f,j,models)), Models.right_expected(S,A,R,arity,X,Y,V,E,W,F,U,G,ls,rs,omega,P,Q,meaning,Diagram.underlying(S,A,R,arity,X,Y,V,E,source,ls,D,P,f),Diagram.underlying(S,A,R,arity,X,Y,W,F,source,rs,D,Q,j),models))

law fixture_declared_left:
  Diagram.Declared(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Bool,Unit,Fixture.shape(),Fixture.Member,Unit{},Fixture.binding(False{}))

law fixture_declared_right:
  Diagram.Declared(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Bool,Unit,Fixture.shape(),Fixture.Member,Unit{},Fixture.binding(True{}))

law fixture_isolated_distinct:
  for same: Graph.Same(Bool,Unit,Bool,Unit,Fixture.binding(False{}),Fixture.binding(True{}))
  Empty

law fixture_square:
  Cocone.Commutes(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Bool,Unit,Bool,Unit,Bool,Unit,Bool,Unit,Fixture.Indices,Fixture.Indices,Fixture.shape(),Fixture.shape(),Fixture.left(),Fixture.right(),Fixture.collapse(),Fixture.collapse(),Fixture.lifted())

law fixture_shared:
  Graph.Same(Bool,Unit,Unit,Unit, Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,Fixture.binding(False{}),Fixture.to_unit()), Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,Fixture.binding(True{}),Fixture.to_unit()))

law fixture_shared_left:
  Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Bool,Unit,Bool,Unit,Unit,Unit,Fixture.Indices,Fixture.Indices,Fixture.left(),Fixture.right(),Fixture.to_unit(),Fixture.to_unit(),Unit{},Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,Fixture.binding(False{}),Fixture.to_unit()))

law fixture_shared_right:
  Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Bool,Unit,Bool,Unit,Unit,Unit,Fixture.Indices,Fixture.Indices,Fixture.left(),Fixture.right(),Fixture.to_unit(),Fixture.to_unit(),Unit{},Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,Fixture.binding(False{}),Fixture.to_unit()))

law fixture_shared_declared_right:
  Diagram.Declared(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Unit,Unit,Fixture.unit_shape(), Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Bool,Unit,Bool,Unit,Unit,Unit,Fixture.Indices,Fixture.Indices,Fixture.left(),Fixture.right(),Fixture.to_unit(),Fixture.to_unit()), Unit{},Graph.compose(Bool,Unit,Bool,Unit,Unit,Unit,Fixture.binding(False{}),Fixture.to_unit()))

law fixture_natural_declared:
  for +n: Nat
  Diagram.Declared(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Unit,Fixture.nat_shape(),Bank.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Unit,Fixture.Nats,Fixture.naturals()),Unit{},Bank.binding(Unit,Fixture.Vertices,Fixture.Edges,Nat,Unit,Fixture.Nats,Fixture.naturals(),Unit{},n))

law fixture_natural_union:
  for +n: Nat
  Diagram.Declared(Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Nat,Unit,Fixture.nat_shape(), Union.Member(Unit,Fixture.Vertices,Fixture.Edges,Nat,Unit,Nat,Unit,Nat,Unit,Fixture.Nats,Fixture.Nats,Fixture.naturals(),Fixture.naturals(),Graph.identity(Nat,Unit),Graph.identity(Nat,Unit)), Unit{},Bank.binding(Unit,Fixture.Vertices,Fixture.Edges,Nat,Unit,Fixture.Nats,Fixture.naturals(),Unit{},n))

law fixture_compatible:
  Models.Compatible<Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Bool,Unit,Bool,Unit,Bool,Unit,Nat,Unit,Fixture.shape(),Fixture.shape(),Fixture.nat_shape(),Fixture.left_predicate,Fixture.right_predicate,Fixture.meaning,Fixture.collapse(),Fixture.collapse()>

law fixture_restricted:
  Models.Restricted<Unit,Fixture.Vertices,Fixture.Edges,Fixture.arity,Bool,Unit,Nat,Unit,Fixture.shape(),Fixture.nat_shape(),Fixture.EmptyMember,Fixture.meaning>

law fixture_left_only_rejects:
  for member: Bank.Member(Unit,Fixture.Vertices,Fixture.Edges,Bool,Unit,Fixture.Indices,Fixture.left(),Unit{},Fixture.binding(True{}))
  Empty

law fixture_different_models:
  for same: Graph.Same(Bool,Unit,Nat,Unit,
    Bank.binding(Unit,Fixture.Vertices,Fixture.Edges,Nat,Unit,Fixture.Nats,Fixture.naturals(),Unit{},0n),
    Bank.binding(Unit,Fixture.Vertices,Fixture.Edges,Nat,Unit,Fixture.Nats,Fixture.naturals(),Unit{},5n))
  Empty

law observations:
  {Fixture.main() == [1n,1n,0n,1n,5n] : List<&2,Nat>}
