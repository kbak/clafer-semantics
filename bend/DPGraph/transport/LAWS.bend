import Base
import ./Fixture.bend as Fixture
import ../semantic/Fixture.bend as Infinite
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../restriction/Model.bend as Model

law injective:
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
  for +source: Graph.Shape<V,E>
  for +target: Graph.Shape<W,F>
  for +omega: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,target,P,Q>
  for j: Diagram.Hom<S,A,R,arity,W,F,V,E,target,source,Q,P>
  for split: Graph.Same(W,F,W,F,Graph.compose(W,F,V,E,W,F,Diagram.underlying(S,A,R,arity,W,F,V,E,target,source,Q,P,j),Diagram.underlying(S,A,R,arity,V,E,W,F,source,target,P,Q,f)),Graph.identity(W,F))
  for m: Model.Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning>
  for n: Model.Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning>
  for same: Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,Model.reduct(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,f,m),Model.reduct(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,f,n))
  Model.Same(S,A,R,arity,W,F,U,G,target,omega,Q,meaning,m,n)

law surjective:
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
  for +source: Graph.Shape<V,E>
  for +target: Graph.Shape<W,F>
  for +omega: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,target,P,Q>
  for j: Diagram.Hom<S,A,R,arity,W,F,V,E,target,source,Q,P>
  for split: Graph.Same(V,E,V,E,Graph.compose(V,E,W,F,V,E,Diagram.underlying(S,A,R,arity,V,E,W,F,source,target,P,Q,f),Diagram.underlying(S,A,R,arity,W,F,V,E,target,source,Q,P,j)),Graph.identity(V,E))
  for m: Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>
  (&n: Model.Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning> -> Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,Model.reduct(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,f,n),m))

law split:
  Graph.Same(Nat,Unit,Nat,Unit,Graph.compose(Nat,Unit,Nat,Bool,Nat,Unit,Fixture.section(False{}),Infinite.collapse()),Graph.identity(Nat,Unit))

law reverse_split_fails:
  for eq: Graph.Same(Nat,Bool,Nat,Bool,Graph.compose(Nat,Bool,Nat,Unit,Nat,Bool,Infinite.collapse(),Fixture.section(False{})),Graph.identity(Nat,Bool))
  Empty

law projection_injective:
  for m: Fixture.Models(Unit)
  for n: Fixture.Models(Unit)
  for eq: Fixture.same(Bool,Fixture.restrict(Bool,Unit,Fixture.projection(),m),Fixture.restrict(Bool,Unit,Fixture.projection(),n))
  Fixture.same(Unit,m,n)

law inclusion_surjective:
  for m: Fixture.Models(Unit)
  (&n: Fixture.Models(Bool) -> Fixture.same(Unit,Fixture.restrict(Unit,Bool,Fixture.inclusion(),n),m))

law inclusion_not_injective:
  for inj: @m: Fixture.Models(Bool) -> @n: Fixture.Models(Bool) -> Fixture.same(Unit,Fixture.restrict(Unit,Bool,Fixture.inclusion(),m),Fixture.restrict(Unit,Bool,Fixture.inclusion(),n)) -> Fixture.same(Bool,m,n)
  Empty

law projection_no_identity_preimage:
  for m: Fixture.Models(Unit)
  for eq: Fixture.same(Bool,Fixture.restrict(Bool,Unit,Fixture.projection(),m),Fixture.identity())
  Empty

law candidate_preimage:
  Graph.Same(Nat,Bool,Nat,Bool,Fixture.map(Bool,Fixture.candidate()),Fixture.map(Bool,Fixture.constant(True{})))

law candidate_restricts:
  Fixture.same(Unit,Fixture.restrict(Unit,Bool,Fixture.inclusion(),Fixture.candidate()),Fixture.small(True{}))

law infinite_vertices:
  for +n: Nat
  {Fixture.model_vertex(Fixture.candidate(),n) == n : Nat}

law observations:
  {Fixture.main() == [1n,1n,1n,0n,0n,5n] : List<&2,Nat>}

law nonempty_declaration:
  Diagram.Declared(Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,Bool,Fixture.shape(Bool),p => b => Fixture.Members(Bool,p,b),Unit{},Graph.identity(Nat,Bool))
