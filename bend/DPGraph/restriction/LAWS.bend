import Base
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ./Model.bend as Model
import ./Fixture.bend as Fixture
import ../semantic/Finite.bend as Finite
import ../semantic/Fixture.bend as Infinite

law model_holds:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for +source: Graph.Shape<V,E>
  for +omega: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for m: Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>
  Model.IsModel(S,A,R,arity,V,E,U,G,source,P,meaning,Model.underlying(S,A,R,arity,V,E,U,G,source,omega,P,meaning,m))

law model_refl:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for +source: Graph.Shape<V,E>
  for +omega: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for m: Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>
  Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,m,m)

law model_sym:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for +source: Graph.Shape<V,E>
  for +omega: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for m: Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>
  for n: Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>
  for eq: Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,m,n)
  Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,n,m)

law model_trans:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for +source: Graph.Shape<V,E>
  for +omega: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for m: Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>
  for n: Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>
  for o: Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>
  for mn: Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,m,n)
  for no: Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,n,o)
  Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,m,o)

law certificate_independent:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for +source: Graph.Shape<V,E>
  for +omega: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for +code: Graph.Code<V,E,U,G>
  for v1: Graph.Valid(V,E,U,G,source,omega,code)
  for v2: Graph.Valid(V,E,U,G,source,omega,code)
  for h1: Model.IsModel(S,A,R,arity,V,E,U,G,source,P,meaning,code)
  for h2: Model.IsModel(S,A,R,arity,V,E,U,G,source,P,meaning,code)
  Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,Model.Model{code,v1,h1},Model.Model{code,v2,h2})

law isModel_reduct:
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
  for +mc: Graph.Code<W,F,U,G>
  for hm: Model.IsModel(S,A,R,arity,W,F,U,G,target,Q,meaning,mc)
  Model.IsModel(S,A,R,arity,V,E,U,G,source,P,meaning,Graph.compose(V,E,W,F,U,G,Diagram.underlying(S,A,R,arity,V,E,W,F,source,target,P,Q,f),mc))

law reduct_map:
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
  for m: Model.Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning>
  Graph.Same(V,E,U,G,Model.underlying(S,A,R,arity,V,E,U,G,source,omega,P,meaning,Model.reduct(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,f,m)),Graph.compose(V,E,W,F,U,G,Diagram.underlying(S,A,R,arity,V,E,W,F,source,target,P,Q,f),Model.underlying(S,A,R,arity,W,F,U,G,target,omega,Q,meaning,m)))

law reduct_id:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for +source: Graph.Shape<V,E>
  for +omega: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for m: Model.Model<S,A,R,arity,V,E,U,G,source,omega,P,meaning>
  Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,Model.reduct(S,A,R,arity,V,E,V,E,U,G,source,source,omega,P,P,meaning,Diagram.identity(S,A,R,arity,V,E,source,P),m),m)

law reduct_comp:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -X: Data
  for -Y: Data
  for -U: Data
  for -G: Data
  for +source: Graph.Shape<V,E>
  for +middle: Graph.Shape<W,F>
  for +target: Graph.Shape<X,Y>
  for +omega: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for -T: @p: S -> @b: Graph.Code<A(p),R(p),X,Y> -> Type
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  for g: Diagram.Hom<S,A,R,arity,W,F,X,Y,middle,target,Q,T>
  for m: Model.Model<S,A,R,arity,X,Y,U,G,target,omega,T,meaning>
  Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,Model.reduct(S,A,R,arity,V,E,X,Y,U,G,source,target,omega,P,T,meaning,Diagram.compose(S,A,R,arity,V,E,W,F,X,Y,source,middle,target,P,Q,T,f,g),m),Model.reduct(S,A,R,arity,V,E,W,F,U,G,source,middle,omega,P,Q,meaning,f,Model.reduct(S,A,R,arity,W,F,X,Y,U,G,middle,target,omega,Q,T,meaning,g,m)))

law reduct_cong:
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
  for f2: Diagram.Hom<S,A,R,arity,V,E,W,F,source,target,P,Q>
  for m: Model.Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning>
  for m2: Model.Model<S,A,R,arity,W,F,U,G,target,omega,Q,meaning>
  for ef: Diagram.Same(S,A,R,arity,V,E,W,F,source,target,P,Q,f,f2)
  for em: Model.Same(S,A,R,arity,W,F,U,G,target,omega,Q,meaning,m,m2)
  Model.Same(S,A,R,arity,V,E,U,G,source,omega,P,meaning,Model.reduct(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,f,m),Model.reduct(S,A,R,arity,V,E,W,F,U,G,source,target,omega,P,Q,meaning,f2,m2))

law interpreted_model:
  Model.Model<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Finite.Source,Fixture.Meaning>

law interpretation_respects:
  Semantics.Interpretation<Unit,Finite.Vertices,Finite.Arrows,Finite.Vertex,Bool>

law identity_fails:
  for h: Model.IsModel(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.Source,Fixture.Meaning,Graph.identity(Finite.Vertex,Bool))
  Empty

law bare_graph_map_fails:
  for h: Model.IsModel(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.Source,Fixture.Meaning,Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Graph.identity(Finite.Vertex,Bool),Finite.swap()))
  Empty

law reflection_fails:
  for reflect: Model.IsModel(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.Missing,Fixture.Meaning,Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Graph.identity(Finite.Vertex,Bool),Graph.identity(Finite.Vertex,Bool))) -> Model.IsModel(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.Source,Fixture.Meaning,Graph.identity(Finite.Vertex,Bool))
  Empty

law empty_inclusion:
  Diagram.Hom<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.source_shape(),Finite.Missing,Finite.Source>

law candidate_restriction:
  Graph.EqualMap(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Fixture.candidate(),Fixture.restricted_map(Fixture.restricted_model()))

law observations:
  {Fixture.main() == [1n,1n,2n,1n,1n,0n,5n] : List<&2,Nat>}

law infinite_vertices:
  for +n: Nat
  {Fixture.infinite_read(n,Fixture.infinite_reduct()) == n : Nat}

law explicit_composition:
  Model.Same(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Finite.Source,Fixture.Meaning,Fixture.composed_model(),Fixture.twice_model())

law explicit_identity:
  Model.Same(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.target_shape(),Finite.target_shape(),Finite.Target,Fixture.Meaning,Model.reduct(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.target_shape(),Finite.target_shape(),Finite.target_shape(),Finite.Target,Finite.Target,Fixture.Meaning,Diagram.identity(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.target_shape(),Finite.Target),Fixture.target_model()),Fixture.target_model())

law empty_model:
  Model.Model<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Finite.Missing,Fixture.Meaning>
