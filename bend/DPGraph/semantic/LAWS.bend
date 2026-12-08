import Base
import ./Fixture.bend as Fixture
import ./Finite.bend as Finite
import ./Function.bend as Fn
import ./Graph.bend as Graph
import ./Diagram.bend as Diagram
import ./Semantics.bend as Semantics

law hom_refl:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +source: Graph.Shape<V,E>
  for +middle: Graph.Shape<W,F>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  Diagram.Same(S,A,R,arity,V,E,W,F,source,middle,P,Q,f,f)

law hom_sym:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +source: Graph.Shape<V,E>
  for +middle: Graph.Shape<W,F>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  for g: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  for eq: Diagram.Same(S,A,R,arity,V,E,W,F,source,middle,P,Q,f,g)
  Diagram.Same(S,A,R,arity,V,E,W,F,source,middle,P,Q,g,f)

law hom_trans:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +source: Graph.Shape<V,E>
  for +middle: Graph.Shape<W,F>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  for g: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  for h: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  for fg: Diagram.Same(S,A,R,arity,V,E,W,F,source,middle,P,Q,f,g)
  for gh: Diagram.Same(S,A,R,arity,V,E,W,F,source,middle,P,Q,g,h)
  Diagram.Same(S,A,R,arity,V,E,W,F,source,middle,P,Q,f,h)

law proof_insensitive:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +source: Graph.Shape<V,E>
  for +middle: Graph.Shape<W,F>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for +code: Graph.Code<V,E,W,F>
  for v1: Graph.Valid(V,E,W,F,source,middle,code)
  for v2: Graph.Valid(V,E,W,F,source,middle,code)
  for p1: @+p: S -> @+b: Graph.Code<A(p),R(p),V,E> -> Diagram.Declared(S,A,R,arity,V,E,source,P,p,b) -> Diagram.Declared(S,A,R,arity,W,F,middle,Q,p,Graph.compose(A(p),R(p),V,E,W,F,b,code))
  for p2: @+p: S -> @+b: Graph.Code<A(p),R(p),V,E> -> Diagram.Declared(S,A,R,arity,V,E,source,P,p,b) -> Diagram.Declared(S,A,R,arity,W,F,middle,Q,p,Graph.compose(A(p),R(p),V,E,W,F,b,code))
  Diagram.Same(S,A,R,arity,V,E,W,F,source,middle,P,Q,Diagram.Hom{code,v1,p1},Diagram.Hom{code,v2,p2})

law hom_identity_left:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +source: Graph.Shape<V,E>
  for +middle: Graph.Shape<W,F>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  Diagram.Same(S,A,R,arity,V,E,W,F,source,middle,P,Q,Diagram.compose(S,A,R,arity,V,E,V,E,W,F,source,source,middle,P,P,Q,Diagram.identity(S,A,R,arity,V,E,source,P),f),f)

law hom_identity_right:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +source: Graph.Shape<V,E>
  for +middle: Graph.Shape<W,F>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  Diagram.Same(S,A,R,arity,V,E,W,F,source,middle,P,Q,Diagram.compose(S,A,R,arity,V,E,W,F,W,F,source,middle,middle,P,Q,Q,f,Diagram.identity(S,A,R,arity,W,F,middle,Q)),f)

law hom_associative:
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
  for +source: Graph.Shape<V,E>
  for +middle: Graph.Shape<W,F>
  for +target: Graph.Shape<U,G>
  for +last: Graph.Shape<Z,H>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for -T: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for -Y: @p: S -> @b: Graph.Code<A(p),R(p),Z,H> -> Type
  for f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  for g: Diagram.Hom<S,A,R,arity,W,F,U,G,middle,target,Q,T>
  for h: Diagram.Hom<S,A,R,arity,U,G,Z,H,target,last,T,Y>
  Diagram.Same(S,A,R,arity,V,E,Z,H,source,last,P,Y,Diagram.compose(S,A,R,arity,V,E,U,G,Z,H,source,target,last,P,T,Y,Diagram.compose(S,A,R,arity,V,E,W,F,U,G,source,middle,target,P,Q,T,f,g),h),Diagram.compose(S,A,R,arity,V,E,W,F,Z,H,source,middle,last,P,Q,Y,f,Diagram.compose(S,A,R,arity,W,F,U,G,Z,H,middle,target,last,Q,T,Y,g,h)))

law hom_compose_cong:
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
  for +middle: Graph.Shape<W,F>
  for +target: Graph.Shape<U,G>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for -T: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  for f2: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  for g: Diagram.Hom<S,A,R,arity,W,F,U,G,middle,target,Q,T>
  for g2: Diagram.Hom<S,A,R,arity,W,F,U,G,middle,target,Q,T>
  for ef: Diagram.Same(S,A,R,arity,V,E,W,F,source,middle,P,Q,f,f2)
  for eg: Diagram.Same(S,A,R,arity,W,F,U,G,middle,target,Q,T,g,g2)
  Diagram.Same(S,A,R,arity,V,E,U,G,source,target,P,T,Diagram.compose(S,A,R,arity,V,E,W,F,U,G,source,middle,target,P,Q,T,f,g),Diagram.compose(S,A,R,arity,V,E,W,F,U,G,source,middle,target,P,Q,T,f2,g2))

law declaration_preserved:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +source: Graph.Shape<V,E>
  for +middle: Graph.Shape<W,F>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  for +p: S
  for +b: Graph.Code<A(p),R(p),V,E>
  for dec: Diagram.Declared(S,A,R,arity,V,E,source,P,p,b)
  Diagram.Preserved(S,A,R,arity,V,E,W,F,source,middle,P,Q,f,p,b)

law map_refl:
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for m: Graph.Code<V,E,W,F>
  Graph.Same(V,E,W,F,m,m)

law map_sym:
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for f: Graph.Code<V,E,W,F>
  for g: Graph.Code<V,E,W,F>
  for eq: Graph.Same(V,E,W,F,f,g)
  Graph.Same(V,E,W,F,g,f)

law map_trans:
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for f: Graph.Code<V,E,W,F>
  for g: Graph.Code<V,E,W,F>
  for h: Graph.Code<V,E,W,F>
  for fg: Graph.Same(V,E,W,F,f,g)
  for gh: Graph.Same(V,E,W,F,g,h)
  Graph.Same(V,E,W,F,f,h)

law translation_cong:
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for +f: Graph.Code<V,E,W,F>
  for +f2: Graph.Code<V,E,W,F>
  for +g: Graph.Code<W,F,U,G>
  for +g2: Graph.Code<W,F,U,G>
  for rf: Graph.Realizes(V,E,W,F,f)
  for ef: Graph.Same(V,E,W,F,f,f2)
  for eg: Graph.Same(W,F,U,G,g,g2)
  Graph.Same(V,E,U,G,Graph.compose(V,E,W,F,U,G,f,g),Graph.compose(V,E,W,F,U,G,f2,g2))

law translation_identity:
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +f: Graph.Code<V,E,W,F>
  Graph.Same(V,E,W,F,Graph.compose(V,E,W,F,W,F,f,Graph.identity(W,F)),f)

law translation_compose:
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -Z: Data
  for -H: Data
  for +f: Graph.Code<V,E,W,F>
  for +g: Graph.Code<W,F,U,G>
  for +h: Graph.Code<U,G,Z,H>
  Graph.Same(V,E,Z,H,Graph.compose(V,E,U,G,Z,H,Graph.compose(V,E,W,F,U,G,f,g),h),
    Graph.compose(V,E,W,F,Z,H,f,Graph.compose(W,F,U,G,Z,H,g,h)))

law satisfaction_respects:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for ext: Diagram.Extensional(S,A,R,U,G,meaning)
  for +p: S
  for +b: Graph.Code<A(p),R(p),V,E>
  for +b2: Graph.Code<A(p),R(p),V,E>
  for +m: Graph.Code<V,E,U,G>
  for +m2: Graph.Code<V,E,U,G>
  for rb: Graph.Realizes(A(p),R(p),V,E,b)
  for eb: Graph.Same(A(p),R(p),V,E,b,b2)
  for em: Graph.Same(V,E,U,G,m,m2)
  for sat: Semantics.CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b,m)
  Semantics.CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b2,m2)

law satisfaction_translate_forward:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for +p: S
  for +b: Graph.Code<A(p),R(p),V,E>
  for +f: Graph.Code<V,E,W,F>
  for +m: Graph.Code<W,F,U,G>
  for sat: Semantics.CodeSatisfies(S,A,R,W,F,U,G,meaning,p,Graph.compose(A(p),R(p),V,E,W,F,b,f),m)
  Semantics.CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b,Graph.compose(V,E,W,F,U,G,f,m))

law satisfaction_translate_backward:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for +p: S
  for +b: Graph.Code<A(p),R(p),V,E>
  for +f: Graph.Code<V,E,W,F>
  for +m: Graph.Code<W,F,U,G>
  for sat: Semantics.CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b,Graph.compose(V,E,W,F,U,G,f,m))
  Semantics.CodeSatisfies(S,A,R,W,F,U,G,meaning,p,Graph.compose(A(p),R(p),V,E,W,F,b,f),m)

law noninjective_witness:
  Diagram.Hom<Unit,Fixture.Vertices,Fixture.Arrows,Fixture.arity,Nat,Bool,Nat,Unit,Fixture.source_shape(),Fixture.target_shape(),Fixture.Source,Fixture.Target>

law no_missing_declaration:
  for f: Diagram.Hom<Unit,Fixture.Vertices,Fixture.Arrows,Fixture.arity,Nat,Bool,Nat,Unit,Fixture.source_shape(),Fixture.target_shape(),Fixture.Source,Fixture.Missing>
  Empty

law parallel_distinct:
  for eq: {False{} == True{} : Bool}
  Empty

law parallel_equal_images:
  {Fixture.edge_read(False{},Fixture.collapse_valid()) == Fixture.edge_read(True{},Fixture.collapse_valid()) : Unit}

law isolated_vertex:
  {Fixture.vertex_read(2n,Fixture.collapse_valid()) == 2n : Nat}

law infinite_vertices:
  for +n: Nat
  {Fixture.vertex_read(n,Fixture.collapse_valid()) == n : Nat}

law equivalent_descriptions:
  Graph.Same(Nat,Bool,Nat,Unit,Fixture.collapse(),Fixture.alternate())

law same_satisfaction:
  Semantics.CodeSatisfies(Unit,Fixture.Vertices,Fixture.Arrows,Nat,Bool,Nat,Unit,Fixture.Target,Unit{},Graph.identity(Nat,Bool),Fixture.alternate())

law checker_sound:
  for +present: Bool
  for accepted: {Fixture.accepts(present) == True{} : Bool}
  Diagram.Hom<Unit,Fixture.Vertices,Fixture.Arrows,Fixture.arity,Nat,Bool,Nat,Unit,Fixture.source_shape(),Fixture.target_shape(),Fixture.Source,p => b => Fixture.Destination(present,p,b)>

law checker_complete:
  for +present: Bool
  for f: Diagram.Hom<Unit,Fixture.Vertices,Fixture.Arrows,Fixture.arity,Nat,Bool,Nat,Unit,Fixture.source_shape(),Fixture.target_shape(),Fixture.Source,p => b => Fixture.Destination(present,p,b)>
  {Fixture.accepts(present) == True{} : Bool}

law retain_arrow_actions:
  for eq: Graph.Same(Nat,Bool,Nat,Bool,Graph.identity(Nat,Bool),Fixture.drop_parallel())
  Empty

law retain_isolated_actions:
  for eq: Graph.Same(Nat,Bool,Nat,Bool,Graph.identity(Nat,Bool),Fixture.changed_isolated())
  Empty

law certified_signature:
  Diagram.Signature<Unit,Fixture.Vertices,Fixture.Arrows,Fixture.arity>

law certified_objects:
  Diagram.Between(Unit,Fixture.Vertices,Fixture.Arrows,Fixture.arity,Nat,Bool,Nat,Unit,Fixture.source_object(),Fixture.target_object())

law hom_ext:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +source: Graph.Shape<V,E>
  for +middle: Graph.Shape<W,F>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for -Q: @p: S -> @b: Graph.Code<A(p),R(p),W,F> -> Type
  for f: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  for g: Diagram.Hom<S,A,R,arity,V,E,W,F,source,middle,P,Q>
  for eq: Graph.Same(V,E,W,F,Diagram.underlying(S,A,R,arity,V,E,W,F,source,middle,P,Q,f),Diagram.underlying(S,A,R,arity,V,E,W,F,source,middle,P,Q,g))
  Diagram.Same(S,A,R,arity,V,E,W,F,source,middle,P,Q,f,g)

law satisfaction_respects_backward:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for ext: Diagram.Extensional(S,A,R,U,G,meaning)
  for +p: S
  for +b: Graph.Code<A(p),R(p),V,E>
  for +b2: Graph.Code<A(p),R(p),V,E>
  for +m: Graph.Code<V,E,U,G>
  for +m2: Graph.Code<V,E,U,G>
  for rb2: Graph.Realizes(A(p),R(p),V,E,b2)
  for eb: Graph.Same(A(p),R(p),V,E,b,b2)
  for em: Graph.Same(V,E,U,G,m,m2)
  for sat: Semantics.CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b2,m2)
  Semantics.CodeSatisfies(S,A,R,V,E,U,G,meaning,p,b,m)
law certified_respects:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for -source: Graph.Shape<V,E>
  for -omega: Graph.Shape<U,G>
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for ext: Diagram.Extensional(S,A,R,U,G,meaning)
  for +p: S
  for b: Graph.CertifiedMap<A(p),R(p),V,E,arity(p),source>
  for b2: Graph.CertifiedMap<A(p),R(p),V,E,arity(p),source>
  for m: Graph.CertifiedMap<V,E,U,G,source,omega>
  for m2: Graph.CertifiedMap<V,E,U,G,source,omega>
  for eb: Graph.EqualMap(A(p),R(p),V,E,arity(p),source,b,b2)
  for em: Graph.EqualMap(V,E,U,G,source,omega,m,m2)
  for sat: Semantics.Satisfies(S,A,R,arity,V,E,U,G,source,omega,meaning,p,b,m)
  Semantics.Satisfies(S,A,R,arity,V,E,U,G,source,omega,meaning,p,b2,m2)

law certified_respects_backward:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for -source: Graph.Shape<V,E>
  for -omega: Graph.Shape<U,G>
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for ext: Diagram.Extensional(S,A,R,U,G,meaning)
  for +p: S
  for b: Graph.CertifiedMap<A(p),R(p),V,E,arity(p),source>
  for b2: Graph.CertifiedMap<A(p),R(p),V,E,arity(p),source>
  for m: Graph.CertifiedMap<V,E,U,G,source,omega>
  for m2: Graph.CertifiedMap<V,E,U,G,source,omega>
  for eb: Graph.EqualMap(A(p),R(p),V,E,arity(p),source,b,b2)
  for em: Graph.EqualMap(V,E,U,G,source,omega,m,m2)
  for sat: Semantics.Satisfies(S,A,R,arity,V,E,U,G,source,omega,meaning,p,b2,m2)
  Semantics.Satisfies(S,A,R,arity,V,E,U,G,source,omega,meaning,p,b,m)

law certified_translate_forward:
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
  for -source: Graph.Shape<V,E>
  for -target: Graph.Shape<W,F>
  for -omega: Graph.Shape<U,G>
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for +p: S
  for b: Graph.CertifiedMap<A(p),R(p),V,E,arity(p),source>
  for f: Graph.CertifiedMap<V,E,W,F,source,target>
  for m: Graph.CertifiedMap<W,F,U,G,target,omega>
  for sat: Semantics.Satisfies(S,A,R,arity,W,F,U,G,target,omega,meaning,p,
    Graph.compose_mapping(A(p),R(p),V,E,W,F,arity(p),source,target,b,f),m)
  Semantics.Satisfies(S,A,R,arity,V,E,U,G,source,omega,meaning,p,b,Graph.compose_mapping(V,E,W,F,U,G,source,target,omega,f,m))

law certified_translate_backward:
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
  for -source: Graph.Shape<V,E>
  for -target: Graph.Shape<W,F>
  for -omega: Graph.Shape<U,G>
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for +p: S
  for b: Graph.CertifiedMap<A(p),R(p),V,E,arity(p),source>
  for f: Graph.CertifiedMap<V,E,W,F,source,target>
  for m: Graph.CertifiedMap<W,F,U,G,target,omega>
  for sat: Semantics.Satisfies(S,A,R,arity,V,E,U,G,source,omega,meaning,p,b,
    Graph.compose_mapping(V,E,W,F,U,G,source,target,omega,f,m))
  Semantics.Satisfies(S,A,R,arity,W,F,U,G,target,omega,meaning,p,Graph.compose_mapping(A(p),R(p),V,E,W,F,arity(p),source,target,b,f),m)

law finite_morphism:
  Diagram.Hom<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Finite.Source,Finite.Target>

law finite_composed:
  Diagram.Hom<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Finite.Source,Finite.Final>

law finite_translation_comp:
  Graph.Same(Finite.Vertex,Bool,Finite.Vertex,Bool,
    Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Graph.identity(Finite.Vertex,Bool),Finite.collapse()),Finite.swap()),
    Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Graph.identity(Finite.Vertex,Bool),Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.collapse(),Finite.swap())))

law finite_observations:
  {Finite.main() == [0n,1n,2n,0n,0n,1n,1n] : List<&2,Nat>}

law finite_no_missing:
  for f: Diagram.Hom<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Finite.Source,Finite.Missing>
  Empty
