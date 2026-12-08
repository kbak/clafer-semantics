import Base
import ./Fixture.bend as Fixture
import ./Examples.bend as Examples
import ./Graph.bend as Graph
import ./Formula.bend as Formula
import ./Semantics.bend as Semantics

law identity_left:
  for -V: Type
  for -E: @-x: V -> @-y: V -> Type
  for -W: Type
  for -F: @-x: W -> @-y: W -> Type
  for f: Graph.GraphMap<V,E,W,F>
  {Graph.compose(V,E,V,E,W,F,Graph.identity(V,E),f) == f : Graph.GraphMap<V,E,W,F>}

law identity_right:
  for -V: Type
  for -E: @-x: V -> @-y: V -> Type
  for -W: Type
  for -F: @-x: W -> @-y: W -> Type
  for f: Graph.GraphMap<V,E,W,F>
  {Graph.compose(V,E,W,F,W,F,f,Graph.identity(W,F)) == f : Graph.GraphMap<V,E,W,F>}

law identity_left_vertex:
  for -V: Type
  for -E: @-x: V -> @-y: V -> Type
  for -W: Type
  for -F: @-x: W -> @-y: W -> Type
  for f: Graph.GraphMap<V,E,W,F>
  for -x: V
  {Graph.vertex(V,E,W,F,Graph.compose(V,E,V,E,W,F,Graph.identity(V,E),f),x) == Graph.vertex(V,E,W,F,f,x) : W}

law identity_left_edge:
  for -V: Type
  for -E: @-x: V -> @-y: V -> Type
  for -W: Type
  for -F: @-x: W -> @-y: W -> Type
  for -fo: V -> W
  for -fe: @-x: V -> @-y: V -> E(x,y) -> F(fo(x),fo(y))
  for -x: V
  for -y: V
  for -e: E(x,y)
  {Graph.edge(V,E,W,F,Graph.compose(V,E,V,E,W,F,Graph.identity(V,E),Graph.MkMap{fo,fe}),x,y,e) == fe(x,y,e) : F(fo(x),fo(y))}

law identity_right_vertex:
  for -V: Type
  for -E: @-x: V -> @-y: V -> Type
  for -W: Type
  for -F: @-x: W -> @-y: W -> Type
  for f: Graph.GraphMap<V,E,W,F>
  for -x: V
  {Graph.vertex(V,E,W,F,Graph.compose(V,E,W,F,W,F,f,Graph.identity(W,F)),x) == Graph.vertex(V,E,W,F,f,x) : W}

law identity_right_edge:
  for -V: Type
  for -E: @-x: V -> @-y: V -> Type
  for -W: Type
  for -F: @-x: W -> @-y: W -> Type
  for -fo: V -> W
  for -fe: @-x: V -> @-y: V -> E(x,y) -> F(fo(x),fo(y))
  for -x: V
  for -y: V
  for -e: E(x,y)
  {Graph.edge(V,E,W,F,Graph.compose(V,E,W,F,W,F,Graph.MkMap{fo,fe},Graph.identity(W,F)),x,y,e) == fe(x,y,e) : F(fo(x),fo(y))}

law compose_assoc:
  for -V: Type
  for -E: @-x: V -> @-y: V -> Type
  for -W: Type
  for -F: @-x: W -> @-y: W -> Type
  for -U: Type
  for -G: @-x: U -> @-y: U -> Type
  for -Z: Type
  for -H: @-x: Z -> @-y: Z -> Type
  for f: Graph.GraphMap<V,E,W,F>
  for g: Graph.GraphMap<W,F,U,G>
  for h: Graph.GraphMap<U,G,Z,H>
  {Graph.compose(V,E,U,G,Z,H,Graph.compose(V,E,W,F,U,G,f,g),h) ==
   Graph.compose(V,E,W,F,Z,H,f,Graph.compose(W,F,U,G,Z,H,g,h)) : Graph.GraphMap<V,E,Z,H>}

law translate_id:
  for -S: Type
  for -A: @-p: S -> Type
  for -R: @-p: S -> @-x: A(p) -> @-y: A(p) -> Type
  for -V: Type
  for -E: @-x: V -> @-y: V -> Type
  for phi: Formula.Formula<S,A,R,V,E>
  {Formula.translate(S,A,R,V,E,V,E,phi,Graph.identity(V,E)) == phi : Formula.Formula<S,A,R,V,E>}

law translate_comp:
  for -S: Type
  for -A: @-p: S -> Type
  for -R: @-p: S -> @-x: A(p) -> @-y: A(p) -> Type
  for -V: Type
  for -E: @-x: V -> @-y: V -> Type
  for -W: Type
  for -F: @-x: W -> @-y: W -> Type
  for -U: Type
  for -G: @-x: U -> @-y: U -> Type
  for phi: Formula.Formula<S,A,R,V,E>
  for f: Graph.GraphMap<V,E,W,F>
  for g: Graph.GraphMap<W,F,U,G>
  {Formula.translate(S,A,R,W,F,U,G,Formula.translate(S,A,R,V,E,W,F,phi,f),g) ==
   Formula.translate(S,A,R,V,E,U,G,phi,Graph.compose(V,E,W,F,U,G,f,g)) : Formula.Formula<S,A,R,U,G>}

law satisfies_translate_forward:
  for -S: Type
  for -A: @-p: S -> Type
  for -R: @-p: S -> @-x: A(p) -> @-y: A(p) -> Type
  for -V: Type
  for -E: @-x: V -> @-y: V -> Type
  for -W: Type
  for -F: @-x: W -> @-y: W -> Type
  for -U: Type
  for -G: @-x: U -> @-y: U -> Type
  for -meaning: @-p: S -> @-b: Graph.GraphMap<A(p),R(p),U,G> -> Type
  for phi: Formula.Formula<S,A,R,V,E>
  for f: Graph.GraphMap<V,E,W,F>
  for m: Graph.GraphMap<W,F,U,G>
  for valid: Semantics.Satisfies(S,A,R,W,F,U,G,meaning,Formula.translate(S,A,R,V,E,W,F,phi,f),m)
  Semantics.Satisfies(S,A,R,V,E,U,G,meaning,phi,Graph.compose(V,E,W,F,U,G,f,m))

law satisfies_translate_backward:
  for -S: Type
  for -A: @-p: S -> Type
  for -R: @-p: S -> @-x: A(p) -> @-y: A(p) -> Type
  for -V: Type
  for -E: @-x: V -> @-y: V -> Type
  for -W: Type
  for -F: @-x: W -> @-y: W -> Type
  for -U: Type
  for -G: @-x: U -> @-y: U -> Type
  for -meaning: @-p: S -> @-b: Graph.GraphMap<A(p),R(p),U,G> -> Type
  for phi: Formula.Formula<S,A,R,V,E>
  for f: Graph.GraphMap<V,E,W,F>
  for m: Graph.GraphMap<W,F,U,G>
  for valid: Semantics.Satisfies(S,A,R,V,E,U,G,meaning,phi,Graph.compose(V,E,W,F,U,G,f,m))
  Semantics.Satisfies(S,A,R,W,F,U,G,meaning,Formula.translate(S,A,R,V,E,W,F,phi,f),m)

# Concrete map semantics is separate from the generic transport theorem.
law parallel_arrows:
  {Examples.edge_at(False{},0n,0n,True{}) == 6n : Nat}

law isolated_vertex:
  {Examples.vertex_at(False{},0n,0n,Examples.Isolated{}) == 4n : Nat}

law noninjective_vertices:
  {Examples.observations(True{},0n,0n) == [0n,0n,0n,5n,6n,0n] : List<&2,Nat>}

law satisfies_witness:
  Semantics.Satisfies(Unit,Examples.arity,Examples.arrows,Nat,Fixture.complete,Nat,Fixture.complete,
    Examples.meaning,Examples.formula(),Fixture.model())
