import Base
import ../../DPGraph/pushout/Bank.bend as Bank
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ./Builtins.bend as Builtins
import ./Cancel.bend as Cancel
import ./Candidate.bend as Candidate
import ./Code.bend as Vocabulary
import ./Coherence.bend as Coherence
import ./Embed.bend as Embed
import ./Extension.bend as Extension
import ./Fixture.bend as Fixture
import ./Formula.bend as Formula
import ./FormulaEquality.bend as FormulaEquality
import ./Injective.bend as Injective
import ./Meaning.bend as Meaning

law projection_vertex:
  ({Fixture.projection_vertex(Arity.Left{}) == Arity.Right{} : Arity.Opposite})

law projection_edge:
  ({Fixture.projection_edge(False{}) == True{} : Bool})

law actual_output:
  ({Fixture.included_observation(Fixture.included()) == 1n : Nat})

law isolated_center:
  for +n: Nat
  ({Fixture.isolated_observation(n) == n : Nat})

law repeated_arguments:
  ({Fixture.repeated_observation() == 0n : Nat})

law coherence_identity_reflect:
  for -A: Data
  (Coherence.Reflect(A,A,z => z))

law coherence_left_reflect:
  for -A: Data
  for -B: Data
  (Coherence.Reflect(A,Either<&2,&2,A,B>,x => Inl{x}))

law formula_refl:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +f: Formula.Code<S,A,R,V,E>
  (Formula.Same(S,A,R,V,E,f,f))

law formula_cast_valid:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -target: Graph.Shape<V,E>
  for -p: S
  for -q: S
  for +same: {p == q : S}
  for +b: Graph.Code<A(p),R(p),V,E>
  for valid: Graph.Valid(A(p),R(p),V,E,arity(p),target,b)
  (Graph.Valid(A(q),R(q),V,E,arity(q),target,Formula.cast(S,A,R,V,E,p,q,same,b)))

law formula_translate_symbol:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +formula: Formula.Code<S,A,R,V,E>
  for +map: Graph.Code<V,E,W,F>
  ({Formula.symbol(S,A,R,W,F,Formula.translate(S,A,R,V,E,W,F,formula,map)) == Formula.symbol(S,A,R,V,E,formula) : S})

law embed_valid_at:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for +code: Vocabulary.Code<S,A,R,include>
  for +p: Builtin.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>
  for at: Vocabulary.At<S,A,R,arity,include,code,p>
  for bv: Graph.Valid(Arity.vertices(p),Arity.edges(p),V,E,Arity.shape(p),target,b)
  (Graph.Valid(A(include(p)),R(include(p)),V,E,arity(include(p)),target,Embed.binding(S,A,R,include,V,E,code,p,b)))

law embed_translate:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +code: Vocabulary.Code<S,A,R,include>
  for +p: Builtin.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>
  for +map: Graph.Code<V,E,W,F>
  (Graph.Same(A(include(p)),R(include(p)),W,F, Embed.binding(S,A,R,include,W,F,code,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,W,F,b,map)), Graph.compose(A(include(p)),R(include(p)),V,E,W,F,Embed.binding(S,A,R,include,V,E,code,p,b),map)))

law embed_injective_at:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for +code: Vocabulary.Code<S,A,R,include>
  for +p: Builtin.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>
  for +c: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>
  for at: Vocabulary.At<S,A,R,arity,include,code,p>
  for same: Graph.Same(A(include(p)),R(include(p)),V,E,Embed.binding(S,A,R,include,V,E,code,p,b),Embed.binding(S,A,R,include,V,E,code,p,c))
  (Graph.Same(Arity.vertices(p),Arity.edges(p),V,E,b,c))

law embed_formula:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for +code: Vocabulary.Code<S,A,R,include>
  for +p: Builtin.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>
  for symbols: Fn.Realizes(Builtin.Symbol,S,Fn.Code{include})
  for at: Vocabulary.At<S,A,R,arity,include,code,p>
  for bv: Graph.Valid(Arity.vertices(p),Arity.edges(p),V,E,Arity.shape(p),target,b)
  (Embed.Embedded<S,A,R,arity,include,V,E,target,code,p,b>)

law injective_formulas:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for +code: Vocabulary.Code<S,A,R,include>
  for +p: Builtin.Symbol
  for +q: Builtin.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>
  for +c: Graph.Code<Arity.vertices(q),Arity.edges(q),V,E>
  for injective: Coherence.Reflect(Builtin.Symbol,S,include)
  for at: Vocabulary.At<S,A,R,arity,include,code,q>
  for same: Formula.Same(S,A,R,V,E,Formula.Formula{include(p),Embed.binding(S,A,R,include,V,E,code,p,b)},
               Formula.Formula{include(q),Embed.binding(S,A,R,include,V,E,code,q,c)})
  (Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,Formula.Formula{p,b},Formula.Formula{q,c}))

law formulaequality_sym:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +f: Formula.Code<S,A,R,V,E>
  for +g: Formula.Code<S,A,R,V,E>
  for same: Formula.Same(S,A,R,V,E,f,g)
  (Formula.Same(S,A,R,V,E,g,f))

law formulaequality_trans:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +f: Formula.Code<S,A,R,V,E>
  for +g: Formula.Code<S,A,R,V,E>
  for +h: Formula.Code<S,A,R,V,E>
  for first: Formula.Same(S,A,R,V,E,f,g)
  for second: Formula.Same(S,A,R,V,E,g,h)
  (Formula.Same(S,A,R,V,E,f,h))

law formulaequality_actual_injective:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for +code: Vocabulary.Code<S,A,R,include>
  for +p: Builtin.Symbol
  for +q: Builtin.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>
  for +c: Graph.Code<Arity.vertices(q),Arity.edges(q),V,E>
  for +actual_first: Formula.Code<S,A,R,V,E>
  for +actual_second: Formula.Code<S,A,R,V,E>
  for injective: Coherence.Reflect(Builtin.Symbol,S,include)
  for at: Vocabulary.At<S,A,R,arity,include,code,q>
  for first: Formula.Same(S,A,R,V,E,Formula.Formula{include(p),Embed.binding(S,A,R,include,V,E,code,p,b)},actual_first)
  for second: Formula.Same(S,A,R,V,E,Formula.Formula{include(q),Embed.binding(S,A,R,include,V,E,code,q,c)},actual_second)
  for same: Formula.Same(S,A,R,V,E,actual_first,actual_second)
  (Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,Formula.Formula{p,b},Formula.Formula{q,c}))

law formulaequality_embedded_injective:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for -target: Graph.Shape<V,E>
  for +code: Vocabulary.Code<S,A,R,include>
  for +p: Builtin.Symbol
  for +q: Builtin.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>
  for +c: Graph.Code<Arity.vertices(q),Arity.edges(q),V,E>
  for injective: Coherence.Reflect(Builtin.Symbol,S,include)
  for at: Vocabulary.At<S,A,R,arity,include,code,q>
  for first: Embed.Embedded<S,A,R,arity,include,V,E,target,code,p,b>
  for second: Embed.Embedded<S,A,R,arity,include,V,E,target,code,q,c>
  for same: FormulaEquality.SameResults(S,A,R,arity,include,V,E,target,code,p,q,b,c,first,second)
  (Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,V,E,Formula.Formula{p,b},Formula.Formula{q,c}))

law builtins_valid:
  (Vocabulary.Valid<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Builtins.code()>)

law extension_valid:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for +extra: Extension.Extra<S,A,R>
  (Vocabulary.Valid<Extension.Symbols(S),Extension.vertices(S,A),Extension.edges(S,R),Extension.shape(S,A,R,extra),Extension.include(S),Extension.code(S,A,R)>)

law extension_signature:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for +extra: Extension.Extra<S,A,R>
  for signature: Diagram.Signature<S,A,R,Extension.extra_shape(S,A,R,extra)>
  (Diagram.Signature<Extension.Symbols(S),Extension.vertices(S,A),Extension.edges(S,R),Extension.shape(S,A,R,extra)>)

law extension_interpretation:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -U: Data
  for -G: Data
  for +omega: Graph.Shape<U,G>
  for endpoints: Graph.ShapeValid(U,G,omega)
  for -original: @p: Builtin.Symbol -> @b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G> -> Type
  for -extra: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for oi: Diagram.Extensional(Builtin.Symbol,Arity.vertices,Arity.edges,U,G,original)
  for ei: Diagram.Extensional(S,A,R,U,G,extra)
  (Semantics.Interpretation<Extension.Symbols(S),Extension.vertices(S,A),Extension.edges(S,R),U,G>)

law extension_recover_forward:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -U: Data
  for -G: Data
  for -original: @p: Builtin.Symbol -> @b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G> -> Type
  for -extra: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for respects: Diagram.Extensional(Builtin.Symbol,Arity.vertices,Arity.edges,U,G,original)
  for +p: Builtin.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G>
  for sat: Meaning.Restricted<Extension.Symbols(S),Extension.vertices(S,A),Extension.edges(S,R),Extension.include(S),U,G,Extension.code(S,A,R),Extension.meaning(S,A,R,U,G,original,extra),p,b>
  (original(p,b))

law extension_recover_backward:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -U: Data
  for -G: Data
  for -original: @p: Builtin.Symbol -> @b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G> -> Type
  for -extra: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for respects: Diagram.Extensional(Builtin.Symbol,Arity.vertices,Arity.edges,U,G,original)
  for +p: Builtin.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G>
  for sat: original(p,b)
  (Meaning.Restricted<Extension.Symbols(S),Extension.vertices(S,A),Extension.edges(S,R),Extension.include(S),U,G,Extension.code(S,A,R),Extension.meaning(S,A,R,U,G,original,extra),p,b>)

law meaning_satisfies_forward:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for +code: Vocabulary.Code<S,A,R,include>
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for +p: Builtin.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>
  for +map: Graph.Code<V,E,U,G>
  for sat: meaning(include(p),Graph.compose(A(include(p)),R(include(p)),V,E,U,G,Embed.binding(S,A,R,include,V,E,code,p,b),map))
  (Meaning.Restricted<S,A,R,include,U,G,code,meaning,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,U,G,b,map)>)

law meaning_satisfies_backward:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for +code: Vocabulary.Code<S,A,R,include>
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for +p: Builtin.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>
  for +map: Graph.Code<V,E,U,G>
  for sat: Meaning.Restricted<S,A,R,include,U,G,code,meaning,p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,U,G,b,map)>
  (meaning(include(p),Graph.compose(A(include(p)),R(include(p)),V,E,U,G,Embed.binding(S,A,R,include,V,E,code,p,b),map)))

law meaning_respects:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -U: Data
  for -G: Data
  for +code: Vocabulary.Code<S,A,R,include>
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for symbols: Fn.Realizes(Builtin.Symbol,S,Fn.Code{include})
  for ext: Diagram.Extensional(S,A,R,U,G,meaning)
  for +p: Builtin.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G>
  for +c: Graph.Code<Arity.vertices(p),Arity.edges(p),U,G>
  for at: Vocabulary.At<S,A,R,arity,include,code,p>
  for same: Graph.Same(Arity.vertices(p),Arity.edges(p),U,G,b,c)
  for sat: Meaning.Restricted<S,A,R,include,U,G,code,meaning,p,b>
  (Meaning.Restricted<S,A,R,include,U,G,code,meaning,p,c>)

law meaning_interpretation:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -U: Data
  for -G: Data
  for +code: Vocabulary.Code<S,A,R,include>
  for vocabulary: Vocabulary.Valid<S,A,R,arity,include,code>
  for interpretation: Semantics.Interpretation<S,A,R,U,G>
  (Semantics.Interpretation<Builtin.Symbol,Arity.vertices,Arity.edges,U,G>)

law fixture_perm_valid:
  for +enabled: Bool
  (Graph.Valid(Arity.Opposite,Bool,Arity.Opposite,Bool,Arity.opposite(),Arity.opposite(),Fixture.perm_map(enabled)))

law fixture_perm_inverse:
  for +enabled: Bool
  (Graph.Same(Arity.Opposite,Bool,Arity.Opposite,Bool, Graph.compose(Arity.Opposite,Bool,Arity.Opposite,Bool,Arity.Opposite,Bool,Fixture.perm_map(enabled),Fixture.perm_map(enabled)),Graph.identity(Arity.Opposite,Bool)))

law fixture_vocabulary:
  (Vocabulary.Valid<Extension.Symbols(Unit),Extension.vertices(Unit,Fixture.extra_vertices),Extension.edges(Unit,Fixture.extra_edges),Fixture.shape,Extension.include(Unit),Fixture.code()>)

law fixture_included:
  (Embed.Embedded<Extension.Symbols(Unit),Extension.vertices(Unit,Fixture.extra_vertices),Extension.edges(Unit,Fixture.extra_edges),Fixture.shape,Extension.include(Unit),Arity.Opposite,Bool,Arity.opposite(),Fixture.code(),Builtin.Inverse{},Graph.identity(Arity.Opposite,Bool)>)

law fixture_repeated_included:
  (Embed.Embedded<Extension.Symbols(Unit),Extension.vertices(Unit,Fixture.extra_vertices),Extension.edges(Unit,Fixture.extra_edges),Fixture.shape,Extension.include(Unit),Unit,Unit,Fixture.unit_shape(),Fixture.code(),Builtin.Cover{2n},Fixture.repeated()>)

law fixture_isolated_included:
  for +value: Nat
  (Embed.Embedded<Extension.Symbols(Unit),Extension.vertices(Unit,Fixture.extra_vertices),Extension.edges(Unit,Fixture.extra_edges),Fixture.shape,Extension.include(Unit),Nat,Unit,Fixture.nat_shape(),Fixture.code(),Builtin.KeyFamily{0n},Fixture.isolated(value)>)

law fixture_interpretation:
  (Semantics.Interpretation<Extension.Symbols(Unit),Extension.vertices(Unit,Fixture.extra_vertices),Extension.edges(Unit,Fixture.extra_edges),Arity.Opposite,Bool>)

law fixture_restricted_interpretation:
  (Semantics.Interpretation<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.Opposite,Bool>)

law fixture_satisfies_permuted:
  (Meaning.Restricted<Extension.Symbols(Unit),Extension.vertices(Unit,Fixture.extra_vertices),Extension.edges(Unit,Fixture.extra_edges),Extension.include(Unit),Arity.Opposite,Bool, Fixture.code(),Fixture.combined_meaning,Builtin.Inverse{},Graph.compose(Arity.Opposite,Bool,Arity.Opposite,Bool,Arity.Opposite,Bool,Fixture.perm_map(Candidate.relabel()),Graph.identity(Arity.Opposite,Bool))>)

law fixture_recovered:
  (Fixture.original_meaning(Builtin.Inverse{},Graph.identity(Arity.Opposite,Bool)))

law fixture_extra_satisfied:
  (Fixture.combined_meaning(Inr{Unit{}},Fixture.extra_binding()))

law fixture_actual_injectivity:
  for +a: Nat
  for +b: Nat
  for first: Embed.Embedded<Extension.Symbols(Unit),Extension.vertices(Unit,Fixture.extra_vertices),Extension.edges(Unit,Fixture.extra_edges),Fixture.shape,Extension.include(Unit),Nat,Unit,Fixture.nat_shape(),Fixture.code(),Builtin.KeyFamily{0n},Fixture.isolated(a)>
  for second: Embed.Embedded<Extension.Symbols(Unit),Extension.vertices(Unit,Fixture.extra_vertices),Extension.edges(Unit,Fixture.extra_edges),Fixture.shape,Extension.include(Unit),Nat,Unit,Fixture.nat_shape(),Fixture.code(),Builtin.KeyFamily{0n},Fixture.isolated(b)>
  for same: FormulaEquality.SameResults(Extension.Symbols(Unit),Extension.vertices(Unit,Fixture.extra_vertices),Extension.edges(Unit,Fixture.extra_edges),Fixture.shape,Extension.include(Unit),Nat,Unit,Fixture.nat_shape(),Fixture.code(),Builtin.KeyFamily{0n},Builtin.KeyFamily{0n},Fixture.isolated(a),Fixture.isolated(b),first,second)
  (Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Nat,Unit, Formula.Formula{Builtin.KeyFamily{0n},Fixture.isolated(a)},Formula.Formula{Builtin.KeyFamily{0n},Fixture.isolated(b)}))

law observations:
  ({Fixture.main() == [1n,1n,0n,7n,1n] : List<&2,Nat>})
