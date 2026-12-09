import Base
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/isomorphism/Fixture.bend as IsoFixture
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Span.bend as Span
import ../../DPGraph/support/Fixture.bend as Support
import ../binding/Fixture.bend as Old
import ../vocabulary/Formula.bend as Formula
import ./Arguments.bend as Arguments
import ./Bank.bend as Bank
import ./Candidate.bend as Candidate
import ./Conditions.bend as Conditions
import ./Fiber.bend as Fiber
import ./Fixture.bend as Fixture
import ./Observation.bend as Observation
import ./Repeated.bend as Repeated

law bank_identity_forward:
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -f: F
  for -g: F
  for path: {f == g : F}
  for live: &v: Formula.Code<S,A,R,V,E> -> {v == decode(f) : Formula.Code<S,A,R,V,E>}
  (Formula.Same(S,A,R,V,E,decode(f),decode(g)))

law bank_identity_of_keys:
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for proof: Bank.Exact<F,S,A,R,arity,V,E,shape,decode,P>
  for +f: F
  for -g: F
  for path: {f == g : F}
  (Formula.Same(S,A,R,V,E,decode(f),decode(g)))

law bank_keys_of_identity:
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for proof: Bank.Exact<F,S,A,R,arity,V,E,shape,decode,P>
  for +f: F
  for +g: F
  for same: Formula.Same(S,A,R,V,E,decode(f),decode(g))
  ({f == g : F})

law bank_registered:
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for proof: Bank.Exact<F,S,A,R,arity,V,E,shape,decode,P>
  for +f: F
  (Formula.Valid(S,A,R,arity,V,E,shape,decode(f)) & P(Formula.symbol(S,A,R,V,E,decode(f)),Formula.binding(S,A,R,V,E,decode(f))))

law bank_complete:
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for proof: Bank.Exact<F,S,A,R,arity,V,E,shape,decode,P>
  for +c: Formula.Code<S,A,R,V,E>
  for valid: Formula.Valid(S,A,R,arity,V,E,shape,c)
  for member: P(Formula.symbol(S,A,R,V,E,c),Formula.binding(S,A,R,V,E,c))
  (&f: F -> Formula.Same(S,A,R,V,E,decode(f),c))

law arguments_family:
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for exact: Arguments.Exact<F,S,A,R,V,E,decode,evaluate>
  (Family.Family<F,E,Dependent.Head<F,f => R(Formula.symbol(S,A,R,V,E,decode(f)))>>)

law arguments_target_exact:
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for exact: Arguments.Exact<F,S,A,R,V,E,decode,evaluate>
  for +f: F
  for +i: R(Formula.symbol(S,A,R,V,E,decode(f)))
  (Fn.At(R(Formula.symbol(S,A,R,V,E,decode(f))),E, Graph.edge_code(A(Formula.symbol(S,A,R,V,E,decode(f))),R(Formula.symbol(S,A,R,V,E,decode(f))),V,E,Formula.binding(S,A,R,V,E,decode(f))),i,evaluate(f,i)))

law fiber_head_extract:
  for -F: Data
  for -I: @f: F -> Data
  for -f: F
  for +h: Dependent.Head<F,I>
  for +path: {Dependent.source(F,I,h) == f : F}
  ({Dependent.Head{f,Fiber.extract(F,I,f,h,path)} == h : Dependent.Head<F,I>})

law fiber_extract_head:
  for -F: Data
  for -I: @f: F -> Data
  for +f: F
  for +i: I(f)
  ({Fiber.extract(F,I,f,Dependent.Head{f,i},{==}) == i : I(f)})

law fiber_index_roundtrip:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for +code: Dependent.Code<F,E,I>
  for +f: F
  for +i: I(f)
  ({Fiber.to_index(F,E,I,code,f,Dependent.member(F,E,I,code,f,i)) == i : I(f)})

law fiber_fiber_roundtrip:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for +code: Dependent.Code<F,E,I>
  for +f: F
  for +x: Family.Fiber<F,E,Dependent.Head<F,I>,Dependent.sum(F,E,I,code),f>
  (Family.SameIndex(F,E,Dependent.Head<F,I>,Dependent.sum(F,E,I,code),f, Dependent.member(F,E,I,code,f,Fiber.to_index(F,E,I,code,f,x)),x))

law conditions_arguments_refl:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +c: Formula.Code<S,A,R,V,E>
  (Conditions.SameArguments(S,A,R,V,E,c,c))

law conditions_arguments_symm:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +f: Formula.Code<S,A,R,V,E>
  for +g: Formula.Code<S,A,R,V,E>
  for same: Conditions.SameArguments(S,A,R,V,E,f,g)
  (Conditions.SameArguments(S,A,R,V,E,g,f))

law fixture_canonical_identity:
  for +a: Nat
  for +b: Nat
  for same: Formula.Same(Unit,Old.Centers,Old.NoEdges,Nat,Empty,Fixture.decode(a),Fixture.decode(b))
  ({a == b : Nat})

law fixture_infinite_bank:
  (Bank.Exact<Nat,Unit,Old.Centers,Old.NoEdges,Old.center_arity,Nat,Empty,Old.no_edges(),Fixture.decode,Fixture.member>)

law fixture_isolated_distinct:
  for same: Formula.Same(Unit,Old.Centers,Old.NoEdges,Nat,Empty,Fixture.decode(0n),Fixture.decode(1n))
  (Empty)

law fixture_unsupported:
  for proof: Conditions.Supported(Nat,Unit,Old.Centers,Old.NoEdges,Nat,Empty,Fixture.decode)
  (Empty)

law fixture_zero_arguments:
  (Arguments.Exact<Nat,Unit,Old.Centers,Old.NoEdges,Nat,Empty,Fixture.decode,Fixture.absent>)

law fixture_empty_bank:
  (Bank.Exact<Empty,Unit,Old.Centers,Old.NoEdges,Old.center_arity,Nat,Empty,Old.no_edges(),Fixture.empty_decode,Fixture.empty_member>)

law fixture_empty_supported:
  (Conditions.Supported(Empty,Unit,Old.Centers,Old.NoEdges,Nat,Empty,Fixture.empty_decode))

law fixture_same_empty_bags:
  for +a: Nat
  for +b: Nat
  (Conditions.SameArguments(Unit,Old.Centers,Old.NoEdges,Nat,Empty,Fixture.decode(a),Fixture.decode(b)))

law fixture_not_separated:
  for proof: Conditions.Separated(Nat,Unit,Old.Centers,Old.NoEdges,Nat,Empty,Fixture.decode)
  (Empty)

law repeated_bank:
  (Bank.Exact<Unit,Unit,Repeated.Vertices,Repeated.Edges,Repeated.arity,Unit,Unit,Repeated.shape(),Repeated.decode,Repeated.member>)

law repeated_arguments:
  (Arguments.Exact<Unit,Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.decode,Repeated.evaluate>)

law repeated_repeated_distinct:
  for same: Family.SameIndex(Unit,Unit,Dependent.Head<Unit,Repeated.indices>,Dependent.sum(Unit,Unit,Repeated.indices,Repeated.code()),Unit{},Repeated.link(False{}),Repeated.link(True{}))
  (Empty)

law repeated_recovered:
  for +i: Bool
  ({Fiber.to_index(Unit,Unit,Repeated.indices,Repeated.code(),Unit{},Repeated.link(i)) == i : Bool})

law repeated_reorder:
  (Conditions.SameArguments(Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.decode(Unit{}),Repeated.decode(Unit{})))

law repeated_supported:
  (Conditions.Supported(Unit,Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.decode))

law repeated_separated:
  (Conditions.Separated(Unit,Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.decode))

law repeated_count_exact:
  ({Repeated.count(Repeated.links()) == 2n : Nat})

law observations:
  ({Observation.main() == [0n,1n,7n,2n,0n,1n] : List<&2,Nat>})
