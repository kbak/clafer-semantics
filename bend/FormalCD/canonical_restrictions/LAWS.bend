import Base
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/bagkeys/Bag.bend as Bag
import ../../DPGraph/bagkeys/Fiber.bend as BagFiber
import ../../DPGraph/bagkeys/Meaning.bend as Meaning
import ../../DPGraph/bagkeys/Members.bend as Members
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/functionalkeys/Function.bend as Function
import ../../DPGraph/functionalkeys/Normalize.bend as Normalize
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Packet.bend as Packet2
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key
import ../canonical_arities/Fiber.bend as Fiber
import ../canonical_arities/Packet.bend as Canonical
import ../canonical_arities/Structural.bend as Structural
import ../disciplines/ArityPacket.bend as Packet
import ../encoding/Construct.bend as Construct
import ../encoding/Functions.bend as Functions
import ../metamodel/Bindings.bend as Bindings
import ../metamodel/Shape.bend as Shape
import ../realization/Arguments.bend as Exact
import ../realization/Conditions.bend as Conditions
import ../reification/Extents.bend as Extents
import ../reification/Tags.bend as Tags
import ../structure/Arrow.bend as SchemaArrow
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ./Arguments.bend as Arguments
import ./Candidate.bend as Candidate
import ./Choice.bend as Choice
import ./Comparison.bend as Comparison
import ./Fixture.bend as Fixture
import ./Full.bend as Full
import ./IdentityLaw.bend as IdentityLaw
import ./KeyIso.bend as KeyIso
import ./KeyPacket.bend as KeyPacket
import ./LiteralKey.bend as LiteralKey
import ./Pair.bend as Pair
import ./Predicate.bend as Predicate
import ./Source.bend as Source
import ./Support.bend as Support
import ./WrappedFunction.bend as WrappedFunction

law fixture_full_valid:
  for +f: Bool
  (Formula.Valid(Fixture.Symbol,Fixture.vertices,Fixture.edges,Fixture.arity,Bool,Fixture.Edge,Fixture.shape(),Fixture.full(f)))

law fixture_zero_valid:
  (Formula.Valid(Fixture.Symbol,Fixture.vertices,Fixture.edges,Fixture.arity,Bool,Fixture.Edge,Fixture.shape(),Fixture.zero()))

law fixture_positive_admitted:
  (Packet.Admitted(Fixture.ambient(Unit),Fixture.positive_packet()))

law fixture_collision_admitted:
  (Packet.Admitted(Fixture.ambient(Bool),Fixture.collision_packet()))

law fixture_empty_admitted:
  (Packet.Admitted(Fixture.ambient(Empty),Fixture.empty_packet()))

law fixture_zero_admitted:
  (Packet.Admitted(Fixture.ambient(Unit),Fixture.zero_packet()))

law fixture_mixed_admitted:
  (Packet.Admitted(Fixture.ambient(Bool),Fixture.mixed_packet()))

law fixture_empty_total:
  (Fixture.ArgsTotal(Empty,Fixture.empty_packet()))

law fixture_empty_key:
  (Fixture.LiteralKey(Empty,Fixture.empty_packet()))

law fixture_zero_not_total:
  for total: Fixture.ArgsTotal(Unit,Fixture.zero_packet())
  (Empty)

law fixture_positive_total:
  (Fixture.ArgsTotal(Unit,Fixture.positive_packet()))

law fixture_positive_key:
  (Fixture.LiteralKey(Unit,Fixture.positive_packet()))

law fixture_collision_arguments_same:
  for +f: Bool
  for +g: Bool
  (Source.SameArguments(Bool,Fixture.Edge,Fixture.collision_indices,Fixture.collision_evaluate,f,g))

law fixture_collision_not_key:
  for key: Fixture.LiteralKey(Bool,Fixture.collision_packet())
  (Empty)

law fixture_same_symbol_bags:
  (Predicate.Bags(Bool,Fixture.Edge,Bool,Fixture.Symbol,Fixture.vertices,Fixture.edges,Fixture.shape(),Fixture.collision_decode,Fixture.collision_evaluate,Vertex.Box{False{}},Vertex.Box{True{}}))

law fixture_distinct_symbols_rejected:
  for bags: Predicate.Bags(Bool,Fixture.Edge,Bool,Fixture.Symbol,Fixture.vertices,Fixture.edges,Fixture.shape(),Fixture.mixed_decode,Fixture.mixed_evaluate,Vertex.Box{False{}},Vertex.Box{True{}})
  (Empty)

law fixture_isolated_exact:
  for +f: Bool
  ({Fixture.isolated_image(f) == f : Bool})

law fixture_original_count:
  for +f: Bool
  ({Fixture.count(Vertex.Box<Dependent.Head<Bool,Fixture.collision_indices>>,Fixture.original_links(f)) == 2n : Nat})

law fixture_distinct_occurrences:
  for +f: Bool
  for same: {Fixture.original_link(f,False{}) == Fixture.original_link(f,True{}) : Vertex.Box<Dependent.Head<Bool,Fixture.collision_indices>>}
  (Empty)

law fixture_occurrences_complete:
  for +f: Bool
  for +i: Bool
  (Fixture.Listed<f,i>)

law fixture_same_bags_sound:
  for +a: Bool
  for +b: Bool
  for accepted: {Fixture.same_bags(a,b) == True{} : Bool}
  (Arguments.Encoded(Bool,Fixture.Edge,Fixture.collision_indices,Fixture.collision_evaluate,a,b))

law fixture_same_bags_complete:
  for +a: Bool
  for +b: Bool
  for bags: Arguments.Encoded(Bool,Fixture.Edge,Fixture.collision_indices,Fixture.collision_evaluate,a,b)
  ({Fixture.same_bags(a,b) == True{} : Bool})

law fixture_full_injective:
  for +a: Bool
  for +b: Bool
  for same: Formula.Same(Fixture.Symbol,Fixture.vertices,Fixture.edges,Bool,Fixture.Edge,Fixture.full(a),Fixture.full(b))
  ({a == b : Bool})

law fixture_full_distinct:
  for same: Formula.Same(Fixture.Symbol,Fixture.vertices,Fixture.edges,Bool,Fixture.Edge,Fixture.full(False{}),Fixture.full(True{}))
  (Empty)

law fixture_identity_sound:
  for +a: Bool
  for +b: Bool
  for accepted: {Fixture.bool_eq(Fixture.isolated_image(a),Fixture.isolated_image(b)) == True{} : Bool}
  (Formula.Same(Fixture.Symbol,Fixture.vertices,Fixture.edges,Bool,Fixture.Edge,Fixture.full(a),Fixture.full(b)))

law fixture_identity_complete:
  for +a: Bool
  for +b: Bool
  for same: Formula.Same(Fixture.Symbol,Fixture.vertices,Fixture.edges,Bool,Fixture.Edge,Fixture.full(a),Fixture.full(b))
  ({Fixture.bool_eq(Fixture.isolated_image(a),Fixture.isolated_image(b)) == True{} : Bool})

law identitylaw_full_identity_sound:
  for +a: Bool
  for +b: Bool
  for accepted: {Candidate.full_identity(a,b) == True{} : Bool}
  (Formula.Same(Fixture.Symbol,Fixture.vertices,Fixture.edges,Bool,Fixture.Edge,Fixture.full(a),Fixture.full(b)))

law identitylaw_full_identity_complete:
  for +a: Bool
  for +b: Bool
  for same: Formula.Same(Fixture.Symbol,Fixture.vertices,Fixture.edges,Bool,Fixture.Edge,Fixture.full(a),Fixture.full(b))
  ({Candidate.full_identity(a,b) == True{} : Bool})

law identitylaw_empty_checker_sound:
  for accepted: {Candidate.key_check([]) == True{} : Bool}
  (Fixture.LiteralKey(Empty,Fixture.empty_packet()))

law identitylaw_positive_checker_sound:
  for accepted: {Candidate.key_check([True{}]) == True{} : Bool}
  (Fixture.LiteralKey(Unit,Fixture.positive_packet()))

law identitylaw_collision_checker_sound:
  for accepted: {Candidate.key_check([False{},True{}]) == True{} : Bool}
  (Fixture.LiteralKey(Bool,Fixture.collision_packet()))

law identitylaw_empty_checker_complete:
  for key: Fixture.LiteralKey(Empty,Fixture.empty_packet())
  ({Candidate.key_check([]) == True{} : Bool})

law identitylaw_positive_checker_complete:
  for key: Fixture.LiteralKey(Unit,Fixture.positive_packet())
  ({Candidate.key_check([True{}]) == True{} : Bool})

law identitylaw_collision_checker_complete:
  for key: Fixture.LiteralKey(Bool,Fixture.collision_packet())
  ({Candidate.key_check([False{},True{}]) == True{} : Bool})

law support_total_of_inhabited:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for support: Support.Inhabited(F,I)
  (Unary.Total(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval)))

law support_inhabited_of_total:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for total: Unary.Total(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval))
  (Support.Inhabited(F,I))

law support_total_of_supported:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for support: Conditions.Supported(F,S,A,R,V,E,decode)
  (Unary.Total(Packet.Formulas(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.Maps(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))))

law support_supported_of_total:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for total: Unary.Total(Packet.Formulas(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.Maps(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)))
  (Conditions.Supported(F,S,A,R,V,E,decode))

law support_witness_index:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: F
  for +i: I(f)
  ({Fiber.index(F,E,I,eval,Vertex.Box{f},Unary.total_to_fibers_at(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval),Vertex.Box{f},Support.witness(F,E,I,eval,Vertex.Box{f},Vertex.Box{i}))) == Vertex.Box{i} : Vertex.Box<I(f)>})

law support_empty_index_refutes_total:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: F
  for none: I(f) -> Empty
  for total: Unary.Total(Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>,Fiber.span(F,E,I,eval))
  (Empty)

law support_empty_arity_refutes_total:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +f: F
  for none: R(Formula.symbol(S,A,R,V,E,decode(f))) -> Empty
  for total: Unary.Total(Packet.Formulas(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.Maps(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)))
  (Empty)

law support_empty_supported:
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -V: Data
  for -E: Data
  for -decode: Empty -> Formula.Code<S,A,R,V,E>
  (Conditions.Supported(Empty,S,A,R,V,E,decode))

law support_empty_total:
  for -V: Data
  for -E: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: Empty -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: Empty -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  (Unary.Total(Packet.Formulas(Tags.Object<V,E,Empty,S>,Canonical.packet(V,E,Empty,S,A,R,shape,decode,evaluate)),Packet.Maps(Tags.Object<V,E,Empty,S>,Canonical.packet(V,E,Empty,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,Empty,S>,Canonical.packet(V,E,Empty,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,Empty,S>,Canonical.packet(V,E,Empty,S,A,R,shape,decode,evaluate))))

law source_refl:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: F
  (Source.SameArguments(F,E,I,eval,f,f))

law source_symm:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: F
  for +g: F
  for same: Source.SameArguments(F,E,I,eval,f,g)
  (Source.SameArguments(F,E,I,eval,g,f))

law source_respect:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: F
  for +i: Vertex.Box<I(f)>
  for +j: Vertex.Box<I(f)>
  for same: Key.Same(Vertex.Box<I(f)>,Vertex.Box<Dependent.Head<F,I>>,Source.key(F,I,f),i,j)
  (Ends.Ends<Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Vertex.Box<I(f)>,Source.span(F,E,I,eval,f),Source.span(F,E,I,eval,f),i,j>)

law arguments_forth_rel:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: F
  for +i: Vertex.Box<I(f)>
  (Iso.Rel<Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f}),Source.span(F,E,I,eval,f),Arguments.bag_span(F,E,I,eval,f),Arguments.relation(F,E,I,eval,f),i,Fiber.backward(F,E,I,eval,Vertex.Box{f},i)>)

law arguments_back_key:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: F
  for +l: Fiber.Fiber(F,E,I,eval,Vertex.Box{f})
  ({Source.occurrence(F,I,f,Fiber.index(F,E,I,eval,Vertex.Box{f},l)) == Vertex.Box{Vertex.unbox(Dependent.Head<F,I>,Fiber.head(F,E,I,eval,Vertex.Box{f},l))} : Vertex.Box<Dependent.Head<F,I>>})

law arguments_back_rel:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: F
  for +l: Fiber.Fiber(F,E,I,eval,Vertex.Box{f})
  (Iso.Rel<Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f}),Source.span(F,E,I,eval,f),Arguments.bag_span(F,E,I,eval,f),Arguments.relation(F,E,I,eval,f),Fiber.index(F,E,I,eval,Vertex.Box{f},l),l>)

law arguments_bridge:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: F
  (Iso.Iso<Unit,Vertex.Box<E>,Vertex.Box<I(f)>,Fiber.Fiber(F,E,I,eval,Vertex.Box{f}),Vertex.Box<Dependent.Head<F,I>>,Vertex.Box<Dependent.Head<F,I>>,Source.span(F,E,I,eval,f),Arguments.bag_span(F,E,I,eval,f),Source.key(F,I,f),Arguments.bag_key(F,E,I,eval,f)>)

law arguments_to_encoded:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: F
  for +g: F
  for same: Source.SameArguments(F,E,I,eval,f,g)
  (Arguments.Encoded(F,E,I,eval,f,g))

law arguments_from_encoded:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: F
  for +g: F
  for same: Arguments.Encoded(F,E,I,eval,f,g)
  (Source.SameArguments(F,E,I,eval,f,g))

law arguments_to_packet:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +f: F
  for +g: F
  for same: Source.SameArguments(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,g)
  (Bag.BagEquiv(Packet.Formulas(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.Maps(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Identity(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Identity(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_key(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_key(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Vertex.Box{f},Vertex.Box{g}))

law arguments_from_packet:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +f: F
  for +g: F
  for same: Bag.BagEquiv(Packet.Formulas(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.Maps(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Head(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Identity(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_Identity(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_span(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_key(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Packet.args_key(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Vertex.Box{f},Vertex.Box{g})
  (Source.SameArguments(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,f,g))

law wrappedfunction_certificate:
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  (Normalize.Certificate<A,B,Vertex.Box<A>,WrappedFunction.span(A,B,f),f>)

law wrappedfunction_single:
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  (Unary.SingleValued(A,B,Vertex.Box<A>,Vertex.Box<A>,WrappedFunction.span(A,B,f),WrappedFunction.key(A)))

law wrappedfunction_respect:
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  (Key.Respect(A,B,Vertex.Box<A>,Vertex.Box<A>,WrappedFunction.span(A,B,f),WrappedFunction.key(A)))

law wrappedfunction_iso:
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  (Iso.Iso<A,B,Vertex.Box<A>,A,Vertex.Box<A>,A,WrappedFunction.span(A,B,f),Function.span(A,B,f),WrappedFunction.key(A),Fn.identity(A)>)

law wrappedfunction_to_value:
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  for +a: A
  for +b: A
  for bags: WrappedFunction.Bags(A,B,f,a,b)
  (Function.ValueSame(A,B,f,a,b))

law wrappedfunction_of_value:
  for -A: Data
  for -B: Data
  for +f: Fn.Code<A,B>
  for +a: A
  for +b: A
  for +same: Function.ValueSame(A,B,f,a,b)
  (WrappedFunction.Bags(A,B,f,a,b))

law predicate_to_symbol:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +f: Vertex.Box<F>
  for +g: Vertex.Box<F>
  for bags: Predicate.Bags(V,E,F,S,A,R,shape,decode,evaluate,f,g)
  ({Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f))) == Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,g))) : S})

law predicate_of_symbol:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +f: Vertex.Box<F>
  for +g: Vertex.Box<F>
  for +same: {Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,f))) == Formula.symbol(S,A,R,V,E,decode(Vertex.unbox(F,g))) : S}
  (Predicate.Bags(V,E,F,S,A,R,shape,decode,evaluate,f,g))

law choice_of_pair:
  for -P: Type
  for -Q: Type
  for first: P
  for second: Q
  (Choice.Select(P,Q))

law choice_map:
  for -P: Type
  for -Q: Type
  for -P2: Type
  for -Q2: Type
  for first: P -> P2
  for second: Q -> Q2
  for values: Choice.Select(P,Q)
  (Choice.Select(P2,Q2))

law pair_to_pair:
  for -U: Data
  for +center: Vertex.Code<U>
  for +left: Vertex.Code<U>
  for +right: Vertex.Code<U>
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>
  for +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for key: Dispatch.key(U,2n,Pair.packet(U,center,left,right,H,K,I,J,q,r,fi,gi))
  (Pair.Separated(U,center,left,right,H,K,I,J,q,r,fi,gi))

law pair_to_bags:
  for -U: Data
  for +center: Vertex.Code<U>
  for +left: Vertex.Code<U>
  for +right: Vertex.Code<U>
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>
  for +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for -x: Vertex.Carrier(U,center)
  for -y: Vertex.Carrier(U,center)
  for values: Choice.Select(Pair.Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,left),H,I,q,fi,x,y),Pair.Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,right),K,J,r,gi,x,y))
  (Pair.Both(U,center,left,right,H,K,I,J,q,r,fi,gi,x,y))

law pair_from_bags:
  for -U: Data
  for +center: Vertex.Code<U>
  for +left: Vertex.Code<U>
  for +right: Vertex.Code<U>
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>
  for +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for -x: Vertex.Carrier(U,center)
  for -y: Vertex.Carrier(U,center)
  for values: Pair.Both(U,center,left,right,H,K,I,J,q,r,fi,gi,x,y)
  (Choice.Select(Pair.Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,left),H,I,q,fi,x,y),Pair.Bags(Vertex.Carrier(U,center),Vertex.Carrier(U,right),K,J,r,gi,x,y)))

law pair_key_of_choice:
  for -U: Data
  for +center: Vertex.Code<U>
  for +left: Vertex.Code<U>
  for +right: Vertex.Code<U>
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>
  for +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for separate: Pair.ChoiceSeparated(U,center,left,right,H,K,I,J,q,r,fi,gi)
  (Dispatch.key(U,2n,Pair.packet(U,center,left,right,H,K,I,J,q,r,fi,gi)))

law pair_choice_of_key:
  for -U: Data
  for +center: Vertex.Code<U>
  for +left: Vertex.Code<U>
  for +right: Vertex.Code<U>
  for -H: Data
  for -K: Data
  for -I: Data
  for -J: Data
  for +q: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,left),H>
  for +r: Raw.Code<Vertex.Carrier(U,center),Vertex.Carrier(U,right),K>
  for +fi: Fn.Code<H,I>
  for +gi: Fn.Code<K,J>
  for key: Dispatch.key(U,2n,Pair.packet(U,center,left,right,H,K,I,J,q,r,fi,gi))
  (Pair.ChoiceSeparated(U,center,left,right,H,K,I,J,q,r,fi,gi))

law keypacket_vertex_exact:
  for -U: Data
  for +p: Packet.Code<U>
  for +v: Arity.Fan<Index.At(2n)>
  ({KeyPacket.vertex_value(U,p,v) == Packet.vertex(U,p,KeyPacket.vertex(v)) : Vertex.Code<U>})

law keypacket_edge_exact:
  for -U: Data
  for +p: Packet.Code<U>
  (Fn.Same(Index.At(2n),Arrow.Code<U>,Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,Packet2.fan_out_code(U,2n,KeyPacket.packet(U,p))), Fn.compose(Index.At(2n),Shape.ArityEdge,Arrow.Code<U>,Fn.Code{KeyPacket.edge},Graph.edge_code(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,Packet.binding(U,p)))))

law keypacket_binding_exact:
  for -U: Data
  for +p: Packet.Code<U>
  (Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<U>,Arrow.Code<U>,Packet2.fan_out_code(U,2n,KeyPacket.packet(U,p)), Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,KeyPacket.binding(),Packet.binding(U,p))))

law keypacket_to_pair:
  for -U: Data
  for +p: Packet.Code<U>
  for key: Dispatch.key(U,2n,KeyPacket.packet(U,p))
  (KeyPacket.Separated(U,p))

law full_key_exact:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  (Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet2.fan_out_code(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.key(),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))))

law full_args_exact:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  (Graph.Same(Arity.Unary,Unit,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet2.unary_code(Tags.Object<V,E,F,S>,Full.args_packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))),Graph.compose(Arity.Unary,Unit,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,SchemaArrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Args{}),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))))

law literalkey_packet_to_key:
  for -U: Data
  for +p: Packet.Code<U>
  for separate: LiteralKey.PacketSeparated(U,p)
  (Dispatch.key(U,2n,KeyPacket.packet(U,p)))

law literalkey_packet_of_key:
  for -U: Data
  for +p: Packet.Code<U>
  for key: Dispatch.key(U,2n,KeyPacket.packet(U,p))
  (LiteralKey.PacketSeparated(U,p))

law literalkey_to_packet_bags:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +f: Vertex.Box<F>
  for +g: Vertex.Box<F>
  for source: LiteralKey.Antecedent(V,E,F,S,A,R,decode,evaluate,Vertex.unbox(F,f),Vertex.unbox(F,g))
  (LiteralKey.PacketBags(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate),f,g))

law literalkey_from_packet_bags:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +f: Vertex.Box<F>
  for +g: Vertex.Box<F>
  for bags: LiteralKey.PacketBags(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate),f,g)
  (LiteralKey.Antecedent(V,E,F,S,A,R,decode,evaluate,Vertex.unbox(F,f),Vertex.unbox(F,g)))

law literalkey_of_separated:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for separate: LiteralKey.Separated(V,E,F,S,A,R,decode,evaluate)
  (Dispatch.key(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))))

law literalkey_to_separated:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for key: Dispatch.key(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)))
  (LiteralKey.Separated(V,E,F,S,A,R,decode,evaluate))

law observations:
  ({Comparison.main() == [1n,0n,1n,1n,0n,2n,1n,0n,0n,1n] : List<&2,Nat>})
