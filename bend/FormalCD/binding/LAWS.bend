import Base
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/bagkeys/Bag.bend as Bag
import ../../DPGraph/bagkeys/Lift.bend as Lift
import ../../DPGraph/isomorphism/Fixture.bend as Rename
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Fixture.bend as Old
import ../../DPGraph/span/Span.bend as Raw
import ../vocabulary/Formula.bend as Formula
import ./Admission.bend as Admission
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Identity.bend as Identity
import ./Incidence.bend as Incidence
import ./Projection.bend as Projection
import ./Transport.bend as Transport

law reconstruction:
  for +value: Nat
  ({Fixture.center_value(Fixture.reconstructed_center(value)) == value : Nat})

law reconstruction_full:
  for +value: Nat
  (Formula.Same(Unit,Fixture.Centers,Fixture.NoEdges,Nat,Empty,Identity.describe(Unit,Fixture.Centers,Fixture.NoEdges,Fixture.center_arity,Nat,Empty,Fixture.no_edges(),Fixture.reconstructed_center(value)),Fixture.isolated(value)))

law incidence_admit:
  for -A: Data
  for -R: Data
  for -V: Data
  for -E: Data
  for +arity: Graph.Shape<A,R>
  for +target: Graph.Shape<V,E>
  for +code: Graph.Code<A,R,V,E>
  for actions: Incidence.Actions(A,R,V,E,code)
  for incidence: Incidence.Incidence(A,R,V,E,arity,target,code)
  (Graph.Valid(A,R,V,E,arity,target,code))

law incidence_incidence:
  for -A: Data
  for -R: Data
  for -V: Data
  for -E: Data
  for +arity: Graph.Shape<A,R>
  for +target: Graph.Shape<V,E>
  for +code: Graph.Code<A,R,V,E>
  for valid: Graph.Valid(A,R,V,E,arity,target,code)
  (Incidence.Incidence(A,R,V,E,arity,target,code))

law incidence_actions:
  for -A: Data
  for -R: Data
  for -V: Data
  for -E: Data
  for +arity: Graph.Shape<A,R>
  for +target: Graph.Shape<V,E>
  for +code: Graph.Code<A,R,V,E>
  for valid: Graph.Valid(A,R,V,E,arity,target,code)
  (Incidence.Actions(A,R,V,E,code))

law transport_valid:
  for -A: Data
  for -R: Data
  for -V: Data
  for -E: Data
  for +arity: Graph.Shape<A,R>
  for +target: Graph.Shape<V,E>
  for +f: Graph.Code<A,R,V,E>
  for +g: Graph.Code<A,R,V,E>
  for endpoints: Graph.ShapeValid(A,R,arity)
  for same: Transport.Comparisons(A,R,V,E,f,g)
  for old: Graph.Valid(A,R,V,E,arity,target,f)
  (Graph.Valid(A,R,V,E,arity,target,g))

law admission_reflexive:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +f: Formula.Code<S,A,R,V,E>
  (Admission.Agreement(S,A,R,V,E,f,f))

law admission_same:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +f: Formula.Code<S,A,R,V,E>
  for +g: Formula.Code<S,A,R,V,E>
  for agreement: Admission.Agreement(S,A,R,V,E,f,g)
  (Formula.Same(S,A,R,V,E,f,g))

law admission_transport:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for +f: Formula.Code<S,A,R,V,E>
  for +g: Formula.Code<S,A,R,V,E>
  for signature: Diagram.Signature<S,A,R,arity>
  for agreement: Admission.Agreement(S,A,R,V,E,f,g)
  for old: Formula.Valid(S,A,R,arity,V,E,target,f)
  (Formula.Valid(S,A,R,arity,V,E,target,g))

law admission_represents:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for +candidate: Formula.Code<S,A,R,V,E>
  for valid: Formula.Valid(S,A,R,arity,V,E,target,candidate)
  (Admission.Represents<S,A,R,arity,V,E,target,candidate>)

law admission_admitted:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for +candidate: Formula.Code<S,A,R,V,E>
  for signature: Diagram.Signature<S,A,R,arity>
  for represented: Admission.Represents<S,A,R,arity,V,E,target,candidate>
  (Formula.Valid(S,A,R,arity,V,E,target,candidate))

law identity_reconstruct:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for +candidate: Formula.Code<S,A,R,V,E>
  for valid: Formula.Valid(S,A,R,arity,V,E,target,candidate)
  (Formula.Certified<S,A,R,arity,V,E,target>)

law identity_describe:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -target: Graph.Shape<V,E>
  for formula: Formula.Certified<S,A,R,arity,V,E,target>
  (Formula.Code<S,A,R,V,E>)

law identity_admitted:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for formula: Formula.Certified<S,A,R,arity,V,E,target>
  (Formula.Valid(S,A,R,arity,V,E,target,Identity.describe(S,A,R,arity,V,E,target,formula)))

law identity_candidate_roundtrip:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for +candidate: Formula.Code<S,A,R,V,E>
  for valid: Formula.Valid(S,A,R,arity,V,E,target,candidate)
  (Formula.Same(S,A,R,V,E,Identity.describe(S,A,R,arity,V,E,target,Identity.reconstruct(S,A,R,arity,V,E,target,candidate,valid)),candidate))

law identity_formula_roundtrip:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for formula: Formula.Certified<S,A,R,arity,V,E,target>
  (Identity.Same(S,A,R,arity,V,E,target, Identity.reconstruct(S,A,R,arity,V,E,target,Identity.describe(S,A,R,arity,V,E,target,formula),Identity.admitted(S,A,R,arity,V,E,target,formula)),formula))

law identity_identity_forward:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for first: Formula.Certified<S,A,R,arity,V,E,target>
  for second: Formula.Certified<S,A,R,arity,V,E,target>
  for same: Identity.Same(S,A,R,arity,V,E,target,first,second)
  (Formula.Same(S,A,R,V,E,Identity.describe(S,A,R,arity,V,E,target,first),Identity.describe(S,A,R,arity,V,E,target,second)))

law identity_identity_backward:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for first: Formula.Certified<S,A,R,arity,V,E,target>
  for second: Formula.Certified<S,A,R,arity,V,E,target>
  for same: Formula.Same(S,A,R,V,E,Identity.describe(S,A,R,arity,V,E,target,first),Identity.describe(S,A,R,arity,V,E,target,second))
  (Identity.Same(S,A,R,arity,V,E,target,first,second))

law identity_symbol:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +first: Formula.Code<S,A,R,V,E>
  for +second: Formula.Code<S,A,R,V,E>
  for same: Formula.Same(S,A,R,V,E,first,second)
  ({Formula.symbol(S,A,R,V,E,first) == Formula.symbol(S,A,R,V,E,second) : S})

law fixture_ordered_valid:
  for +move: Bool
  (Graph.Valid(Unit,Bool,Unit,Bool,Fixture.loops(),Fixture.loops(),Fixture.ordered_map(move)))

law fixture_repeated_valid:
  (Formula.Valid(Bool,Fixture.Vertices,Fixture.Edges,Fixture.arity,Unit,Bool,Fixture.loops(),Fixture.repeated()))

law fixture_changed_position:
  for same: Formula.Same(Bool,Fixture.Vertices,Fixture.Edges,Unit,Bool,Fixture.ordered(False{},False{}),Fixture.ordered(False{},True{}))
  (Empty)

law fixture_changed_symbol:
  for same: Formula.Same(Bool,Fixture.Vertices,Fixture.Edges,Unit,Bool,Fixture.ordered(False{},False{}),Fixture.ordered(True{},False{}))
  (Empty)

law fixture_semantic_representation:
  (Admission.Represents<Bool,Fixture.Vertices,Fixture.Edges,Fixture.arity,Unit,Bool,Fixture.loops(),Fixture.double_description()>)

law fixture_semantic_admission:
  (Formula.Valid(Bool,Fixture.Vertices,Fixture.Edges,Fixture.arity,Unit,Bool,Fixture.loops(),Fixture.double_description()))

law fixture_malformed_actions:
  for +vertex: Bool
  (Incidence.Actions(Bool,Unit,Bool,Unit,Fixture.malformed(vertex)))

law fixture_bad_source:
  for valid: Graph.Valid(Bool,Unit,Bool,Unit,Fixture.unary(),Fixture.unary(),Fixture.malformed(True{}))
  (Empty)

law fixture_bad_target:
  for valid: Graph.Valid(Bool,Unit,Bool,Unit,Fixture.unary(),Fixture.unary(),Fixture.malformed(False{}))
  (Empty)

law fixture_source_has_no_formula:
  for represented: Admission.Represents<Unit,Fixture.UnaryVertices,Fixture.UnaryEdges,Fixture.unary_arity,Bool,Unit,Fixture.unary(),Fixture.bad_candidate(True{})>
  (Empty)

law fixture_target_has_no_formula:
  for represented: Admission.Represents<Unit,Fixture.UnaryVertices,Fixture.UnaryEdges,Fixture.unary_arity,Bool,Unit,Fixture.unary(),Fixture.bad_candidate(False{})>
  (Empty)

law fixture_isolated_valid:
  for +value: Nat
  (Formula.Valid(Unit,Fixture.Centers,Fixture.NoEdges,Fixture.center_arity,Nat,Empty,Fixture.no_edges(),Fixture.isolated(value)))

law fixture_changed_isolated:
  for same: Formula.Same(Unit,Fixture.Centers,Fixture.NoEdges,Nat,Empty,Fixture.isolated(0n),Fixture.isolated(1n))
  (Empty)

law fixture_isolated_arrow_equal:
  for +a: Nat
  for +b: Nat
  (Fn.Same(Empty,Empty, Graph.edge_code(Unit,Empty,Nat,Empty,Formula.binding(Unit,Fixture.Centers,Fixture.NoEdges,Nat,Empty,Fixture.isolated(a))), Graph.edge_code(Unit,Empty,Nat,Empty,Formula.binding(Unit,Fixture.Centers,Fixture.NoEdges,Nat,Empty,Fixture.isolated(b)))))

law fixture_infinite_valid:
  for +offset: Nat
  (Formula.Valid(Unit,Fixture.Nats,Fixture.Nats,Fixture.infinite_arity,Nat,Nat,Fixture.infinite_shape(),Fixture.infinite_code(offset)))

law fixture_infinite_observation:
  for +offset: Nat
  for +index: Nat
  ({Fixture.infinite_value(index,Fixture.infinite(offset)) == Nat.add(index,offset) : Nat})

law fixture_repeated_occurrences:
  ({Fixture.edge_value(False{},Identity.reconstruct(Bool,Fixture.Vertices,Fixture.Edges,Fixture.arity,Unit,Bool,Fixture.loops(),Fixture.repeated(),Fixture.repeated_valid())) == Fixture.edge_value(True{},Identity.reconstruct(Bool,Fixture.Vertices,Fixture.Edges,Fixture.arity,Unit,Bool,Fixture.loops(),Fixture.repeated(),Fixture.repeated_valid())) : Bool})

law projection_argument_projection:
  for +move: Bool
  (Fn.Same(Bool,Bool,Graph.edge_code(Unit,Bool,Unit,Bool,Formula.binding(Bool,Fixture.Vertices,Fixture.Edges,Unit,Bool,Fixture.ordered(False{},move))), Fn.Code{Fixture.ordered_value(move)}))

law projection_argument_iso:
  (Iso.Iso<Unit,Bool,Bool,Bool,Bool,Bool,Projection.arguments(False{}),Projection.arguments(True{}),Fn.identity(Bool),Fn.identity(Bool)>)

law projection_equal_bags:
  (Bag.BagEquiv(Unit,Bool,Bool,Bool,Bool,Bool,Projection.arguments(False{}),Projection.arguments(True{}),Fn.identity(Bool),Fn.identity(Bool),Unit{},Unit{}))

law projection_bag_does_not_identify:
  (Bag.BagEquiv(Unit,Bool,Bool,Bool,Bool,Bool,Projection.arguments(False{}),Projection.arguments(True{}),Fn.identity(Bool),Fn.identity(Bool),Unit{},Unit{}) & (Formula.Same(Bool,Fixture.Vertices,Fixture.Edges,Unit,Bool,Fixture.ordered(False{},False{}),Fixture.ordered(False{},True{})) -> Empty))

law observations:
  ({Fixture.main() == [0n,1n,1n,7n,37n] : List<&2,Nat>})
