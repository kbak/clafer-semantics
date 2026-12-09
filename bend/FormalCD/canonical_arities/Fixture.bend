import Base

# SoSyM §6.1.3/Figure 21c and Appendix 2 Definition 8.
import ../../DPGraph/semantic/Fixture.bend as Logic
import ./Packet.bend as SourcePacket
import ./Context.bend as Context
import ./Descriptor.bend as Canonical
import ./Construct.bend as Construct
import ./Formula.bend as FormulaProof
import ./Fiber.bend as Fiber
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../disciplines/FiberArity.bend as Law
import ../disciplines/ArityPacket.bend as Packet
import ../disciplines/ArityContext.bend as ArityContext
import ../realization/Repeated.bend as Repeated
import ../realization/Arguments.bend as SourceArguments
import ../realization/Fixture.bend as Isolated
import ../binding/Fixture.bend as Binding
import ../reification/Tags.bend as Tags
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/support/Core.bend as Key

def unit_identity(x: Unit) -> Unit:
  x

def source_shape() -> Graph.Shape<Unit,Unit>:
  Graph.Shape{Fn.Code{unit_identity},Fn.Code{unit_identity}}

def Ambient() -> Data:
  Tags.Object<Unit,Unit,Unit,Unit>

# The actual restriction of the source encoding, with both original occurrences.
# [impl->req~formalcd-metamodel-realization~1]
def packet() -> Packet.Code<Ambient()>:
  SourcePacket.packet(Unit,Unit,Unit,Unit,Repeated.Vertices,Repeated.Edges,source_shape(),Repeated.decode,Repeated.evaluate)

def descriptor() -> Descriptor.Code<Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,packet()>:
  Canonical.code(Unit,Unit,Unit,Unit,Repeated.Vertices,Repeated.Edges,source_shape(),Repeated.decode,Repeated.evaluate)

def inputs() -> Construct.Inputs<Unit,Unit,Unit,Unit,Repeated.Vertices,Repeated.Edges,Repeated.arity,source_shape(),Repeated.decode,Repeated.evaluate>:
  Construct.Inputs{(Fn.realize_identity(Unit),Fn.realize_identity(Unit)),f => (Repeated.decode(f),{==}),Repeated.arguments(),f => (Repeated.decode(f),{==}),Repeated.admitted,Repeated.arguments()}

# [proof->req~formalcd-metamodel-realization~1]
def discipline() -> Law.Meaning<Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.arity,source_shape(),Context.code(Unit,Unit,Unit,Unit),packet(),descriptor()>:
  Construct.discipline(Unit,Unit,Unit,Unit,Repeated.Vertices,Repeated.Edges,source_shape(),Repeated.decode,Repeated.evaluate,Repeated.arity,inputs())

# [proof->req~formalcd-metamodel-realization~1]
def formula(+f: Vertex.Box<Unit>) -> Descriptor.ValidAt<Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.arity,source_shape(),Context.code(Unit,Unit,Unit,Unit),packet(),descriptor(),f>:
  FormulaProof.valid(Unit,Unit,Unit,Unit,Repeated.Vertices,Repeated.Edges,source_shape(),Repeated.decode,Repeated.evaluate,Repeated.arity,f,Repeated.decode(Vertex.unbox(Unit,f)),{==},Repeated.admitted(Vertex.unbox(Unit,f)),Repeated.arguments())

# Construct the original sigma link before observing the descriptor index.
def link(+i: Bool) -> Packet.args_Fiber(Ambient(),packet(),Vertex.Box{Unit{}}):
  Family.Fiber{Vertex.Box{Dependent.Head{Unit{},i}},{==}}

def selected_index(-f: Vertex.Box<Unit>, -l: Packet.args_Fiber(Ambient(),packet(),f),
    result: &i: Descriptor.Indices(Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,packet(),descriptor(),f) ->
      (Descriptor.IndexAt(Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,packet(),descriptor(),f,l,i) &
       Descriptor.ArgumentValue(Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,packet(),descriptor(),Context.code(Unit,Unit,Unit,Unit),f,l,i))) -> Vertex.Box<Bool>:
  match result:
    case (i,proof): i

# Runtime observation comes from the production descriptor's live forward proof.
def recovered(+i: Bool) -> Bool:
  Vertex.unbox(Bool,selected_index(Vertex.Box{Unit{}},link(i),
    FormulaProof.forward(Unit,Unit,Unit,Unit,Repeated.Vertices,Repeated.Edges,source_shape(),Repeated.decode,Repeated.evaluate,Vertex.Box{Unit{}},Repeated.decode(Unit{}),{==},Repeated.arguments())(link(i))))

# [proof->req~span-family-correspondence~1]
def recovered_exact(+i: Bool) -> {recovered(i) == i : Bool}:
  {==}

def target(+i: Bool) -> Vertex.Box<Unit>:
  Fiber.target(Unit,Unit,Repeated.indices,Repeated.evaluate,Fiber.head(Unit,Unit,Repeated.indices,Repeated.evaluate,Vertex.Box{Unit{}},link(i)))

# [proof->req~formalcd-realization-boundaries~1]
def repeated_targets() -> {target(False{}) == target(True{}) : Vertex.Box<Unit>}:
  {==}

# The empty-arity fixture has an unbounded effective bank of isolated bindings.
def isolated_packet() -> Packet.Code<Tags.Object<Nat,Empty,Nat,Unit>>:
  SourcePacket.packet(Nat,Empty,Nat,Unit,Binding.Centers,Binding.NoEdges,Binding.no_edges(),Isolated.decode,Isolated.absent)

def isolated_descriptor() -> Descriptor.Code<Tags.Object<Nat,Empty,Nat,Unit>,Unit,Binding.Centers,Binding.NoEdges,Nat,Empty,isolated_packet()>:
  Canonical.code(Nat,Empty,Nat,Unit,Binding.Centers,Binding.NoEdges,Binding.no_edges(),Isolated.decode,Isolated.absent)

def empty_endpoint(+e: Empty) -> Fn.RealizationAt(Empty,Nat,Fn.Code{Logic.absurd(Nat)},e):
  match e:

def isolated_inputs() -> Construct.Inputs<Nat,Empty,Nat,Unit,Binding.Centers,Binding.NoEdges,Binding.center_arity,Binding.no_edges(),Isolated.decode,Isolated.absent>:
  Construct.Inputs{(empty_endpoint,empty_endpoint),n => (Isolated.decode(n),{==}),Isolated.zero_arguments(),n => (Isolated.decode(n),{==}),n => Binding.isolated_valid(n),Isolated.zero_arguments()}

# [proof->req~formalcd-realization-boundaries~1]
def isolated_discipline() -> Law.Meaning<Tags.Object<Nat,Empty,Nat,Unit>,Unit,Binding.Centers,Binding.NoEdges,Nat,Empty,Binding.center_arity,Binding.no_edges(),Context.code(Nat,Empty,Nat,Unit),isolated_packet(),isolated_descriptor()>:
  Construct.discipline(Nat,Empty,Nat,Unit,Binding.Centers,Binding.NoEdges,Binding.no_edges(),Isolated.decode,Isolated.absent,Binding.center_arity,isolated_inputs())

# Generic elimination keeps the fixed descriptor visible to the kernel.
def retained(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data,
    -arity: @s: S -> Graph.Shape<A(s),R(s)>, +shape: Graph.Shape<V,E>, +context: ArityContext.Code<U,S,V,E>,
    +p: Packet.Code<U>, +d: Descriptor.Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p),
    valid: Descriptor.ValidAt<U,S,A,R,V,E,arity,shape,context,p,d,f>) ->
    &c: Formula.Code<S,A,R,V,E> -> (Descriptor.Selected(U,S,A,R,V,E,p,d,f,c) & Formula.Valid(S,A,R,arity,V,E,shape,c)):
  match valid:
    case Descriptor.ValidAt{candidate,selected,admitted,forward,backward,injective,coherent,pred_nonempty,pred_values}:
      (candidate,(selected,admitted))

def valid_injective_at(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data,
    -arity: @s: S -> Graph.Shape<A(s),R(s)>, +shape: Graph.Shape<V,E>, +context: ArityContext.Code<U,S,V,E>,
    +p: Packet.Code<U>, +d: Descriptor.Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p),
    +l: Packet.args_Fiber(U,p,f), +m: Packet.args_Fiber(U,p,f), +i: Descriptor.Indices(U,S,A,R,V,E,p,d,f), +j: Descriptor.Indices(U,S,A,R,V,E,p,d,f),
    first: Descriptor.IndexAt(U,S,A,R,V,E,p,d,f,l,i), second: Descriptor.IndexAt(U,S,A,R,V,E,p,d,f,m,j), same: Descriptor.Same(U,S,A,R,V,E,p,d,f,i,j),
    valid: Descriptor.ValidAt<U,S,A,R,V,E,arity,shape,context,p,d,f>) ->
    Key.Same(Packet.args_Head(U,p),Packet.args_Identity(U,p),Packet.args_key(U,p),Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,l),Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,m)):
  match valid:
    case Descriptor.ValidAt{candidate,selected,admitted,forward,backward,injective,coherent,pred_nonempty,pred_values}: injective(l,m,i,j,first,second,same)

def valid_forward_at(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data,
    -arity: @s: S -> Graph.Shape<A(s),R(s)>, +shape: Graph.Shape<V,E>, +context: ArityContext.Code<U,S,V,E>,
    +p: Packet.Code<U>, +d: Descriptor.Code<U,S,A,R,V,E,p>, -f: Packet.Formulas(U,p), +l: Packet.args_Fiber(U,p,f),
    valid: Descriptor.ValidAt<U,S,A,R,V,E,arity,shape,context,p,d,f>) ->
    &i: Descriptor.Indices(U,S,A,R,V,E,p,d,f) -> (Descriptor.IndexAt(U,S,A,R,V,E,p,d,f,l,i) & Descriptor.ArgumentValue(U,S,A,R,V,E,p,d,context,f,l,i)):
  match valid:
    case Descriptor.ValidAt{candidate,selected,admitted,forward,backward,injective,coherent,pred_nonempty,pred_values}: forward(l)

# Read the actual selected full candidate using its live vertex realization.
def isolated_read(-n: Nat,
    result: &c: Formula.Code<Unit,Binding.Centers,Binding.NoEdges,Nat,Empty> ->
      (Descriptor.Selected(Tags.Object<Nat,Empty,Nat,Unit>,Unit,Binding.Centers,Binding.NoEdges,Nat,Empty,isolated_packet(),isolated_descriptor(),Vertex.Box{n},c) &
       Formula.Valid(Unit,Binding.Centers,Binding.NoEdges,Binding.center_arity,Nat,Empty,Binding.no_edges(),c))) -> Nat:
  match result:
    case (Formula.Formula{p,Graph.Code{v,e}},(selected,admitted)):
      match admitted:
        case (vertices,edges): Fn.observe(Unit,Nat,v,Unit{},vertices)

def isolated_result(-n: Nat,
    valid: Descriptor.ValidAt<Tags.Object<Nat,Empty,Nat,Unit>,Unit,Binding.Centers,Binding.NoEdges,Nat,Empty,Binding.center_arity,Binding.no_edges(),Context.code(Nat,Empty,Nat,Unit),isolated_packet(),isolated_descriptor(),Vertex.Box{n}>) -> Nat:
  isolated_read(n,retained(Tags.Object<Nat,Empty,Nat,Unit>,Unit,Binding.Centers,Binding.NoEdges,Nat,Empty,Binding.center_arity,Binding.no_edges(),Context.code(Nat,Empty,Nat,Unit),isolated_packet(),isolated_descriptor(),Vertex.Box{n},valid))

def isolated(+n: Nat) -> Nat:
  isolated_result(n,FormulaProof.valid(Nat,Empty,Nat,Unit,Binding.Centers,Binding.NoEdges,Binding.no_edges(),Isolated.decode,Isolated.absent,Binding.center_arity,Vertex.Box{n},Isolated.decode(n),{==},Binding.isolated_valid(n),Isolated.zero_arguments()))

# [proof->req~formalcd-formula-identity~1]
def isolated_exact(+n: Nat) -> {isolated(n) == n : Nat}:
  {==}

# [proof->req~formalcd-realization-boundaries~1]
def isolated_empty(+n: Nat, +l: Packet.args_Fiber(Tags.Object<Nat,Empty,Nat,Unit>,isolated_packet(),Vertex.Box{n})) -> Empty:
  Vertex.unbox(Empty,Fiber.index(Nat,Empty,x => Empty,Isolated.absent,Vertex.Box{n},l))

def zero_links(+n: Nat) -> List<&2,Packet.args_Fiber(Tags.Object<Nat,Empty,Nat,Unit>,isolated_packet(),Vertex.Box{n})>:
  []

def count(-A: Data, xs: List<&2,A>) -> Nat:
  match xs:
    case []: 0n
    case x <> rest: 1n+count(A,rest)

# The empty inventory is complete because every actual fiber member is impossible.
# [proof->req~formalcd-realization-boundaries~1]
def zero_complete(+n: Nat, +l: Packet.args_Fiber(Tags.Object<Nat,Empty,Nat,Unit>,isolated_packet(),Vertex.Box{n})) -> Empty:
  isolated_empty(n,l)

def zero_count(+n: Nat) -> Nat:
  count(Packet.args_Fiber(Tags.Object<Nat,Empty,Nat,Unit>,isolated_packet(),Vertex.Box{n}),zero_links(n))

# Independently malformed index data; the encoded packet is unchanged.
def collapsed() -> Descriptor.Code<Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,packet()>:
  Descriptor.Code{{Canonical.candidate(Unit,Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.decode) : Vertex.Box<Unit> -> Maybe<&2,Formula.Code<Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit>>},
    {f => l => Some{Vertex.Box{False{}}} : @f: Vertex.Box<Unit> -> Packet.args_Fiber(Ambient(),packet(),f) -> Maybe<&2,Vertex.Box<Bool>>}}

def collapsed_result(+i: Bool) ->
    &j: Vertex.Box<Bool> -> Descriptor.IndexAt(Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,packet(),collapsed(),Vertex.Box{Unit{}},link(i),j):
  (Vertex.Box{False{}},{==})

def collapsed_read(-i: Bool,
    result: &j: Vertex.Box<Bool> -> Descriptor.IndexAt(Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,packet(),collapsed(),Vertex.Box{Unit{}},link(i),j)) -> Bool:
  match result:
    case (j,proof): Vertex.unbox(Bool,j)

def collapsed_observed(+i: Bool) -> Bool:
  collapsed_read(i,collapsed_result(i))

def key_position(h: Vertex.Box<Dependent.Head<Unit,Repeated.indices>>) -> Bool:
  Repeated.position(Vertex.unbox(Dependent.Head<Unit,Repeated.indices>,h))

# [proof->req~span-representation~1]
def original_keys_distinct(same: {Vertex.Box{Dependent.Head{Unit{},False{}}} == Vertex.Box{Dependent.Head{Unit{},True{}}} : Vertex.Box<Dependent.Head<Unit,Repeated.indices>>}) -> Empty:
  Logic.false_true(Equal.cong(Vertex.Box<Dependent.Head<Unit,Repeated.indices>>,Bool,key_position,Vertex.Box{Dependent.Head{Unit{},False{}}},Vertex.Box{Dependent.Head{Unit{},True{}}},same))

# [proof->req~formalcd-metamodel-disciplines~1]
def collapsed_not_injective(proof: Descriptor.Injective(Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,packet(),collapsed(),Vertex.Box{Unit{}})) -> Empty:
  original_keys_distinct(proof(link(False{}),link(True{}),Vertex.Box{False{}},Vertex.Box{False{}},{==},{==},{==}))

# [proof->req~formalcd-metamodel-disciplines~1]
def collapsed_rejected(valid: Descriptor.ValidAt<Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.arity,source_shape(),Context.code(Unit,Unit,Unit,Unit),packet(),collapsed(),Vertex.Box{Unit{}}>) -> Empty:
  original_keys_distinct(valid_injective_at(Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.arity,source_shape(),Context.code(Unit,Unit,Unit,Unit),packet(),collapsed(),Vertex.Box{Unit{}},link(False{}),link(True{}),Vertex.Box{False{}},Vertex.Box{False{}},{==},{==},{==},valid))

# A second admitted source keeps two actual parallel edge values, so an incorrect
# argument target remains well typed while violating the existing descriptor law.
def wrong_shape() -> Graph.Shape<Unit,Bool>:
  Graph.Shape{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

def wrong_decode(f: Unit) -> Formula.Code<Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool>:
  Formula.Formula{Unit{},Graph.Code{Fn.Code{x => Unit{}},Fn.Code{x => False{}}}}

def wrong_evaluate(f: Unit, i: Bool) -> Bool:
  False{}

def wrong_packet() -> Packet.Code<Tags.Object<Unit,Bool,Unit,Unit>>:
  SourcePacket.packet(Unit,Bool,Unit,Unit,Repeated.Vertices,Repeated.Edges,wrong_shape(),wrong_decode,wrong_evaluate)

def wrong_formula() -> Formula.Code<Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool>:
  Formula.Formula{Unit{},Graph.Code{Fn.Code{x => Unit{}},Fn.Code{x => True{}}}}

# The incorrect binding itself still preserves both endpoints.
# [proof->req~formalcd-formula-identity~1]
def wrong_formula_valid() -> Formula.Valid(Unit,Repeated.Vertices,Repeated.Edges,Repeated.arity,Unit,Bool,wrong_shape(),wrong_formula()):
  (u => (Unit{},{==}),e => (True{},({==},({==},{==}))))

def wrong_candidate(f: Vertex.Box<Unit>) -> Maybe<&2,Formula.Code<Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool>>:
  Some{wrong_formula()}

def wrong_descriptor() -> Descriptor.Code<Tags.Object<Unit,Bool,Unit,Unit>,Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool,wrong_packet()>:
  Descriptor.Code{wrong_candidate,f => l => Some{Fiber.index(Unit,Bool,Repeated.indices,wrong_evaluate,f,l)}}

def wrong_link(+i: Bool) -> Packet.args_Fiber(Tags.Object<Unit,Bool,Unit,Unit>,wrong_packet(),Vertex.Box{Unit{}}):
  Family.Fiber{Vertex.Box{Dependent.Head{Unit{},i}},{==}}

def wrong_live() -> &c: Formula.Code<Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool> ->
    (Descriptor.Selected(Tags.Object<Unit,Bool,Unit,Unit>,Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool,wrong_packet(),wrong_descriptor(),Vertex.Box{Unit{}},c) &
      Formula.Valid(Unit,Repeated.Vertices,Repeated.Edges,Repeated.arity,Unit,Bool,wrong_shape(),c)):
  (wrong_formula(),({==},wrong_formula_valid()))

def wrong_read(result: &c: Formula.Code<Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool> ->
    (Descriptor.Selected(Tags.Object<Unit,Bool,Unit,Unit>,Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool,wrong_packet(),wrong_descriptor(),Vertex.Box{Unit{}},c) &
      Formula.Valid(Unit,Repeated.Vertices,Repeated.Edges,Repeated.arity,Unit,Bool,wrong_shape(),c))) -> Bool:
  match result:
    case (Formula.Formula{p,Graph.Code{v,e}},(selected,valid)):
      match valid:
        case (vertices,edges): Fn.observe(Bool,Bool,e,False{},x => Graph.edge_value(Unit,Bool,Unit,Bool,Repeated.arity(p),wrong_shape(),Graph.Code{v,e},x,edges(x)))

def wrong_observed() -> Bool:
  wrong_read(wrong_live())

def wrong_tag(x: Tags.Object<Unit,Bool,Unit,Unit>) -> Bool:
  match x:
    case Tags.Vertex{v}: False{}
    case Tags.Arrow{e}: e
    case Tags.Formula{f}: False{}
    case Tags.Symbol{s}: False{}
    case Tags.TextValue{t}: False{}

def wrong_equality_rejected(value: Vertex.Box<{Tags.Arrow{False{}} == Tags.Arrow{True{}} : Tags.Object<Unit,Bool,Unit,Unit>}>) -> Empty:
  match value:
    case Vertex.Box{same}:
      Logic.false_true(Equal.cong(Tags.Object<Unit,Bool,Unit,Unit>,Bool,wrong_tag,Tags.Arrow{False{}},Tags.Arrow{True{}},same))

def wrong_value_rejected(-i: Vertex.Box<Bool>, value: Descriptor.ArgumentValue(Tags.Object<Unit,Bool,Unit,Unit>,Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool,wrong_packet(),wrong_descriptor(),Context.code(Unit,Bool,Unit,Unit),Vertex.Box{Unit{}},wrong_link(False{}),i)) -> Empty:
  wrong_equality_rejected(value)

def wrong_forward_rejected(result: &i: Vertex.Box<Bool> ->
    (Descriptor.IndexAt(Tags.Object<Unit,Bool,Unit,Unit>,Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool,wrong_packet(),wrong_descriptor(),Vertex.Box{Unit{}},wrong_link(False{}),i) &
      Descriptor.ArgumentValue(Tags.Object<Unit,Bool,Unit,Unit>,Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool,wrong_packet(),wrong_descriptor(),Context.code(Unit,Bool,Unit,Unit),Vertex.Box{Unit{}},wrong_link(False{}),i))) -> Empty:
  match result:
    case (i,(indexed,value)): wrong_value_rejected(i,value)

# [proof->req~formalcd-metamodel-disciplines~1]
def wrong_target_rejected(valid: Descriptor.ValidAt<Tags.Object<Unit,Bool,Unit,Unit>,Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool,Repeated.arity,wrong_shape(),Context.code(Unit,Bool,Unit,Unit),wrong_packet(),wrong_descriptor(),Vertex.Box{Unit{}}>) -> Empty:
  wrong_forward_rejected(valid_forward_at(Tags.Object<Unit,Bool,Unit,Unit>,Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool,Repeated.arity,wrong_shape(),Context.code(Unit,Bool,Unit,Unit),wrong_packet(),wrong_descriptor(),Vertex.Box{Unit{}},wrong_link(False{}),valid))

# [proof->req~formalcd-metamodel-disciplines~1]
def missing_candidate_rejected(valid: Descriptor.ValidAt<Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.arity,source_shape(),Context.code(Unit,Unit,Unit,Unit),packet(),Descriptor.missing(Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,packet()),Vertex.Box{Unit{}}>) -> Empty:
  Descriptor.missing_rejected(Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.arity,source_shape(),Context.code(Unit,Unit,Unit,Unit),packet(),Vertex.Box{Unit{}},valid)

def missing_index() -> Descriptor.Code<Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,packet()>:
  Descriptor.Code{Canonical.candidate(Unit,Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.decode),f => l => None{}}

def has_index(value: Maybe<&2,Vertex.Box<Bool>>) -> Bool:
  match value:
    case None{}: False{}
    case Some{i}: True{}

def missing_forward(result: &i: Vertex.Box<Bool> ->
    (Descriptor.IndexAt(Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,packet(),missing_index(),Vertex.Box{Unit{}},link(False{}),i) &
     Descriptor.ArgumentValue(Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,packet(),missing_index(),Context.code(Unit,Unit,Unit,Unit),Vertex.Box{Unit{}},link(False{}),i))) -> Empty:
  match result:
    case (i,(same,value)):
      Logic.false_true(Equal.cong(Maybe<&2,Vertex.Box<Bool>>,Bool,has_index,None{},Some{i},same))

# [proof->req~formalcd-metamodel-disciplines~1]
def missing_index_rejected(valid: Descriptor.ValidAt<Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.arity,source_shape(),Context.code(Unit,Unit,Unit,Unit),packet(),missing_index(),Vertex.Box{Unit{}}>) -> Empty:
  missing_forward(valid_forward_at(Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.arity,source_shape(),Context.code(Unit,Unit,Unit,Unit),packet(),missing_index(),Vertex.Box{Unit{}},link(False{}),valid))


def wrong_arguments() -> SourceArguments.Exact<Unit,Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool,wrong_decode,wrong_evaluate>:
  SourceArguments.Exact{f => i => (False{},{==}),f => i => {==}}

def wrong_source_inputs() -> Construct.Inputs<Unit,Bool,Unit,Unit,Repeated.Vertices,Repeated.Edges,Repeated.arity,wrong_shape(),wrong_decode,wrong_evaluate>:
  Construct.Inputs{(e => (Unit{},{==}),e => (Unit{},{==})),f => (wrong_decode(f),{==}),wrong_arguments(),f => (wrong_decode(f),{==}),
    f => (u => (Unit{},{==}),e => (False{},({==},({==},{==})))),wrong_arguments()}

# The graph challenged by wrong_target_rejected is itself fully admitted.
# [proof->req~formalcd-metamodel-realization~1]
def wrong_source_discipline() -> Law.Meaning<Tags.Object<Unit,Bool,Unit,Unit>,Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool,Repeated.arity,wrong_shape(),Context.code(Unit,Bool,Unit,Unit),wrong_packet(),Canonical.code(Unit,Bool,Unit,Unit,Repeated.Vertices,Repeated.Edges,wrong_shape(),wrong_decode,wrong_evaluate)>:
  Construct.discipline(Unit,Bool,Unit,Unit,Repeated.Vertices,Repeated.Edges,wrong_shape(),wrong_decode,wrong_evaluate,Repeated.arity,wrong_source_inputs())

# Generic arity acceptance does not supply the separate total-args declaration.
# [proof->req~formalcd-realization-boundaries~1]
def zero_not_total(proof: Unary.Total(Packet.Formulas(Tags.Object<Nat,Empty,Nat,Unit>,isolated_packet()),Packet.Maps(Tags.Object<Nat,Empty,Nat,Unit>,isolated_packet()),Packet.args_Head(Tags.Object<Nat,Empty,Nat,Unit>,isolated_packet()),Packet.args_span(Tags.Object<Nat,Empty,Nat,Unit>,isolated_packet()))) -> Empty:
  isolated_empty(0n,Unary.total_to_fibers_at(Packet.Formulas(Tags.Object<Nat,Empty,Nat,Unit>,isolated_packet()),Packet.Maps(Tags.Object<Nat,Empty,Nat,Unit>,isolated_packet()),Packet.args_Head(Tags.Object<Nat,Empty,Nat,Unit>,isolated_packet()),Packet.args_span(Tags.Object<Nat,Empty,Nat,Unit>,isolated_packet()),Vertex.Box{0n},proof(Vertex.Box{0n})))

# [proof->req~formalcd-formula-identity~1]
def isolated_selected(+n: Nat) -> Descriptor.Selected(Tags.Object<Nat,Empty,Nat,Unit>,Unit,Binding.Centers,Binding.NoEdges,Nat,Empty,isolated_packet(),isolated_descriptor(),Vertex.Box{n},Isolated.decode(n)):
  Canonical.selected(Nat,Empty,Nat,Unit,Binding.Centers,Binding.NoEdges,Binding.no_edges(),Isolated.decode,Isolated.absent,Vertex.Box{n},Isolated.decode(n),{==})
