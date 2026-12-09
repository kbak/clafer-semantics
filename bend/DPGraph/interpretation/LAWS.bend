import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../semantic/Fixture.bend as Logic
import ../restriction/Model.bend as Model
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../inclusion/Inclusion.bend as Literal
import ../ambient/Vertex.bend as Vertex
import ../ambient/Arrow.bend as Arrow
import ../ambient/Binding.bend as Ambient
import ../signature/Arity.bend as Arity
import ../signature/Index.bend as Index
import ../signature/Vocabulary.bend as Vocabulary
import ../coverage/Family.bend as Family
import ../coverage/Meaning.bend as Coverage
import ./Packet.bend as Packet
import ./Dispatch.bend as Dispatch
import ./Concrete.bend as Concrete
import ./Witness.bend as Witness
import ./Fixture.bend as Fixture

law dispatch_disjoint:
  for -U: Data
  for -n: Nat
  for -packet: Packet.FanIn<U,n>
  for proof: Dispatch.Meaning(U,Vocabulary.Disjoint{n},packet)
  Dispatch.disjoint(U,n,packet)

law dispatch_inverse:
  for -U: Data
  for -packet: Packet.Opposite<U>
  for proof: Dispatch.Meaning(U,Vocabulary.Inverse{},packet)
  Dispatch.inverse(U,packet)

law dispatch_commutation:
  for -U: Data
  for -packet: Packet.Triangle<U>
  for proof: Dispatch.Meaning(U,Vocabulary.Commutation{},packet)
  Dispatch.commutation(U,packet)

law dispatch_key:
  for -U: Data
  for -n: Nat
  for -packet: Packet.FanOut<U,n>
  for proof: Dispatch.Meaning(U,Vocabulary.KeyFamily{n},packet)
  Dispatch.key(U,n,packet)

law dispatch_cover:
  for -U: Data
  for -n: Nat
  for -packet: Packet.FanIn<U,n>
  for proof: Dispatch.Meaning(U,Vocabulary.Cover{n},packet)
  Dispatch.cover(U,n,packet)

law dispatch_set_valued:
  for -U: Data
  for -packet: Packet.Unary<U>
  for proof: Dispatch.Meaning(U,Vocabulary.SetValued{},packet)
  Dispatch.set_valued(U,packet)

law dispatch_total:
  for -U: Data
  for -packet: Packet.Unary<U>
  for proof: Dispatch.Meaning(U,Vocabulary.Total{},packet)
  Dispatch.total(U,packet)

law dispatch_single_valued:
  for -U: Data
  for -packet: Packet.Unary<U>
  for proof: Dispatch.Meaning(U,Vocabulary.SingleValued{},packet)
  Dispatch.single_valued(U,packet)

law dispatch_inclusion:
  for -U: Data
  for -packet: Packet.Unary<U>
  for proof: Dispatch.Meaning(U,Vocabulary.Inclusion{},packet)
  Dispatch.inclusion(U,packet)

law dispatch_target_multiplicity:
  for -U: Data
  for -range: Vocabulary.Range
  for -packet: Packet.Unary<U>
  for proof: Dispatch.Meaning(U,Vocabulary.TargetMultiplicity{range},packet)
  Dispatch.target_multiplicity(U,range,packet)

law dispatch_source_multiplicity:
  for -U: Data
  for -range: Vocabulary.Range
  for -packet: Packet.Unary<U>
  for proof: Dispatch.Meaning(U,Vocabulary.SourceMultiplicity{range},packet)
  Dispatch.source_multiplicity(U,range,packet)

law selected_repeated_rejected:
  for proof: Dispatch.Meaning(Unit,Vocabulary.Disjoint{2n},Fixture.repeated(Unit))
  Empty

law binding_disjoint:
  for -U: Data
  for +n: Nat
  for +packet: Packet.FanIn<U,n>
  {Dispatch.code(U,Vocabulary.Disjoint{n},packet) == Packet.fan_in_code(U,n,packet) : Graph.Code<Arity.vertices(Vocabulary.Disjoint{n}),Arity.edges(Vocabulary.Disjoint{n}),Vertex.Code<U>,Arrow.Code<U>>}

law binding_inverse:
  for -U: Data
  for +packet: Packet.Opposite<U>
  {Dispatch.code(U,Vocabulary.Inverse{},packet) == Packet.opposite_code(U,packet) : Graph.Code<Arity.vertices(Vocabulary.Inverse{}),Arity.edges(Vocabulary.Inverse{}),Vertex.Code<U>,Arrow.Code<U>>}

law binding_commutation:
  for -U: Data
  for +packet: Packet.Triangle<U>
  {Dispatch.code(U,Vocabulary.Commutation{},packet) == Packet.triangle_code(U,packet) : Graph.Code<Arity.vertices(Vocabulary.Commutation{}),Arity.edges(Vocabulary.Commutation{}),Vertex.Code<U>,Arrow.Code<U>>}

law binding_key:
  for -U: Data
  for +n: Nat
  for +packet: Packet.FanOut<U,n>
  {Dispatch.code(U,Vocabulary.KeyFamily{n},packet) == Packet.fan_out_code(U,n,packet) : Graph.Code<Arity.vertices(Vocabulary.KeyFamily{n}),Arity.edges(Vocabulary.KeyFamily{n}),Vertex.Code<U>,Arrow.Code<U>>}

law binding_cover:
  for -U: Data
  for +n: Nat
  for +packet: Packet.FanIn<U,n>
  {Dispatch.code(U,Vocabulary.Cover{n},packet) == Packet.fan_in_code(U,n,packet) : Graph.Code<Arity.vertices(Vocabulary.Cover{n}),Arity.edges(Vocabulary.Cover{n}),Vertex.Code<U>,Arrow.Code<U>>}

law binding_set_valued:
  for -U: Data
  for +packet: Packet.Unary<U>
  {Dispatch.code(U,Vocabulary.SetValued{},packet) == Packet.unary_code(U,packet) : Graph.Code<Arity.vertices(Vocabulary.SetValued{}),Arity.edges(Vocabulary.SetValued{}),Vertex.Code<U>,Arrow.Code<U>>}

law binding_total:
  for -U: Data
  for +packet: Packet.Unary<U>
  {Dispatch.code(U,Vocabulary.Total{},packet) == Packet.unary_code(U,packet) : Graph.Code<Arity.vertices(Vocabulary.Total{}),Arity.edges(Vocabulary.Total{}),Vertex.Code<U>,Arrow.Code<U>>}

law binding_single_valued:
  for -U: Data
  for +packet: Packet.Unary<U>
  {Dispatch.code(U,Vocabulary.SingleValued{},packet) == Packet.unary_code(U,packet) : Graph.Code<Arity.vertices(Vocabulary.SingleValued{}),Arity.edges(Vocabulary.SingleValued{}),Vertex.Code<U>,Arrow.Code<U>>}

law binding_inclusion:
  for -U: Data
  for +packet: Packet.Unary<U>
  {Dispatch.code(U,Vocabulary.Inclusion{},packet) == Packet.unary_code(U,packet) : Graph.Code<Arity.vertices(Vocabulary.Inclusion{}),Arity.edges(Vocabulary.Inclusion{}),Vertex.Code<U>,Arrow.Code<U>>}

law binding_target_multiplicity:
  for -U: Data
  for +range: Vocabulary.Range
  for +packet: Packet.Unary<U>
  {Dispatch.code(U,Vocabulary.TargetMultiplicity{range},packet) == Packet.unary_code(U,packet) : Graph.Code<Arity.vertices(Vocabulary.TargetMultiplicity{range}),Arity.edges(Vocabulary.TargetMultiplicity{range}),Vertex.Code<U>,Arrow.Code<U>>}

law binding_source_multiplicity:
  for -U: Data
  for +range: Vocabulary.Range
  for +packet: Packet.Unary<U>
  {Dispatch.code(U,Vocabulary.SourceMultiplicity{range},packet) == Packet.unary_code(U,packet) : Graph.Code<Arity.vertices(Vocabulary.SourceMultiplicity{range}),Arity.edges(Vocabulary.SourceMultiplicity{range}),Vertex.Code<U>,Arrow.Code<U>>}

law witness_introduce:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +p: S
  for +binding: Graph.Code<A(p),R(p),V,E>
  for primitive: P(p,binding)
  Witness.Evidence<S,A,R,V,E,P,p,binding>

law witness_transport:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for +p: S
  for +binding: Graph.Code<A(p),R(p),V,E>
  for +next: Graph.Code<A(p),R(p),V,E>
  for equal: Graph.Same(A(p),R(p),V,E,binding,next)
  for evidence: Witness.Evidence<S,A,R,V,E,P,p,binding>
  Witness.Evidence<S,A,R,V,E,P,p,next>

law witness_respects:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  Diagram.Extensional(S,A,R,V,E,Witness.meaning(S,A,R,V,E,P))

law witness_eliminate:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  for ext: Diagram.Extensional(S,A,R,V,E,P)
  for +p: S
  for +binding: Graph.Code<A(p),R(p),V,E>
  for evidence: Witness.Evidence<S,A,R,V,E,P,p,binding>
  P(p,binding)

law witness_interpretation:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +shape: Graph.Shape<V,E>
  for endpoints: Graph.ShapeValid(V,E,shape)
  for -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type
  Semantics.Interpretation<S,A,R,V,E>

law concrete_introduce:
  for -U: Data
  for +p: Vocabulary.Symbol
  for +packet: Dispatch.PacketFor(U,p)
  for admission: Ambient.Valid(U,Arity.vertices(p),Arity.edges(p),Arity.shape(p),Dispatch.code(U,p,packet))
  for proof: Dispatch.Meaning(U,p,packet)
  Concrete.Meaning(U,p,Dispatch.code(U,p,packet))

law concrete_respects:
  for -U: Data
  Diagram.Extensional(Vocabulary.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U))

law concrete_interpretation:
  for -U: Data
  Semantics.Interpretation<Vocabulary.Symbol,Arity.vertices,Arity.edges,Vertex.Code<U>,Arrow.Code<U>>

law identity_valid:
  for -U: Data
  Arrow.Valid(U,Fixture.identity_arrow(U))

law repeated_admission:
  for -U: Data
  Ambient.Valid(U,Fixture.V(),Fixture.I(),Arity.fan_in(2n),Fixture.repeated_code(U))

law repeated_cover:
  for -U: Data
  Dispatch.cover(U,2n,Fixture.repeated(U))

law repeated_rejected:
  for -U: Data
  for +u: U
  for proof: Dispatch.disjoint(U,2n,Fixture.repeated(U))
  Empty

law repeated_meaning:
  for -U: Data
  Concrete.Meaning(U,Vocabulary.Cover{2n},Fixture.repeated_code(U))

law collapse_valid:
  Graph.Valid(Fixture.V(),Fixture.I(),Fixture.V(),Fixture.I(),Arity.fan_in(2n),Arity.fan_in(2n),Fixture.collapse())

law collapse_not_identity:
  for same: Graph.Same(Fixture.V(),Fixture.I(),Fixture.V(),Fixture.I(),Fixture.collapse(),Graph.identity(Fixture.V(),Fixture.I()))
  Empty

law source_object:
  Diagram.Object<Vocabulary.Symbol,Arity.vertices,Arity.edges,Fixture.V(),Fixture.I()>

law target_object:
  Diagram.Object<Vocabulary.Symbol,Arity.vertices,Arity.edges,Fixture.V(),Fixture.I()>

law source_declaration:
  Diagram.Declared(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Arity.fan_in(2n),Fixture.Source,Vocabulary.Cover{2n},Graph.identity(Fixture.V(),Fixture.I()))

law collapse_hom:
  Diagram.Hom<Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Fixture.V(),Fixture.I(),Arity.fan_in(2n),Arity.fan_in(2n),Fixture.Source,Fixture.Target>

law target_model:
  for -U: Data
  Model.Model<Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Ambient.shape(U),Fixture.Target,Concrete.Meaning(U)>

law restricted_model:
  for -U: Data
  Model.Model<Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Ambient.shape(U),Fixture.Source,Concrete.Meaning(U)>

law target_admitted:
  for -U: Data
  Ambient.Binding<U,Fixture.V(),Fixture.I(),Arity.fan_in(2n)>

law restricted_admitted:
  for -U: Data
  Ambient.Binding<U,Fixture.V(),Fixture.I(),Arity.fan_in(2n)>

law restricted_satisfies:
  for -U: Data
  Concrete.Meaning(U,Vocabulary.Cover{2n},Graph.compose(Fixture.V(),Fixture.I(),Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Fixture.collapse(),Fixture.repeated_code(U)))

law parallel_valid:
  Arrow.Valid(Unit,Packet.unary_edge(Unit,Fixture.parallel(),Unit{}))

law parallel_not_set:
  for proof: Dispatch.set_valued(Unit,Fixture.parallel())
  Empty

law zero_admission:
  for -U: Data
  Ambient.Valid(U,Arity.Fan<Index.At(0n)>,Index.At(0n),Arity.fan_in(0n),Fixture.zero_code(U))

law zero_disjoint:
  for -U: Data
  Dispatch.disjoint(U,0n,Fixture.zero(U))

law zero_cover_rejected:
  for -U: Data
  for +u: U
  for proof: Dispatch.cover(U,0n,Fixture.zero(U))
  Empty

law zero_empty_cover:
  Dispatch.cover(Empty,0n,Fixture.zero(Empty))

law empty_meaning:
  Concrete.Meaning(Empty,Vocabulary.Cover{0n},Fixture.zero_code(Empty))

law moving_valid:
  Arrow.Valid(Bool,Packet.unary_edge(Bool,Fixture.moving(),Unit{}))

law moving_rejected:
  for proof: Dispatch.inclusion(Bool,Fixture.moving())
  Empty

law translate_forward:
  for -U: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +p: Vocabulary.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>
  for +f: Graph.Code<V,E,W,F>
  for +m: Graph.Code<W,F,Vertex.Code<U>,Arrow.Code<U>>
  for sat: Semantics.CodeSatisfies(Vocabulary.Symbol,Arity.vertices,Arity.edges,W,F,Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,W,F,b,f),m)
  Semantics.CodeSatisfies(Vocabulary.Symbol,Arity.vertices,Arity.edges,V,E,Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),p,b,Graph.compose(V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,f,m))

law translate_backward:
  for -U: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +p: Vocabulary.Symbol
  for +b: Graph.Code<Arity.vertices(p),Arity.edges(p),V,E>
  for +f: Graph.Code<V,E,W,F>
  for +m: Graph.Code<W,F,Vertex.Code<U>,Arrow.Code<U>>
  for sat: Semantics.CodeSatisfies(Vocabulary.Symbol,Arity.vertices,Arity.edges,V,E,Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),p,b,Graph.compose(V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,f,m))
  Semantics.CodeSatisfies(Vocabulary.Symbol,Arity.vertices,Arity.edges,W,F,Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),p,Graph.compose(Arity.vertices(p),Arity.edges(p),V,E,W,F,b,f),m)

law reduct_identity:
  for -U: Data
  Model.Same(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Ambient.shape(U),Fixture.Target,Concrete.Meaning(U),Model.reduct(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Arity.fan_in(2n),Ambient.shape(U),Fixture.Target,Fixture.Target,Concrete.Meaning(U),Diagram.identity(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Arity.fan_in(2n),Fixture.Target),Fixture.target_model(U)),Fixture.target_model(U))

law reduct_composition:
  for -U: Data
  Model.Same(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Ambient.shape(U),Fixture.Source,Concrete.Meaning(U),Model.reduct(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Arity.fan_in(2n),Ambient.shape(U),Fixture.Source,Fixture.Target,Concrete.Meaning(U),Diagram.compose(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Fixture.V(),Fixture.I(),Fixture.V(),Fixture.I(),Arity.fan_in(2n),Arity.fan_in(2n),Arity.fan_in(2n),Fixture.Source,Fixture.Target,Fixture.Target,Fixture.collapse_hom(),Diagram.identity(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Arity.fan_in(2n),Fixture.Target)),Fixture.target_model(U)),Model.reduct(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Arity.fan_in(2n),Ambient.shape(U),Fixture.Source,Fixture.Target,Concrete.Meaning(U),Fixture.collapse_hom(),Model.reduct(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Arity.fan_in(2n),Ambient.shape(U),Fixture.Target,Fixture.Target,Concrete.Meaning(U),Diagram.identity(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Arity.fan_in(2n),Fixture.Target),Fixture.target_model(U))))

law admitted_model_actions:
  for -U: Data
  Graph.Same(Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Fixture.admitted_code(U,Fixture.restricted_admitted(U)),Model.underlying(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Arity.fan_in(2n),Ambient.shape(U),Fixture.Source,Concrete.Meaning(U),Fixture.restricted_model(U)))

law chosen_index:
  for -U: Data
  for +u: U
  {Fixture.chosen_index(U,u) == 0n : Nat}

law chosen_value:
  for -U: Data
  for +u: U
  {Fixture.chosen_value(U,u) == u : U}

law restricted_center:
  for -U: Data
  {Fixture.restricted_center(U) == Vertex.whole(U) : Vertex.Code<U>}

law restricted_value:
  for +n: Nat
  {Fixture.restricted_value(n) == n : Nat}

law collapsed_index:
  for +i: Fixture.I()
  {Fixture.collapsed_index(i) == 0n : Nat}

law zero_center:
  for -U: Data
  {Fixture.zero_center(U) == Vertex.whole(U) : Vertex.Code<U>}

law zero_value:
  for +b: Bool
  {Fixture.zero_value(b) == b : Bool}

law observations:
  {Fixture.main() == [0n,5n,0n,0n,1n,5n] : List<&2,Nat>}
