import Base
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/family/Occurrence.bend as Occurrence
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key
import ../binding/Admission.bend as Admission
import ../binding/Fixture.bend as Binding
import ../disciplines/ArityContext.bend as Context2
import ../disciplines/ArityPacket.bend as Packet2
import ../disciplines/Descriptor.bend as Old
import ../disciplines/DescriptorFold.bend as Fold
import ../disciplines/DescriptorIndex.bend as Index
import ../disciplines/Envelope.bend as Envelope
import ../disciplines/FiberArity.bend as Law
import ../disciplines/FiberArityMeaning.bend as FiberMeaning
import ../disciplines/FiberContext.bend as FiberContext
import ../disciplines/FiberDescriptor.bend as FiberDescription
import ../disciplines/NameContext.bend as Names
import ../encoding/Arguments.bend as Arguments
import ../encoding/Construct.bend as Construct2
import ../encoding/Functions.bend as Functions
import ../encoding/Live.bend as Live
import ../encoding/Spans.bend as Spans
import ../metamodel/Shape.bend as Shape
import ../realization/Arguments.bend as Original
import ../realization/Fixture.bend as Isolated
import ../realization/Repeated.bend as Repeated
import ../reification/Basic.bend as Basic
import ../reification/Extents.bend as Extents
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Construct.bend as Construct
import ./Context.bend as Context
import ./Descriptor.bend as Descriptor
import ./Fiber.bend as Fiber
import ./Fixture.bend as Fixture
import ./Formula.bend as FormulaProof
import ./IndexLaw.bend as IndexLaw
import ./Packet.bend as Packet
import ./Structural.bend as Structural
import ./Targets.bend as Targets

law context_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  (Context2.Valid(Tags.Object<V,E,F,S>,S,V,E,Context.code(V,E,F,S)))

law packet_vertex_exact:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +n: Shape.ArityNode
  ({Packet2.vertex(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),n) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.arity_vertex(n)) : Vertex.Code<Tags.Object<V,E,F,S>>})

law packet_edge_exact:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +e: Shape.ArityEdge
  ({Packet2.edge(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),e) == Construct2.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.arity_edge(e)) : Arrow.Code<Tags.Object<V,E,F,S>>})

law packet_full_map_same:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  (Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet2.binding(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)), Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),Construct2.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))))

law occurrence_coherent:
  for -A: Data
  for -B: Data
  for -I: @a: A -> Data
  for +code: Dependent.Code<A,B,I>
  for +a: A
  for +f: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>
  for +g: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>
  for same: Family.SameIndex(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,f,g)
  (Occurrence.Same(A,I,a,Occurrence.index(A,B,I,code,a,f),Occurrence.index(A,B,I,code,a,g)))

law occurrence_injective:
  for -A: Data
  for -B: Data
  for -I: @a: A -> Data
  for +code: Dependent.Code<A,B,I>
  for +a: A
  for +f: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>
  for +g: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>
  for same: Occurrence.Same(A,I,a,Occurrence.index(A,B,I,code,a,f),Occurrence.index(A,B,I,code,a,g))
  (Family.SameIndex(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a,f,g))

law occurrence_backward_index:
  for -A: Data
  for -B: Data
  for -I: @a: A -> Data
  for +code: Dependent.Code<A,B,I>
  for +a: A
  for +i: I(a)
  ({Occurrence.index(A,B,I,code,a,Occurrence.backward(A,B,I,code,a,i)) == i : I(a)})

law occurrence_roundtrip:
  for -A: Data
  for -B: Data
  for -I: @a: A -> Data
  for +code: Dependent.Code<A,B,I>
  for +a: A
  for +fiber: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a>
  (Family.SameIndex(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,code),a, Occurrence.backward(A,B,I,code,a,Occurrence.index(A,B,I,code,a,fiber)),fiber))

law occurrence_target_action:
  for -A: Data
  for -B: Data
  for -I: @a: A -> Data
  for -eval: @a: A -> I(a) -> B
  for +a: A
  for +fiber: Family.Fiber<A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,Dependent.Code{eval}),a>
  ({eval(a,Occurrence.index(A,B,I,Dependent.Code{eval},a,fiber)) == Dependent.apply(A,B,I,eval,Family.index(A,B,Dependent.Head<A,I>,Dependent.sum(A,B,I,Dependent.Code{eval}),a,fiber)) : B})

law fiber_span_exact:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  ({Fiber.span(F,E,I,eval) == Arrow.wrap_span(Vertex.Box<F>,Vertex.Box<E>,Dependent.Head<F,I>,Arguments.span(F,E,I,eval)) : Raw.Code<Vertex.Box<F>,Vertex.Box<E>,Vertex.Box<Dependent.Head<F,I>>>})

law fiber_unpack_pack:
  for -F: Data
  for -I: @f: F -> Data
  for +h: Dependent.Head<F,I>
  ({Fiber.unpack(F,I,Fiber.pack(F,I,h)) == h : Dependent.Head<F,I>})

law fiber_pack_unpack:
  for -F: Data
  for -I: @f: F -> Data
  for +h: Fiber.Output(F,I)
  ({Fiber.pack(F,I,Fiber.unpack(F,I,h)) == h : Fiber.Output(F,I)})

law fiber_unpack_pack_box:
  for -F: Data
  for -I: @f: F -> Data
  for +h: Vertex.Box<Dependent.Head<F,I>>
  ({Fiber.unpack_box(F,I,Fiber.pack_box(F,I,h)) == h : Vertex.Box<Dependent.Head<F,I>>})

law fiber_pack_unpack_box:
  for -F: Data
  for -I: @f: F -> Data
  for +h: Fiber.Output(F,I)
  ({Fiber.pack_box(F,I,Fiber.unpack_box(F,I,h)) == h : Fiber.Output(F,I)})

law fiber_occurrence:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: Vertex.Box<F>
  for +fiber: Fiber.Fiber(F,E,I,eval,f)
  ({Fiber.head(F,E,I,eval,f,fiber) == Fiber.unpack_box(F,I,Fiber.key(F,E,I,eval,f,fiber)) : Vertex.Box<Dependent.Head<F,I>>})

law fiber_coherent:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: Vertex.Box<F>
  for +l: Fiber.Fiber(F,E,I,eval,f)
  for +m: Fiber.Fiber(F,E,I,eval,f)
  for same: {Fiber.head(F,E,I,eval,f,l) == Fiber.head(F,E,I,eval,f,m) : Vertex.Box<Dependent.Head<F,I>>}
  ({Fiber.key(F,E,I,eval,f,l) == Fiber.key(F,E,I,eval,f,m) : Fiber.Output(F,I)})

law fiber_injective:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: Vertex.Box<F>
  for +l: Fiber.Fiber(F,E,I,eval,f)
  for +m: Fiber.Fiber(F,E,I,eval,f)
  for same: {Fiber.key(F,E,I,eval,f,l) == Fiber.key(F,E,I,eval,f,m) : Fiber.Output(F,I)}
  ({Fiber.head(F,E,I,eval,f,l) == Fiber.head(F,E,I,eval,f,m) : Vertex.Box<Dependent.Head<F,I>>})

law fiber_backward_index:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: Vertex.Box<F>
  for +i: Fiber.Indices(F,I,f)
  ({Fiber.index(F,E,I,eval,f,Fiber.backward(F,E,I,eval,f,i)) == i : Fiber.Indices(F,I,f)})

law fiber_roundtrip:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: Vertex.Box<F>
  for +fiber: Fiber.Fiber(F,E,I,eval,f)
  ({Fiber.head(F,E,I,eval,f,Fiber.backward(F,E,I,eval,f,Fiber.index(F,E,I,eval,f,fiber))) == Fiber.head(F,E,I,eval,f,fiber) : Vertex.Box<Dependent.Head<F,I>>})

law fiber_target_action:
  for -F: Data
  for -E: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for +f: Vertex.Box<F>
  for +fiber: Fiber.Fiber(F,E,I,eval,f)
  ({eval(Vertex.unbox(F,f),Vertex.unbox(I(Vertex.unbox(F,f)),Fiber.index(F,E,I,eval,f,fiber))) == Dependent.apply(F,E,I,eval,Vertex.unbox(Dependent.Head<F,I>,Fiber.head(F,E,I,eval,f,fiber))) : E})

law structural_classes:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  (Vertex.SameExtent(Tags.Object<V,E,F,S>,Packet2.vertex(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Shape.AClass{}),Context2.vertex_extent(Tags.Object<V,E,F,S>,S,V,E,Context.code(V,E,F,S))))

law structural_maps:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  (Vertex.SameExtent(Tags.Object<V,E,F,S>,Packet2.vertex(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Shape.AMap{}),Context2.arrow_extent(Tags.Object<V,E,F,S>,S,V,E,Context.code(V,E,F,S))))

law structural_symbols:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  (Vertex.SameExtent(Tags.Object<V,E,F,S>,Packet2.vertex(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Shape.ASignature{}),Context2.symbol_extent(Tags.Object<V,E,F,S>,S,V,E,Context.code(V,E,F,S))))

law structural_sources:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  (Law.Sources(Tags.Object<V,E,F,S>,S,V,E,shape,Context.code(V,E,F,S),Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)))

law structural_targets:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  (Law.Targets(Tags.Object<V,E,F,S>,S,V,E,shape,Context.code(V,E,F,S),Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)))

law structural_admitted:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for endpoints: Graph.ShapeValid(V,E,shape)
  for formulas: Fn.Realizes(F,Formula.Code<S,A,R,V,E>,Fn.Code{decode})
  for arguments: Original.Exact<F,S,A,R,V,E,decode,evaluate>
  (Packet2.Admitted(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)))

law descriptor_selected:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -f: Vertex.Box<F>
  for -c: Formula.Code<S,A,R,V,E>
  for same: {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>}
  (FiberDescription.Selected(Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),f,c))

law descriptor_backward:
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
  (FiberDescription.Backward(Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),f))

law descriptor_injective:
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
  (FiberDescription.Injective(Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),f))

law descriptor_coherent:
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
  (FiberDescription.Coherent(Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),f))

law formulaproof_forward:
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
  for +c: Formula.Code<S,A,R,V,E>
  for +same: {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>}
  for exact: Original.Exact<F,S,A,R,V,E,decode,evaluate>
  (FiberDescription.Forward(Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),Context.code(V,E,F,S),f))

law formulaproof_predicate:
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
  for +c: Formula.Code<S,A,R,V,E>
  for +same: {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>}
  for +l: Packet2.pred_Fiber(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),f)
  (Old.PredValue(Tags.Object<V,E,F,S>,S,A,R,V,E,Context.code(V,E,F,S),Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),f,c,l))

law formulaproof_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> Graph.Shape<A(s),R(s)>
  for +f: Vertex.Box<F>
  for +c: Formula.Code<S,A,R,V,E>
  for +same: {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>}
  for valid: Formula.Valid(S,A,R,arity,V,E,shape,decode(Vertex.unbox(F,f)))
  for exact: Original.Exact<F,S,A,R,V,E,decode,evaluate>
  (FiberDescription.ValidAt<Tags.Object<V,E,F,S>,S,A,R,V,E,arity,shape,Context.code(V,E,F,S),Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),f>)

law formulaproof_observed:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> Graph.Shape<A(s),R(s)>
  for +f: Vertex.Box<F>
  for live: &c: Formula.Code<S,A,R,V,E> -> {c == decode(Vertex.unbox(F,f)) : Formula.Code<S,A,R,V,E>}
  for admitted: Formula.Valid(S,A,R,arity,V,E,shape,decode(Vertex.unbox(F,f)))
  for exact: Original.Exact<F,S,A,R,V,E,decode,evaluate>
  (FiberDescription.ValidAt<Tags.Object<V,E,F,S>,S,A,R,V,E,arity,shape,Context.code(V,E,F,S),Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate),f>)

law construct_discipline:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> Graph.Shape<A(s),R(s)>
  for inputs: Construct.Inputs<V,E,F,S,A,R,arity,shape,decode,evaluate>
  (Law.Meaning<Tags.Object<V,E,F,S>,S,A,R,V,E,arity,shape,Context.code(V,E,F,S),Packet.packet(V,E,F,S,A,R,shape,decode,evaluate),Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate)>)

law construct_selected_meaning:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> Graph.Shape<A(s),R(s)>
  for -Id: Data
  for +names: Names.Code<Tags.Object<V,E,F,S>,Id>
  for -describe: @p: Packet2.Code<Tags.Object<V,E,F,S>> -> FiberDescription.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  for +selected: {Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate) == describe(Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)) : FiberDescription.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)>}
  for inputs: Construct.Inputs<V,E,F,S,A,R,arity,shape,decode,evaluate>
  (FiberMeaning.Meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,FiberContext.Code{names,Context.code(V,E,F,S),describe},Packet2.binding(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate))))

law construct_full_meaning:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> Graph.Shape<A(s),R(s)>
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +names: Names.Code<Tags.Object<V,E,F,S>,Id>
  for -describe: @p: Packet2.Code<Tags.Object<V,E,F,S>> -> FiberDescription.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  for +selected: {Descriptor.code(V,E,F,S,A,R,shape,decode,evaluate) == describe(Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)) : FiberDescription.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,Packet.packet(V,E,F,S,A,R,shape,decode,evaluate)>}
  for inputs: Construct.Inputs<V,E,F,S,A,R,arity,shape,decode,evaluate>
  (FiberMeaning.Meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,FiberContext.Code{names,Context.code(V,E,F,S),describe},Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),Construct2.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))))

law fiberdescription_represented:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +context: Context2.Code<U,S,V,E>
  for +p: Packet2.Code<U>
  for +d: FiberDescription.Code<U,S,A,R,V,E,p>
  for -f: Packet2.Formulas(U,p)
  for valid: FiberDescription.ValidAt<U,S,A,R,V,E,arity,target,context,p,d,f>
  (&c: Formula.Code<S,A,R,V,E> -> (FiberDescription.Selected(U,S,A,R,V,E,p,d,f,c) & Admission.Represents<S,A,R,arity,V,E,target,c>))

law fiberdescription_missing_rejected:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +context: Context2.Code<U,S,V,E>
  for +p: Packet2.Code<U>
  for -f: Packet2.Formulas(U,p)
  for valid: FiberDescription.ValidAt<U,S,A,R,V,E,arity,target,context,p,FiberDescription.missing(U,S,A,R,V,E,p),f>
  (Empty)

law fibercontext_unique:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +c: FiberContext.Code<U,Id,S,A,R,V,E>
  for -p: Packet2.Code<U>
  for -d: FiberDescription.Code<U,S,A,R,V,E,p>
  for -e: FiberDescription.Code<U,S,A,R,V,E,p>
  for first: FiberContext.Selected(U,Id,S,A,R,V,E,c,p,d)
  for second: FiberContext.Selected(U,Id,S,A,R,V,E,c,p,e)
  ({d == e : FiberDescription.Code<U,S,A,R,V,E,p>})

law fibercontext_transport:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +c: FiberContext.Code<U,Id,S,A,R,V,E>
  for -p: Packet2.Code<U>
  for -q: Packet2.Code<U>
  for +path: {p == q : Packet2.Code<U>}
  for +d: FiberDescription.Code<U,S,A,R,V,E,p>
  for selected: FiberContext.Selected(U,Id,S,A,R,V,E,c,p,d)
  (FiberContext.Selected(U,Id,S,A,R,V,E,c,q,FiberContext.cast(U,S,A,R,V,E,p,q,path,d)))

law fibermeaning_introduce:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +c: FiberContext.Code<U,Id,S,A,R,V,E>
  for +packet: Packet2.Code<U>
  for +descriptor: FiberDescription.Code<U,S,A,R,V,E,packet>
  for +selected: FiberContext.Selected(U,Id,S,A,R,V,E,c,packet,descriptor)
  for context: Context2.Valid(U,S,V,E,FiberContext.arities(U,Id,S,A,R,V,E,c))
  for proof: Law.Meaning<U,S,A,R,V,E,arity,target,FiberContext.arities(U,Id,S,A,R,V,E,c),packet,descriptor>
  (FiberMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,c,Packet2.binding(U,packet)))

law fibermeaning_transport:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +c: FiberContext.Code<U,Id,S,A,R,V,E>
  for +binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>
  for +next: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>
  for same: Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,binding,next)
  for proof: FiberMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,c,binding)
  (FiberMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,c,next))

law fibermeaning_selected_witness:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +c: FiberContext.Code<U,Id,S,A,R,V,E>
  for +binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>
  for evidence: FiberMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,c,binding)
  (FiberMeaning.SelectedWitness<U,Id,S,A,R,V,E,arity,target,c,binding>)

law fixture_discipline:
  (Law.Meaning<Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.arity,Fixture.source_shape(),Context.code(Unit,Unit,Unit,Unit),Fixture.packet(),Fixture.descriptor()>)

law fixture_formula:
  for +f: Vertex.Box<Unit>
  (FiberDescription.ValidAt<Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.arity,Fixture.source_shape(),Context.code(Unit,Unit,Unit,Unit),Fixture.packet(),Fixture.descriptor(),f>)

law fixture_recovered_exact:
  for +i: Bool
  ({Fixture.recovered(i) == i : Bool})

law fixture_repeated_targets:
  ({Fixture.target(False{}) == Fixture.target(True{}) : Vertex.Box<Unit>})

law fixture_isolated_discipline:
  (Law.Meaning<Tags.Object<Nat,Empty,Nat,Unit>,Unit,Binding.Centers,Binding.NoEdges,Nat,Empty,Binding.center_arity,Binding.no_edges(),Context.code(Nat,Empty,Nat,Unit),Fixture.isolated_packet(),Fixture.isolated_descriptor()>)

law fixture_isolated_exact:
  for +n: Nat
  ({Fixture.isolated(n) == n : Nat})

law fixture_isolated_empty:
  for +n: Nat
  for +l: Packet2.args_Fiber(Tags.Object<Nat,Empty,Nat,Unit>,Fixture.isolated_packet(),Vertex.Box{n})
  (Empty)

law fixture_zero_complete:
  for +n: Nat
  for +l: Packet2.args_Fiber(Tags.Object<Nat,Empty,Nat,Unit>,Fixture.isolated_packet(),Vertex.Box{n})
  (Empty)

law fixture_original_keys_distinct:
  for same: {Vertex.Box{Dependent.Head{Unit{},False{}}} == Vertex.Box{Dependent.Head{Unit{},True{}}} : Vertex.Box<Dependent.Head<Unit,Repeated.indices>>}
  (Empty)

law fixture_collapsed_not_injective:
  for proof: FiberDescription.Injective(Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Fixture.packet(),Fixture.collapsed(),Vertex.Box{Unit{}})
  (Empty)

law fixture_wrong_target_rejected:
  for valid: FiberDescription.ValidAt<Tags.Object<Unit,Bool,Unit,Unit>,Unit,Repeated.Vertices,Repeated.Edges,Unit,Bool,Repeated.arity,Fixture.wrong_shape(),Context.code(Unit,Bool,Unit,Unit),Fixture.wrong_packet(),Fixture.wrong_descriptor(),Vertex.Box{Unit{}}>
  (Empty)

law fixture_missing_candidate_rejected:
  for valid: FiberDescription.ValidAt<Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.arity,Fixture.source_shape(),Context.code(Unit,Unit,Unit,Unit),Fixture.packet(),FiberDescription.missing(Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Fixture.packet()),Vertex.Box{Unit{}}>
  (Empty)

law fixture_missing_index_rejected:
  for valid: FiberDescription.ValidAt<Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Repeated.arity,Fixture.source_shape(),Context.code(Unit,Unit,Unit,Unit),Fixture.packet(),Fixture.missing_index(),Vertex.Box{Unit{}}>
  (Empty)

law indexlaw_candidate_injective:
  for +f: Vertex.Box<Unit>
  (FiberDescription.Injective(Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Fixture.packet(),Candidate.code(),f))

law indexlaw_candidate_coherent:
  for +f: Vertex.Box<Unit>
  (FiberDescription.Coherent(Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Fixture.packet(),Candidate.code(),f))

law indexlaw_candidate_action:
  for +i: Bool
  (FiberDescription.IndexAt(Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Fixture.packet(),Candidate.code(),Vertex.Box{Unit{}},Fixture.link(i),Vertex.Box{i}))

law observations:
  ({Comparison.main() == [0n,1n,0n,0n,0n,1n,0n,0n,0n,1n] : List<&2,Nat>})
