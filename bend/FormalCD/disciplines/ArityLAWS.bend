import Base
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as AmbientBinding
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as PrimitivePacket
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key
import ../binding/Admission.bend as Admission
import ../metamodel/Shape.bend as Shape
import ../vocabulary/Formula.bend as Formula
import ./Arity.bend as Arity
import ./ArityCandidate.bend as ArityCandidate
import ./ArityContext.bend as Context
import ./ArityEndpoint.bend as ArityEndpoint
import ./ArityFixture.bend as ArityFixture
import ./ArityNegative.bend as ArityNegative
import ./ArityPacket.bend as Packet
import ./Descriptor.bend as Descriptor
import ./DescriptorFold.bend as Fold
import ./DescriptorIndex.bend as Index

law candidate_indexed:
  (Arity.Meaning<String,Unit,ArityFixture.vertices,ArityFixture.edges(Bool),Unit,Unit,ArityFixture.arity(Bool),ArityFixture.graph(Unit),ArityFixture.context(),ArityFixture.packet(Bool),ArityCandidate.descriptor()>)

law aritypacket_binding_valid:
  for -U: Data
  for +p: Packet.Code<U>
  (Graph.Valid(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_shape(),AmbientBinding.shape(U),Packet.binding(U,p)))

law aritypacket_admitted_binding:
  for -U: Data
  for +p: Packet.Code<U>
  for admitted: Packet.Admitted(U,p)
  (AmbientBinding.Valid(U,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),Packet.binding(U,p)))

law aritycontext_extent_valid:
  for -U: Data
  for -S: Data
  for -V: Data
  for -E: Data
  for +c: Context.Code<U,S,V,E>
  for valid: Context.Valid(U,S,V,E,c)
  (Vertex.Valid(U,Context.symbol_extent(U,S,V,E,c)) & (Vertex.Valid(U,Context.vertex_extent(U,S,V,E,c)) & Vertex.Valid(U,Context.arrow_extent(U,S,V,E,c))))

law descriptorindex_coherent:
  for -X: Data
  for -I: Data
  for -Y: Data
  for +key: Fn.Code<X,I>
  for +index: Fn.Code<I,Maybe<&2,Y>>
  for -x: X
  for -x2: X
  for -y: Y
  for -y2: Y
  for same: Key.Same(X,I,key,x,x2)
  for first: Index.At(X,I,Y,key,index,x,y)
  for second: Index.At(X,I,Y,key,index,x2,y2)
  ({y == y2 : Y})

law descriptor_represented:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +context: Context.Code<U,S,V,E>
  for +p: Packet.Code<U>
  for +d: Descriptor.Code<U,S,A,R,V,E,p>
  for -f: Packet.Formulas(U,p)
  for valid: Descriptor.ValidAt<U,S,A,R,V,E,arity,target,context,p,d,f>
  (&c: Formula.Code<S,A,R,V,E> -> (Descriptor.Selected(U,S,A,R,V,E,p,d,f,c) & Admission.Represents<S,A,R,arity,V,E,target,c>))

law descriptor_index_coherent:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +p: Packet.Code<U>
  for +d: Descriptor.Code<U,S,A,R,V,E,p>
  for -f: Packet.Formulas(U,p)
  for +c: Formula.Code<S,A,R,V,E>
  for -l: Packet.args_Fiber(U,p,f)
  for -m: Packet.args_Fiber(U,p,f)
  for -e: R(Formula.symbol(S,A,R,V,E,c))
  for -e2: R(Formula.symbol(S,A,R,V,E,c))
  for same: Key.Same(Packet.args_Head(U,p),Packet.args_Identity(U,p),Packet.args_key(U,p),Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,l),Family.index(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p),f,m))
  for first: Descriptor.IndexAt(U,S,A,R,V,E,p,d,f,c,l,e)
  for second: Descriptor.IndexAt(U,S,A,R,V,E,p,d,f,c,m,e2)
  ({e == e2 : R(Formula.symbol(S,A,R,V,E,c))})

law descriptor_missing_rejected:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +context: Context.Code<U,S,V,E>
  for +p: Packet.Code<U>
  for -f: Packet.Formulas(U,p)
  for valid: Descriptor.ValidAt<U,S,A,R,V,E,arity,target,context,p,Descriptor.missing(U,S,A,R,V,E,p),f>
  (Empty)

law descriptor_zero_arrow_not_total:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +context: Context.Code<U,S,V,E>
  for +p: Packet.Code<U>
  for +d: Descriptor.Code<U,S,A,R,V,E,p>
  for +f: Packet.Formulas(U,p)
  for +c: Formula.Code<S,A,R,V,E>
  for empty: @+e: R(Formula.symbol(S,A,R,V,E,c)) -> Empty
  for forward: Descriptor.Forward(U,S,A,R,V,E,context,p,d,f,c)
  for total: Unary.Total(Packet.Formulas(U,p),Packet.Maps(U,p),Packet.args_Head(U,p),Packet.args_span(U,p))
  (Empty)

law arity_admitted:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +context: Context.Code<U,S,V,E>
  for +p: Packet.Code<U>
  for +d: Descriptor.Code<U,S,A,R,V,E,p>
  for meaning: Arity.Meaning<U,S,A,R,V,E,arity,target,context,p,d>
  (AmbientBinding.Valid(U,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),Packet.binding(U,p)))

law arity_formula:
  for -U: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +context: Context.Code<U,S,V,E>
  for +p: Packet.Code<U>
  for +d: Descriptor.Code<U,S,A,R,V,E,p>
  for +f: Packet.Formulas(U,p)
  for meaning: Arity.Meaning<U,S,A,R,V,E,arity,target,context,p,d>
  (Descriptor.ValidAt<U,S,A,R,V,E,arity,target,context,p,d,f>)

law arityfixture_candidate_valid:
  for -R: Data
  (Formula.Valid(Unit,ArityFixture.vertices,ArityFixture.edges(R),ArityFixture.arity(R),Unit,Unit,ArityFixture.graph(Unit),ArityFixture.candidate(R)))

law arityfixture_context_valid:
  (Context.Valid(String,Unit,Unit,Unit,ArityFixture.context()))

law arityfixture_admitted:
  for -R: Data
  (Packet.Admitted(String,ArityFixture.packet(R)))

law arityfixture_forward:
  for -R: Data
  for -f: Packet.Formulas(String,ArityFixture.packet(R))
  for +l: Packet.args_Fiber(String,ArityFixture.packet(R),f)
  (&e: R -> (Descriptor.IndexAt(String,Unit,ArityFixture.vertices,ArityFixture.edges(R),Unit,Unit,ArityFixture.packet(R),ArityFixture.descriptor(R),f,ArityFixture.candidate(R),l,e) & Descriptor.ArgumentValue(String,Unit,ArityFixture.vertices,ArityFixture.edges(R),Unit,Unit,ArityFixture.context(),ArityFixture.packet(R),f,ArityFixture.candidate(R),l,e)))

law arityfixture_backward:
  for -R: Data
  for +f: Packet.Formulas(String,ArityFixture.packet(R))
  for +r: R
  (&l: Packet.args_Fiber(String,ArityFixture.packet(R),f) -> Descriptor.IndexAt(String,Unit,ArityFixture.vertices,ArityFixture.edges(R),Unit,Unit,ArityFixture.packet(R),ArityFixture.descriptor(R),f,ArityFixture.candidate(R),l,r))

law arityfixture_injective:
  for -R: Data
  for -f: Packet.Formulas(String,ArityFixture.packet(R))
  for +l: Packet.args_Fiber(String,ArityFixture.packet(R),f)
  for +m: Packet.args_Fiber(String,ArityFixture.packet(R),f)
  for -e: R
  for first: Descriptor.IndexAt(String,Unit,ArityFixture.vertices,ArityFixture.edges(R),Unit,Unit,ArityFixture.packet(R),ArityFixture.descriptor(R),f,ArityFixture.candidate(R),l,e)
  for second: Descriptor.IndexAt(String,Unit,ArityFixture.vertices,ArityFixture.edges(R),Unit,Unit,ArityFixture.packet(R),ArityFixture.descriptor(R),f,ArityFixture.candidate(R),m,e)
  (Key.Same(Packet.args_Head(String,ArityFixture.packet(R)),Packet.args_Identity(String,ArityFixture.packet(R)),Packet.args_key(String,ArityFixture.packet(R)), Family.index(Packet.Formulas(String,ArityFixture.packet(R)),Packet.Maps(String,ArityFixture.packet(R)),Packet.args_Head(String,ArityFixture.packet(R)),Packet.args_span(String,ArityFixture.packet(R)),f,l), Family.index(Packet.Formulas(String,ArityFixture.packet(R)),Packet.Maps(String,ArityFixture.packet(R)),Packet.args_Head(String,ArityFixture.packet(R)),Packet.args_span(String,ArityFixture.packet(R)),f,m)))

law arityfixture_at:
  for -R: Data
  for +f: Packet.Formulas(String,ArityFixture.packet(R))
  (Descriptor.ValidAt<String,Unit,ArityFixture.vertices,ArityFixture.edges(R),Unit,Unit,ArityFixture.arity(R),ArityFixture.graph(Unit),ArityFixture.context(),ArityFixture.packet(R),ArityFixture.descriptor(R),f>)

law arityfixture_meaning:
  for -R: Data
  (Arity.Meaning<String,Unit,ArityFixture.vertices,ArityFixture.edges(R),Unit,Unit,ArityFixture.arity(R),ArityFixture.graph(Unit),ArityFixture.context(),ArityFixture.packet(R),ArityFixture.descriptor(R)>)

law arityfixture_total:
  for -R: Data
  for +chosen: R
  (Unary.Total(Packet.Formulas(String,ArityFixture.packet(R)),Packet.Maps(String,ArityFixture.packet(R)),Packet.args_Head(String,ArityFixture.packet(R)),Packet.args_span(String,ArityFixture.packet(R))))

law arityfixture_zero_not_total:
  for total: Unary.Total(Packet.Formulas(String,ArityFixture.packet(Empty)),Packet.Maps(String,ArityFixture.packet(Empty)),Packet.args_Head(String,ArityFixture.packet(Empty)),Packet.args_span(String,ArityFixture.packet(Empty)))
  (Empty)

law arityfixture_unit_meaning:
  (Arity.Meaning<String,Unit,ArityFixture.vertices,ArityFixture.edges(Unit),Unit,Unit,ArityFixture.arity(Unit),ArityFixture.graph(Unit),ArityFixture.context(),ArityFixture.packet(Unit),ArityFixture.constant_descriptor(ArityFixture.packet(Unit))>)

law aritynegative_missing_candidate_rejected:
  for valid: Descriptor.ValidAt<String,Unit,ArityFixture.vertices,ArityFixture.edges(Bool),Unit,Unit,ArityFixture.arity(Bool),ArityFixture.graph(Unit),ArityFixture.context(),ArityFixture.packet(Bool),Descriptor.missing(String,Unit,ArityFixture.vertices,ArityFixture.edges(Bool),Unit,Unit,ArityFixture.packet(Bool)),Vertex.Box{Unit{}}>
  (Empty)

law aritynegative_missing_index_rejected:
  for valid: Descriptor.ValidAt<String,Unit,ArityFixture.vertices,ArityFixture.edges(Bool),Unit,Unit,ArityFixture.arity(Bool),ArityFixture.graph(Unit),ArityFixture.context(),ArityFixture.packet(Bool),ArityNegative.missing_index(),Vertex.Box{Unit{}}>
  (Empty)

law aritynegative_duplicate_index_rejected:
  for valid: Descriptor.ValidAt<String,Unit,ArityFixture.vertices,ArityFixture.edges(Bool),Unit,Unit,ArityFixture.arity(Bool),ArityFixture.graph(Unit),ArityFixture.context(),ArityFixture.packet(Bool),ArityNegative.duplicate_index(),Vertex.Box{Unit{}}>
  (Empty)

law aritynegative_wrong_argument_context_valid:
  (Context.Valid(String,Unit,Unit,Unit,ArityNegative.wrong_argument_context()))

law aritynegative_wrong_argument_rejected:
  for valid: Descriptor.ValidAt<String,Unit,ArityFixture.vertices,ArityFixture.edges(Bool),Unit,Unit,ArityFixture.arity(Bool),ArityFixture.graph(Unit),ArityNegative.wrong_argument_context(),ArityFixture.packet(Bool),ArityFixture.descriptor(Bool),Vertex.Box{Unit{}}>
  (Empty)

law aritynegative_wrong_pred_context_valid:
  (Context.Valid(String,Unit,Unit,Unit,ArityNegative.wrong_pred_context()))

law aritynegative_wrong_pred_rejected:
  for valid: Descriptor.ValidAt<String,Unit,ArityFixture.vertices,ArityFixture.edges(Bool),Unit,Unit,ArityFixture.arity(Bool),ArityFixture.graph(Unit),ArityNegative.wrong_pred_context(),ArityFixture.packet(Bool),ArityFixture.descriptor(Bool),Vertex.Box{Unit{}}>
  (Empty)

law arityendpoint_context_valid:
  (Context.Valid(String,Unit,Bool,Unit,ArityEndpoint.context()))

law arityendpoint_candidate_rejected:
  for valid: Formula.Valid(Unit,ArityEndpoint.vertices,ArityEndpoint.edges,ArityEndpoint.arity,Bool,Unit,ArityEndpoint.target(),ArityEndpoint.candidate())
  (Empty)

law arityendpoint_rejected:
  for valid: Descriptor.ValidAt<String,Unit,ArityEndpoint.vertices,ArityEndpoint.edges,Bool,Unit,ArityEndpoint.arity,ArityEndpoint.target(),ArityEndpoint.context(),ArityFixture.packet(Unit),ArityEndpoint.descriptor(),Vertex.Box{Unit{}}>
  (Empty)

law natural_image:
  for +n: Nat
  ({ArityCandidate.natural_image(n) == n : Nat})

law observations:
  ({ArityCandidate.main() == [0n,1n,5n] : List<&2,Nat>})
