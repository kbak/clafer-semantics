import Base
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/bagkeys/Bag.bend as Bag
import ../../DPGraph/bagkeys/Meaning.bend as Key
import ../../DPGraph/bagkeys/Members.bend as Out
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/inclusion/Ambient.bend as Ambient2
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Raw
import ../canonical_arities/Fiber.bend as Fiber
import ../canonical_arities/Packet.bend as Canonical
import ../canonical_arities/Structural.bend as Structural
import ../canonical_builtins/Packet.bend as Complete
import ../canonical_restrictions/Fixture.bend as Source
import ../canonical_restrictions/Full.bend as Full
import ../canonical_restrictions/KeyPacket.bend as KeyPacket
import ../canonical_restrictions/LiteralKey.bend as Literal
import ../canonical_restrictions/Support.bend as Support
import ../disciplines/ArityPacket.bend as ArityPacket
import ../disciplines/Envelope.bend as Envelope
import ../encoding/Arguments.bend as Arguments2
import ../encoding/Construct.bend as Construct
import ../encoding/Spans.bend as Spans
import ../metamodel/Bindings.bend as Bindings
import ../metamodel/Shape.bend as Shape
import ../realization/Arguments.bend as Original
import ../realization/Conditions.bend as Conditions
import ../reification/Basic.bend as Basic
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ./Arguments.bend as Arguments
import ./Candidate.bend as Candidate
import ./CandidateAdmission.bend as CandidateAdmission
import ./Comparison.bend as Comparison
import ./IdentityLaw.bend as IdentityLaw
import ./KeyAdmission.bend as KeyAdmission
import ./KeyArrow.bend as KeyArrow
import ./KeyCast.bend as KeyCast
import ./KeyFixture.bend as KeyFixture
import ./KeyPacketAdmission.bend as KeyPacketAdmission
import ./KeyReflection.bend as KeyReflection
import ./KeySatisfaction.bend as KeySatisfaction
import ./KeyTransport.bend as KeyTransport
import ./SetStatus.bend as SetStatus
import ./Total.bend as Total
import ./TotalFixture.bend as TotalFixture

law setstatus_checked:
  (SetStatus.Evidence)

law candidateadmission_arrow_valid:
  (Arrow.Valid(Candidate.Ambient(),Candidate.arrow()))

law candidateadmission_admitted:
  (Ambient.Valid(Candidate.Ambient(),Arity.Unary,Unit,Arity.unary(),Packet.unary_code(Candidate.Ambient(),Candidate.packet())))

law identitylaw_source_witness:
  for +f: Vertex.Box<Bool>
  (&h: Vertex.Box<Bool> -> {Vertex.Box{Candidate.source(Vertex.unbox(Bool,h))} == f : Vertex.Box<Bool>})

law identitylaw_candidate_total:
  (Dispatch.total(Candidate.Ambient(),Candidate.packet()))

law identitylaw_actual_meaning:
  (Concrete.Meaning(Candidate.Ambient(),Builtin.Total{},Packet.unary_code(Candidate.Ambient(),Candidate.packet())))

law identitylaw_reflected:
  (Total.ArrowTotal(Candidate.Ambient(),Candidate.arrow()))

law total_arrow_transport:
  for -U: Data
  for +before: Arrow.Code<U>
  for -after: Arrow.Code<U>
  for same: {before == after : Arrow.Code<U>}
  for proof: Total.ArrowTotal(U,before)
  (Total.ArrowTotal(U,after))

law total_packet_total:
  for -U: Data
  for +packet: Packet.Unary<U>
  for proof: Dispatch.total(U,packet)
  (Total.ArrowTotal(U,Packet.unary_edge(U,packet,Unit{})))

law total_packet_equal:
  for -U: Data
  for +packet: Packet.Unary<U>
  for -diagram: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>
  for same: {Packet.unary_code(U,packet) == diagram : Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>}
  (Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Packet.unary_code(U,packet),diagram))

law total_selected_equal:
  for -U: Data
  for +packet: Packet.Unary<U>
  for +binding: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>
  for +target: Arrow.Code<U>
  for selected: Fn.At(Unit,Arrow.Code<U>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,binding),Unit{},target)
  for same: Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Packet.unary_code(U,packet),binding)
  ({Packet.unary_edge(U,packet,Unit{}) == target : Arrow.Code<U>})

law total_primitive:
  for -U: Data
  for +diagram: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>
  for +binding: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>
  for +target: Arrow.Code<U>
  for selected: Fn.At(Unit,Arrow.Code<U>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,binding),Unit{},target)
  for equal: Graph.Same(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,diagram,binding)
  for evidence: Concrete.Primitive<U,Builtin.Total{},diagram>
  (Total.ArrowTotal(U,target))

law total_reflect:
  for -U: Data
  for +binding: Graph.Code<Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>>
  for +target: Arrow.Code<U>
  for selected: Fn.At(Unit,Arrow.Code<U>,Graph.edge_code(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,binding),Unit{},target)
  for evidence: Concrete.Meaning(U,Builtin.Total{},binding)
  (Total.ArrowTotal(U,target))

law arguments_introduce:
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
  for live: Dependent.Realizes(F,E,f => R(Formula.symbol(S,A,R,V,E,decode(f))),Dependent.Code{evaluate})
  for support: Conditions.Supported(F,S,A,R,V,E,decode)
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Builtin.Total{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{})))

law arguments_introduce_exact:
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
  for exact: Original.Exact<F,S,A,R,V,E,decode,evaluate>
  for support: Conditions.Supported(F,S,A,R,V,E,decode)
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Builtin.Total{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{})))

law arguments_reflect:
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
  for evidence: Concrete.Meaning(Tags.Object<V,E,F,S>,Builtin.Total{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{}))
  (Conditions.Supported(F,S,A,R,V,E,decode))

law arguments_empty_arity_rejected:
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
  for +f: F
  for none: R(Formula.symbol(S,A,R,V,E,decode(f))) -> Empty
  for evidence: Concrete.Meaning(Tags.Object<V,E,F,S>,Builtin.Total{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.Args{}))
  (Empty)

law totalfixture_empty_meaning:
  (TotalFixture.Meaning(Empty,Source.empty_decode,Source.empty_evaluate))

law totalfixture_repeated_meaning:
  for +chosen: Bool
  (TotalFixture.Meaning(Unit,Source.positive_decode,Source.positive_evaluate))

law totalfixture_recovered_exact:
  for +chosen: Bool
  ({TotalFixture.recovered(chosen) == chosen : Bool})

law totalfixture_zero_rejected:
  for evidence: TotalFixture.Meaning(Unit,Source.zero_decode,Source.zero_evaluate)
  (Empty)

law keyfixture_collision_rejected:
  for evidence: KeyFixture.Meaning(Bool,Source.collision_decode,Source.collision_evaluate)
  (Empty)

law keyfixture_empty_separated:
  (Literal.Separated(Bool,Source.Edge,Empty,Source.Symbol,Source.vertices,Source.edges,Source.empty_decode,Source.empty_evaluate))

law keyfixture_repeated_separated:
  (Literal.Separated(Bool,Source.Edge,Unit,Source.Symbol,Source.vertices,Source.edges,Source.positive_decode,Source.positive_evaluate))

law keyfixture_repeated_not_set:
  for proof: KeyFixture.RepeatedSet()
  (Empty)

law keyfixture_occurrence_count_exact:
  ({KeyFixture.occurrence_count() == 2n : Nat})

law keyfixture_original_index:
  for +i: Bool
  ({KeyFixture.position(KeyFixture.original_link(i)) == i : Bool})

law keyfixture_empty_arguments:
  (Original.Exact<Empty,Source.Symbol,Source.vertices,Source.edges,Bool,Source.Edge,Source.empty_decode,Source.empty_evaluate>)

law keyfixture_empty_meaning:
  (KeyFixture.Meaning(Empty,Source.empty_decode,Source.empty_evaluate))

law keyfixture_repeated_meaning:
  (KeyFixture.Meaning(Unit,Source.positive_decode,Source.positive_evaluate))

law keyfixture_empty_key:
  (Source.LiteralKey(Empty,Source.empty_packet()))

law keyfixture_repeated_key:
  (Source.LiteralKey(Unit,Source.positive_packet()))

law keycast_image:
  for -U: Data
  for +s: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for +path: {s == t : Vertex.Code<U>}
  for +x: Vertex.Carrier(U,s)
  (Vertex.Equal(U,t,s,KeyCast.cast(U,s,t,path,x),x))

law keycast_align:
  for -U: Data
  for +s: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for +first: {s == t : Vertex.Code<U>}
  for +second: {s == t : Vertex.Code<U>}
  for +x: Vertex.Carrier(U,s)
  for injective: Ambient2.Injective(Vertex.Carrier(U,t),U,Vertex.embedding(U,t))
  ({KeyCast.cast(U,s,t,first,x) == KeyCast.cast(U,s,t,second,x) : Vertex.Carrier(U,t)})

law keycast_roundtrip:
  for -U: Data
  for +s: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for +path: {s == t : Vertex.Code<U>}
  for +x: Vertex.Carrier(U,s)
  ({KeyCast.cast(U,t,s,Equal.sym(Vertex.Code<U>,s,t,path),KeyCast.cast(U,s,t,path,x)) == x : Vertex.Carrier(U,s)})

law keycast_injective:
  for -U: Data
  for +s: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for +path: {s == t : Vertex.Code<U>}
  for +x: Vertex.Carrier(U,s)
  for +y: Vertex.Carrier(U,s)
  ({KeyCast.cast(U,s,t,path,x) == KeyCast.cast(U,s,t,path,y) : Vertex.Carrier(U,t)} -> {x == y : Vertex.Carrier(U,s)})

law keyarrow_transport:
  for -U: Data
  for -a: Arrow.Code<U>
  for -b: Arrow.Code<U>
  for +same: {a == b : Arrow.Code<U>}
  for +x: Vertex.Carrier(U,Arrow.source(U,a))
  for +y: Vertex.Carrier(U,Arrow.source(U,a))
  (KeyArrow.Bags(U,a,x,y) -> KeyArrow.Bags(U,b,KeyCast.cast(U,Arrow.source(U,a),Arrow.source(U,b),KeyArrow.source_path(U,a,b,same),x),KeyCast.cast(U,Arrow.source(U,a),Arrow.source(U,b),KeyArrow.source_path(U,a,b,same),y)))

law keyarrow_change_points:
  for -U: Data
  for -a: Arrow.Code<U>
  for -x: Vertex.Carrier(U,Arrow.source(U,a))
  for -y: Vertex.Carrier(U,Arrow.source(U,a))
  for -x2: Vertex.Carrier(U,Arrow.source(U,a))
  for -y2: Vertex.Carrier(U,Arrow.source(U,a))
  for ex: {x == x2 : Vertex.Carrier(U,Arrow.source(U,a))}
  for ey: {y == y2 : Vertex.Carrier(U,Arrow.source(U,a))}
  for bags: KeyArrow.Bags(U,a,x,y)
  (KeyArrow.Bags(U,a,x2,y2))

law keyarrow_aligned:
  for -U: Data
  for +s: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for -a: Vertex.Code<U>
  for -b: Vertex.Code<U>
  for -H: Data
  for -I: Data
  for -K: Data
  for -J: Data
  for -q: Raw.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,a),H>
  for -r: Raw.Code<Vertex.Carrier(U,t),Vertex.Carrier(U,b),K>
  for -qi: Fn.Code<H,I>
  for -ri: Fn.Code<K,J>
  for +center: {t == s : Vertex.Code<U>}
  for +same: {Arrow.Code{t,b,K,J,r,ri} == Arrow.Code{s,a,H,I,q,qi} : Arrow.Code<U>}
  for +x: Vertex.Carrier(U,t)
  for +y: Vertex.Carrier(U,t)
  for first: Ambient2.Injective(Vertex.Carrier(U,s),U,Vertex.embedding(U,s))
  for second: Ambient2.Injective(Vertex.Carrier(U,s),U,Vertex.embedding(U,s))
  for bags: KeyArrow.Bags(U,Arrow.Code{t,b,K,J,r,ri},x,y)
  (KeyArrow.Bags(U,Arrow.Code{s,a,H,I,q,qi},KeyCast.cast(U,t,s,center,x),KeyCast.cast(U,t,s,center,y)))

law keyadmission_vertex_injective:
  for -U: Data
  for -v: Vertex.Code<U>
  for valid: Vertex.Valid(U,v)
  (Ambient2.Injective(Vertex.Carrier(U,v),U,Vertex.embedding(U,v)))

law keyadmission_arrow_source:
  for -U: Data
  for -a: Arrow.Code<U>
  for valid: Arrow.Valid(U,a)
  (Ambient2.Injective(Vertex.Carrier(U,Arrow.source(U,a)),U,Vertex.embedding(U,Arrow.source(U,a))))

law keyadmission_vertex_transport:
  for -U: Data
  for -v: Vertex.Code<U>
  for -w: Vertex.Code<U>
  for same: {v == w : Vertex.Code<U>}
  for valid: Vertex.Valid(U,v)
  (Vertex.Valid(U,w))

law keyadmission_arrow_transport:
  for -U: Data
  for -a: Arrow.Code<U>
  for -b: Arrow.Code<U>
  for same: {a == b : Arrow.Code<U>}
  for valid: Arrow.Valid(U,a)
  (Arrow.Valid(U,b))

law keyadmission_vertex_at:
  for -U: Data
  for -V: Data
  for -f: V -> Vertex.Code<U>
  for +x: V
  for result: Ambient.VertexAt(U,V,Fn.Code{f},x)
  (Ambient2.Injective(Vertex.Carrier(U,f(x)),U,Vertex.embedding(U,f(x))))

law keyadmission_arrow_at:
  for -U: Data
  for -E: Data
  for -f: E -> Arrow.Code<U>
  for +x: E
  for result: Ambient.ArrowAt(U,E,Fn.Code{f},x)
  (Ambient2.Injective(Vertex.Carrier(U,Arrow.source(U,f(x))),U,Vertex.embedding(U,Arrow.source(U,f(x)))))

law keytransport_forward:
  for -U: Data
  for -n: Nat
  for +p: Packet.FanOut<U,n>
  for +q: Packet.FanOut<U,n>
  for admitted: Ambient.Admission(U,Arity.Fan<Index.At(n)>,Index.At(n),Packet.fan_out_code(U,n,p))
  for same: Graph.Same(Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_out_code(U,n,p),Packet.fan_out_code(U,n,q))
  for proof: Dispatch.key(U,n,p)
  (Dispatch.key(U,n,q))

law keyreflection_compose_equality:
  for -U: Data
  for -n: Nat
  for +p: Packet.FanOut<U,n>
  for -diagram: Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>>
  for -binding: Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>>
  for same: {Packet.fan_out_code(U,n,p) == diagram : Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>>}
  (Graph.Same(Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>,diagram,binding) -> Graph.Same(Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_out_code(U,n,p),binding))

law keyreflection_primitive:
  for -U: Data
  for +n: Nat
  for +q: Packet.FanOut<U,n>
  for +diagram: Graph.Code<Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>>
  for primitive: Concrete.Primitive<U,Builtin.KeyFamily{n},diagram>
  for equal: Graph.Same(Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>,diagram,Packet.fan_out_code(U,n,q))
  (Dispatch.key(U,n,q))

law keyreflection_reflect:
  for -U: Data
  for +n: Nat
  for +q: Packet.FanOut<U,n>
  for evidence: Concrete.Meaning(U,Builtin.KeyFamily{n},Packet.fan_out_code(U,n,q))
  (Dispatch.key(U,n,q))

law keypacketadmission_admitted:
  for -U: Data
  for +p: ArityPacket.Code<U>
  for admission: ArityPacket.Admitted(U,p)
  (Ambient.Valid(U,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_out(2n),Packet.fan_out_code(U,2n,KeyPacket.packet(U,p))))

law keysatisfaction_primitive:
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
  for evidence: KeySatisfaction.Satisfies(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)
  (Dispatch.key(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))))

law keysatisfaction_separated:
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
  for evidence: KeySatisfaction.Satisfies(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)
  (Literal.Separated(V,E,F,S,A,R,decode,evaluate))

law keysatisfaction_introduce:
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
  for admitted: Ambient.Valid(Tags.Object<V,E,F,S>,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_out(2n),Packet.fan_out_code(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))))
  for separate: Literal.Separated(V,E,F,S,A,R,decode,evaluate)
  (KeySatisfaction.Satisfies(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))

law keysatisfaction_from_inputs:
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
  for endpoints: Graph.ShapeValid(V,E,shape)
  for formulas: Fn.Realizes(F,Formula.Code<S,A,R,V,E>,Fn.Code{decode})
  for arguments: Original.Exact<F,S,A,R,V,E,decode,evaluate>
  for separate: Literal.Separated(V,E,F,S,A,R,decode,evaluate)
  (KeySatisfaction.Satisfies(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))

law observations:
  ({Comparison.main() == [1n,1n,1n,1n,0n,0n,0n,2n,1n,1n] : List<&2,Nat>})
