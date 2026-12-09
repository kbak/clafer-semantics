import Base
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/coverage/Family.bend as Family
import ../../DPGraph/inclusion/Inclusion.bend as LawInclusion
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Packet.bend as Packet2
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/predicates/Unary.bend as Law
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/span/Span.bend as Raw
import ../canonical_names/Comparison.bend as NameObservation
import ../canonical_names/Primary.bend as Primary
import ../canonical_names/User.bend as User
import ../canonical_restrictions/WrappedFunction.bend as Wrapped
import ../disciplines/Context.bend as Context
import ../disciplines/Interpretation.bend as Interpretation
import ../encoding/Actions.bend as Actions
import ../encoding/Admission.bend as Admission
import ../encoding/Construct.bend as Encoding
import ../encoding/Functions.bend as Functions
import ../encoding/Inclusions.bend as Literal
import ../encoding/Live.bend as Live
import ../encoding/Observation.bend as Observation
import ../encoding/Predefined.bend as Predefined
import ../encoding/Spans.bend as Spans
import ../metamodel/Bindings.bend as Bindings
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../reification/Basic.bend as Basic
import ../reification/Candidate.bend as Registry
import ../reification/Classification.bend as Classification
import ../reification/Extents.bend as Extents
import ../reification/Membership.bend as Membership
import ../reification/Subset.bend as Subset
import ../reification/Tags.bend as Tags
import ../structure/Arrow.bend as SchemaArrow
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Extended.bend as Extended
import ./Fixture.bend as Fixture
import ./FixtureBase.bend as FixtureBase
import ./IdentityLaw.bend as IdentityLaw
import ./Inclusions.bend as Inclusions
import ./Packet.bend as Packet
import ./PairIn.bend as PairIn
import ./Partitions.bend as Partitions
import ./Subclass.bend as Subclass
import ./Unary.bend as Unary

law fixturebase_arrow_valid:
  (Arrow.Valid(Candidate.Ambient(),FixtureBase.arrow()))

law fixturebase_vertex_valid:
  for +v: Arity.Unary
  (Vertex.Valid(Candidate.Ambient(),Packet2.unary_vertex(Candidate.Ambient(),Candidate.packet(),v)))

law fixturebase_admitted:
  (Ambient.Valid(Candidate.Ambient(),Arity.Unary,Unit,Arity.unary(),Packet2.unary_code(Candidate.Ambient(),Candidate.packet())))

law fixturebase_candidate_total:
  (Dispatch.total(Candidate.Ambient(),Candidate.packet()))

law fixturebase_candidate_single:
  (Dispatch.single_valued(Candidate.Ambient(),Candidate.packet()))

law fixturebase_candidate_set:
  (Dispatch.set_valued(Candidate.Ambient(),Candidate.packet()))

law identitylaw_candidate_literal:
  for +v: Bool
  (Vertex.Equal(Candidate.Ambient(),Basic.classes(Bool,Empty,Empty,Symbol.Symbol),Basic.classifiers(Bool,Empty,Empty,Symbol.Symbol),Vertex.Box{v},Candidate.action(Vertex.Box{v})))

law identitylaw_vertex_exact:
  for +v: Arity.Unary
  ({Packet2.unary_vertex(Candidate.Ambient(),Candidate.packet(),v) == Extents.vertex(Bool,Empty,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),SchemaArrow.endpoint(Shape.Node,Shape.Edge,Shape.source,Shape.target,Shape.ClassIn{},v)) : Vertex.Code<Candidate.Ambient()>})

law identitylaw_target_exact:
  for +v: Bool
  ({Candidate.action(Vertex.Box{v}) == Actions.class_in(Bool,Empty,Vertex.Box{v}) : Vertex.Box<Basic.Classifier<Bool,Empty>>})

law identitylaw_candidate_inclusion:
  (Dispatch.inclusion(Candidate.Ambient(),Candidate.packet()))

law fixture_singleton_exact:
  ({Fixture.singleton_target() == Vertex.Box{Subset.Member{False{},{==}}} : Vertex.Box<Subset.Carrier(Bool,Classification.predefined(Bool,Empty,Bool,Primary.metadata()))>})

law fixture_domain_exact:
  ({Fixture.domain_target() == Vertex.Box{Subset.Member{True{},{==}}} : Vertex.Box<Subset.Carrier(Bool,Classification.predefined(Bool,Empty,Bool,Primary.metadata()))>})

law fixture_pred_total:
  (Concrete.Meaning(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Symbol.Total{},Packet.binding(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate,Shape.Pred{})))

law fixture_partitions:
  (Fixture.PartitionMeanings())

law packet_vertex_exact:
  for -U: Data
  for +arrow: Arrow.Code<U>
  for +x: Arity.Unary
  ({Packet2.unary_vertex(U,Packet.packet(U,arrow),x) == SchemaArrow.endpoint(Vertex.Code<U>,Arrow.Code<U>,Arrow.source(U),Arrow.target(U),arrow,x) : Vertex.Code<U>})

law packet_edge_exact:
  for -U: Data
  for +arrow: Arrow.Code<U>
  for +x: Unit
  ({Packet2.unary_edge(U,Packet.packet(U,arrow),x) == arrow : Arrow.Code<U>})

law packet_map_valid:
  for -U: Data
  for +arrow: Arrow.Code<U>
  (Graph.Valid(Arity.Unary,Unit,Vertex.Code<U>,Arrow.Code<U>,Arity.shape(Symbol.Total{}),Ambient.shape(U),Packet2.unary_code(U,Packet.packet(U,arrow))))

law packet_admitted:
  for -U: Data
  for +arrow: Arrow.Code<U>
  for vertices: Vertex.Valid(U,Arrow.source(U,arrow)) & Vertex.Valid(U,Arrow.target(U,arrow))
  for valid: Arrow.Valid(U,arrow)
  (Ambient.Valid(U,Arity.Unary,Unit,Arity.shape(Symbol.Total{}),Packet2.unary_code(U,Packet.packet(U,arrow))))

law packet_binding_vertex:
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
  for +edge: Shape.Edge
  for +x: Arity.Unary
  ({Packet2.unary_vertex(Tags.Object<V,E,F,S>,Packet.packet(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)),x) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,SchemaArrow.endpoint(Shape.Node,Shape.Edge,Shape.source,Shape.target,edge,x)) : Vertex.Code<Tags.Object<V,E,F,S>>})

law packet_binding_exact:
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
  for +edge: Shape.Edge
  (Graph.Same(Arity.Unary,Unit,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet2.unary_code(Tags.Object<V,E,F,S>,Packet.packet(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge))),Packet.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)))

law packet_vertices:
  for -U: Data
  for +arrow: Arrow.Code<U>
  for valid: Arrow.Valid(U,arrow)
  (Vertex.Valid(U,Arrow.source(U,arrow)) & Vertex.Valid(U,Arrow.target(U,arrow)))

law unary_function_total:
  for -U: Data
  for +s: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>
  (Dispatch.total(U,Packet.packet(U,Spans.function(U,s,t,f))))

law unary_function_single:
  for -U: Data
  for +s: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>
  (Dispatch.single_valued(U,Packet.packet(U,Spans.function(U,s,t,f))))

law unary_function_set:
  for -U: Data
  for +s: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>
  (Dispatch.set_valued(U,Packet.packet(U,Spans.function(U,s,t,f))))

law unary_total:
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
  for +which: Unary.FunctionCase
  (Dispatch.total(Tags.Object<V,E,F,S>,Packet.packet(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which)))))

law unary_single:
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
  for +which: Unary.FunctionCase
  (Dispatch.single_valued(Tags.Object<V,E,F,S>,Packet.packet(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which)))))

law unary_set:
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
  for +which: Unary.FunctionCase
  (Dispatch.set_valued(Tags.Object<V,E,F,S>,Packet.packet(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which)))))

law unary_total_meaning:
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
  for +which: Unary.FunctionCase
  for vertices: Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.source(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which)))) & Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.target(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which))))
  for admitted: Arrow.Valid(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which)))
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Symbol.Total{},Packet.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which))))

law unary_single_meaning:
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
  for +which: Unary.FunctionCase
  for vertices: Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.source(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which)))) & Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.target(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which))))
  for admitted: Arrow.Valid(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which)))
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Symbol.SingleValued{},Packet.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which))))

law unary_set_meaning:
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
  for +which: Unary.FunctionCase
  for vertices: Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.source(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which)))) & Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.target(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which))))
  for admitted: Arrow.Valid(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which)))
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Symbol.SetValued{},Packet.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which))))

law unary_total_from_inputs:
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
  for +which: Unary.FunctionCase
  for inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  for inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Symbol.Total{},Packet.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which))))

law unary_single_from_inputs:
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
  for +which: Unary.FunctionCase
  for inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  for inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Symbol.SingleValued{},Packet.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which))))

law unary_set_from_inputs:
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
  for +which: Unary.FunctionCase
  for inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  for inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Symbol.SetValued{},Packet.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.edge(which))))

law inclusions_literal_at:
  for -U: Data
  for +arrow: Arrow.Code<U>
  for +h: Arrow.Head(U,arrow)
  for same: Literal.Literal(U,arrow,h)
  (LawInclusion.LiteralAt(U,Vertex.Carrier(U,Arrow.source(U,arrow)),Vertex.Carrier(U,Arrow.target(U,arrow)),Arrow.Head(U,arrow),Arrow.span(U,arrow),Vertex.embedding(U,Arrow.source(U,arrow)),Vertex.embedding(U,Arrow.target(U,arrow)),h))

law inclusions_function:
  for -U: Data
  for +s: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>
  for admitted: Arrow.Valid(U,Spans.function(U,s,t,f))
  for literal: @+h: Arrow.Head(U,Spans.function(U,s,t,f)) -> Literal.Literal(U,Spans.function(U,s,t,f),h)
  (Dispatch.inclusion(U,Packet.packet(U,Spans.function(U,s,t,f))))

law inclusions_inclusion:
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
  for +which: Inclusions.Case
  for admitted: Arrow.Valid(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.edge(which)))
  (Dispatch.inclusion(Tags.Object<V,E,F,S>,Packet.packet(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.edge(which)))))

law inclusions_meaning:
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
  for +which: Inclusions.Case
  for vertices: Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.source(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.edge(which)))) & Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.target(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.edge(which))))
  for admitted: Arrow.Valid(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.edge(which)))
  for live: Arrow.Valid(Tags.Object<V,E,F,S>,Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.edge(which)))
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Symbol.Inclusion{},Packet.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.edge(which))))

law inclusions_inclusion_from_inputs:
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
  for +which: Inclusions.Case
  for inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  for inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  for inputs2: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Symbol.Inclusion{},Packet.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.edge(which))))

law subclass_refine_same:
  for -V: Data
  for -Id: Data
  for -p: V -> Metadata.Annotation<Id>
  for -k: Id -> Metadata.PredefinedKind
  for -test: Metadata.PredefinedKind -> Bool
  for +x: Subset.Member<V,v => Classification.kind_at(Id,k,test,p(v))>
  for +y: Subset.Member<V,v => Classification.annotated(Id,p(v))>
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Fn.Code{p})
  for same: {Subset.value(V,v => Classification.kind_at(Id,k,test,p(v)),x) == Subset.value(V,v => Classification.annotated(Id,p(v)),y) : V}
  ({Vertex.Box{Actions.refine_kind(V,Id,p,k,test,x)} == Vertex.Box{y} : Vertex.Box<Subset.Member<V,v => Classification.annotated(Id,p(v))>>})

law subclass_preimages:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for kinds: Metadata.RegistryLive(Id,registry)
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for refinement: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for +x: Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>
  (PairIn.PreimagesCodes(Vertex.Box<Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata))>,Vertex.Box<Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata))>,Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>,Actions.singles_in(V,E,Id,registry,metadata),Actions.domains_in(V,E,Id,registry,metadata),x))

law subclass_apart:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for kinds: Metadata.RegistryLive(Id,registry)
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for +x: Vertex.Box<Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata))>
  for +y: Vertex.Box<Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata))>
  for same: Subclass.Apart(V,E,Id,registry,metadata,x,y)
  (Empty)

law subclass_singles_live:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  (Fn.Realizes(Vertex.Box<Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata))>,Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>,Actions.singles_in(V,E,Id,registry,metadata)))

law subclass_domains_live:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  (Fn.Realizes(Vertex.Box<Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata))>,Vertex.Box<Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))>,Actions.domains_in(V,E,Id,registry,metadata)))

law partitions_classifiers_preimages:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +c: Vertex.Box<Basic.Classifier<V,E>>
  (PairIn.Preimages(Vertex.Box<V>,Vertex.Box<E>,Vertex.Box<Basic.Classifier<V,E>>,Actions.class_in(V,E),Actions.map_in(V,E),c))

law partitions_classifiers_cover:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  (Dispatch.cover(Tags.Object<V,E,F,S>,2n,Partitions.classifiers_packet(V,E,F,S)))

law partitions_classifiers_apart:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +v: Vertex.Box<V>
  for +e: Vertex.Box<E>
  for same: {Actions.class_in(V,E,v) == Actions.map_in(V,E,e) : Vertex.Box<Basic.Classifier<V,E>>}
  (Empty)

law partitions_classifiers_disjoint:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  (Dispatch.disjoint(Tags.Object<V,E,F,S>,2n,Partitions.classifiers_packet(V,E,F,S)))

law partitions_classifiers_admitted:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  (Ambient.Valid(Tags.Object<V,E,F,S>,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_in(2n),Packet2.fan_in_code(Tags.Object<V,E,F,S>,2n,Partitions.classifiers_packet(V,E,F,S))))

law partitions_predefined_cover:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for kinds: Metadata.RegistryLive(Id,registry)
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for refinement: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  (Dispatch.cover(Tags.Object<V,E,F,S>,2n,Partitions.predefined_packet(V,E,F,S,Id,registry,metadata)))

law partitions_predefined_disjoint:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for kinds: Metadata.RegistryLive(Id,registry)
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  (Dispatch.disjoint(Tags.Object<V,E,F,S>,2n,Partitions.predefined_packet(V,E,F,S,Id,registry,metadata)))

law partitions_predefined_admitted:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  (Ambient.Valid(Tags.Object<V,E,F,S>,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_in(2n),Packet2.fan_in_code(Tags.Object<V,E,F,S>,2n,Partitions.predefined_packet(V,E,F,S,Id,registry,metadata))))

law partitions_classifiers_vertex_exact:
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
  for +x: Arity.Fan<Index.At(2n)>
  ({Packet2.fan_vertex(Tags.Object<V,E,F,S>,Index.At(2n),Basic.classifiers(V,E,F,S),PairIn.member(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.maps(V,E,F,S)),x) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Bindings.classifiers_vertex(x)) : Vertex.Code<Tags.Object<V,E,F,S>>})

law partitions_classifiers_edge_exact:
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
  for +i: Index.At(2n)
  ({PairIn.arrow(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.maps(V,E,F,S),Basic.classifiers(V,E,F,S),Actions.class_in(V,E),Actions.map_in(V,E),i) == Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Bindings.classifiers_edge(i)) : Arrow.Code<Tags.Object<V,E,F,S>>})

law partitions_classifiers_binding:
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
  (Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet2.fan_in_code(Tags.Object<V,E,F,S>,2n,Partitions.classifiers_packet(V,E,F,S)),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.classifiers(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))))

law partitions_classifiers_cover_meaning:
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
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Symbol.Cover{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.classifiers(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))))

law partitions_classifiers_disjoint_meaning:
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
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Symbol.Disjoint{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.classifiers(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))))

law partitions_predefined_vertex_exact:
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
  for +x: Arity.Fan<Index.At(2n)>
  ({Packet2.fan_vertex(Tags.Object<V,E,F,S>,Index.At(2n),Partitions.predef(V,E,F,S,Id,metadata),PairIn.member(Tags.Object<V,E,F,S>,Partitions.single(V,E,F,S,Id,registry,metadata),Partitions.domain(V,E,F,S,Id,registry,metadata)),x) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Bindings.predefined_vertex(x)) : Vertex.Code<Tags.Object<V,E,F,S>>})

law partitions_predefined_edge_exact:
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
  for +i: Index.At(2n)
  ({PairIn.arrow_codes(Tags.Object<V,E,F,S>,Partitions.single(V,E,F,S,Id,registry,metadata),Partitions.domain(V,E,F,S,Id,registry,metadata),Partitions.predef(V,E,F,S,Id,metadata),Actions.singles_in(V,E,Id,registry,metadata),Actions.domains_in(V,E,Id,registry,metadata),i) == Encoding.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Bindings.predefined_edge(i)) : Arrow.Code<Tags.Object<V,E,F,S>>})

law partitions_predefined_binding:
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
  (Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet2.fan_in_code(Tags.Object<V,E,F,S>,2n,Partitions.predefined_packet(V,E,F,S,Id,registry,metadata)),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.predefined(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))))

law partitions_predefined_cover_meaning:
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
  for kinds: Metadata.RegistryLive(Id,registry)
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for refinement: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for admission_annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Symbol.Cover{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.predefined(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))))

law partitions_predefined_disjoint_meaning:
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
  for kinds: Metadata.RegistryLive(Id,registry)
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for admission_annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  (Concrete.Meaning(Tags.Object<V,E,F,S>,Symbol.Disjoint{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.predefined(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))))

law pairin_cover:
  for -U: Data
  for +left: Vertex.Code<U>
  for +right: Vertex.Code<U>
  for +center: Vertex.Code<U>
  for -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center)
  for -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center)
  for preimages: @+c: Vertex.Carrier(U,center) -> PairIn.Preimages(Vertex.Carrier(U,left),Vertex.Carrier(U,right),Vertex.Carrier(U,center),f,g,c)
  (Dispatch.cover(U,2n,PairIn.packet(U,left,right,center,f,g)))

law pairin_disjoint:
  for -U: Data
  for +left: Vertex.Code<U>
  for +right: Vertex.Code<U>
  for +center: Vertex.Code<U>
  for -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center)
  for -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center)
  for apart: @+a: Vertex.Carrier(U,left) -> @+b: Vertex.Carrier(U,right) ->
      {f(a) == g(b) : Vertex.Carrier(U,center)} -> Empty
  (Dispatch.disjoint(U,2n,PairIn.packet(U,left,right,center,f,g)))

law pairin_admitted:
  for -U: Data
  for +left: Vertex.Code<U>
  for +right: Vertex.Code<U>
  for +center: Vertex.Code<U>
  for -f: Vertex.Carrier(U,left) -> Vertex.Carrier(U,center)
  for -g: Vertex.Carrier(U,right) -> Vertex.Carrier(U,center)
  for vertices: @+v: Arity.Fan<Index.At(2n)> -> Vertex.Valid(U,Packet2.fan_vertex(U,Index.At(2n),center,PairIn.member(U,left,right),v))
  for arrows: @+i: Index.At(2n) -> Arrow.Valid(U,PairIn.arrow(U,left,right,center,f,g,i))
  (Ambient.Valid(U,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_in(2n),PairIn.code(U,left,right,center,f,g)))

law pairin_admitted_codes:
  for -U: Data
  for +left: Vertex.Code<U>
  for +right: Vertex.Code<U>
  for +center: Vertex.Code<U>
  for +f: Fn.Code<Vertex.Carrier(U,left),Vertex.Carrier(U,center)>
  for +g: Fn.Code<Vertex.Carrier(U,right),Vertex.Carrier(U,center)>
  for vertices: @+v: Arity.Fan<Index.At(2n)> -> Vertex.Valid(U,Packet2.fan_vertex(U,Index.At(2n),center,PairIn.member(U,left,right),v))
  for arrows: @+i: Index.At(2n) -> Arrow.Valid(U,PairIn.arrow_codes(U,left,right,center,f,g,i))
  (Ambient.Valid(U,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_in(2n),Packet2.fan_in_code(U,2n,PairIn.packet_codes(U,left,right,center,f,g))))

law extended_inclusion:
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
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>
  for +which: Inclusions.Case
  for inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  for inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  for inputs2: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  (Extended.Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Inclusions.declaration(which)))

law extended_total:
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
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>
  for +which: Unary.FunctionCase
  for inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  for inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  (Extended.Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Unary.total_declaration(which)))

law extended_single:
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
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>
  for +which: Unary.FunctionCase
  for inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  for inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  (Extended.Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Unary.single_declaration(which)))

law extended_set:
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
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>
  for +which: Unary.FunctionCase
  for inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  for inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  (Extended.Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Unary.set_declaration(which)))

law extended_classifiers_cover:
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
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>
  (Extended.Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Declarations.ClassifiersCover{}))

law extended_classifiers_disjoint:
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
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>
  (Extended.Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Declarations.ClassifiersDisjoint{}))

law extended_predefined_cover:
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
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>
  for kinds: Metadata.RegistryLive(Id,registry)
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for refinement: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for admission_annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  (Extended.Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Declarations.PredefinedCover{}))

law extended_predefined_disjoint:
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
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>
  for kinds: Metadata.RegistryLive(Id,registry)
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for admission_annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  (Extended.Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Declarations.PredefinedDisjoint{}))

law observations:
  ({Comparison.main() == [0n,1n,0n,1n,1n,0n,1n,1n,1n,1n] : List<&2,Nat>})
