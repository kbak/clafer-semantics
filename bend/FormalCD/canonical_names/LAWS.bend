import Base
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/functionalkeys/Function.bend as Function
import ../../DPGraph/functionalkeys/Normalize.bend as Normalize
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/pathpredicates/Composition.bend as Composition
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key
import ../disciplines/Name.bend as Law
import ../disciplines/NameContext.bend as Context2
import ../disciplines/NameMeaning.bend as Meaning
import ../disciplines/NamePacket.bend as Packet2
import ../disciplines/NameSquare.bend as Square2
import ../encoding/Actions.bend as Actions
import ../encoding/Admission.bend as Admission2
import ../encoding/Construct.bend as Construct2
import ../encoding/Functions.bend as Functions
import ../encoding/Isolated.bend as Isolated
import ../encoding/Live.bend as Live
import ../encoding/Observation.bend as Observation
import ../encoding/Predefined.bend as Predefined
import ../metamodel/Shape.bend as Shape
import ../realization/Arguments.bend as Arguments
import ../reification/Basic.bend as Basic
import ../reification/Candidate.bend as Registry
import ../reification/Classification.bend as Classification
import ../reification/EmptyBank.bend as EmptyBank
import ../reification/Extents.bend as Extents
import ../reification/Fixture.bend as RegistryProof
import ../reification/Membership.bend as Membership
import ../reification/Names.bend as Names
import ../reification/Reserved.bend as Reserved2
import ../reification/Subset.bend as Subset
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ./Admission.bend as Admission
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Construct.bend as Construct
import ./Context.bend as Context
import ./DecoderLaw.bend as DecoderLaw
import ./Fixture.bend as Fixture
import ./FunctionPath.bend as FunctionPath
import ./Inclusion.bend as Inclusion
import ./InclusionFixture.bend as InclusionFixture
import ./Kinds.bend as Kinds
import ./Naming.bend as Naming
import ./Packet.bend as Packet
import ./Primary.bend as Primary
import ./Realized.bend as Realized
import ./Reserved.bend as Reserved
import ./Square.bend as Square
import ./User.bend as User

law context_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for +metadata: Metadata.Code<V,E,Id>
  for live: Metadata.Live(V,E,Id,metadata)
  (Context2.Valid<Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata)>)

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
  for +n: Shape.NameNode
  ({Packet2.vertex(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,Id,H,registry,metadata,image),n) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.name_vertex(n)) : Vertex.Code<Tags.Object<V,E,F,S>>})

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
  for +e: Shape.NameEdge
  ({Packet2.edge(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,Id,H,registry,metadata,image),e) == Construct2.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.name_edge(e)) : Arrow.Code<Tags.Object<V,E,F,S>>})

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
  (Graph.Same(Shape.NameNode,Shape.NameEdge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet2.code(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,Id,H,registry,metadata,image)), Graph.compose(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.name_binding(),Construct2.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))))

law naming_names:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  (Law.Names(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),Packet.packet(V,E,F,S,Id,H,registry,metadata,image)))

law naming_predefined_names:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for naming: Metadata.Naming<V,E,Id,registry,metadata>
  (Law.PredefinedNames(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),registry,Packet.packet(V,E,F,S,Id,H,registry,metadata,image)))

law naming_user_names:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for naming: Metadata.Naming<V,E,Id,registry,metadata>
  (Law.UserNames(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),registry,Packet.packet(V,E,F,S,Id,H,registry,metadata,image)))

law naming_unique_identifier:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for naming: Metadata.Naming<V,E,Id,registry,metadata>
  (Law.UniqueIdentifier(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),Packet.packet(V,E,F,S,Id,H,registry,metadata,image)))

law realized_forward:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for live: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  (Law.RealizedForward(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),Packet.packet(V,E,F,S,Id,H,registry,metadata,image)))

law realized_backward:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  (Law.RealizedBackward(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),Packet.packet(V,E,F,S,Id,H,registry,metadata,image)))

law reserved_forward:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for valid: Image.Valid<Id,Name.Name,H,Reserved2.names(Id,registry),image>
  (Law.ReservedForward(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),registry,Packet.packet(V,E,F,S,Id,H,registry,metadata,image)))

law reserved_backward:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for valid: Image.Valid<Id,Name.Name,H,Reserved2.names(Id,registry),image>
  (Law.ReservedBackward(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),registry,Packet.packet(V,E,F,S,Id,H,registry,metadata,image)))

law kinds_single_forward:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for kinds: Fn.Realizes(Id,Metadata.PredefinedKind,Kinds.registry_kinds(Id,registry))
  (Law.KindForward(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),registry,Packet.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NSing{},Metadata.Singleton{}))

law kinds_single_backward:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  (Law.KindBackward(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),registry,Packet.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NSing{},Metadata.Singleton{}))

law kinds_domain_forward:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for kinds: Fn.Realizes(Id,Metadata.PredefinedKind,Kinds.registry_kinds(Id,registry))
  (Law.KindForward(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),registry,Packet.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NDom{},Metadata.Primitive{}))

law kinds_domain_backward:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  (Law.KindBackward(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),registry,Packet.packet(V,E,F,S,Id,H,registry,metadata,image),Shape.NDom{},Metadata.Primitive{}))

law inclusion_inclusion_names:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for naming: Metadata.Naming<V,E,Id,registry,metadata>
  for live: Fn.Realizes(E,Metadata.Mode,Metadata.modes(V,E,Id,metadata))
  (Law.InclusionNames(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),Packet.packet(V,E,F,S,Id,H,registry,metadata,image)))

law functionpath_function_comp:
  for -U: Data
  for +s: Vertex.Code<U>
  for +m: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,m)>
  for +g: Fn.Code<Vertex.Carrier(U,m),Vertex.Carrier(U,t)>
  for live1: Fn.Realizes(Vertex.Carrier(U,s),Vertex.Carrier(U,m),f)
  for live2: Fn.Realizes(Vertex.Carrier(U,s),Vertex.Carrier(U,m),f)
  (Square2.Same(U,s,t,Square2.compose(U,s,m,t,Packet.function(U,s,m,f),Packet.function(U,m,t,g)), Packet.function(U,s,t,Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,m),Vertex.Carrier(U,t),f,g))))

law functionpath_function_same:
  for -U: Data
  for +s: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>
  for +g: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>
  for first: Fn.Same(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f,g)
  for second: Fn.Same(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f,g)
  for third: Fn.Same(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f,g)
  for fourth: Fn.Same(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f,g)
  (Square2.Same(U,s,t,Packet.function(U,s,t,f),Packet.function(U,s,t,g)))

law functionpath_three:
  for -U: Data
  for +s: Vertex.Code<U>
  for +b: Vertex.Code<U>
  for +c: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,b)>
  for +g: Fn.Code<Vertex.Carrier(U,b),Vertex.Carrier(U,c)>
  for +h: Fn.Code<Vertex.Carrier(U,c),Vertex.Carrier(U,t)>
  for f1: Fn.Realizes(Vertex.Carrier(U,s),Vertex.Carrier(U,b),f)
  for f2: Fn.Realizes(Vertex.Carrier(U,s),Vertex.Carrier(U,b),f)
  for fg1: Fn.Realizes(Vertex.Carrier(U,s),Vertex.Carrier(U,c),Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,b),Vertex.Carrier(U,c),f,g))
  for fg2: Fn.Realizes(Vertex.Carrier(U,s),Vertex.Carrier(U,c),Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,b),Vertex.Carrier(U,c),f,g))
  (Square2.Same(U,s,t, Square2.compose(U,s,c,t,Square2.compose(U,s,b,c,Packet.function(U,s,b,f),Packet.function(U,b,c,g)),Packet.function(U,c,t,h)), Packet.function(U,s,t,Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,c),Vertex.Carrier(U,t),Fn.compose(Vertex.Carrier(U,s),Vertex.Carrier(U,b),Vertex.Carrier(U,c),f,g),h))))

law square_agreement:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for inputs: Square.AgreementInputs<V,E,Id,H,registry,metadata,image>
  (Fn.Same(Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{})),Vertex.Carrier(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{})),Square.left(V,E,F,S,Id,H,registry,metadata,image),Square.right(V,E,F,S,Id,H,registry,metadata,image)))

law square_restriction:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for inputs: Square.Inputs<V,E,Id,H,registry,metadata,image>
  (Square2.Restriction(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,Id,H,registry,metadata,image)))

law admission_restricted:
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
  for full: Binding.Admission(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Construct2.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))
  (Binding.Valid(Tags.Object<V,E,F,S>,Shape.NameNode,Shape.NameEdge,Shape.name_shape(),Packet2.code(Tags.Object<V,E,F,S>,Packet.packet(V,E,F,S,Id,H,registry,metadata,image))))

law construct_discipline:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for inputs: Construct.Inputs<V,E,Id,H,registry,metadata,image>
  (Law.Discipline<Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),registry,Packet.packet(V,E,F,S,Id,H,registry,metadata,image)>)

law construct_meaning:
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
  for full: Binding.Admission(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Construct2.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))
  for inputs: Construct.Inputs<V,E,Id,H,registry,metadata,image>
  (Meaning.Meaning(Tags.Object<V,E,F,S>,Id,Context.code(V,E,F,S,Id,metadata),registry,Graph.compose(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.name_binding(),Construct2.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))))

law primary_naming:
  (Metadata.Naming<Bool,Empty,Bool,Registry.registry(),Primary.metadata()>)

law primary_admitted:
  (Binding.Admission(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Shape.Node,Shape.Edge, Construct2.code(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate)))

law fixture_context:
  (Context2.Valid<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool,Context.code(Bool,Empty,Empty,Symbol.Symbol,Bool,Primary.metadata())>)

law fixture_discipline:
  (Law.Discipline<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool, Context.code(Bool,Empty,Empty,Symbol.Symbol,Bool,Primary.metadata()),Registry.registry(), Packet.packet(Bool,Empty,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image())>)

law fixture_meaning:
  (Meaning.Meaning(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool, Context.code(Bool,Empty,Empty,Symbol.Symbol,Bool,Primary.metadata()),Registry.registry(), Graph.compose(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge, Vertex.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>>,Arrow.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>>, Shape.name_binding(),Construct2.code(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit, Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate))))

law candidate_valid:
  (Context2.Valid<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool,Candidate.code()>)

law decoderlaw_names:
  (Law.Names(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Bool,Candidate.code(),DecoderLaw.packet()))

law user_naming:
  (Metadata.Naming<Bool,Bool,Bool,Registry.registry(),Registry.metadata()>)

law user_context:
  (Context2.Valid<Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Bool,Context.code(Bool,Bool,Empty,Symbol.Symbol,Bool,Registry.metadata())>)

law user_discipline:
  (Law.Discipline<Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Bool, Context.code(Bool,Bool,Empty,Symbol.Symbol,Bool,Registry.metadata()),Registry.registry(), Packet.packet(Bool,Bool,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Registry.metadata(),Registry.image())>)

law user_unrealized_alias:
  (Vertex.Contains(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Packet2.vertex(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Packet.packet(Bool,Bool,Empty,Symbol.Symbol,Bool,Unit,Registry.registry(),Registry.metadata(),Registry.image()),Shape.NPredefStr{}),Tags.TextValue{Name.Name{"Reserved",{==}}}))

law inclusionfixture_naming:
  (Metadata.Naming<Bool,Bool,Bool,Registry.registry(),RegistryProof.kind_metadata()>)

law inclusionfixture_name:
  (Context2.NameAt(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Bool, Context.code(Bool,Bool,Empty,Symbol.Symbol,Bool,RegistryProof.kind_metadata()),Tags.Arrow{False{}},Name.inclusion()))

law observations:
  ({Comparison.main() == [1n,1n,1n,0n,1n,0n,1n,1n,1n,1n,1n] : List<&2,Nat>})
