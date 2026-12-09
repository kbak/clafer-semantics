import Base
import ./NameContext.bend as NameContext
import ./NamePacket.bend as NamePacket
import ./NameSquare.bend as NameSquare
import ./Name.bend as Name
import ./NameMeaning.bend as NameMeaning
import ./NameContext.bend as Context
import ./NamePacket.bend as Packet
import ./NameSquare.bend as Square
import ../metamodel/Shape.bend as Shape
import ../structure/Name.bend as NameText
import ../structure/Metadata.bend as Registry
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as EdgePacket

import ./NameFixtureBase.bend as F
import ./NameFixturePredefined.bend as P
import ./NameFixtureNegative.bend as Negative
import ./NameFixture.bend as Fixture
import ./NameCandidate.bend as Candidate
import ../../DPGraph/span/Span.bend as Raw

law candidate_names:
  (Name.Names(F.Value,Empty,F.context(),F.packet(Candidate.chosen_name())))

law user_context:
  (Context.Valid<F.Value,Empty,F.context()>)

law predefined_context:
  (Context.Valid<F.Value,Unit,P.context()>)

law user_discipline:
  (Name.Discipline<F.Value,Empty,F.context(),F.registry(),F.packet(F.user())>)

law predefined_discipline:
  (Name.Discipline<F.Value,Unit,P.context(),P.registry(),P.packet()>)

law user_meaning:
  (NameMeaning.Meaning(F.Value,Empty,F.context(),F.registry(),Packet.code(F.Value,F.packet(F.user()))))

law predefined_meaning:
  (NameMeaning.Meaning(F.Value,Unit,P.context(),P.registry(),Packet.code(F.Value,P.packet())))

law candidate_admitted:
  (Ambient.Valid(F.Value,Shape.NameNode,Shape.NameEdge,Shape.name_shape(),Packet.code(F.Value,F.packet(Candidate.chosen_name()))))

law repeated_names:
  for +n: Nat
  (Name.LinkName(F.Value,Empty,F.context(),Packet.edge(F.Value,F.packet(F.user()),Shape.NName{}),Vertex.Box{n}))

law reserved_user:
  for proof: Name.UserNames(F.Value,Unit,Negative.reserved_user(),P.registry(),P.packet())
  (Empty)

law wrong_predefined:
  for proof: Name.PredefinedNames(F.Value,Unit,Negative.wrong_predefined(),P.registry(),P.packet())
  (Empty)

law duplicate_identifier:
  for proof: Name.UniqueIdentifier(F.Value,Unit,P.context(),F.packet(F.canonical()))
  (Empty)

law square_admitted:
  (Ambient.Valid(F.Value,Shape.NameNode,Shape.NameEdge,Shape.name_shape(),Packet.code(F.Value,Negative.packet())))

law square_multiplicity:
  for proof: Square.Restriction(F.Value,Negative.packet())
  (Empty)

law square_reduction_forward:
  for -a: Vertex.Box<Unit>
  for -b: Vertex.Box<Unit>
  for red: Raw.Red(Vertex.Box<Unit>,Vertex.Box<Unit>,P.H3(),P.q3(),a,b)
  (Raw.Red(Vertex.Box<Unit>,Vertex.Box<Unit>,Negative.bad_head(),Negative.bad_span(),a,b))

law square_reduction_backward:
  for -a: Vertex.Box<Unit>
  for -b: Vertex.Box<Unit>
  for red: Raw.Red(Vertex.Box<Unit>,Vertex.Box<Unit>,Negative.bad_head(),Negative.bad_span(),a,b)
  (Raw.Red(Vertex.Box<Unit>,Vertex.Box<Unit>,P.H3(),P.q3(),a,b))

law observations:
  ({Fixture.observations() == [4n,5n,6n,0n,1n] : List<Nat>})


law namecontext_respects:
  for -U: Data
  for -Id: Data
  for +c: NameContext.Code<U,Id>
  for valid: NameContext.Valid<U,Id,c>
  for +a: NameText.Name
  for +b: NameText.Name
  for same: NameText.Same(a,b)
  (NameContext.TextEqual(U,Id,c,a,b))

law namecontext_injective:
  for -U: Data
  for -Id: Data
  for +c: NameContext.Code<U,Id>
  for valid: NameContext.Valid<U,Id,c>
  for +a: NameText.Name
  for +b: NameText.Name
  for same: NameContext.TextEqual(U,Id,c,a,b)
  (NameText.Same(a,b))

law namepacket_source_law:
  for -U: Data
  for +p: NamePacket.Code<U>
  for +e: Shape.NameEdge
  ({Arrow.source(U,NamePacket.edge(U,p,e)) == NamePacket.vertex(U,p,Shape.name_source(e)) : Vertex.Code<U>})

law namepacket_target_law:
  for -U: Data
  for +p: NamePacket.Code<U>
  for +e: Shape.NameEdge
  ({Arrow.target(U,NamePacket.edge(U,p,e)) == NamePacket.vertex(U,p,Shape.name_target(e)) : Vertex.Code<U>})

law namepacket_valid:
  for -U: Data
  for +p: NamePacket.Code<U>
  (Graph.Valid(Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>,Shape.name_shape(),
      Graph.Shape{Fn.Code{Arrow.source(U)},Fn.Code{Arrow.target(U)}},NamePacket.code(U,p)))

law namesquare_refl:
  for -U: Data
  for +s: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for e: EdgePacket.Edge<U,s,t>
  (NameSquare.Same(U,s,t,e,e))

law name_names:
  for -U: Data
  for -Id: Data
  for +c: Context.Code<U,Id>
  for +r: Registry.Registry<Id>
  for +p: Packet.Code<U>
  for proof: Name.Discipline<U,Id,c,r,p>
  (Name.Names(U,Id,c,p))

law name_predefined_names:
  for -U: Data
  for -Id: Data
  for +c: Context.Code<U,Id>
  for +r: Registry.Registry<Id>
  for +p: Packet.Code<U>
  for proof: Name.Discipline<U,Id,c,r,p>
  (Name.PredefinedNames(U,Id,c,r,p))

law name_user_names:
  for -U: Data
  for -Id: Data
  for +c: Context.Code<U,Id>
  for +r: Registry.Registry<Id>
  for +p: Packet.Code<U>
  for proof: Name.Discipline<U,Id,c,r,p>
  (Name.UserNames(U,Id,c,r,p))

law name_unique_identifier:
  for -U: Data
  for -Id: Data
  for +c: Context.Code<U,Id>
  for +r: Registry.Registry<Id>
  for +p: Packet.Code<U>
  for proof: Name.Discipline<U,Id,c,r,p>
  (Name.UniqueIdentifier(U,Id,c,p))

law name_realized:
  for -U: Data
  for -Id: Data
  for +c: Context.Code<U,Id>
  for +r: Registry.Registry<Id>
  for +p: Packet.Code<U>
  for proof: Name.Discipline<U,Id,c,r,p>
  (Name.RealizedForward(U,Id,c,p) & Name.RealizedBackward(U,Id,c,p))

law name_reserved:
  for -U: Data
  for -Id: Data
  for +c: Context.Code<U,Id>
  for +r: Registry.Registry<Id>
  for +p: Packet.Code<U>
  for proof: Name.Discipline<U,Id,c,r,p>
  (Name.ReservedForward(U,Id,c,r,p) & Name.ReservedBackward(U,Id,c,r,p))

law name_singleton_kind:
  for -U: Data
  for -Id: Data
  for +c: Context.Code<U,Id>
  for +r: Registry.Registry<Id>
  for +p: Packet.Code<U>
  for proof: Name.Discipline<U,Id,c,r,p>
  (Name.KindForward(U,Id,c,r,p,Shape.NSing{},Registry.Singleton{}) & Name.KindBackward(U,Id,c,r,p,Shape.NSing{},Registry.Singleton{}))

law name_primitive_kind:
  for -U: Data
  for -Id: Data
  for +c: Context.Code<U,Id>
  for +r: Registry.Registry<Id>
  for +p: Packet.Code<U>
  for proof: Name.Discipline<U,Id,c,r,p>
  (Name.KindForward(U,Id,c,r,p,Shape.NDom{},Registry.Primitive{}) & Name.KindBackward(U,Id,c,r,p,Shape.NDom{},Registry.Primitive{}))

law name_inclusion_names:
  for -U: Data
  for -Id: Data
  for +c: Context.Code<U,Id>
  for +r: Registry.Registry<Id>
  for +p: Packet.Code<U>
  for proof: Name.Discipline<U,Id,c,r,p>
  (Name.InclusionNames(U,Id,c,p))

law name_restriction:
  for -U: Data
  for -Id: Data
  for +c: Context.Code<U,Id>
  for +r: Registry.Registry<Id>
  for +p: Packet.Code<U>
  for proof: Name.Discipline<U,Id,c,r,p>
  (Square.Restriction(U,p))

law namemeaning_introduce:
  for -U: Data
  for -Id: Data
  for +c: Context.Code<U,Id>
  for +r: Registry.Registry<Id>
  for +packet: Packet.Code<U>
  for admission: Ambient.Valid(U,Shape.NameNode,Shape.NameEdge,Shape.name_shape(),Packet.code(U,packet))
  for proof: Name.Discipline<U,Id,c,r,packet>
  (NameMeaning.Meaning(U,Id,c,r,Packet.code(U,packet)))

law namemeaning_transport:
  for -U: Data
  for -Id: Data
  for +c: Context.Code<U,Id>
  for +r: Registry.Registry<Id>
  for +binding: Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>>
  for +next: Graph.Code<Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>>
  for same: Graph.Same(Shape.NameNode,Shape.NameEdge,Vertex.Code<U>,Arrow.Code<U>,binding,next)
  for proof: NameMeaning.Meaning(U,Id,c,r,binding)
  (NameMeaning.Meaning(U,Id,c,r,next))

