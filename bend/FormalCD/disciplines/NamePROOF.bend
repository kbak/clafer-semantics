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
import ./NameLAWS.bend as Laws

import ./NameFixtureBase.bend as F
import ./NameFixturePredefined.bend as P
import ./NameFixtureNegative.bend as Negative
import ./NameFixture.bend as Fixture
import ./NameCandidate.bend as Candidate
import ../../DPGraph/span/Span.bend as Raw

# [proof->req~formalcd-metamodel-examples~1]
def Laws.candidate_names():
  h => {==}

# [proof->req~formalcd-metamodel-examples~1]
def Laws.user_context():
  F.context_valid()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.predefined_context():
  P.context_valid()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.user_discipline():
  F.discipline()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.predefined_discipline():
  P.discipline()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.user_meaning():
  NameMeaning.introduce(F.Value,Empty,F.context(),F.registry(),F.packet(F.user()),F.admitted(F.user()),F.discipline())

# [proof->req~formalcd-metamodel-examples~1]
def Laws.predefined_meaning():
  NameMeaning.introduce(F.Value,Unit,P.context(),P.registry(),P.packet(),P.admitted(),P.discipline())

# [proof->req~formalcd-metamodel-examples~1]
def Laws.candidate_admitted():
  Fixture.candidate_admitted()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.repeated_names(n):
  F.repeated_names(n)

# [proof->req~formalcd-metamodel-examples~1]
def Laws.reserved_user(proof):
  Negative.rejects_reserved_user(proof)

# [proof->req~formalcd-metamodel-examples~1]
def Laws.wrong_predefined(proof):
  Negative.rejects_wrong_predefined(proof)

# [proof->req~formalcd-metamodel-examples~1]
def Laws.duplicate_identifier(proof):
  Negative.rejects_duplicate_identifier(proof)

# [proof->req~formalcd-metamodel-examples~1]
def Laws.square_admitted():
  Negative.admitted()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.square_multiplicity(proof):
  Negative.square_rejected(proof)

# [proof->req~formalcd-metamodel-examples~1]
def Laws.square_reduction_forward(a,b,red):
  Negative.reduction_forward(a,b,red)

# [proof->req~formalcd-metamodel-examples~1]
def Laws.square_reduction_backward(a,b,red):
  Negative.reduction_backward(a,b,red)

# [proof->req~formalcd-metamodel-examples~1]
def Laws.observations():
  {==}


# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.namecontext_respects(U,Id,c,valid,a,b,same):
  NameContext.respects(U,Id,c,valid,a,b,same)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.namecontext_injective(U,Id,c,valid,a,b,same):
  NameContext.injective(U,Id,c,valid,a,b,same)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.namepacket_source_law(U,p,e):
  NamePacket.source_law(U,p,e)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.namepacket_target_law(U,p,e):
  NamePacket.target_law(U,p,e)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.namepacket_valid(U,p):
  NamePacket.valid(U,p)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.namesquare_refl(U,s,t,e):
  NameSquare.refl(U,s,t,e)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.name_names(U,Id,c,r,p,proof):
  Name.names(U,Id,c,r,p,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.name_predefined_names(U,Id,c,r,p,proof):
  Name.predefined_names(U,Id,c,r,p,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.name_user_names(U,Id,c,r,p,proof):
  Name.user_names(U,Id,c,r,p,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.name_unique_identifier(U,Id,c,r,p,proof):
  Name.unique_identifier(U,Id,c,r,p,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.name_realized(U,Id,c,r,p,proof):
  Name.realized(U,Id,c,r,p,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.name_reserved(U,Id,c,r,p,proof):
  Name.reserved(U,Id,c,r,p,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.name_singleton_kind(U,Id,c,r,p,proof):
  Name.singleton_kind(U,Id,c,r,p,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.name_primitive_kind(U,Id,c,r,p,proof):
  Name.primitive_kind(U,Id,c,r,p,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.name_inclusion_names(U,Id,c,r,p,proof):
  Name.inclusion_names(U,Id,c,r,p,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.name_restriction(U,Id,c,r,p,proof):
  Name.restriction(U,Id,c,r,p,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.namemeaning_introduce(U,Id,c,r,packet,admission,proof):
  NameMeaning.introduce(U,Id,c,r,packet,admission,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.namemeaning_transport(U,Id,c,r,binding,next,same,proof):
  NameMeaning.transport(U,Id,c,r,binding,next,same,proof)

