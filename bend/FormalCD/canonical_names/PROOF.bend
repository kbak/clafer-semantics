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
import ./LAWS.bend as Laws

# [proof->req~formalcd-metamodel-realization~1]
def Laws.context_valid(V,E,F,S,Id,metadata,live):
  Context.valid(V,E,F,S,Id,metadata,live)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.packet_vertex_exact(V,E,F,S,Id,H,registry,metadata,image,n):
  Packet.vertex_exact(V,E,F,S,Id,H,registry,metadata,image,n)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.packet_edge_exact(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,e):
  Packet.edge_exact(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,e)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.packet_full_map_same(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate):
  Packet.full_map_same(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.naming_names(V,E,F,S,Id,H,registry,metadata,image):
  Naming.names(V,E,F,S,Id,H,registry,metadata,image)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.naming_predefined_names(V,E,F,S,Id,H,registry,metadata,image,naming):
  Naming.predefined_names(V,E,F,S,Id,H,registry,metadata,image,naming)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.naming_user_names(V,E,F,S,Id,H,registry,metadata,image,naming):
  Naming.user_names(V,E,F,S,Id,H,registry,metadata,image,naming)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.naming_unique_identifier(V,E,F,S,Id,H,registry,metadata,image,naming):
  Naming.unique_identifier(V,E,F,S,Id,H,registry,metadata,image,naming)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.realized_forward(V,E,F,S,Id,H,registry,metadata,image,live):
  Realized.forward(V,E,F,S,Id,H,registry,metadata,image,live)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.realized_backward(V,E,F,S,Id,H,registry,metadata,image):
  Realized.backward(V,E,F,S,Id,H,registry,metadata,image)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.reserved_forward(V,E,F,S,Id,H,registry,metadata,image,valid):
  Reserved.forward(V,E,F,S,Id,H,registry,metadata,image,valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.reserved_backward(V,E,F,S,Id,H,registry,metadata,image,valid):
  Reserved.backward(V,E,F,S,Id,H,registry,metadata,image,valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.kinds_single_forward(V,E,F,S,Id,H,registry,metadata,image,annotations,kinds):
  Kinds.single_forward(V,E,F,S,Id,H,registry,metadata,image,annotations,kinds)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.kinds_single_backward(V,E,F,S,Id,H,registry,metadata,image):
  Kinds.single_backward(V,E,F,S,Id,H,registry,metadata,image)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.kinds_domain_forward(V,E,F,S,Id,H,registry,metadata,image,annotations,kinds):
  Kinds.domain_forward(V,E,F,S,Id,H,registry,metadata,image,annotations,kinds)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.kinds_domain_backward(V,E,F,S,Id,H,registry,metadata,image):
  Kinds.domain_backward(V,E,F,S,Id,H,registry,metadata,image)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusion_inclusion_names(V,E,F,S,Id,H,registry,metadata,image,naming,live):
  Inclusion.inclusion_names(V,E,F,S,Id,H,registry,metadata,image,naming,live)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.functionpath_function_comp(U,s,m,t,f,g,live1,live2):
  FunctionPath.function_comp(U,s,m,t,f,g,live1,live2)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.functionpath_function_same(U,s,t,f,g,first,second,third,fourth):
  FunctionPath.function_same(U,s,t,f,g,first,second,third,fourth)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.functionpath_three(U,s,b,c,t,f,g,h,f1,f2,fg1,fg2):
  FunctionPath.three(U,s,b,c,t,f,g,h,f1,f2,fg1,fg2)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.square_agreement(V,E,F,S,Id,H,registry,metadata,image,inputs):
  Square.agreement(V,E,F,S,Id,H,registry,metadata,image,inputs)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.square_restriction(V,E,F,S,Id,H,registry,metadata,image,inputs):
  Square.restriction(V,E,F,S,Id,H,registry,metadata,image,inputs)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.admission_restricted(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,full):
  Admission.restricted(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,full)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.construct_discipline(V,E,F,S,Id,H,registry,metadata,image,inputs):
  Construct.discipline(V,E,F,S,Id,H,registry,metadata,image,inputs)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.construct_meaning(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,full,inputs):
  Construct.meaning(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,full,inputs)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.primary_naming():
  Primary.naming()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.primary_admitted():
  Primary.admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_context():
  Fixture.context()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_discipline():
  Fixture.discipline()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_meaning():
  Fixture.meaning()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_valid():
  Candidate.valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.decoderlaw_names():
  DecoderLaw.names()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.user_naming():
  User.naming()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.user_context():
  User.context()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.user_discipline():
  User.discipline()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.user_unrealized_alias():
  User.unrealized_alias()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusionfixture_naming():
  InclusionFixture.naming()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusionfixture_name():
  InclusionFixture.name()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observations():
  {==}
