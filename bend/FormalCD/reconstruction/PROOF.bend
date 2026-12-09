import Base
import ./Representation.bend as Representation
import ./Decode.bend as Decode
import ./Membership.bend as Membership
import ./Typed.bend as Typed
import ./Same.bend as Same
import ../canonical_arities/Packet.bend as Packet
import ../canonical_arities/Descriptor.bend as Descriptor
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_names/Context.bend as NameContext
import ../disciplines/FiberContext.bend as Context
import ../disciplines/FiberDescriptor.bend as FiberDescriptor
import ../disciplines/ArityPacket.bend as ArityPacket
import ../encoding/Construct.bend as Encoding
import ../realization/Bank.bend as Bank
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Metadata
import ../structure/Raw.bend as Raw
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as Equality
import ../reification/Tags.bend as Tags
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/referent/Image.bend as Image
import ./Canonical.bend as Canonical
import ./Roundtrip.bend as Roundtrip
import ./Full.bend as Full
import ./Observe.bend as Observe
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../canonical_model/Fixture.bend as Models
import ../canonical_model/FixtureResources.bend as Resources
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_model/Source.bend as ModelSource
import ../canonical_reflection/KeyFixture.bend as Prior
import ../canonical_restrictions/Fixture.bend as Syntax
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./FixtureBank.bend as Bank2
import ./Observation.bend as Observation
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_roundtrip(describe,selected):
  Fixture.repeated_roundtrip(describe,selected)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixturebank_respects(F,decode):
  Bank2.respects(F,decode)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixturebank_empty_exact():
  Bank2.empty_exact()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixturebank_repeated_exact():
  Bank2.repeated_exact()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixturebank_zero_exact():
  Bank2.zero_exact()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixturebank_collision_exact():
  Bank2.collision_exact()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observation_chosen(f):
  Observation.chosen(f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observation_isolated_exact(f):
  Observation.isolated_exact(f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observation_occurrence_count_exact():
  Observation.occurrence_count_exact()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observation_duplicate_class_names():
  Observation.duplicate_class_names()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observation_duplicate_map_names():
  Observation.duplicate_map_names()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observation_actual_mode(e):
  Observation.actual_mode(e)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_empty_roundtrip(describe,selected):
  Fixture.empty_roundtrip(describe,selected)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_repeated_roundtrip(describe,selected):
  Fixture.repeated_roundtrip(describe,selected)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_zero_roundtrip(describe,selected):
  Fixture.zero_roundtrip(describe,selected)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_collision_roundtrip(describe,selected):
  Fixture.collision_roundtrip(describe,selected)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_candidate_valid(describe,selected):
  Fixture.candidate_valid(describe,selected)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_candidate_metadata(describe,selected):
  Fixture.candidate_metadata(describe,selected)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_zero_not_model(describe,model):
  Fixture.zero_not_model(describe,model)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_collision_not_model(describe,model):
  Fixture.collision_not_model(describe,model)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observations():
  {==}


# [proof->req~formalcd-metamodel-realization~1]
def Laws.representation_restriction(U,Id,S,A,R,V,E,g,m,c,p,d,mode,valid):
  Representation.restriction(U,Id,S,A,R,V,E,g,m,c,p,d,mode,valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.membership_transport(U,S,A,R,V,E,packet,descriptor,first,second,same,member):
  Membership.transport(U,S,A,R,V,E,packet,descriptor,first,second,same,member)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.membership_respects(U,S,A,R,V,E,packet,descriptor):
  Membership.respects(U,S,A,R,V,E,packet,descriptor)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.membership_selected(U,S,A,R,V,E,packet,descriptor,object,candidate,selected):
  Membership.selected(U,S,A,R,V,E,packet,descriptor,object,candidate,selected)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.typed_transport(S,A,R,V,E,P,first,second,ext,same,proof):
  Typed.transport(S,A,R,V,E,P,first,second,ext,same,proof)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.decode_mode_exact(U,Id,S,A,R,V,E,context,modes):
  Decode.mode_exact(U,Id,S,A,R,V,E,context,modes)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.canonical_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe,selected,endpoints):
  Canonical.valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe,selected,endpoints)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.canonical_candidate_roundtrip(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,f):
  Canonical.candidate_roundtrip(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.canonical_class_names(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe):
  Canonical.class_names(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.canonical_map_names(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe):
  Canonical.map_names(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.canonical_identifiers(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe):
  Canonical.identifiers(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.canonical_modes(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe):
  Canonical.modes(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.roundtrip_sound(V,E,F,S,A,R,shape,decode,evaluate,arity,P,registered,ext,symbol,binding,declared):
  Roundtrip.sound(V,E,F,S,A,R,shape,decode,evaluate,arity,P,registered,ext,symbol,binding,declared)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.roundtrip_complete(V,E,F,S,A,R,shape,decode,evaluate,arity,P,live,covers,symbol,binding,declared):
  Roundtrip.complete(V,E,F,S,A,R,shape,decode,evaluate,arity,P,live,covers,symbol,binding,declared)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.full_roundtrip(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe,arity,P,selected,endpoints,ext,bank):
  Full.roundtrip(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,describe,arity,P,selected,endpoints,ext,bank)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observe_shape_exact(U,Id,S,A,R,V,E,code,valid):
  Observe.shape_exact(U,Id,S,A,R,V,E,code,valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observe_metadata_exact(U,Id,S,A,R,V,E,code,valid):
  Observe.metadata_exact(U,Id,S,A,R,V,E,code,valid)
