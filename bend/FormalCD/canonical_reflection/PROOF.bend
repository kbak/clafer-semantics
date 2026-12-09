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
import ./LAWS.bend as Laws

# [proof->req~formalcd-metamodel-realization~1]
def Laws.setstatus_checked():
  SetStatus.checked()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidateadmission_arrow_valid():
  CandidateAdmission.arrow_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidateadmission_admitted():
  CandidateAdmission.admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_source_witness(f):
  IdentityLaw.source_witness(f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_candidate_total():
  IdentityLaw.candidate_total()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_actual_meaning():
  IdentityLaw.actual_meaning()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_reflected():
  IdentityLaw.reflected()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.total_arrow_transport(U,before,after,same,proof):
  Total.arrow_transport(U,before,after,same,proof)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.total_packet_total(U,packet,proof):
  Total.packet_total(U,packet,proof)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.total_packet_equal(U,packet,diagram,same):
  Total.packet_equal(U,packet,diagram,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.total_selected_equal(U,packet,binding,target,selected,same):
  Total.selected_equal(U,packet,binding,target,selected,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.total_primitive(U,diagram,binding,target,selected,equal,evidence):
  Total.primitive(U,diagram,binding,target,selected,equal,evidence)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.total_reflect(U,binding,target,selected,evidence):
  Total.reflect(U,binding,target,selected,evidence)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_introduce(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,live,support):
  Arguments.introduce(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,live,support)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_introduce_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,exact,support):
  Arguments.introduce_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,exact,support)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_reflect(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,evidence):
  Arguments.reflect(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,evidence)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_empty_arity_rejected(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,f,none,evidence):
  Arguments.empty_arity_rejected(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,f,none,evidence)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.totalfixture_empty_meaning():
  TotalFixture.empty_meaning()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.totalfixture_repeated_meaning(chosen):
  TotalFixture.repeated_meaning(chosen)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.totalfixture_recovered_exact(chosen):
  TotalFixture.recovered_exact(chosen)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.totalfixture_zero_rejected(evidence):
  TotalFixture.zero_rejected(evidence)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyfixture_collision_rejected(evidence):
  KeyFixture.collision_rejected(evidence)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyfixture_empty_separated():
  KeyFixture.empty_separated()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyfixture_repeated_separated():
  KeyFixture.repeated_separated()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyfixture_repeated_not_set(proof):
  Logic.false_true(Equal.cong(Vertex.Box<Dependent.Head<Unit,u => Bool>>,Bool,KeyFixture.position,Vertex.Box{Dependent.Head{Unit{},False{}}},Vertex.Box{Dependent.Head{Unit{},True{}}},proof(Vertex.Box{Dependent.Head{Unit{},False{}}},Vertex.Box{Dependent.Head{Unit{},True{}}},Ends.Ends{{==},{==}})))

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyfixture_occurrence_count_exact():
  KeyFixture.occurrence_count_exact()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyfixture_original_index(i):
  KeyFixture.original_index(i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyfixture_empty_arguments():
  KeyFixture.empty_arguments()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyfixture_empty_meaning():
  KeyFixture.empty_meaning()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyfixture_repeated_meaning():
  KeyFixture.repeated_meaning()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyfixture_empty_key():
  KeyFixture.empty_key()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyfixture_repeated_key():
  KeyFixture.repeated_key()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keycast_image(U,s,t,path,x):
  KeyCast.image(U,s,t,path,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keycast_align(U,s,t,first,second,x,injective):
  KeyCast.align(U,s,t,first,second,x,injective)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keycast_roundtrip(U,s,t,path,x):
  KeyCast.roundtrip(U,s,t,path,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keycast_injective(U,s,t,path,x,y):
  KeyCast.injective(U,s,t,path,x,y)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyarrow_transport(U,a,b,same,x,y):
  KeyArrow.transport(U,a,b,same,x,y)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyarrow_change_points(U,a,x,y,x2,y2,ex,ey,bags):
  KeyArrow.change_points(U,a,x,y,x2,y2,ex,ey,bags)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyarrow_aligned(U,s,t,a,b,H,I,K,J,q,r,qi,ri,center,same,x,y,first,second,bags):
  KeyArrow.aligned(U,s,t,a,b,H,I,K,J,q,r,qi,ri,center,same,x,y,first,second,bags)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyadmission_vertex_injective(U,v,valid):
  KeyAdmission.vertex_injective(U,v,valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyadmission_arrow_source(U,a,valid):
  KeyAdmission.arrow_source(U,a,valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyadmission_vertex_transport(U,v,w,same,valid):
  KeyAdmission.vertex_transport(U,v,w,same,valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyadmission_arrow_transport(U,a,b,same,valid):
  KeyAdmission.arrow_transport(U,a,b,same,valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyadmission_vertex_at(U,V,f,x,result):
  KeyAdmission.vertex_at(U,V,f,x,result)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyadmission_arrow_at(U,E,f,x,result):
  KeyAdmission.arrow_at(U,E,f,x,result)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keytransport_forward(U,n,p,q,admitted,same,proof):
  KeyTransport.forward(U,n,p,q,admitted,same,proof)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyreflection_compose_equality(U,n,p,diagram,binding,same):
  KeyReflection.compose_equality(U,n,p,diagram,binding,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyreflection_primitive(U,n,q,diagram,primitive,equal):
  KeyReflection.primitive(U,n,q,diagram,primitive,equal)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keyreflection_reflect(U,n,q,evidence):
  KeyReflection.reflect(U,n,q,evidence)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keypacketadmission_admitted(U,p,admission):
  KeyPacketAdmission.admitted(U,p,admission)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keysatisfaction_primitive(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,evidence):
  KeySatisfaction.primitive(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,evidence)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keysatisfaction_separated(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,evidence):
  KeySatisfaction.separated(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,evidence)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keysatisfaction_introduce(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,admitted,separate):
  KeySatisfaction.introduce(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,admitted,separate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keysatisfaction_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,endpoints,formulas,arguments,separate):
  KeySatisfaction.from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,endpoints,formulas,arguments,separate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observations():
  {==}
