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
import ./LAWS.bend as Laws

# [proof->req~formalcd-metamodel-realization~1]
def Laws.context_valid(V,E,F,S):
  Context.valid(V,E,F,S)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.packet_vertex_exact(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,n):
  Packet.vertex_exact(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,n)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.packet_edge_exact(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,e):
  Packet.edge_exact(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate,e)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.packet_full_map_same(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate):
  Packet.full_map_same(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.occurrence_coherent(A,B,I,code,a,f,g,same):
  Occurrence.coherent(A,B,I,code,a,f,g,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.occurrence_injective(A,B,I,code,a,f,g,same):
  Occurrence.injective(A,B,I,code,a,f,g,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.occurrence_backward_index(A,B,I,code,a,i):
  Occurrence.backward_index(A,B,I,code,a,i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.occurrence_roundtrip(A,B,I,code,a,fiber):
  Occurrence.roundtrip(A,B,I,code,a,fiber)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.occurrence_target_action(A,B,I,eval,a,fiber):
  Occurrence.target_action(A,B,I,eval,a,fiber)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_span_exact(F,E,I,eval):
  Fiber.span_exact(F,E,I,eval)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_unpack_pack(F,I,h):
  Fiber.unpack_pack(F,I,h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_pack_unpack(F,I,h):
  Fiber.pack_unpack(F,I,h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_unpack_pack_box(F,I,h):
  Fiber.unpack_pack_box(F,I,h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_pack_unpack_box(F,I,h):
  Fiber.pack_unpack_box(F,I,h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_occurrence(F,E,I,eval,f,fiber):
  Fiber.occurrence(F,E,I,eval,f,fiber)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_coherent(F,E,I,eval,f,l,m,same):
  Fiber.coherent(F,E,I,eval,f,l,m,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_injective(F,E,I,eval,f,l,m,same):
  Fiber.injective(F,E,I,eval,f,l,m,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_backward_index(F,E,I,eval,f,i):
  match f:
    case Vertex.Box{x}:
      match i:
        case Vertex.Box{e}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_roundtrip(F,E,I,eval,f,fiber):
  Fiber.roundtrip(F,E,I,eval,f,fiber)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_target_action(F,E,I,eval,f,fiber):
  Fiber.target_action(F,E,I,eval,f,fiber)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.structural_classes(V,E,F,S,A,R,shape,decode,evaluate):
  Structural.classes(V,E,F,S,A,R,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.structural_maps(V,E,F,S,A,R,shape,decode,evaluate):
  Structural.maps(V,E,F,S,A,R,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.structural_symbols(V,E,F,S,A,R,shape,decode,evaluate):
  Structural.symbols(V,E,F,S,A,R,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.structural_sources(V,E,F,S,A,R,shape,decode,evaluate):
  Structural.sources(V,E,F,S,A,R,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.structural_targets(V,E,F,S,A,R,shape,decode,evaluate):
  Structural.targets(V,E,F,S,A,R,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.structural_admitted(V,E,F,S,A,R,shape,decode,evaluate,endpoints,formulas,arguments):
  Structural.admitted(V,E,F,S,A,R,shape,decode,evaluate,endpoints,formulas,arguments)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.descriptor_selected(V,E,F,S,A,R,shape,decode,evaluate,f,c,same):
  Descriptor.selected(V,E,F,S,A,R,shape,decode,evaluate,f,c,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.descriptor_backward(V,E,F,S,A,R,shape,decode,evaluate,f):
  Descriptor.backward(V,E,F,S,A,R,shape,decode,evaluate,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.descriptor_injective(V,E,F,S,A,R,shape,decode,evaluate,f):
  Descriptor.injective(V,E,F,S,A,R,shape,decode,evaluate,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.descriptor_coherent(V,E,F,S,A,R,shape,decode,evaluate,f):
  Descriptor.coherent(V,E,F,S,A,R,shape,decode,evaluate,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.formulaproof_forward(V,E,F,S,A,R,shape,decode,evaluate,f,c,same,exact):
  FormulaProof.forward(V,E,F,S,A,R,shape,decode,evaluate,f,c,same,exact)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.formulaproof_predicate(V,E,F,S,A,R,shape,decode,evaluate,f,c,same,l):
  FormulaProof.predicate(V,E,F,S,A,R,shape,decode,evaluate,f,c,same,l)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.formulaproof_valid(V,E,F,S,A,R,shape,decode,evaluate,arity,f,c,same,valid,exact):
  FormulaProof.valid(V,E,F,S,A,R,shape,decode,evaluate,arity,f,c,same,valid,exact)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.formulaproof_observed(V,E,F,S,A,R,shape,decode,evaluate,arity,f,live,admitted,exact):
  FormulaProof.observed(V,E,F,S,A,R,shape,decode,evaluate,arity,f,live,admitted,exact)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.construct_discipline(V,E,F,S,A,R,shape,decode,evaluate,arity,inputs):
  Construct.discipline(V,E,F,S,A,R,shape,decode,evaluate,arity,inputs)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.construct_selected_meaning(V,E,F,S,A,R,shape,decode,evaluate,arity,Id,names,describe,selected,inputs):
  Construct.selected_meaning(V,E,F,S,A,R,shape,decode,evaluate,arity,Id,names,describe,selected,inputs)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.construct_full_meaning(V,E,F,S,A,R,shape,decode,evaluate,arity,Id,H,registry,metadata,image,names,describe,selected,inputs):
  Construct.full_meaning(V,E,F,S,A,R,shape,decode,evaluate,arity,Id,H,registry,metadata,image,names,describe,selected,inputs)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiberdescription_represented(U,S,A,R,V,E,arity,target,context,p,d,f,valid):
  FiberDescription.represented(U,S,A,R,V,E,arity,target,context,p,d,f,valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiberdescription_missing_rejected(U,S,A,R,V,E,arity,target,context,p,f,valid):
  FiberDescription.missing_rejected(U,S,A,R,V,E,arity,target,context,p,f,valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fibercontext_unique(U,Id,S,A,R,V,E,c,p,d,e,first,second):
  FiberContext.unique(U,Id,S,A,R,V,E,c,p,d,e,first,second)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fibercontext_transport(U,Id,S,A,R,V,E,c,p,q,path,d,selected):
  FiberContext.transport(U,Id,S,A,R,V,E,c,p,q,path,d,selected)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fibermeaning_introduce(U,Id,S,A,R,V,E,arity,target,c,packet,descriptor,selected,context,proof):
  FiberMeaning.introduce(U,Id,S,A,R,V,E,arity,target,c,packet,descriptor,selected,context,proof)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fibermeaning_transport(U,Id,S,A,R,V,E,arity,target,c,binding,next,same,proof):
  FiberMeaning.transport(U,Id,S,A,R,V,E,arity,target,c,binding,next,same,proof)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fibermeaning_selected_witness(U,Id,S,A,R,V,E,arity,target,c,binding,evidence):
  FiberMeaning.selected_witness(U,Id,S,A,R,V,E,arity,target,c,binding,evidence)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_discipline():
  Fixture.discipline()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_formula(f):
  Fixture.formula(f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_recovered_exact(i):
  Fixture.recovered_exact(i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_repeated_targets():
  Fixture.repeated_targets()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_isolated_discipline():
  Fixture.isolated_discipline()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_isolated_exact(n):
  Fixture.isolated_exact(n)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_isolated_empty(n,l):
  Fixture.isolated_empty(n,l)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_zero_complete(n,l):
  Fixture.zero_complete(n,l)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_original_keys_distinct(same):
  Fixture.original_keys_distinct(same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_collapsed_not_injective(proof):
  Fixture.original_keys_distinct(proof(Fixture.link(False{}),Fixture.link(True{}),Vertex.Box{False{}},Vertex.Box{False{}},{==},{==},{==}))

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_wrong_target_rejected(valid):
  Fixture.wrong_target_rejected(valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_missing_candidate_rejected(valid):
  Fixture.missing_candidate_rejected(valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_missing_index_rejected(valid):
  Fixture.missing_index_rejected(valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.indexlaw_candidate_injective(f):
  IndexLaw.candidate_injective(f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.indexlaw_candidate_coherent(f):
  IndexLaw.candidate_coherent(f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.indexlaw_candidate_action(i):
  IndexLaw.candidate_action(i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observations():
  {==}
