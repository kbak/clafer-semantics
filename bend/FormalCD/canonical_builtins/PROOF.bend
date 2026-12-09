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
import ./LAWS.bend as Laws

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixturebase_arrow_valid():
  FixtureBase.arrow_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixturebase_vertex_valid(v):
  FixtureBase.vertex_valid(v)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixturebase_admitted():
  FixtureBase.admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixturebase_candidate_total():
  FixtureBase.candidate_total()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixturebase_candidate_single():
  FixtureBase.candidate_single()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixturebase_candidate_set():
  FixtureBase.candidate_set()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_candidate_literal(v):
  IdentityLaw.candidate_literal(v)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_vertex_exact(v):
  IdentityLaw.vertex_exact(v)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_target_exact(v):
  IdentityLaw.target_exact(v)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_candidate_inclusion():
  IdentityLaw.candidate_inclusion()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_singleton_exact():
  Fixture.singleton_exact()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_domain_exact():
  Fixture.domain_exact()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_pred_total():
  Fixture.pred_total()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_partitions():
  Fixture.partitions()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.packet_vertex_exact(U,arrow,x):
  Packet.vertex_exact(U,arrow,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.packet_edge_exact(U,arrow,x):
  Packet.edge_exact(U,arrow,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.packet_map_valid(U,arrow):
  Packet.map_valid(U,arrow)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.packet_admitted(U,arrow,vertices,valid):
  Packet.admitted(U,arrow,vertices,valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.packet_binding_vertex(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge,x):
  Packet.binding_vertex(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.packet_binding_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge):
  Packet.binding_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.packet_vertices(U,arrow,valid):
  Packet.vertices(U,arrow,valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.unary_function_total(U,s,t,f):
  Unary.function_total(U,s,t,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.unary_function_single(U,s,t,f):
  Unary.function_single(U,s,t,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.unary_function_set(U,s,t,f):
  Unary.function_set(U,s,t,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.unary_total(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which):
  Unary.total(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.unary_single(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which):
  Unary.single(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.unary_set(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which):
  Unary.set(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.unary_total_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,vertices,admitted):
  Unary.total_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,vertices,admitted)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.unary_single_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,vertices,admitted):
  Unary.single_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,vertices,admitted)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.unary_set_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,vertices,admitted):
  Unary.set_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,vertices,admitted)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.unary_total_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,inputs0,inputs1):
  Unary.total_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,inputs0,inputs1)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.unary_single_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,inputs0,inputs1):
  Unary.single_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,inputs0,inputs1)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.unary_set_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,inputs0,inputs1):
  Unary.set_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,inputs0,inputs1)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusions_literal_at(U,arrow,h,same):
  Inclusions.literal_at(U,arrow,h,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusions_function(U,s,t,f,admitted,literal):
  Inclusions.function(U,s,t,f,admitted,literal)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusions_inclusion(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,admitted):
  Inclusions.inclusion(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,admitted)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusions_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,vertices,admitted,live):
  Inclusions.meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,vertices,admitted,live)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusions_inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,inputs0,inputs1,inputs2):
  Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,inputs0,inputs1,inputs2)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.subclass_refine_same(V,Id,p,k,test,x,y,annotations,same):
  Subclass.refine_same(V,Id,p,k,test,x,y,annotations,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.subclass_preimages(V,E,Id,registry,metadata,kinds,annotations,refinement,x):
  Subclass.preimages(V,E,Id,registry,metadata,kinds,annotations,refinement,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.subclass_apart(V,E,Id,registry,metadata,kinds,annotations,x,y,same):
  Subclass.apart(V,E,Id,registry,metadata,kinds,annotations,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.subclass_singles_live(V,E,Id,registry,metadata,annotations):
  Subclass.singles_live(V,E,Id,registry,metadata,annotations)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.subclass_domains_live(V,E,Id,registry,metadata,annotations):
  Subclass.domains_live(V,E,Id,registry,metadata,annotations)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_classifiers_preimages(V,E,F,S,c):
  Partitions.classifiers_preimages(V,E,F,S,c)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_classifiers_cover(V,E,F,S):
  Partitions.classifiers_cover(V,E,F,S)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_classifiers_apart(V,E,F,S,v,e,same):
  Partitions.classifiers_apart(V,E,F,S,v,e,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_classifiers_disjoint(V,E,F,S):
  Partitions.classifiers_disjoint(V,E,F,S)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_classifiers_admitted(V,E,F,S):
  Partitions.classifiers_admitted(V,E,F,S)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_predefined_cover(V,E,F,S,Id,registry,metadata,kinds,annotations,refinement):
  Partitions.predefined_cover(V,E,F,S,Id,registry,metadata,kinds,annotations,refinement)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_predefined_disjoint(V,E,F,S,Id,registry,metadata,kinds,annotations):
  Partitions.predefined_disjoint(V,E,F,S,Id,registry,metadata,kinds,annotations)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_predefined_admitted(V,E,F,S,Id,registry,metadata,annotations):
  Partitions.predefined_admitted(V,E,F,S,Id,registry,metadata,annotations)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_classifiers_vertex_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,x):
  Partitions.classifiers_vertex_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_classifiers_edge_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,i):
  Partitions.classifiers_edge_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_classifiers_binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate):
  Partitions.classifiers_binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_classifiers_cover_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate):
  Partitions.classifiers_cover_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_classifiers_disjoint_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate):
  Partitions.classifiers_disjoint_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_predefined_vertex_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,x):
  Partitions.predefined_vertex_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_predefined_edge_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,i):
  Partitions.predefined_edge_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_predefined_binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate):
  Partitions.predefined_binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_predefined_cover_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,kinds,annotations,refinement,admission_annotations):
  Partitions.predefined_cover_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,kinds,annotations,refinement,admission_annotations)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.partitions_predefined_disjoint_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,kinds,annotations,admission_annotations):
  Partitions.predefined_disjoint_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,kinds,annotations,admission_annotations)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.pairin_cover(U,left,right,center,f,g,preimages):
  PairIn.cover(U,left,right,center,f,g,preimages)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.pairin_disjoint(U,left,right,center,f,g,apart):
  PairIn.disjoint(U,left,right,center,f,g,apart)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.pairin_admitted(U,left,right,center,f,g,vertices,arrows):
  PairIn.admitted(U,left,right,center,f,g,vertices,arrows)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.pairin_admitted_codes(U,left,right,center,f,g,vertices,arrows):
  PairIn.admitted_codes(U,left,right,center,f,g,vertices,arrows)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.extended_inclusion(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,which,inputs0,inputs1,inputs2):
  Extended.inclusion(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,which,inputs0,inputs1,inputs2)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.extended_total(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,which,inputs0,inputs1):
  Extended.total(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,which,inputs0,inputs1)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.extended_single(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,which,inputs0,inputs1):
  Extended.single(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,which,inputs0,inputs1)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.extended_set(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,which,inputs0,inputs1):
  Extended.set(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,which,inputs0,inputs1)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.extended_classifiers_cover(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context):
  Extended.classifiers_cover(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.extended_classifiers_disjoint(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context):
  Extended.classifiers_disjoint(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.extended_predefined_cover(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,kinds,annotations,refinement,admission_annotations):
  Extended.predefined_cover(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,kinds,annotations,refinement,admission_annotations)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.extended_predefined_disjoint(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,kinds,annotations,admission_annotations):
  Extended.predefined_disjoint(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,kinds,annotations,admission_annotations)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observations():
  {==}
