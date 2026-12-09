import Base
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key
import ../metamodel/Fixture.bend as ShapeProof
import ../metamodel/Shape.bend as Shape
import ../realization/Arguments.bend as Original
import ../realization/Bank.bend as Bank
import ../reification/Basic.bend as Basic
import ../reification/Candidate.bend as Registry
import ../reification/Classification.bend as Classification
import ../reification/EmptyBank.bend as EmptyBank
import ../reification/Extents.bend as Extents
import ../reification/Fixture.bend as RegistryProof
import ../reification/Membership.bend as Membership
import ../reification/Reserved.bend as Reserved
import ../reification/Subset.bend as Subset
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ./Actions.bend as Actions
import ./Admission.bend as Admission
import ./Arguments.bend as Arguments
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Construct.bend as Construct
import ./Fixture.bend as Fixture
import ./Functions.bend as Functions
import ./Inclusions.bend as Inclusions
import ./Isolated.bend as Isolated
import ./Live.bend as Live
import ./Observation.bend as Observation
import ./Predefined.bend as Predefined
import ./Spans.bend as Spans
import ./LAWS.bend as Laws

# [proof->req~formalcd-metamodel-realization~1]
def Laws.spans_original_valid(U,source,target,H,span,source_valid,target_valid,live):
  Spans.original_valid(U,source,target,H,span,source_valid,target_valid,live)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.spans_original_identity(U,source,target,H,span,x,y,same):
  Spans.original_identity(U,source,target,H,span,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.spans_function_valid(U,source,target,action,source_valid,target_valid,live):
  Spans.function_valid(U,source,target,action,source_valid,target_valid,live)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.actions_class_identity(V,E,F,S,x):
  Actions.class_identity(V,E,F,S,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.actions_map_identity(V,E,F,S,x):
  Actions.map_identity(V,E,F,S,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.actions_subset_identity(A,U,predicate,embedding,x):
  Actions.subset_identity(A,U,predicate,embedding,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.actions_refine_value(V,Id,annotations,kinds,test,x):
  Actions.refine_value(V,Id,annotations,kinds,test,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.actions_refine_live(V,Id,annotations,kinds,test,live,x):
  Actions.refine_live(V,Id,annotations,kinds,test,live,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.functions_boxed_live(A,B,code,live):
  Functions.boxed_live(A,B,code,live)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.functions_names_live(V,E,Id,metadata,live):
  Functions.names_live(V,E,Id,metadata,live)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.functions_predicate_live(F,S,A,R,V,E,decode,live):
  Functions.predicate_live(F,S,A,R,V,E,decode,live)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.predefined_names_live(V,Id,H,p,label,annotations,labels,x):
  Predefined.names_live(V,Id,H,p,label,annotations,labels,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.predefined_canonical_at(V,E,Id,H,registry,metadata,image,naming,v,i,annotation,pair,admitted):
  Predefined.canonical_at(V,E,Id,H,registry,metadata,image,naming,v,i,annotation,pair,admitted)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_valid(V,E,F,S,I,eval,live):
  Arguments.valid(V,E,F,S,I,eval,live)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_exact_valid(V,E,F,S,A,R,decode,evaluate,exact):
  Arguments.exact_valid(V,E,F,S,A,R,decode,evaluate,exact)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_binding_target(V,E,F,S,A,R,decode,evaluate,exact,f,i):
  Arguments.binding_target(V,E,F,S,A,R,decode,evaluate,exact,f,i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.construct_source_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge):
  Construct.source_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.construct_target_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge):
  Construct.target_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.construct_incidence(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate):
  Construct.incidence(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.admission_arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge):
  Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs,edge)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.admission_admission(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,vertex_image,inputs):
  Admission.admission(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,vertex_image,inputs)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.admission_binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,vertex_image,inputs):
  Admission.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,vertex_image,inputs)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusions_class_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h):
  Inclusions.class_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusions_map_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h):
  Inclusions.map_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusions_inclusion_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h):
  Inclusions.inclusion_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusions_predefined_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h):
  Inclusions.predefined_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusions_singleton_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h):
  Inclusions.singleton_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusions_domain_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h):
  Inclusions.domain_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.inclusions_reserved_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h):
  Inclusions.reserved_identity(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_argument_target(f,i):
  Fixture.argument_target(f,i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_arguments():
  Fixture.arguments()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_canonical_binding():
  Fixture.canonical_binding()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_formula_valid(f):
  Fixture.formula_valid(f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_bank():
  Fixture.bank()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_repeated_distinct(same):
  Fixture.repeated_distinct(same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_repeated_targets():
  Fixture.repeated_targets()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_name_arrows_distinct(same):
  Fixture.name_arrows_distinct(same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.isolated_naming():
  Isolated.naming()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.isolated_bank():
  Isolated.bank()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.isolated_binding():
  Isolated.binding()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.isolated_canonical_name():
  Isolated.canonical_name()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.isolated_name_target():
  Isolated.name_target()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.isolated_singleton_target():
  Isolated.singleton_target()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.isolated_empty_arguments(h):
  Isolated.empty_arguments(h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_binding():
  Candidate.binding()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observations():
  {==}
