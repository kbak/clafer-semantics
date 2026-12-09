import Base
import ../../DPGraph/pushout/Bank.bend as Bank
import ../../DPGraph/referent/Endpoint.bend as Endpoint
import ../../DPGraph/referent/Graph.bend as Referent
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../structure/Arrow.bend as Arrow
import ../structure/Fixture.bend as Old
import ../structure/Metadata.bend as StructureMetadata
import ../structure/Name.bend as Name
import ../structure/Raw.bend as FormalRaw
import ../structure/Supported.bend as Supported
import ../vocabulary/Builtins.bend as Builtins
import ../vocabulary/Code.bend as Vocabulary
import ./Candidate.bend as Candidate
import ./Defaults.bend as Defaults
import ./Fixture.bend as Fixture
import ./Metadata.bend as Metadata
import ./Naming.bend as Naming
import ./Raw.bend as Raw
import ./Representative.bend as Representative
import ./Value.bend as Value
import ./LAWS.bend as Laws

# [proof->req~formalcd-referent-descent~1]
def Laws.candidate_class_labels():
  Fixture.actual_labels(False{})

# [proof->req~formalcd-referent-descent~1]
def Laws.value_realizes(A,B,H,M,image,values,representatives,live):
  Value.realizes(A,B,H,M,image,values,representatives,live)

# [proof->req~formalcd-referent-descent~1]
def Laws.value_labeling(A,B,H,M,O,referents,image,values,observation,valid,compatible):
  Value.labeling(A,B,H,M,O,referents,image,values,observation,valid,compatible)

# [proof->req~formalcd-referent-descent~1]
def Laws.value_labeling_same(A,B,H,M,O,referents,image,values,observation,valid,compatible):
  Value.labeling_same(A,B,H,M,O,referents,image,values,observation,valid,compatible)

# [proof->req~formalcd-referent-descent~1]
def Laws.value_representative_independent(A,B,H,M,O,referents,image,values,observation,factor,compatible,x,y,same):
  Value.representative_independent(A,B,H,M,O,referents,image,values,observation,factor,compatible,x,y,same)

# [proof->req~formalcd-referent-descent~1]
def Laws.metadata_labeling(V,E,CV,CE,UV,UE,Id,fv,fe,vertices,edges,metadata,inputs,compatible):
  Metadata.labeling(V,E,CV,CE,UV,UE,Id,fv,fe,vertices,edges,metadata,inputs,compatible)

# [proof->req~formalcd-referent-descent~1]
def Laws.metadata_annotation_observation(V,E,CV,UV,Id,O,vertices,metadata,observe,v,same):
  Metadata.annotation_observation(V,E,CV,UV,Id,O,vertices,metadata,observe,v,same)

# [proof->req~formalcd-referent-descent~1]
def Laws.naming_canonical(V,E,CV,CE,UV,UE,Id,vertices,edges,registry,metadata,rule,live,u,i,given):
  Naming.canonical(V,E,CV,CE,UV,UE,Id,vertices,edges,registry,metadata,rule,live,u,i,given)

# [proof->req~formalcd-referent-descent~1]
def Laws.naming_user(V,E,CV,CE,UV,UE,Id,vertices,edges,registry,metadata,rule,live,u,given):
  Naming.user(V,E,CV,CE,UV,UE,Id,vertices,edges,registry,metadata,rule,live,u,given)

# [proof->req~formalcd-referent-descent~1]
def Laws.naming_inclusion(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata,rule,live,e,given):
  Naming.inclusion(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata,rule,live,e,given)

# [proof->req~formalcd-referent-descent~1]
def Laws.naming_unique(V,E,CV,CE,UV,UE,Id,fv,vertices,edges,metadata,rule,first,second,labels,u,w,i,hu,hw):
  Naming.unique(V,E,CV,CE,UV,UE,Id,fv,vertices,edges,metadata,rule,first,second,labels,u,w,i,hu,hw)

# [proof->req~formalcd-referent-descent~1]
def Laws.naming_descend(V,E,CV,CE,UV,UE,Id,fv,fe,vertices,edges,registry,metadata,inputs,source):
  Naming.descend(V,E,CV,CE,UV,UE,Id,fv,fe,vertices,edges,registry,metadata,inputs,source)

# [proof->req~formalcd-referent-descent~1]
def Laws.defaults_transfer(S,A,R,V,E,W,F,J,bank,p,project,source,target,map,edge,h,image_eq,member,project_live,map_live):
  Defaults.transfer(S,A,R,V,E,W,F,J,bank,p,project,source,target,map,edge,h,image_eq,member,project_live,map_live)

# [proof->req~formalcd-referent-descent~1]
def Laws.defaults_descend(S,A,R,arity,include,V,E,CV,CE,W,F,J,Id,vocabulary,source,metadata,fe,vertices,edges,bank,inputs,defaults):
  Defaults.descend(S,A,R,arity,include,V,E,CV,CE,W,F,J,Id,vocabulary,source,metadata,fe,vertices,edges,bank,inputs,defaults)

# [proof->req~formalcd-referent-descent~1]
def Laws.raw_raw(S,A,R,arity,V,E,CV,CE,W,F,J,Id,source,metadata,vertices,edges,bank,target_live,translated_valid):
  Raw.raw(S,A,R,arity,V,E,CV,CE,W,F,J,Id,source,metadata,vertices,edges,bank,target_live,translated_valid)

# [proof->req~formalcd-referent-descent~1]
def Laws.raw_build(S,A,R,arity,include,V,E,CV,CE,W,F,J,Id,vocabulary,registry,source,metadata,fv,fe,vertices,edges,bank,supported,signature,original_valid,graph_inputs,target_live,compatible,naming_inputs,source_naming,default_inputs,source_defaults):
  Raw.build(S,A,R,arity,include,V,E,CV,CE,W,F,J,Id,vocabulary,registry,source,metadata,fv,fe,vertices,edges,bank,supported,signature,original_valid,graph_inputs,target_live,compatible,naming_inputs,source_naming,default_inputs,source_defaults)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_vertices_valid():
  Fixture.vertices_valid()

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_edges_valid():
  Fixture.edges_valid()

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_label_valid():
  Fixture.label_valid()

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_used_valid():
  Fixture.used_valid()

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_compatible(flavor):
  Fixture.compatible(flavor)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_labels(flavor):
  Fixture.labels(flavor)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_source_naming(flavor):
  Fixture.source_naming(flavor)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_target_naming(flavor):
  Fixture.target_naming(flavor)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_bank_valid(p,i):
  Fixture.bank_valid(p,i)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_source_defaults(flavor):
  Fixture.source_defaults(flavor)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_target_defaults(flavor):
  Fixture.target_defaults(flavor)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_target_diagram(flavor):
  Fixture.target_diagram(flavor)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_actual_labels(flavor):
  Fixture.actual_labels(flavor)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_source_occurrence_unique_rejected(naming):
  Fixture.source_occurrence_unique_rejected(naming)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_selected_copies():
  Fixture.selected_copies()

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_merged_referents():
  Fixture.merged_referents()

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_parallel_distinct(h):
  Fixture.parallel_distinct(h)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_repeated_declarations(copy):
  Fixture.repeated_declarations(copy)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_repeated_binding():
  Fixture.repeated_binding()

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_authored_bag():
  Fixture.authored_bag()

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_bag_no_default(member):
  Fixture.bag_no_default(member)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_conflicting_names_rejected(h):
  Fixture.conflicting_names_rejected(h)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_conflicting_modes_rejected(h):
  Fixture.conflicting_modes_rejected(h)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_different_referents_rejected(h):
  Fixture.different_referents_rejected(h)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_missing_ordinary(h):
  Fixture.missing_ordinary(h)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_missing_inclusion(h):
  Fixture.missing_inclusion(h)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_actual_authored_bag(flavor):
  Fixture.actual_authored_bag(flavor)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_actual_no_bag_default(flavor,dec):
  Fixture.actual_no_bag_default(flavor,dec)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_incidence_conflict(h):
  Fixture.incidence_conflict(h)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_unused_ambient_valid():
  Fixture.unused_ambient_valid()

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_unused_absent(v,h):
  Fixture.unused_absent(v,h)

# [proof->req~formalcd-referent-descent~1]
def Laws.fixture_infinite_identity(n):
  Fixture.infinite_identity(n)

# [proof->req~formalcd-referent-descent~1]
def Laws.observations():
  {==}
