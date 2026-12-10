import Base
import ./LAWS.bend as Laws
import ./Registry.bend as ImplRegistry
import ./HeadInverse.bend as ImplHeadInverse
import ./Annotations.bend as ImplAnnotations
import ./Rules.bend as ImplRules
import ./Clauses.bend as ImplClauses
import ./Inclusion.bend as ImplInclusion
import ./Naming.bend as ImplNaming
import ./Construct.bend as ImplConstruct
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./RichFixture.bend as Rich
import ./SpellingFixture.bend as Spelling
import ./ThreeOwnerFixture.bend as ThreeOwner

def Laws.registry_origin_roundtrip(value):
  ImplRegistry.origin_roundtrip(value)

def Laws.registry_annotation_roundtrip(value):
  ImplRegistry.annotation_roundtrip(value)

def Laws.registry_injective(first,second,equal):
  ImplRegistry.injective(first,second,equal)

def Laws.registry_live():
  ImplRegistry.live()

def Laws.headinverse_right(C,V,heads,given):
  ImplHeadInverse.right(C,V,heads,given)

def Laws.headinverse_live(C,V,heads,given):
  ImplHeadInverse.live(C,V,heads,given)

def Laws.headinverse_independent(C,V,heads,injective,first,second):
  ImplHeadInverse.independent(C,V,heads,injective,first,second)

def Laws.headinverse_left(C,V,heads,injective,given,heads_live):
  ImplHeadInverse.left(C,V,heads,injective,given,heads_live)

def Laws.annotations_canonical(C,V,family,roles,selected):
  ImplAnnotations.canonical(C,V,family,roles,selected)

def Laws.annotations_observe(C,V,heads,selected,v):
  ImplAnnotations.observe(C,V,heads,selected,v)

def Laws.annotations_head(C,V,family,roles,injective,selected,live):
  ImplAnnotations.head(C,V,family,roles,injective,selected,live)

def Laws.annotations_independent(C,V,family,roles,injective,first,second):
  ImplAnnotations.independent(C,V,family,roles,injective,first,second)

def Laws.annotations_origins_live(C,family,live):
  ImplAnnotations.origins_live(C,family,live)

def Laws.rules_names(C,V,CR,MR,family,roles,labels,naming):
  ImplRules.names(C,V,CR,MR,family,roles,labels,naming)

def Laws.rules_unique(C,family,first,second):
  ImplRules.unique(C,family,first,second)

def Laws.clauses_predefined(C,V,CR,MR,family,roles,labels,owners,v,i,observed,origins,rule,given):
  ImplClauses.predefined(C,V,CR,MR,family,roles,labels,owners,v,i,observed,origins,rule,given)

def Laws.clauses_user(C,V,CR,MR,family,roles,labels,owners,v,i,observed,origins,naming,given,same):
  ImplClauses.user(C,V,CR,MR,family,roles,labels,owners,v,i,observed,origins,naming,given,same)

def Laws.clauses_unique(C,V,CR,MR,family,roles,labels,owners,v,w,i,first,second,first_origins,second_origins,rule,a,b):
  ImplClauses.unique(C,V,CR,MR,family,roles,labels,owners,v,w,i,first,second,first_origins,second_origins,rule,a,b)

def Laws.inclusion_named(C,V,CR,MR,family,labels,owners,edge,rule,live,given):
  ImplInclusion.named(C,V,CR,MR,family,labels,owners,edge,rule,live,given)

def Laws.naming_derive(C,V,CR,MR,family,roles,labels,owners,inputs,valid,naming):
  ImplNaming.derive(C,V,CR,MR,family,roles,labels,owners,inputs,valid,naming)

def Laws.construct_owners(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid):
  ImplConstruct.owners(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid)

def Laws.construct_annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid):
  ImplConstruct.annotations(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid)

def Laws.construct_owner_at(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid,v):
  ImplConstruct.owner_at(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid,v)

def Laws.construct_annotations_head(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid,live):
  ImplConstruct.annotations_head(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid,live)

def Laws.construct_naming_of_valid(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid,inputs):
  ImplConstruct.naming_of_valid(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,valid,inputs)

def Laws.construct_of_valid(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,family,roles,labels,image,bank,vocabulary,valid,naming_observations,supported,target_live,compatible,naming_inputs,default_inputs,source_defaults,signature,graph_inputs,admitted):
  ImplConstruct.of_valid(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,family,roles,labels,image,bank,vocabulary,valid,naming_observations,supported,target_live,compatible,naming_inputs,default_inputs,source_defaults,signature,graph_inputs,admitted)

def Laws.construct_annotations_independent(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,first,second):
  ImplConstruct.annotations_independent(C,V,F,CR,MR,S,A,R,family,roles,labels,bank,first,second)

def Laws.candidate_annotations():
  Fixture.original_exact()

def Laws.candidate_live_at(keep):
  Candidate.live_at(keep)

def Laws.spellingfixture_ignores_name(name):
  Spelling.ignores_name(name)

def Laws.richfixture_valid():
  Rich.valid()

def Laws.richfixture_owner_at(v):
  Rich.owner_at(v)

def Laws.richfixture_live():
  Rich.live()

def Laws.richfixture_head_action():
  Rich.head_action()

def Laws.richfixture_naming():
  Rich.naming()

def Laws.richfixture_root_annotation():
  Rich.root_annotation()

def Laws.richfixture_primitive_annotation(domain):
  Rich.primitive_annotation(domain)

def Laws.threeownerfixture_naming():
  ThreeOwner.naming()

def Laws.threeownerfixture_annotation_exact(v):
  ThreeOwner.annotation_exact(v)

def Laws.threeownerfixture_compatible():
  ThreeOwner.compatible()

def Laws.threeownerfixture_defaults():
  ThreeOwner.defaults()

def Laws.threeownerfixture_diagram():
  ThreeOwner.diagram()

def Laws.fixture_original_exact():
  Fixture.original_exact()

def Laws.fixture_changed_user():
  Fixture.changed_user()

def Laws.fixture_canonical_user():
  Fixture.canonical_user()

def Laws.fixture_changed_origin_rejected(same):
  Fixture.changed_origin_rejected(same)

def Laws.fixture_changed_naming_rejected(naming):
  Fixture.changed_naming_rejected(naming)

def Laws.observations():
  {==}

def main() -> Nat:
  Zero{}
