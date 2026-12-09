import Base
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/referent/Graph.bend as Used
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/PositiveFixture.bend as LogicFamily
import ../mcs_family/Rank.bend as Rank
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/WellFormed.bend as WF
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bag.bend as Bag
import ../mcs_formulas/Bank.bend as Admission
import ../mcs_formulas/Bundle.bend as Bundle
import ../mcs_formulas/Code.bend as Bank
import ../mcs_formulas/WellFormed.bend as WF2
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Expected.bend as Expected
import ../mcs_labels/Naming.bend as Naming
import ../shape/Roles.bend as Local
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ./BankFixture.bend as BankFixture
import ./Candidate.bend as Candidate
import ./Code.bend as Glue
import ./Comparison.bend as Comparison
import ./Declarations.bend as Declarations
import ./Endpoints.bend as Ends
import ./FamilyNamingFixture.bend as FamilyNamingFixture
import ./Fixture.bend as Fixture
import ./ImageFixture.bend as ImageFixture
import ./LabelFixture.bend as LabelFixture
import ./SourceFixture.bend as SourceFixture
import ./Translate.bend as Translate
import ./TranslationFixture.bend as TranslationFixture
import ./FixtureLAWS.bend as Laws

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_identity():
  Candidate.original_exact()

# [proof->req~clafer-gluing-examples~1]
def Laws.familynamingfixture_family_valid():
  FamilyNamingFixture.family_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.familynamingfixture_naming_valid():
  FamilyNamingFixture.naming_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.sourcefixture_endpoints():
  SourceFixture.endpoints()

# [proof->req~clafer-gluing-examples~1]
def Laws.sourcefixture_normalize(e):
  SourceFixture.normalize(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.labelfixture_source_factor(e):
  LabelFixture.source_factor(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.labelfixture_target_factor(e):
  LabelFixture.target_factor(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.labelfixture_incidence():
  LabelFixture.incidence()

# [proof->req~clafer-gluing-examples~1]
def Laws.labelfixture_parents_distinct(same):
  LabelFixture.parents_distinct(same)

# [proof->req~clafer-gluing-examples~1]
def Laws.labelfixture_parent_names():
  LabelFixture.parent_names()

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_classes_valid():
  ImageFixture.classes_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_maps_valid():
  ImageFixture.maps_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_inputs():
  ImageFixture.inputs()

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_label_valid():
  ImageFixture.label_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_graph_valid():
  ImageFixture.graph_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_source_at(ref):
  ImageFixture.source_at(ref)

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_target_at(ref):
  ImageFixture.target_at(ref)

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_signature():
  BankFixture.signature()

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_binding_valid(e):
  BankFixture.binding_valid(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_formula_valid(e):
  BankFixture.formula_valid(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_admission():
  BankFixture.admission()

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_key(i,j,symbols,bag):
  BankFixture.key(i,j,symbols,bag)

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_total():
  BankFixture.total()

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_valid():
  BankFixture.valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_complete(arg):
  BankFixture.complete(arg)

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_valid_at(keep):
  Candidate.valid_at(keep)

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_valid():
  Candidate.valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_original_exact():
  Candidate.original_exact()

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_moved_rejected(same):
  Candidate.moved_rejected(same)

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_original_reflection():
  Candidate.original_reflection()

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_moved_identifies():
  Candidate.moved_identifies()

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_moved_identity_rejected(reflect):
  Candidate.moved_identity_rejected(reflect)

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_admission():
  TranslationFixture.admission()

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_hom():
  TranslationFixture.hom()

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_declared(id):
  TranslationFixture.declared(id)

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_preimage(id):
  TranslationFixture.preimage(id)

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_head_collision():
  TranslationFixture.head_collision()

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_head_bags():
  TranslationFixture.head_bags()

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_heads_distinct(same):
  TranslationFixture.heads_distinct(same)

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_translated_key_rejected(key):
  TranslationFixture.translated_key_rejected(key)

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_candidate_admission():
  TranslationFixture.candidate_admission()

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_image_member(id):
  TranslationFixture.image_member(id)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_model():
  Fixture.model()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_class_merge():
  Fixture.class_merge()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_classes_distinct(same):
  Fixture.classes_distinct(same)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_head_merge():
  Fixture.head_merge()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_parallel_sources():
  Fixture.parallel_sources()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_parallel_targets():
  Fixture.parallel_targets()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_parallel_distinct(equal):
  Fixture.parallel_distinct(equal)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_source_conflict(incidence):
  Fixture.source_conflict(incidence)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_target_conflict(incidence):
  Fixture.target_conflict(incidence)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_repeated_occurrences(same):
  Fixture.repeated_occurrences(same)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_repeated_images():
  Fixture.repeated_images()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_isolated_retained():
  Fixture.isolated_retained()

# [proof->req~clafer-gluing-examples~1]
def Laws.observations():
  {==}
