import Base
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as AmbientBinding
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/bagkeys/Fiber.bend as Fiber
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/inclusion/Ambient.bend as AmbientIdentity
import ../../DPGraph/inclusion/Inclusion.bend as Inclusion
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/multiplicity/Meaning.bend as Multiplicity
import ../../DPGraph/navigation/One.bend as One
import ../../DPGraph/navigation/OneSpan.bend as OneSpan
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Span
import ../../DPGraph/support/Core.bend as Key
import ../integer/Fixture.bend as Integer
import ../integer/Integer.bend as Z
import ../integer/Order.bend as Order
import ../integer/Realization.bend as Realization
import ../integer/Singleton.bend as Singleton
import ../vocabulary/Code.bend as VocabularyCode
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/Meaning.bend as Restriction
import ./AmbientWitness.bend as AmbientWitness
import ./Candidate.bend as Candidate
import ./Equivalence.bend as Equivalence
import ./Extraction.bend as Extraction
import ./Fixture.bend as Fixture
import ./FixtureBase.bend as BaseFixture
import ./FixtureDeclarations.bend as FixtureDeclarations
import ./FixtureExtraction.bend as FixtureExtraction
import ./FixtureModel.bend as FixtureModel
import ./FixtureNavigation.bend as FixtureNavigation
import ./FixtureSatisfaction.bend as Satisfaction
import ./Graph.bend as Carrier
import ./Guarded.bend as Guarded
import ./Inherited.bend as Inherited
import ./Interpretation.bend as Interpretation
import ./Meaning.bend as Meaning
import ./Observation.bend as Observation
import ./ObservationMeaning.bend as ObservationMeaning
import ./Packet.bend as Packet
import ./Raw.bend as VC
import ./Shape.bend as Shape
import ./Value.bend as Value
import ./Vocabulary.bend as Vocabulary
import ./LAWS.bend as Laws

# [proof->req~formalcd-vc-semantics~1]
def Laws.checker_sound(served,display,ecu,yes):
  match served:
    case False{}: Satisfaction.checker_sound(False{},display,ecu,yes)
    case True{}: Satisfaction.checker_sound(True{},display,ecu,yes)

# [proof->req~formalcd-vc-semantics~1]
def Laws.checker_complete(served,display,ecu,proof):
  match served:
    case False{}: Fixture.accepted_complete(False{},display,ecu,proof)
    case True{}: Fixture.accepted_complete(True{},display,ecu,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.shape_valid():
  Shape.valid()

# [proof->req~formalcd-vc-semantics~1]
def Laws.graph_valid():
  Carrier.valid()

# [proof->req~formalcd-vc-semantics~1]
def Laws.graph_binding_valid():
  Carrier.binding_valid()

# [proof->req~formalcd-vc-semantics~1]
def Laws.vocabulary_signature():
  Vocabulary.signature()

# [proof->req~formalcd-vc-semantics~1]
def Laws.vocabulary_valid():
  Vocabulary.valid()

# [proof->req~formalcd-vc-semantics~1]
def Laws.vocabulary_formula_valid():
  Vocabulary.formula_valid()

# [proof->req~formalcd-vc-semantics~1]
def Laws.packet_valid(U,p):
  Packet.valid(U,p)

# [proof->req~formalcd-vc-semantics~1]
def Laws.packet_admitted(U,p,proof):
  Packet.admitted(U,p,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.inherited_decoded(A,C,B,H,V,c,v,n,at):
  Inherited.decoded(A,C,B,H,V,c,v,n,at)

# [proof->req~formalcd-vc-semantics~1]
def Laws.inherited_decoded_at(A,C,B,H,V,c,v,n,at):
  Inherited.decoded_at(A,C,B,H,V,c,v,n,at)

# [proof->req~formalcd-vc-semantics~1]
def Laws.inherited_cast_source(A,C,B,H,V,c,a,b,same,n,witness):
  Inherited.cast_source(A,C,B,H,V,c,a,b,same,n,witness)

# [proof->req~formalcd-vc-semantics~1]
def Laws.value_values(U,A,C,B,H,V,I,J,c,ik,vk,fa,fc,inputs):
  Value.values(U,A,C,B,H,V,I,J,c,ik,vk,fa,fc,inputs)

# [proof->req~formalcd-vc-semantics~1]
def Laws.guarded_forward(D,E,C,B,S,HD,HE,V,q,display,ecu,display_values,ecu_values,comparison):
  Guarded.forward(D,E,C,B,S,HD,HE,V,q,display,ecu,display_values,ecu_values,comparison)

# [proof->req~formalcd-vc-semantics~1]
def Laws.guarded_backward(D,E,C,B,S,HD,HE,V,q,display,ecu,valid,comparison):
  Guarded.backward(D,E,C,B,S,HD,HE,V,q,display,ecu,valid,comparison)

# [proof->req~formalcd-vc-semantics~1]
def Laws.meaning_introduce(U,r,p,admission,proof):
  Meaning.introduce(U,r,p,admission,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.meaning_transport(U,r,binding,next,same,proof):
  Meaning.transport(U,r,binding,next,same,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.meaning_retain(U,r,binding,proof):
  Meaning.retain(U,r,binding,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.interpretation_interpretation(U,r,valid):
  Interpretation.interpretation(U,r,valid)

# [proof->req~formalcd-vc-semantics~1]
def Laws.interpretation_builtin_forward(U,r,p,binding,proof):
  Interpretation.builtin_forward(U,r,p,binding,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.interpretation_builtin_backward(U,r,p,binding,proof):
  Interpretation.builtin_backward(U,r,p,binding,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.interpretation_restricted_forward(U,r,p,binding,proof):
  Interpretation.restricted_forward(U,r,p,binding,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.interpretation_restricted_backward(U,r,p,binding,proof):
  Interpretation.restricted_backward(U,r,p,binding,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.interpretation_satisfies_forward(U,V,E,r,binding,model,proof):
  Interpretation.satisfies_forward(U,V,E,r,binding,model,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.interpretation_satisfies_backward(U,V,E,r,binding,model,proof):
  Interpretation.satisfies_backward(U,V,E,r,binding,model,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturebase_admitted(served,display,ecu):
  BaseFixture.admitted(served,display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturebase_wide_admitted(served,display,ecu):
  BaseFixture.wide_admitted(served,display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturenavigation_witness(b,display,ecu,a):
  FixtureNavigation.witness(b,display,ecu,a)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturenavigation_unique(b,display,ecu,a,n,w):
  FixtureNavigation.unique(b,display,ecu,a,n,w)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturenavigation_value(b,display,ecu,a):
  FixtureNavigation.value(b,display,ecu,a)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturedeclarations_inclusion(b):
  FixtureDeclarations.inclusion(b)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturedeclarations_version(display,ecu):
  FixtureDeclarations.version(display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturedeclarations_inputs(b,display,ecu):
  FixtureDeclarations.inputs(b,display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturedeclarations_normalized(b,display,ecu,a):
  FixtureDeclarations.normalized(b,display,ecu,a)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturedeclarations_observed_value(b,display,ecu):
  FixtureDeclarations.observed_value(b,display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturemodel_valid(served,display,ecu):
  FixtureModel.valid(served,display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturemodel_admitted(served,display,ecu):
  FixtureModel.admitted(served,display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturemodel_bound(served,display,ecu):
  FixtureModel.bound(served,display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixture_comparison(display,ecu,proof):
  Fixture.comparison(display,ecu,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixture_served_meaning(display,ecu,proof):
  Fixture.served_meaning(display,ecu,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixture_served_value(display,ecu,proof):
  Fixture.served_value(display,ecu,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixture_unserved(display,ecu):
  Fixture.unserved(display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixture_wrong_domain(served,display,ecu,proof):
  Fixture.wrong_domain(served,display,ecu,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixture_accepted_sound(served,display,ecu,yes):
  Fixture.accepted_sound(served,display,ecu,yes)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixture_accepted_complete(served,display,ecu,proof):
  Fixture.accepted_complete(served,display,ecu,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturesatisfaction_satisfies(served,display,ecu,proof):
  Satisfaction.satisfies(served,display,ecu,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturesatisfaction_interpretation():
  Satisfaction.interpretation()

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturesatisfaction_greater():
  Satisfaction.greater()

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturesatisfaction_equal():
  Satisfaction.equal()

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturesatisfaction_negative():
  Satisfaction.negative()

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturesatisfaction_crossing():
  Satisfaction.crossing()

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturesatisfaction_unserved(display,ecu):
  Satisfaction.unserved(display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturesatisfaction_lower_raw(proof):
  Satisfaction.lower_raw(proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixturesatisfaction_negative_lower_raw(proof):
  Satisfaction.negative_lower_raw(proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.observation_equal(U,b,c,copies):
  Observation.equal(U,b,c,copies)

# [proof->req~formalcd-vc-semantics~1]
def Laws.observation_packets(U,p,q,copies):
  Observation.packets(U,p,q,copies)

# [proof->req~formalcd-vc-semantics~1]
def Laws.observationmeaning_forward(U,r,p,reflection,proof):
  ObservationMeaning.forward(U,r,p,reflection,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.observationmeaning_backward(U,r,p,proof):
  ObservationMeaning.backward(U,r,p,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.observationmeaning_transport(U,r,p,q,same,proof):
  ObservationMeaning.transport(U,r,p,q,same,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.ambientwitness_forward(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,n,witness):
  AmbientWitness.forward(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,n,witness)

# [proof->req~formalcd-vc-semantics~1]
def Laws.ambientwitness_backward(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,n,reflection,witness):
  AmbientWitness.backward(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,n,reflection,witness)

# [proof->req~formalcd-vc-semantics~1]
def Laws.ambientwitness_reflect_source(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,actual,same,n,reflection,witness):
  AmbientWitness.reflect_source(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,actual,same,n,reflection,witness)

# [proof->req~formalcd-vc-semantics~1]
def Laws.equivalence_forward(U,r,p,inputs,proof):
  Equivalence.forward(U,r,p,inputs,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.equivalence_backward(U,r,p,valid,proof):
  Equivalence.backward(U,r,p,valid,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.extraction_fixed(U,r,p,admission,reflection,proof):
  Extraction.fixed(U,r,p,admission,reflection,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.extraction_meaning(U,r,binding,certificate):
  Extraction.meaning(U,r,binding,certificate)

# [proof->req~formalcd-vc-semantics~1]
def Laws.extraction_raw(U,r,p,certificate):
  Extraction.raw(U,r,p,certificate)

# [proof->req~formalcd-vc-semantics~1]
def Laws.extraction_guarded(U,r,p,inputs,certificate):
  Extraction.guarded(U,r,p,inputs,certificate)

# [proof->req~formalcd-vc-semantics~1]
def Laws.extraction_of_guarded(U,r,p,admission,reflection,server,proof):
  Extraction.of_guarded(U,r,p,admission,reflection,server,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.extraction_satisfies(U,V,E,r,binding,model,certificate):
  Extraction.satisfies(U,V,E,r,binding,model,certificate)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixtureextraction_reflection(served,display,ecu):
  FixtureExtraction.reflection(served,display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixtureextraction_certificate(served,display,ecu,yes):
  FixtureExtraction.certificate(served,display,ecu,yes)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixtureextraction_recovered(served,display,ecu,proof):
  FixtureExtraction.recovered(served,display,ecu,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixtureextraction_guarded(served,display,ecu,proof):
  FixtureExtraction.guarded(served,display,ecu,proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixtureextraction_served():
  FixtureExtraction.served()

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixtureextraction_unserved(display,ecu):
  FixtureExtraction.unserved(display,ecu)

# [proof->req~formalcd-vc-semantics~1]
def Laws.fixtureextraction_lower_rejected(proof):
  FixtureExtraction.lower_rejected(proof)

# [proof->req~formalcd-vc-semantics~1]
def Laws.observations():
  {==}
