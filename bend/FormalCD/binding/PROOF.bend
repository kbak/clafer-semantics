import Base
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/bagkeys/Bag.bend as Bag
import ../../DPGraph/bagkeys/Lift.bend as Lift
import ../../DPGraph/isomorphism/Fixture.bend as Rename
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Fixture.bend as Old
import ../../DPGraph/span/Span.bend as Raw
import ../vocabulary/Formula.bend as Formula
import ./Admission.bend as Admission
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Identity.bend as Identity
import ./Incidence.bend as Incidence
import ./Projection.bend as Projection
import ./Transport.bend as Transport
import ./LAWS.bend as Laws

# [proof->req~formalcd-formula-identity~1]
def Laws.reconstruction(value):
  {==}

# [proof->req~formalcd-formula-identity~1]
def Laws.reconstruction_full(value):
  Formula.refl(Unit,Fixture.Centers,Fixture.NoEdges,Nat,Empty,Fixture.isolated(value))

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.incidence_admit(A,R,V,E,arity,target,code,actions,incidence):
  Incidence.admit(A,R,V,E,arity,target,code,actions,incidence)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.incidence_incidence(A,R,V,E,arity,target,code,valid):
  Incidence.incidence(A,R,V,E,arity,target,code,valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.incidence_actions(A,R,V,E,arity,target,code,valid):
  Incidence.actions(A,R,V,E,arity,target,code,valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.transport_valid(A,R,V,E,arity,target,f,g,endpoints,same,old):
  Transport.valid(A,R,V,E,arity,target,f,g,endpoints,same,old)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.admission_reflexive(S,A,R,V,E,f):
  Admission.reflexive(S,A,R,V,E,f)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.admission_same(S,A,R,V,E,f,g,agreement):
  Admission.same(S,A,R,V,E,f,g,agreement)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.admission_transport(S,A,R,arity,V,E,target,f,g,signature,agreement,old):
  Admission.transport(S,A,R,arity,V,E,target,f,g,signature,agreement,old)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.admission_represents(S,A,R,arity,V,E,target,candidate,valid):
  Admission.represents(S,A,R,arity,V,E,target,candidate,valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.admission_admitted(S,A,R,arity,V,E,target,candidate,signature,represented):
  Admission.admitted(S,A,R,arity,V,E,target,candidate,signature,represented)

# [proof->req~formalcd-formula-identity~1]
def Laws.identity_reconstruct(S,A,R,arity,V,E,target,candidate,valid):
  Identity.reconstruct(S,A,R,arity,V,E,target,candidate,valid)

# [proof->req~formalcd-formula-identity~1]
def Laws.identity_describe(S,A,R,arity,V,E,target,formula):
  Identity.describe(S,A,R,arity,V,E,target,formula)

# [proof->req~formalcd-formula-identity~1]
def Laws.identity_admitted(S,A,R,arity,V,E,target,formula):
  Identity.admitted(S,A,R,arity,V,E,target,formula)

# [proof->req~formalcd-formula-identity~1]
def Laws.identity_candidate_roundtrip(S,A,R,arity,V,E,target,candidate,valid):
  Identity.candidate_roundtrip(S,A,R,arity,V,E,target,candidate,valid)

# [proof->req~formalcd-formula-identity~1]
def Laws.identity_formula_roundtrip(S,A,R,arity,V,E,target,formula):
  Identity.formula_roundtrip(S,A,R,arity,V,E,target,formula)

# [proof->req~formalcd-formula-identity~1]
def Laws.identity_identity_forward(S,A,R,arity,V,E,target,first,second,same):
  Identity.identity_forward(S,A,R,arity,V,E,target,first,second,same)

# [proof->req~formalcd-formula-identity~1]
def Laws.identity_identity_backward(S,A,R,arity,V,E,target,first,second,same):
  Identity.identity_backward(S,A,R,arity,V,E,target,first,second,same)

# [proof->req~formalcd-formula-identity~1]
def Laws.identity_symbol(S,A,R,V,E,first,second,same):
  Identity.symbol(S,A,R,V,E,first,second,same)

# [proof->req~formalcd-formula-identity~1]
def Laws.fixture_ordered_valid(move):
  Fixture.ordered_valid(move)

# [proof->req~formalcd-formula-identity~1]
def Laws.fixture_repeated_valid():
  Fixture.repeated_valid()

# [proof->req~formalcd-formula-identity~1]
def Laws.fixture_changed_position(same):
  Fixture.changed_position(same)

# [proof->req~formalcd-formula-identity~1]
def Laws.fixture_changed_symbol(same):
  Fixture.changed_symbol(same)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.fixture_semantic_representation():
  Fixture.semantic_representation()

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.fixture_semantic_admission():
  Fixture.semantic_admission()

# [proof->req~formalcd-formula-identity~1]
def Laws.fixture_malformed_actions(vertex):
  Fixture.malformed_actions(vertex)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.fixture_bad_source(valid):
  Fixture.bad_source(valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.fixture_bad_target(valid):
  Fixture.bad_target(valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.fixture_source_has_no_formula(represented):
  Fixture.source_has_no_formula(represented)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.fixture_target_has_no_formula(represented):
  Fixture.target_has_no_formula(represented)

# [proof->req~formalcd-formula-identity~1]
def Laws.fixture_isolated_valid(value):
  Fixture.isolated_valid(value)

# [proof->req~formalcd-formula-identity~1]
def Laws.fixture_changed_isolated(same):
  Fixture.changed_isolated(same)

# [proof->req~formalcd-formula-identity~1]
def Laws.fixture_isolated_arrow_equal(a,b):
  Fixture.isolated_arrow_equal(a,b)

# [proof->req~formalcd-formula-identity~1]
def Laws.fixture_infinite_valid(offset):
  Fixture.infinite_valid(offset)

# [proof->req~formalcd-formula-identity~1]
def Laws.fixture_infinite_observation(offset,index):
  Fixture.infinite_observation(offset,index)

# [proof->req~formalcd-formula-identity~1]
def Laws.fixture_repeated_occurrences():
  Fixture.repeated_occurrences()

# [proof->req~formalcd-formula-identity~1]
def Laws.projection_argument_projection(move):
  Projection.argument_projection(move)

# [proof->req~formalcd-formula-identity~1]
def Laws.projection_argument_iso():
  Projection.argument_iso()

# [proof->req~formalcd-formula-identity~1]
def Laws.projection_equal_bags():
  Projection.equal_bags()

# [proof->req~formalcd-formula-identity~1]
def Laws.projection_bag_does_not_identify():
  Projection.bag_does_not_identify()

# [proof->req~formalcd-formula-identity~1]
def Laws.observations():
  {==}
