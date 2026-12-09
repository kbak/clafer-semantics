import Base
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ../canonical_names/Primary.bend as Primary
import ../canonical_names/User.bend as User
import ../canonical_names/Comparison.bend as NameObservation
import ../reification/Candidate.bend as Registry
import ../structure/Name.bend as Name
import ../encoding/Observation.bend as Observation

# The final three entries report independently constructed semantic witnesses.
# [itest->req~formalcd-metamodel-realization~1]
# [itest->req~formalcd-realization-boundaries~1]
def main() -> List<&2,Nat>:
  [Observation.number(False{}),Observation.number(True{}),
   Observation.number(Candidate.observed(False{})),Observation.number(Candidate.observed(True{})),
   Observation.number(String.eq(Name.text(Registry.registry_name(False{})),Name.text(Registry.registry_name(True{})))),
   Fixture.singleton_origin(),Fixture.domain_origin(),Fixture.partitions_status(),Fixture.pred_status(),
   Observation.number(String.eq(Name.text(NameObservation.reserved_name(User.unrealized_alias())),"Reserved"))]
