import Base
import ./Candidate.bend as Candidate
import ./TotalFixture.bend as Total
import ./KeyFixture.bend as Key
import ./SetStatus.bend as SetStatus
import ../canonical_restrictions/Fixture.bend as Source

def zero_report(proof: Total.Meaning(Unit,Source.zero_decode,Source.zero_evaluate) -> Empty) -> Nat:
  0n

def collision_report(proof: Key.Meaning(Bool,Source.collision_decode,Source.collision_evaluate) -> Empty) -> Nat:
  0n

# Status entries carry checked acceptance/refutation witnesses; the final counts
# observe the actual source action while retaining both original link keys.
# [itest->req~formalcd-realization-boundaries~1]
def main() -> List<&2,Nat>:
  [Total.accepted(Total.Meaning(Empty,Source.empty_decode,Source.empty_evaluate),Total.empty_meaning()),
   Key.empty_observation(Key.empty_key()),
   Total.accepted(Total.Meaning(Unit,Source.positive_decode,Source.positive_evaluate),Total.repeated_meaning(False{})),
   Key.repeated_observation(Key.repeated_key()),
   zero_report(Total.zero_rejected),
   collision_report(Key.collision_rejected),
   SetStatus.report(SetStatus.checked()),Key.occurrence_count(),
   Candidate.count(False{}),Candidate.count(True{})]
