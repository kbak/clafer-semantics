import Base
import ./SourceFixture.bend as Source
import ./PositiveFixture.bend as Positive
import ./Fixture.bend as Fixture
import ./RoleFixture.bend as Role
import ./Occurrence.bend as Occurrence
import ./WellFormed.bend as WF
import ./Cojoining.bend as Cojoining
import ./Canonical.bend as Canonical

# Status fields consume the actual certificates above. They are not a
# decision procedure for well-formedness of arbitrary unbounded families.
def report(-P: Type,proof: P) -> Nat:
  1n

def main() -> List<&2,Nat>:
  [report(WF.WellFormed<Nat,Source.family()>,Positive.valid()),report(Cojoining.Cojoining<Nat,Nat,Source.family(),Canonical.code(Nat,Source.family())>,Fixture.cojoining()),Fixture.head(25n),
   Fixture.source(Role.head_inclusion()),Fixture.target(Role.head_inclusion()),
   Fixture.source(Role.source_inclusion()),Fixture.target(Role.source_inclusion()),
   Fixture.source(Role.target_inclusion()),Fixture.target(Role.target_inclusion()),
   Occurrence.owner(Nat,Source.family(),Role.head_inclusion()),Fixture.mode_value(Fixture.observed_mode(Role.head_inclusion())),
   Role.source(Role.head_map())]
