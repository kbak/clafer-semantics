import Base
import ./SourceFixture.bend as Source
import ./NameFixture.bend as Names
import ./PositiveFixture.bend as Positive
import ./Fixture.bend as Fixture
import ./Candidate.bend as Candidate
import ./Naming.bend as Naming
import ../../FormalCD/structure/Name.bend as Name

def report(proof: Naming.Naming<Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Names.code()>) -> Nat:
  1n

def bit(value: Bool) -> Nat:
  match value:
    case False{}: 0n
    case True{}: 1n

def names_equal(+first: Source.Maps(),+second: Source.Maps()) -> Nat:
  bit(String.eq(Name.text(Names.read_map(first)),Name.text(Names.read_map(second))))

def main() -> List<&2,Nat>:
  [report(Positive.valid()),String.length(Name.text(Names.read_class(Source.Root{}))),
   String.length(Name.text(Names.read_class(Source.IntOwner{}))),String.length(Name.text(Names.read_class(Source.StringOwner{}))),String.length(Name.text(Names.read_class(Source.BoolOwner{}))),
   names_equal(Fixture.basic_parent(),Fixture.set_parent()),names_equal(Fixture.set_dref(),Fixture.bag_dref()),names_equal(Fixture.head_inclusion(),Fixture.target_inclusion()),
   bit(String.eq(Name.text(Names.read_map(Fixture.set_target())),"相机📷*")),bit(String.eq(Name.text(Candidate.read(Fixture.basic_parent())),"dref"))]
