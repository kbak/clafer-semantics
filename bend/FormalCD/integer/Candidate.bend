import Base
import ./Integer.bend as Z
import ./Singleton.bend as S
import ./Failure.bend as Failure
import ./Fixture.bend as Fixture

# The proposed result is observed through the actual integer decoder.
# [impl->req~formalcd-integer-realization~1]
def recovered(value: Z.Integer) -> Z.Integer:
  value

def result() -> Maybe<&2,Z.Integer>:
  Some{recovered(Fixture.decoded(Fixture.encode(Z.Negative{4n})))}

def main() -> List<&2,Nat>:
  [Fixture.sign(result()),Fixture.magnitude(result()),
    Fixture.magnitude(Fixture.read(S.encoded(Fixture.Object,Fixture.realization(),Z.Nonnegative{7n}),Fixture.certified(Z.Nonnegative{7n}))),
    Fixture.magnitude(Fixture.read(S.encoded(Fixture.Object,Fixture.realization(),Z.Nonnegative{0n}),Fixture.certified(Z.Nonnegative{0n}))),
    Fixture.present(Fixture.read(Failure.empty(Fixture.Object),Fixture.empty_result())),
    Fixture.present(Fixture.read(Fixture.all(),Fixture.multiple_result())),
    Fixture.present(Fixture.read(S.singleton(Fixture.Object,Fixture.Other{3n}),Fixture.off_result(3n)))]
