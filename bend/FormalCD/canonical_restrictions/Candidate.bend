import Base
import ./Fixture.bend as Fixture

# The finite checker uses complete formula identity after comparing actual bags.
# In this family the isolated assignment is the sole varying binding component.
# [impl->req~formalcd-realization-boundaries~1]
def full_identity(a: Bool,b: Bool) -> Bool:
  Fixture.bool_eq(Fixture.isolated_image(a),Fixture.isolated_image(b))

def row(+a: Bool,+choices: List<&2,Bool>) -> Bool:
  match choices:
    case []: True{}
    case b <> rest:
      Bool.and(Bool.or(Bool.not(Fixture.same_bags(a,b)),full_identity(a,b)),row(a,rest))

def rows(choices: List<&2,Bool>,+all: List<&2,Bool>) -> Bool:
  match choices:
    case []: True{}
    case a <> rest: Bool.and(row(a,all),rows(rest,all))

def key_check(+choices: List<&2,Bool>) -> Bool:
  rows(choices,choices)
