import Base
import ../structure/Name.bend as Text
import ./NameFixtureBase.bend as F

# Mutation changes the actual name-span target while leaving admission intact.
def correct() -> Bool:
  True{}

def choose(b: Bool) -> Text.Name:
  match b:
    case True{}: F.user()
    case False{}: Text.Name{"Wrong",{==}}

def chosen_name() -> Text.Name:
  choose(correct())
