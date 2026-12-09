import Base
import ./Observation.bend as Observation
import ./Isolated.bend as Isolated

def append(xs: List<&2,Nat>, ys: List<&2,Nat>) -> List<&2,Nat>:
  match xs:
    case []: ys
    case x <> rest: x <> append(rest,ys)

def main() -> List<&2,Nat>:
  append(Observation.main(),Isolated.observations())
