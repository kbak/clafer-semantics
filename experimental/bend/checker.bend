import Base
import ./model.bend as Model

def local(n: Nat, mode: Model.Mode) -> Bool:
  match n:
    case 0n:
      match mode:
        case Model.Optional{}:
          True{}
        case Model.Mandatory{}:
          False{}
    case 1n+p:
      match p:
        case 0n:
          True{}
        case 1n+q:
          False{}

# [impl->req~bend-local-multiplicity~1]
def check(xs: List<&2, Nat>, +mode: Model.Mode) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{n, rest}:
      here later = local(n, mode) check(rest, mode)
      here && later
