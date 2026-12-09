import Base
import ./Data.bend as Syntax
import ./Defaults.bend as Defaults
import ../../DPGraph/signature/Vocabulary.bend as Bounds

# Candidate child-default implementation. The fixed law compares every group
# with the original policy, including the same-range opt/numeric distinction.
# [impl->req~clafer-resolved-syntax~1]
def opt() -> Bounds.Range:
  Defaults.optional()

def child_default(group: Syntax.GroupCard) -> Bounds.Range:
  match group:
    case Syntax.Numeric{range}: Defaults.child_default(Syntax.Numeric{range})
    case Syntax.Xor{}: Defaults.child_default(Syntax.Xor{})
    case Syntax.Or{}: Defaults.child_default(Syntax.Or{})
    case Syntax.Mux{}: Defaults.child_default(Syntax.Mux{})
    case Syntax.Opt{}: opt()
