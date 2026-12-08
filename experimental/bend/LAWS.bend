import Base
import ./model.bend as Model
import ./checker.bend as Checker

# The two implications express iff; neither assumes multiplicity satisfaction.
law sound:
  for +xs: List<&2, Nat>
  for +mode: Model.Mode
  for +accepted: {Checker.check(xs, mode) == True{} : Bool}
  Model.Every(xs, mode)

law complete:
  for +xs: List<&2, Nat>
  for +mode: Model.Mode
  for valid: Model.Every(xs, mode)
  {Checker.check(xs, mode) == True{} : Bool}
