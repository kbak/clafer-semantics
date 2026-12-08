import Base
import ./model.bend as Model
import ./LAWS.bend as Laws

# [itest->req~lean-validation~1]
def Laws.inhabited():
  Model.Ordinary{}

def Laws.pointwise(x):
  match x:
    case Model.Ordinary{}:
      {==}
    case Model.Ghost{impossible}:
      match impossible:

# Function equality can be eliminated in a dead motive, which can supply
# inputs that could never be constructed live. At such an input these two
# functions reduce to distinct booleans. The assumed equality is used live.
def Laws.not_equal(e):
  -delta: @-x: Model.Loop -> Empty = x => Model.unroll(x,x)
  -dead: Empty = delta(Model.Loop{delta})
  %e : Model.discriminate(_(Model.Ghost{dead}))
  Unit{}

def Laws.refutes_funext(ext):
  Laws.not_equal(ext(Model.left,Model.right,Laws.pointwise))

# This constructs a record, not a live proof of Empty. Erasure alone cannot
# enforce the preservation contract of a DP-graph morphism.
def Laws.erased_false_certificate():
  -delta: @-x: Model.Loop -> Empty = x => Model.unroll(x,x)
  -dead: Empty = delta(Model.Loop{delta})
  Model.ErasedCertificate{Unit{},dead}
