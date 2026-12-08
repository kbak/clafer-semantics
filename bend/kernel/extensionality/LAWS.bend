import Base
import ./model.bend as Model

law inhabited:
  Model.Domain

law pointwise:
  for x: Model.Domain
  {Model.left(x) == Model.right(x) : Bool}

law not_equal:
  for e: {Model.left == Model.right : Model.Domain -> Bool}
  Empty

law refutes_funext:
  for ext: Model.Extensionality(Model.Domain,Bool)
  Empty

law erased_false_certificate:
  Model.ErasedCertificate<Empty>
