import Base
import ./Raw.bend as Raw
import ./Metadata.bend as Metadata
import ../vocabulary/Code.bend as Vocabulary
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Graph.bend as Graph

# SoSyM B.4 Definitions 6–9: a FormalCD uses a supported vocabulary.
# Raw/CD remain inspectable algebraic data; this public context retains the
# actual compatibility certificate for exactly their fixed inclusion and maps.
# [impl->req~formalcd-structure~1]
# [impl->req~formalcd-signature-extension~1]
type CD<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
        -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
        -V: Data, -E: Data, -Id: Data, -registry: Metadata.Registry<Id>, -code: Vocabulary.Code<S,A,R,include>> is Type:
  Supported{vocabulary: Vocabulary.Valid<S,A,R,arity,include,code>,
            diagram: Raw.CD<S,A,R,arity,include,V,E,Id,registry,code>}

# [proof->req~formalcd-structure~1]
def build(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
          -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
          -V: Data, -E: Data, -Id: Data, -registry: Metadata.Registry<Id>, -code: Vocabulary.Code<S,A,R,include>,
          vocabulary: Vocabulary.Valid<S,A,R,arity,include,code>,
          diagram: Raw.CD<S,A,R,arity,include,V,E,Id,registry,code>) ->
    CD<S,A,R,arity,include,V,E,Id,registry,code>:
  Supported{vocabulary,diagram}

# Return both owned resources without copying either affine certificate.
# [proof->req~formalcd-structure~1]
def split(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
          -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
          -V: Data, -E: Data, -Id: Data, -registry: Metadata.Registry<Id>, -code: Vocabulary.Code<S,A,R,include>,
          supported: CD<S,A,R,arity,include,V,E,Id,registry,code>) ->
    (Vocabulary.Valid<S,A,R,arity,include,code> & Raw.CD<S,A,R,arity,include,V,E,Id,registry,code>):
  match supported:
    case Supported{vocabulary,diagram}: (vocabulary,diagram)

# [proof->req~formalcd-structure~1]
def forget(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
           -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
           -V: Data, -E: Data, -Id: Data, -registry: Metadata.Registry<Id>, -code: Vocabulary.Code<S,A,R,include>,
           supported: CD<S,A,R,arity,include,V,E,Id,registry,code>) -> Raw.Raw<S,A,R,V,E,Id>:
  match supported:
    case Supported{vocabulary,diagram}:
      Raw.forget(S,A,R,arity,include,V,E,Id,registry,code,diagram)
