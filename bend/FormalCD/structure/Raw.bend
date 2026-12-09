import Base
import ./Metadata.bend as Metadata
import ./Arrow.bend as Arrow
import ../vocabulary/Code.bend as Vocabulary
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# SoSyM §6.1.1–3/Figure 21. This is the original full DP object, augmented
# with inspectable metadata; validity does not assert model satisfaction.
# [impl->req~formalcd-structure~1]
type Raw<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -Id: Data> is Type:
  Raw{object: Diagram.Object<S,A,R,V,E>, +metadata: Metadata.Code<V,E,Id>}

# Membership obligations use the same effective predicate as authored formulas.
# Bag mode has no implicit membership obligation and inserts no defaults.
# [impl->req~formalcd-declarations~1]
type Defaults<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
              -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
              -V: Data, -E: Data, -Id: Data, -vocabulary: Vocabulary.Code<S,A,R,include>,
              -shape: Graph.Shape<V,E>, -P: @p: S -> @b: Graph.Code<A(p),R(p),V,E> -> Type,
              -metadata: Metadata.Code<V,E,Id>> is Type:
  Defaults{
    inclusion_decl: @+edge: E -> Metadata.ModeAt(V,E,Id,metadata,edge,Metadata.Inclusion{}) ->
      Diagram.Declared(S,A,R,arity,V,E,shape,P,include(Builtin.Inclusion{}),Arrow.inclusion(S,A,R,include,V,E,vocabulary,shape,edge)),
    ordinary_decl: @+edge: E -> Metadata.ModeAt(V,E,Id,metadata,edge,Metadata.Ordinary{}) ->
      Diagram.Declared(S,A,R,arity,V,E,shape,P,include(Builtin.SetValued{}),Arrow.set_valued(S,A,R,include,V,E,vocabulary,shape,edge))}

# [impl->req~formalcd-naming~1]
# [impl->req~formalcd-declarations~1]
def WellFormed(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
               -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
               -V: Data, -E: Data, -Id: Data, -registry: Metadata.Registry<Id>, -vocabulary: Vocabulary.Code<S,A,R,include>,
               raw: Raw<S,A,R,V,E,Id>) -> Type:
  match raw:
    case Raw{Diagram.Object{shape,live,P,respects},metadata}:
      Metadata.Naming<V,E,Id,registry,metadata> & Defaults<S,A,R,arity,include,V,E,Id,vocabulary,shape,P,metadata>

# [impl->req~formalcd-structure~1]
type CD<-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
        -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
        -V: Data, -E: Data, -Id: Data, -registry: Metadata.Registry<Id>, -vocabulary: Vocabulary.Code<S,A,R,include>> is Type:
  CD{raw: Raw<S,A,R,V,E,Id>, well_formed: WellFormed(S,A,R,arity,include,V,E,Id,registry,vocabulary,raw)}

# The raw data, including a naming/default-invalid object, remains separately
# available. This projection makes no semantic/model claim.
# [proof->req~formalcd-structure~1]
def forget(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
           -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
           -V: Data, -E: Data, -Id: Data, -registry: Metadata.Registry<Id>, -vocabulary: Vocabulary.Code<S,A,R,include>,
           cd: CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>) -> Raw<S,A,R,V,E,Id>:
  match cd:
    case CD{raw,well_formed}: raw
