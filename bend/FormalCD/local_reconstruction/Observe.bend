import Base
import ./Representation.bend as Representation
import ./Decode.bend as Decode
import ../reconstruction/Observe.bend as Original
import ../structure/Raw.bend as Raw
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Graph.bend as Graph

# Observations inspect the actual returned raw object. The existing observers
# retain its represented carrier and metadata independently of proof records.
# [proof->req~formalcd-metamodel-realization~1]
def shape_exact(-U:Data,-Id:Data,-S:Data,-A:@p:S -> Data,-R:@p:S -> Data,-V:Data,-E:Data,
    +code:Representation.Code<U,Id,S,A,R,V,E>,valid:Representation.Valid(U,Id,S,A,R,V,E,code)) ->
    {Original.shape(S,A,R,V,E,Id,Decode.raw(U,Id,S,A,R,V,E,code,valid)) == Representation.carrier(U,Id,S,A,R,V,E,code) : Graph.Shape<V,E>}:
  match code:
    case Representation.Code{g,m,n,a,p,d,mode}:
      match valid:
        case (endpoints,same): {==}

# [proof->req~formalcd-metamodel-realization~1]
def metadata_exact(-U:Data,-Id:Data,-S:Data,-A:@p:S -> Data,-R:@p:S -> Data,-V:Data,-E:Data,
    +code:Representation.Code<U,Id,S,A,R,V,E>,valid:Representation.Valid(U,Id,S,A,R,V,E,code)) ->
    {Original.metadata(S,A,R,V,E,Id,Decode.raw(U,Id,S,A,R,V,E,code,valid)) == Decode.metadata(U,Id,S,A,R,V,E,code) : Metadata.Code<V,E,Id>}:
  match code:
    case Representation.Code{g,m,n,a,p,d,mode}:
      match valid:
        case (endpoints,same): {==}
