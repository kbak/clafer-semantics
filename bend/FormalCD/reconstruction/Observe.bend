import Base
import ./Representation.bend as Representation
import ./Decode.bend as Decode
import ../structure/Raw.bend as Raw
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# These observations consume the actual returned raw object.
def shape(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -Id: Data,
    raw: Raw.Raw<S,A,R,V,E,Id>) -> Graph.Shape<V,E>:
  match raw:
    case Raw.Raw{Diagram.Object{g,endpoints,P,ext},metadata}: g

def metadata(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data, -Id: Data,
    raw: Raw.Raw<S,A,R,V,E,Id>) -> Metadata.Code<V,E,Id>:
  match raw:
    case Raw.Raw{object,data}: data

# [proof->req~formalcd-metamodel-realization~1]
def shape_exact(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    +code: Representation.Code<U,Id,S,A,R,V,E>, valid: Representation.Valid(U,Id,S,A,R,V,E,code)) ->
    {shape(S,A,R,V,E,Id,Decode.raw(U,Id,S,A,R,V,E,code,valid)) == Representation.carrier(U,Id,S,A,R,V,E,code) : Graph.Shape<V,E>}:
  match code:
    case Representation.Code{g,m,c,p,d,mode}:
      match valid:
        case (endpoints,(selected,same)): {==}

# [impl->req~formalcd-metamodel-realization~1]
def decoded_metadata(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    code: Representation.Code<U,Id,S,A,R,V,E>) -> Metadata.Code<V,E,Id>:
  match code:
    case Representation.Code{g,m,c,p,d,mode}: Decode.metadata(U,Id,S,A,R,V,E,c,mode)

# [proof->req~formalcd-metamodel-realization~1]
def metadata_exact(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    +code: Representation.Code<U,Id,S,A,R,V,E>, valid: Representation.Valid(U,Id,S,A,R,V,E,code)) ->
    {metadata(S,A,R,V,E,Id,Decode.raw(U,Id,S,A,R,V,E,code,valid)) == decoded_metadata(U,Id,S,A,R,V,E,code) : Metadata.Code<V,E,Id>}:
  match code:
    case Representation.Code{g,m,c,p,d,mode}:
      match valid:
        case (endpoints,(selected,same)): {==}
