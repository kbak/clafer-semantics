import Base
import ./Representation.bend as Representation
import ../reconstruction/Fields.bend as Fields
import ../reconstruction/Representation.bend as Original
import ../reconstruction/Membership.bend as Membership
import ../structure/Metadata.bend as Metadata
import ../structure/Raw.bend as Raw
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn

# [impl->req~formalcd-declarations~1]
def declarations(-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data,
    +code:Representation.Code<U,Id,S,A,R,V,E>,symbol:S,binding:Graph.Code<A(symbol),R(symbol),V,E>) -> Type:
  match code:
    case Representation.Code{g,m,n,a,p,d,mode}: Membership.declarations(U,S,A,R,V,E,p,d,symbol,binding)

# [impl->req~formalcd-metamodel-realization~1]
def metadata(-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data,
    +code:Representation.Code<U,Id,S,A,R,V,E>) -> Metadata.Code<V,E,Id>:
  match code:
    case Representation.Code{g,m,n,a,p,d,mode}: Fields.metadata(U,Id,S,V,E,n,a,mode)

# The raw decoder takes only represented observations and their consistency.
# Typed declaration identity remains the existing complete Formula.Same.
# [impl->req~formalcd-metamodel-realization~1]
def raw(-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data,
    +code:Representation.Code<U,Id,S,A,R,V,E>,valid:Representation.Valid(U,Id,S,A,R,V,E,code)) -> Raw.Raw<S,A,R,V,E,Id>:
  match code:
    case Representation.Code{g,m,n,a,p,d,mode}:
      match valid:
        case (endpoints,same): Fields.raw(U,Id,S,A,R,V,E,g,n,a,p,d,mode,endpoints)

# Authored modes are retained explicit data, independent of effective predicates.
# [proof->req~formalcd-metamodel-realization~1]
def mode_exact(-U:Data,-Id:Data,-S:Data,-A:@p:S -> Data,-R:@p:S -> Data,-V:Data,-E:Data,
    +code:Representation.Code<U,Id,S,A,R,V,E>) ->
    Fn.Same(E,Metadata.Mode,Metadata.modes(V,E,Id,metadata(U,Id,S,A,R,V,E,code)),Original.modes(E,Representation.mode(U,Id,S,A,R,V,E,code))):
  match code:
    case Representation.Code{g,m,n,a,p,d,mode}: Fn.refl(E,Metadata.Mode,Original.modes(E,mode))
