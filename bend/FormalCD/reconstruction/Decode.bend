import Base
import ./Representation.bend as Representation
import ./Membership.bend as Membership
import ../disciplines/FiberContext.bend as Context
import ../disciplines/NameContext.bend as Names
import ../disciplines/ArityContext.bend as Arity
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../structure/Raw.bend as Raw
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# Names and identifiers are decoded through the exposed context embeddings.
# No original source metadata is an argument; mode is separate retained data.
# [impl->req~formalcd-metamodel-realization~1]
def metadata(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    +context: Context.Code<U,Id,S,A,R,V,E>, +modes: Representation.Modes<E>) -> Metadata.Code<V,E,Id>:
  Metadata.Code{
    Fn.compose(V,U,Name.Name,Arity.vertices(U,S,V,E,Context.arities(U,Id,S,A,R,V,E,context)),Names.name(U,Id,Context.names(U,Id,S,A,R,V,E,context))),
    Fn.compose(E,U,Name.Name,Arity.arrows(U,S,V,E,Context.arities(U,Id,S,A,R,V,E,context)),Names.name(U,Id,Context.names(U,Id,S,A,R,V,E,context))),
    Fn.compose(V,U,Metadata.Annotation<Id>,Arity.vertices(U,S,V,E,Context.arities(U,Id,S,A,R,V,E,context)),Names.identifier(U,Id,Context.names(U,Id,S,A,R,V,E,context))),
    Representation.modes(E,modes)}

# [impl->req~formalcd-declarations~1]
def declarations(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    +code: Representation.Code<U,Id,S,A,R,V,E>, symbol: S, binding: Graph.Code<A(symbol),R(symbol),V,E>) -> Type:
  match code:
    case Representation.Code{g,m,c,p,d,mode}: Membership.declarations(U,S,A,R,V,E,p,d,symbol,binding)

# Reconstruction requires local map/packet and selection agreement, not any
# model, support, separation, candidate validity or discipline certificate.
# [impl->req~formalcd-metamodel-realization~1]
def raw(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    +code: Representation.Code<U,Id,S,A,R,V,E>, valid: Representation.Valid(U,Id,S,A,R,V,E,code)) -> Raw.Raw<S,A,R,V,E,Id>:
  match code:
    case Representation.Code{g,m,c,p,d,mode}:
      match valid:
        case (endpoints,(selected,same)):
          Raw.Raw{Diagram.Object{g,endpoints,Membership.declarations(U,S,A,R,V,E,p,d),Membership.respects(U,S,A,R,V,E,p,d)},metadata(U,Id,S,A,R,V,E,c,mode)}

# [proof->req~formalcd-metamodel-realization~1]
def mode_exact(-U: Data, -Id: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    +context: Context.Code<U,Id,S,A,R,V,E>, +modes: Representation.Modes<E>) ->
    Fn.Same(E,Metadata.Mode,Metadata.modes(V,E,Id,metadata(U,Id,S,A,R,V,E,context,modes)),Representation.modes(E,modes)):
  Fn.refl(E,Metadata.Mode,Representation.modes(E,modes))
