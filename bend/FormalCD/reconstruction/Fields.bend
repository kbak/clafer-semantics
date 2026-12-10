import Base
import ./Representation.bend as Representation
import ./Membership.bend as Membership
import ../disciplines/NameContext.bend as Names
import ../disciplines/ArityContext.bend as Arity
import ../disciplines/ArityPacket.bend as Packet
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../structure/Raw.bend as Raw
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# SoSyM Appendix 2 Definition 8 (legacy B.4), and the accepted realization
# faithfulness contract: the
# decoder reads the actual retained local data, never a global selector.
# [impl->req~formalcd-metamodel-realization~1]
def metadata(-U: Data,-Id: Data,-S: Data,-V: Data,-E: Data,
    +names: Names.Code<U,Id>,+arities: Arity.Code<U,S,V,E>,+modes: Representation.Modes<E>) -> Metadata.Code<V,E,Id>:
  Metadata.Code{
    Fn.compose(V,U,Name.Name,Arity.vertices(U,S,V,E,arities),Names.name(U,Id,names)),
    Fn.compose(E,U,Name.Name,Arity.arrows(U,S,V,E,arities),Names.name(U,Id,names)),
    Fn.compose(V,U,Metadata.Annotation<Id>,Arity.vertices(U,S,V,E,arities),Names.identifier(U,Id,names)),
    Representation.modes(E,modes)}

# Full typed candidate membership is the existing declaration predicate.
# [impl->req~formalcd-formula-identity~1]
# [impl->req~formalcd-declarations~1]
# [impl->req~formalcd-metamodel-realization~1]
def raw(-U: Data,-Id: Data,-S: Data,-A: @p:S -> Data,-R: @p:S -> Data,-V: Data,-E: Data,
    +carrier: Graph.Shape<V,E>,+names: Names.Code<U,Id>,+arities: Arity.Code<U,S,V,E>,
    +packet: Packet.Code<U>,+descriptor: Descriptor.Code<U,S,A,R,V,E,packet>,+modes: Representation.Modes<E>,
    endpoints: Graph.ShapeValid(V,E,carrier)) -> Raw.Raw<S,A,R,V,E,Id>:
  Raw.Raw{Diagram.Object{carrier,endpoints,Membership.declarations(U,S,A,R,V,E,packet,descriptor),Membership.respects(U,S,A,R,V,E,packet,descriptor)},metadata(U,Id,S,V,E,names,arities,modes)}

# Proof-insensitive raw equality consumes an existing typed membership in each
# direction; it does not duplicate the affine Formula.Valid certificate.
def member(-S:Data,-A:@p:S -> Data,-R:@p:S -> Data,-arity:@p:S -> Graph.Shape<A(p),R(p)>,-V:Data,-E:Data,
    -carrier:Graph.Shape<V,E>,-P:@p:S -> @b:Graph.Code<A(p),R(p),V,E> -> Type,+p:S,+b:Graph.Code<A(p),R(p),V,E>,
    declared:Diagram.Declared(S,A,R,arity,V,E,carrier,P,p,b)) -> P(p,b):
  match declared:
    case (valid,member): member
