import Base
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../disciplines/ArityPacket.bend as Packet
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as Equality
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# SoSyM B.4 Definition 8: an actual selected full candidate, closed under
# complete formula identity. Admission remains the existing Declared boundary.
# [impl->req~formalcd-declarations~1]
type Member<-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    -packet: Packet.Code<U>, -descriptor: Descriptor.Code<U,S,A,R,V,E,packet>, -query: Formula.Code<S,A,R,V,E>> is Type:
  Member{+object: Packet.Formulas(U,packet), +candidate: Formula.Code<S,A,R,V,E>,
    +selected: Descriptor.Selected(U,S,A,R,V,E,packet,descriptor,object,candidate),
    same: Formula.Same(S,A,R,V,E,candidate,query)}

def declarations(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    +packet: Packet.Code<U>, +descriptor: Descriptor.Code<U,S,A,R,V,E,packet>, symbol: S, binding: Graph.Code<A(symbol),R(symbol),V,E>) -> Type:
  Member<U,S,A,R,V,E,packet,descriptor,Formula.Formula{symbol,binding}>

# [proof->req~formalcd-formula-identity~1]
def transport(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    +packet: Packet.Code<U>, +descriptor: Descriptor.Code<U,S,A,R,V,E,packet>,
    +first: Formula.Code<S,A,R,V,E>, +second: Formula.Code<S,A,R,V,E>,
    same: Formula.Same(S,A,R,V,E,first,second), member: Member<U,S,A,R,V,E,packet,descriptor,first>) -> Member<U,S,A,R,V,E,packet,descriptor,second>:
  match member:
    case Member{object,candidate,selected,previous}:
      Member{object,candidate,selected,Equality.trans(S,A,R,V,E,candidate,first,second,previous,same)}

# [proof->req~formalcd-declarations~1]
def respects(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    +packet: Packet.Code<U>, +descriptor: Descriptor.Code<U,S,A,R,V,E,packet>) -> Diagram.Extensional(S,A,R,V,E,declarations(U,S,A,R,V,E,packet,descriptor)):
  symbol => first => second => same => member => transport(U,S,A,R,V,E,packet,descriptor,Formula.Formula{symbol,first},Formula.Formula{symbol,second},({==},same),member)

# [proof->req~formalcd-formula-identity~1]
def selected(-U: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -V: Data, -E: Data,
    +packet: Packet.Code<U>, +descriptor: Descriptor.Code<U,S,A,R,V,E,packet>, +object: Packet.Formulas(U,packet),
    +candidate: Formula.Code<S,A,R,V,E>, +selected: Descriptor.Selected(U,S,A,R,V,E,packet,descriptor,object,candidate)) -> Member<U,S,A,R,V,E,packet,descriptor,candidate>:
  Member{object,candidate,selected,Formula.refl(S,A,R,V,E,candidate)}
