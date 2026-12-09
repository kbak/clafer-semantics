import Base
import ../disciplines/ArityPacket.bend as Packet
import ../disciplines/ArityContext.bend as Context
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../disciplines/FiberArity.bend as Arity
import ../../DPGraph/semantic/Graph.bend as Graph

def absurd(-T: Type,e: Empty) -> T:
  match e:

# A missing candidate cannot satisfy any actual formula object.
# [proof->req~formalcd-metamodel-disciplines~1]
def no_formula(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data,
    -arity: @s: S -> Graph.Shape<A(s),R(s)>, +target: Graph.Shape<V,E>, +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>,
    +f: Packet.Formulas(U,p), proof: Arity.Meaning<U,S,A,R,V,E,arity,target,context,p,Descriptor.missing(U,S,A,R,V,E,p)>) -> Empty:
  Descriptor.missing_rejected(U,S,A,R,V,E,arity,target,context,p,f,Arity.formula(U,S,A,R,V,E,arity,target,context,p,Descriptor.missing(U,S,A,R,V,E,p),f,proof))

# With no formula objects, replacing a missing descriptor does not alter any
# obligation. Admission, extents and endpoint equations are retained unchanged.
# [proof->req~formalcd-metamodel-disciplines~1]
def replace(-U: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -V: Data, -E: Data,
    -arity: @s: S -> Graph.Shape<A(s),R(s)>, +target: Graph.Shape<V,E>, +context: Context.Code<U,S,V,E>, +p: Packet.Code<U>, +d: Descriptor.Code<U,S,A,R,V,E,p>,
    proof: Arity.Meaning<U,S,A,R,V,E,arity,target,context,p,Descriptor.missing(U,S,A,R,V,E,p)>) -> Arity.Meaning<U,S,A,R,V,E,arity,target,context,p,d>:
  match proof:
    case Arity.Meaning{admitted,classes,maps,symbols,sources,targets,formulas}:
      Arity.Meaning{admitted,classes,maps,symbols,sources,targets,f => absurd(Descriptor.ValidAt<U,S,A,R,V,E,arity,target,context,p,d,f>,Descriptor.missing_rejected(U,S,A,R,V,E,arity,target,context,p,f,formulas(f)))}
