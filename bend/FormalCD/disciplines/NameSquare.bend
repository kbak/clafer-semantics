import Base
import ./NamePacket.bend as NamePacket
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/support/Core.bend as Key
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/isomorphism/Iso.bend as Iso

# Composition retains all composable original link keys, including multiplicity.
def compose(-U: Data, +s: Vertex.Code<U>, +m: Vertex.Code<U>, +t: Vertex.Code<U>,
            e: Packet.Edge<U,s,m>, f: Packet.Edge<U,m,t>) -> Packet.Edge<U,s,t>:
  match e f:
    case Packet.Edge{H,I,q,k} Packet.Edge{K,J,r,j}:
      Packet.Edge{Key.Pullback<Vertex.Carrier(U,s),Vertex.Carrier(U,m),Vertex.Carrier(U,t),H,K,q,r>,Pair.LinkPair<I,J>,
        Key.composition(Vertex.Carrier(U,s),Vertex.Carrier(U,m),Vertex.Carrier(U,t),H,K,q,r),
        Key.pullback_key(Vertex.Carrier(U,s),Vertex.Carrier(U,m),Vertex.Carrier(U,t),H,K,I,J,q,r,k,j)}

def Same(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, e: Packet.Edge<U,s,t>, f: Packet.Edge<U,s,t>) -> Type:
  match e f:
    case Packet.Edge{H,I,q,k} Packet.Edge{K,J,r,j}:
      Iso.Iso<Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,K,I,J,q,r,k,j>

# The actual Predef→Class→Classifier→String and Predef→PredefStr→String paths.
# [impl->req~formalcd-metamodel-disciplines~1]
def Restriction(-U: Data, p: NamePacket.Code<U>) -> Type:
  match p:
    case NamePacket.Code{classifier,classes,maps,inclusions,predefined,singletons,domains,strings,reserved,
                         reserved_in,class_in,map_in,predef_in,sing_in,dom_in,incl_in,names,predef_names}:
      Same(U,predefined,strings,
        compose(U,predefined,classifier,strings,compose(U,predefined,classes,classifier,predef_in,class_in),names),
        compose(U,predefined,reserved,strings,predef_names,reserved_in))

# [proof->req~formalcd-metamodel-disciplines~1]
def refl(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, e: Packet.Edge<U,s,t>) -> Same(U,s,t,e,e):
  match e:
    case Packet.Edge{H,I,q,k}: Iso.refl(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,I,q,k)
