import Base
import ./KeyCast.bend as Cast
import ./KeyArrow.bend as ArrowBag
import ./KeyAdmission.bend as Admission
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Vocabulary
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/bagkeys/Members.bend as Out
import ../../DPGraph/bagkeys/Meaning.bend as Key

# SoSyM Table 3: transport each original bag only when that indexed component
# is requested. The center path is shared by every component and both values.
# [proof->req~predicate-key~1]
def forward(-U: Data, -n: Nat, +p: Packet.FanOut<U,n>, +q: Packet.FanOut<U,n>,
    admitted: Binding.Admission(U,Arity.Fan<Index.At(n)>,Index.At(n),Packet.fan_out_code(U,n,p)),
    same: Graph.Same(Arity.Fan<Index.At(n)>,Index.At(n),Vertex.Code<U>,Arrow.Code<U>,Packet.fan_out_code(U,n,p),Packet.fan_out_code(U,n,q)),
    proof: Dispatch.key(U,n,p)) -> Dispatch.key(U,n,q):
  match p q:
    case Packet.FanOut{c,members,H,I,Out.Code{ps,pt,pk}} Packet.FanOut{d,targets,K,J,Out.Code{qs,qt,qk}}:
      match admitted:
        case (av,ae):
          match same:
            case (vertices,edges):
              +center: {d == c : Vertex.Code<U>} = Equal.sym(Vertex.Code<U>,c,d,vertices(Arity.Center{}))
              x => y => bags => Cast.injective(U,d,c,center,x,y)(
                proof(Cast.cast(U,d,c,center,x),Cast.cast(U,d,c,center,y),
                  i => ArrowBag.aligned(U,c,d,members(i),targets(i),H(i),I(i),K(i),J(i),
                    Out.member(Index.At(n),Vertex.Carrier(U,c),Packet.Carriers(U,Index.At(n),members),H,I,Out.Code{ps,pt,pk},i),Out.member(Index.At(n),Vertex.Carrier(U,d),Packet.Carriers(U,Index.At(n),targets),K,J,Out.Code{qs,qt,qk},i),
                    Out.key(Index.At(n),Vertex.Carrier(U,c),Packet.Carriers(U,Index.At(n),members),H,I,Out.Code{ps,pt,pk},i),Out.key(Index.At(n),Vertex.Carrier(U,d),Packet.Carriers(U,Index.At(n),targets),K,J,Out.Code{qs,qt,qk},i),
                    center,Equal.sym(Arrow.Code<U>,Arrow.Code{c,members(i),H(i),I(i),Out.member(Index.At(n),Vertex.Carrier(U,c),Packet.Carriers(U,Index.At(n),members),H,I,Out.Code{ps,pt,pk},i),Out.key(Index.At(n),Vertex.Carrier(U,c),Packet.Carriers(U,Index.At(n),members),H,I,Out.Code{ps,pt,pk},i)},Arrow.Code{d,targets(i),K(i),J(i),Out.member(Index.At(n),Vertex.Carrier(U,d),Packet.Carriers(U,Index.At(n),targets),K,J,Out.Code{qs,qt,qk},i),Out.key(Index.At(n),Vertex.Carrier(U,d),Packet.Carriers(U,Index.At(n),targets),K,J,Out.Code{qs,qt,qk},i)},edges(i)),x,y,
                    Admission.vertex_at(U,Arity.Fan<Index.At(n)>,Packet.fan_vertex(U,Index.At(n),c,members),Arity.Center{},av(Arity.Center{})),
                    Admission.arrow_at(U,Index.At(n),i => Arrow.Code{c,members(i),H(i),I(i),Out.member(Index.At(n),Vertex.Carrier(U,c),Packet.Carriers(U,Index.At(n),members),H,I,Out.Code{ps,pt,pk},i),Out.key(Index.At(n),Vertex.Carrier(U,c),Packet.Carriers(U,Index.At(n),members),H,I,Out.Code{ps,pt,pk},i)},i,ae(i)),bags(i))))
