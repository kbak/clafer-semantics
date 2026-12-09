import Base
import ./Shape.bend as Shape
import ./Packet.bend as Packet
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow

# Nondependent observations retain all literal vertex and arrow descriptors.
# [impl->req~formalcd-vc-semantics~1]
type Code<-U: Data> is Data:
  Code{+comp: Vertex.Code<U>, +ecu: Vertex.Code<U>, +display: Vertex.Code<U>, +integers: Vertex.Code<U>,
    +server: Arrow.Code<U>, +i1: Arrow.Code<U>, +i2: Arrow.Code<U>, +version: Arrow.Code<U>}

def packet(-U: Data, +p: Packet.Code<U>) -> Code<U>:
  Code{Packet.vertex(U,p,Shape.Comp{}),Packet.vertex(U,p,Shape.ECU{}),Packet.vertex(U,p,Shape.Display{}),Packet.vertex(U,p,Shape.Int{}),
    Packet.edge(U,p,Shape.Server{}),Packet.edge(U,p,Shape.I1{}),Packet.edge(U,p,Shape.I2{}),Packet.edge(U,p,Shape.Version{})}

def Equal(-U: Data, b: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>, c: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>) -> Data:
  match b c:
    case Graph.Code{Fn.Code{v},Fn.Code{e}} Graph.Code{Fn.Code{w},Fn.Code{f}}:
      {Code{v(Shape.Comp{}),v(Shape.ECU{}),v(Shape.Display{}),v(Shape.Int{}),e(Shape.Server{}),e(Shape.I1{}),e(Shape.I2{}),e(Shape.Version{})} == Code{w(Shape.Comp{}),w(Shape.ECU{}),w(Shape.Display{}),w(Shape.Int{}),f(Shape.Server{}),f(Shape.I1{}),f(Shape.I2{}),f(Shape.Version{})} : Code<U>}

# Four independent queries certify the same fixed full maps; no callback is copied.
type Copies<-U: Data, -b: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>, -c: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>> is Type:
  Copies{first: Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,b,c),
    second: Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,b,c),
    third: Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,b,c),
    fourth: Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,b,c)}

def equal_fields(-U: Data, -comp: Vertex.Code<U>, -ecu: Vertex.Code<U>, -display: Vertex.Code<U>, -integers: Vertex.Code<U>, -server: Arrow.Code<U>, -i1: Arrow.Code<U>, -i2: Arrow.Code<U>, -version: Arrow.Code<U>,
  -comp2: Vertex.Code<U>, -ecu2: Vertex.Code<U>, -display2: Vertex.Code<U>, -integers2: Vertex.Code<U>, -server2: Arrow.Code<U>, -i12: Arrow.Code<U>, -i22: Arrow.Code<U>, -version2: Arrow.Code<U>,
  e0: {comp == comp2 : Vertex.Code<U>}, e1: {ecu == ecu2 : Vertex.Code<U>}, e2: {display == display2 : Vertex.Code<U>}, e3: {integers == integers2 : Vertex.Code<U>}, e4: {server == server2 : Arrow.Code<U>}, e5: {i1 == i12 : Arrow.Code<U>}, e6: {i2 == i22 : Arrow.Code<U>}, e7: {version == version2 : Arrow.Code<U>}) ->
  {Code{comp,ecu,display,integers,server,i1,i2,version} == Code{comp2,ecu2,display2,integers2,server2,i12,i22,version2} : Code<U>}:
  %e0 : {Code{comp,ecu,display,integers,server,i1,i2,version} == Code{_,ecu2,display2,integers2,server2,i12,i22,version2} : Code<U>}
  %e1 : {Code{comp,ecu,display,integers,server,i1,i2,version} == Code{comp,_,display2,integers2,server2,i12,i22,version2} : Code<U>}
  %e2 : {Code{comp,ecu,display,integers,server,i1,i2,version} == Code{comp,ecu,_,integers2,server2,i12,i22,version2} : Code<U>}
  %e3 : {Code{comp,ecu,display,integers,server,i1,i2,version} == Code{comp,ecu,display,_,server2,i12,i22,version2} : Code<U>}
  %e4 : {Code{comp,ecu,display,integers,server,i1,i2,version} == Code{comp,ecu,display,integers,_,i12,i22,version2} : Code<U>}
  %e5 : {Code{comp,ecu,display,integers,server,i1,i2,version} == Code{comp,ecu,display,integers,server,_,i22,version2} : Code<U>}
  %e6 : {Code{comp,ecu,display,integers,server,i1,i2,version} == Code{comp,ecu,display,integers,server,i1,_,version2} : Code<U>}
  %e7 : {Code{comp,ecu,display,integers,server,i1,i2,version} == Code{comp,ecu,display,integers,server,i1,i2,_} : Code<U>}
  {==}

# [proof->req~formalcd-vc-semantics~1]
def equal(-U: Data, +b: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>, +c: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>, copies: Copies<U,b,c>) -> Equal(U,b,c):
  match b c:
    case Graph.Code{Fn.Code{v},Fn.Code{e}} Graph.Code{Fn.Code{v2},Fn.Code{e2}}:
      match copies:
        case Copies{(v0,e0),(v1,e1),(v2p,e2p),(v3,e3)}:
          equal_fields(U,v(Shape.Comp{}),v(Shape.ECU{}),v(Shape.Display{}),v(Shape.Int{}),e(Shape.Server{}),e(Shape.I1{}),e(Shape.I2{}),e(Shape.Version{}),
            v2(Shape.Comp{}),v2(Shape.ECU{}),v2(Shape.Display{}),v2(Shape.Int{}),e2(Shape.Server{}),e2(Shape.I1{}),e2(Shape.I2{}),e2(Shape.Version{}),
            v0(Shape.Comp{}),v1(Shape.ECU{}),v2p(Shape.Display{}),v3(Shape.Int{}),e0(Shape.Server{}),e1(Shape.I1{}),e2p(Shape.I2{}),e3(Shape.Version{}))

def refl(-U: Data, +b: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>) -> Copies<U,b,b>:
  Copies{Graph.refl(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,b),Graph.refl(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,b),Graph.refl(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,b),Graph.refl(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,b)}

# [proof->req~formalcd-vc-semantics~1]
def packets(-U: Data, +p: Packet.Code<U>, +q: Packet.Code<U>, copies: Copies<U,Packet.binding(U,p),Packet.binding(U,q)>) -> {packet(U,p) == packet(U,q) : Code<U>}:
  equal(U,Packet.binding(U,p),Packet.binding(U,q),copies)
