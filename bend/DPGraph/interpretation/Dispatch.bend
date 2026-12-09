import Base
import ../semantic/Graph.bend as Graph
import ../ambient/Vertex.bend as Vertex
import ../ambient/Arrow.bend as Arrow
import ../signature/Vocabulary.bend as Vocabulary
import ../signature/Arity.bend as Arity
import ../signature/Index.bend as Index
import ../predicates/Unary.bend as Unary
import ../pathpredicates/Meaning.bend as Path
import ../bagkeys/Meaning.bend as Bag
import ../coverage/Meaning.bend as Coverage
import ../inclusion/Inclusion.bend as Literal
import ../multiplicity/Meaning.bend as Multiplicity
import ./Packet.bend as Packet

# SoSyM Table 3/A.1: each symbol retains its entire range or family payload.
# [impl->req~predicate-interpretation~1]
def PacketFor(-U: Data, symbol: Vocabulary.Symbol) -> Data:
  match symbol:
    case Vocabulary.Inverse{}:
      Packet.Opposite<U>
    case Vocabulary.Commutation{}:
      Packet.Triangle<U>
    case Vocabulary.KeyFamily{n}:
      Packet.FanOut<U,n>
    case Vocabulary.Cover{n}:
      Packet.FanIn<U,n>
    case Vocabulary.Disjoint{n}:
      Packet.FanIn<U,n>
    case Vocabulary.SetValued{}:
      Packet.Unary<U>
    case Vocabulary.Total{}:
      Packet.Unary<U>
    case Vocabulary.SingleValued{}:
      Packet.Unary<U>
    case Vocabulary.Inclusion{}:
      Packet.Unary<U>
    case Vocabulary.TargetMultiplicity{range}:
      Packet.Unary<U>
    case Vocabulary.SourceMultiplicity{range}:
      Packet.Unary<U>

# Full vertex and edge actions are preserved; repeated arguments stay repeated.
# [impl->req~predicate-arities~1]
def code(-U: Data, symbol: Vocabulary.Symbol, packet: PacketFor(U,symbol)) -> Graph.Code<Arity.vertices(symbol),Arity.edges(symbol),Vertex.Code<U>,Arrow.Code<U>>:
  match symbol:
    case Vocabulary.Inverse{}:
      Packet.opposite_code(U,packet)
    case Vocabulary.Commutation{}:
      Packet.triangle_code(U,packet)
    case Vocabulary.KeyFamily{n}:
      Packet.fan_out_code(U,n,packet)
    case Vocabulary.Cover{n}:
      Packet.fan_in_code(U,n,packet)
    case Vocabulary.Disjoint{n}:
      Packet.fan_in_code(U,n,packet)
    case Vocabulary.SetValued{}:
      Packet.unary_code(U,packet)
    case Vocabulary.Total{}:
      Packet.unary_code(U,packet)
    case Vocabulary.SingleValued{}:
      Packet.unary_code(U,packet)
    case Vocabulary.Inclusion{}:
      Packet.unary_code(U,packet)
    case Vocabulary.TargetMultiplicity{range}:
      Packet.unary_code(U,packet)
    case Vocabulary.SourceMultiplicity{range}:
      Packet.unary_code(U,packet)

def set_valued(-U: Data, packet: Packet.Unary<U>) -> Type:
  match packet:
    case Packet.Unary{s,t,Packet.Edge{H,I,q,k}}:
      Unary.SetValued(Vertex.Carrier(U,s),Vertex.Carrier(U,t),Vertex.Box<H>,Vertex.Box<I>,Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q),Arrow.wrap_key(H,I,k))

def total(-U: Data, packet: Packet.Unary<U>) -> Type:
  match packet:
    case Packet.Unary{s,t,Packet.Edge{H,I,q,k}}:
      Unary.Total(Vertex.Carrier(U,s),Vertex.Carrier(U,t),Vertex.Box<H>,Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q))

def single_valued(-U: Data, packet: Packet.Unary<U>) -> Type:
  match packet:
    case Packet.Unary{s,t,Packet.Edge{H,I,q,k}}:
      Unary.SingleValued(Vertex.Carrier(U,s),Vertex.Carrier(U,t),Vertex.Box<H>,Vertex.Box<I>,Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q),Arrow.wrap_key(H,I,k))

def inclusion(-U: Data, packet: Packet.Unary<U>) -> Type:
  match packet:
    case Packet.Unary{s,t,Packet.Edge{H,I,q,k}}:
      Literal.Inclusion(U,Vertex.Carrier(U,s),Vertex.Carrier(U,t),Vertex.Box<H>,Vertex.Box<I>,Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q),Arrow.wrap_key(H,I,k),Vertex.embedding(U,s),Vertex.embedding(U,t))

def target_multiplicity(-U: Data, range: Vocabulary.Range, packet: Packet.Unary<U>) -> Type:
  match packet:
    case Packet.Unary{s,t,Packet.Edge{H,I,q,k}}:
      Multiplicity.TargetMultiplicity(Vertex.Carrier(U,s),Vertex.Carrier(U,t),Vertex.Box<H>,Vertex.Box<I>,Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q),Arrow.wrap_key(H,I,k),range)

def source_multiplicity(-U: Data, range: Vocabulary.Range, packet: Packet.Unary<U>) -> Type:
  match packet:
    case Packet.Unary{s,t,Packet.Edge{H,I,q,k}}:
      Multiplicity.SourceMultiplicity(Vertex.Carrier(U,s),Vertex.Carrier(U,t),Vertex.Box<H>,Vertex.Box<I>,Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q),Arrow.wrap_key(H,I,k),range)

def inverse(-U: Data, packet: Packet.Opposite<U>) -> Type:
  match packet:
    case Packet.Opposite{s,t,Packet.Edge{H,I,q,qi},Packet.Edge{K,J,r,ri}}:
      Path.Inverse(Vertex.Carrier(U,s),Vertex.Carrier(U,t),Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<I>,Vertex.Box<J>,
        Arrow.wrap_span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,q),Arrow.wrap_span(Vertex.Carrier(U,t),Vertex.Carrier(U,s),K,r),Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri))

def commutation(-U: Data, packet: Packet.Triangle<U>) -> Type:
  match packet:
    case Packet.Triangle{a,b,c,Packet.Edge{H,I,q,qi},Packet.Edge{K,J,r,ri},Packet.Edge{M,N,s,si}}:
      Path.Commutation(Vertex.Carrier(U,a),Vertex.Carrier(U,b),Vertex.Carrier(U,c),Vertex.Box<H>,Vertex.Box<K>,Vertex.Box<M>,Vertex.Box<I>,Vertex.Box<J>,Vertex.Box<N>,
        Arrow.wrap_span(Vertex.Carrier(U,a),Vertex.Carrier(U,b),H,q),Arrow.wrap_span(Vertex.Carrier(U,b),Vertex.Carrier(U,c),K,r),Arrow.wrap_span(Vertex.Carrier(U,a),Vertex.Carrier(U,c),M,s),Arrow.wrap_key(H,I,qi),Arrow.wrap_key(K,J,ri),Arrow.wrap_key(M,N,si))

def key(-U: Data, -n: Nat, packet: Packet.FanOut<U,n>) -> Type:
  match packet:
    case Packet.FanOut{center,members,H,I,family}:
      Bag.KeyLaw(Index.At(n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(n),members),Packet.Boxes(Index.At(n),H),Packet.Boxes(Index.At(n),I),
        Packet.wrap_out(Index.At(n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(n),members),H,I,family))

def cover(-U: Data, -n: Nat, packet: Packet.FanIn<U,n>) -> Type:
  match packet:
    case Packet.FanIn{center,members,H,I,family}:
      Coverage.Cover(Index.At(n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(n),members),Packet.Boxes(Index.At(n),H),Packet.Boxes(Index.At(n),I),
        Packet.wrap_in(Index.At(n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(n),members),H,I,family))

def disjoint(-U: Data, -n: Nat, packet: Packet.FanIn<U,n>) -> Type:
  match packet:
    case Packet.FanIn{center,members,H,I,family}:
      Coverage.Disjoint(Index.At(n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(n),members),Packet.Boxes(Index.At(n),H),Packet.Boxes(Index.At(n),I),
        Packet.wrap_in(Index.At(n),Vertex.Carrier(U,center),Packet.Carriers(U,Index.At(n),members),H,I,family))

# The dispatch selects primitive meanings, not executable Boolean approximations.
# [impl->req~predicate-interpretation~1]
def Meaning(-U: Data, symbol: Vocabulary.Symbol, packet: PacketFor(U,symbol)) -> Type:
  match symbol:
    case Vocabulary.Inverse{}:
      inverse(U,packet)
    case Vocabulary.Commutation{}:
      commutation(U,packet)
    case Vocabulary.KeyFamily{n}:
      key(U,n,packet)
    case Vocabulary.Cover{n}:
      cover(U,n,packet)
    case Vocabulary.Disjoint{n}:
      disjoint(U,n,packet)
    case Vocabulary.SetValued{}:
      set_valued(U,packet)
    case Vocabulary.Total{}:
      total(U,packet)
    case Vocabulary.SingleValued{}:
      single_valued(U,packet)
    case Vocabulary.Inclusion{}:
      inclusion(U,packet)
    case Vocabulary.TargetMultiplicity{range}:
      target_multiplicity(U,range,packet)
    case Vocabulary.SourceMultiplicity{range}:
      source_multiplicity(U,range,packet)
