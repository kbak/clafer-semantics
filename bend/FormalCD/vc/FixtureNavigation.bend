import Base
import ./FixtureBase.bend as BaseFixture
import ./Inherited.bend as Inherited
import ../integer/Integer.bend as Z
import ../integer/Fixture.bend as Integer
import ../integer/Realization.bend as Realization
import ../integer/Singleton.bend as Singleton
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/support/Core.bend as Key
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow

# Generic elimination keeps opaque validity packets out of specialized matches.
def fold(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
    +c: Inherited.Code<A,C,B,H,V>, -a: A, -n: Z.Integer, -T: Type,
    witness: Inherited.Witness<A,C,B,H,V,c,a,n>,
    finish: @+i: H -> @+v: V -> Family.Member(A,C,H,Inherited.inclusion(A,C,B,H,V,c),a,i) ->
      Key.Matching(A,C,B,H,V,Inherited.inclusion(A,C,B,H,V,c),Inherited.version(A,C,B,H,V,c),i,v) ->
      Inherited.Decoded(A,C,B,H,V,c,v,n) -> T) -> T:
  match witness:
    case Inherited.Witness{i,v,owned,joined,decoded}: finish(i,v,owned,joined,decoded)

def code(+b: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Inherited.Code<Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>>:
  Inherited.Code{Arrow.wrap_span(Vertex.Box<Unit>,Vertex.Box<Bool>,Unit,BaseFixture.inclusion(b)),
    Arrow.wrap_span(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Bool,BaseFixture.version(display,ecu)),
    Fn.compose(Vertex.Box<Z.Integer>,Integer.Object,Z.Integer,
      Vertex.embedding(Integer.Object,Realization.domain(Integer.Object,Integer.realization())),Realization.decoding(Integer.Object,Integer.realization()))}

def unit_equal(+a: Vertex.Box<Unit>, +b: Vertex.Box<Unit>) -> {a == b : Vertex.Box<Unit>}:
  match a b:
    case Vertex.Box{x} Vertex.Box{y}:
      Equal.cong(Unit,Vertex.Box<Unit>,u => Vertex.Box{u},x,y,Singleton.unit_equal(x,y))

# [proof->req~formalcd-vc-semantics~1]
def witness(+b: Bool, +display: Z.Integer, +ecu: Z.Integer, +a: Vertex.Box<Unit>) ->
    Inherited.Witness<Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,code(b,display,ecu),a,BaseFixture.pick(display,ecu,b)>:
  Inherited.Witness{Vertex.Box{Unit{}},Vertex.Box{b},unit_equal(Vertex.Box{Unit{}},a),{==},{==}}

def finish(+b: Bool, +display: Z.Integer, +ecu: Z.Integer, -n: Z.Integer, +v: Vertex.Box<Bool>,
    joined: {Vertex.Box{b} == Vertex.Box{Vertex.unbox(Bool,v)} : Vertex.Box<Bool>},
    decoded: {n == BaseFixture.pick(display,ecu,Vertex.unbox(Bool,v)) : Z.Integer}) -> {n == BaseFixture.pick(display,ecu,b) : Z.Integer}:
  Equal.trans(Z.Integer,n,BaseFixture.pick(display,ecu,Vertex.unbox(Bool,v)),BaseFixture.pick(display,ecu,b),decoded,
    Equal.cong(Bool,Z.Integer,BaseFixture.pick(display,ecu),Vertex.unbox(Bool,v),b,
      Equal.sym(Bool,b,Vertex.unbox(Bool,v),Equal.cong(Vertex.Box<Bool>,Bool,Vertex.unbox(Bool),Vertex.Box{b},Vertex.Box{Vertex.unbox(Bool,v)},joined))))

# Every competing actual navigation witness yields the same fixed integer.
# [proof->req~formalcd-vc-semantics~1]
def unique(+b: Bool, +display: Z.Integer, +ecu: Z.Integer, -a: Vertex.Box<Unit>, +n: Z.Integer,
    w: Inherited.Witness<Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,code(b,display,ecu),a,n>) -> {n == BaseFixture.pick(display,ecu,b) : Z.Integer}:
  fold(Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,code(b,display,ecu),a,n,
    {n == BaseFixture.pick(display,ecu,b) : Z.Integer},w,i => v => owned => joined => decoded => finish(b,display,ecu,n,v,joined,decoded))

# [proof->req~formalcd-vc-semantics~1]
def value(+b: Bool, +display: Z.Integer, +ecu: Z.Integer, +a: Vertex.Box<Unit>) ->
    Inherited.Value<Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,code(b,display,ecu),a>:
  Inherited.Value{BaseFixture.pick(display,ecu,b),witness(b,display,ecu,a),n => w => unique(b,display,ecu,a,n,w)}

def read(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data, -c: Inherited.Code<A,C,B,H,V>, -a: A,
    value: Inherited.Value<A,C,B,H,V,c,a>) -> Z.Integer:
  match value:
    case Inherited.Value{integer,witness,unique}: integer

# The executable value comes from the retained navigation certificate.
def observed(+b: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Z.Integer:
  read(Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,code(b,display,ecu),Vertex.Box{Unit{}},value(b,display,ecu,Vertex.Box{Unit{}}))
