import Base
import ./FixtureBase.bend as BaseFixture
import ./FixtureNavigation.bend as Navigation
import ./Inherited.bend as Inherited
import ./Value.bend as Value
import ../integer/Integer.bend as Z
import ../integer/Fixture.bend as Integer
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/inclusion/Inclusion.bend as Inclusion
import ../../DPGraph/navigation/One.bend as One
import ../../DPGraph/navigation/OneSpan.bend as OneSpan
import ../../DPGraph/multiplicity/Meaning.bend as Multiplicity

def box_eta(-A: Data, +x: Vertex.Box<A>) -> {Vertex.Box{Vertex.unbox(A,x)} == x : Vertex.Box<A>}:
  match x:
    case Vertex.Box{a}: {==}

# Both component views preserve their literal ambient objects.
# [proof->req~formalcd-vc-semantics~1]
def inclusion(+b: Bool) -> Inclusion.Inclusion(Integer.Object,Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Unit>,Vertex.Box<Unit>,
    Arrow.wrap_span(Vertex.Box<Unit>,Vertex.Box<Bool>,Unit,BaseFixture.inclusion(b)),Arrow.wrap_key(Unit,Unit,Fn.identity(Unit)),
    Vertex.embedding(Integer.Object,BaseFixture.view(b)),Vertex.embedding(Integer.Object,BaseFixture.component())):
  a => Inclusion.At{Vertex.Box{Unit{}},Vertex.Box{b},Navigation.unit_equal(Vertex.Box{Unit{}},a),{==},{==},
    x => y => sx => sy => Navigation.unit_equal(Vertex.Box{Vertex.unbox(Unit,x)},Vertex.Box{Vertex.unbox(Unit,y)})}

# Every component owns precisely one original version link, even for equal values.
# [proof->req~formalcd-vc-semantics~1]
def version(+display: Z.Integer, +ecu: Z.Integer) -> Multiplicity.TargetMultiplicity(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Bool>,Vertex.Box<Bool>,
    Arrow.wrap_span(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Bool,BaseFixture.version(display,ecu)),Arrow.wrap_key(Bool,Bool,Fn.identity(Bool)),One.range()):
  OneSpan.of_total_single(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Bool>,Vertex.Box<Bool>,
    Arrow.wrap_span(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Bool,BaseFixture.version(display,ecu)),Arrow.wrap_key(Bool,Bool,Fn.identity(Bool)),
    a => (a,box_eta(Bool,a)),x => y => same => same)

# [proof->req~formalcd-vc-semantics~1]
def inputs(+b: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Value.Inputs<Integer.Object,Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Unit>,Vertex.Box<Bool>,
    Navigation.code(b,display,ecu),Arrow.wrap_key(Unit,Unit,Fn.identity(Unit)),Arrow.wrap_key(Bool,Bool,Fn.identity(Bool)),
    Vertex.embedding(Integer.Object,BaseFixture.view(b)),Vertex.embedding(Integer.Object,BaseFixture.component())>:
  Value.Inputs{inclusion(b),version(display,ecu),
    x => y => same => Arrow.wrap_respect(Vertex.Box<Unit>,Vertex.Box<Bool>,Unit,Unit,BaseFixture.inclusion(b),Fn.identity(Unit),
      x => y => eq => BaseFixture.respect(Vertex.Box<Unit>,Vertex.Box<Bool>,Unit,BaseFixture.inclusion(b),x,y,eq),x,y,same),
    x => y => same => Arrow.wrap_respect(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Bool,Bool,BaseFixture.version(display,ecu),Fn.identity(Bool),
      x => y => eq => BaseFixture.respect(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Bool,BaseFixture.version(display,ecu),x,y,eq),x,y,same),
    v => (BaseFixture.pick(display,ecu,Vertex.unbox(Bool,v)),{==})}

# This is the production inclusion/1..1 navigation constructor.
# [proof->req~formalcd-vc-semantics~1]
def normalized(+b: Bool, +display: Z.Integer, +ecu: Z.Integer, +a: Vertex.Box<Unit>) ->
    Inherited.Value<Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,Navigation.code(b,display,ecu),a>:
  Value.values(Integer.Object,Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Unit>,Vertex.Box<Bool>,
    Navigation.code(b,display,ecu),Arrow.wrap_key(Unit,Unit,Fn.identity(Unit)),Arrow.wrap_key(Bool,Bool,Fn.identity(Bool)),
    Vertex.embedding(Integer.Object,BaseFixture.view(b)),Vertex.embedding(Integer.Object,BaseFixture.component()),inputs(b,display,ecu))(a)

def observed(+b: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Z.Integer:
  Navigation.read(Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,Navigation.code(b,display,ecu),Vertex.Box{Unit{}},normalized(b,display,ecu,Vertex.Box{Unit{}}))

# [proof->req~formalcd-vc-semantics~1]
def observed_value(+b: Bool, +display: Z.Integer, +ecu: Z.Integer) -> {observed(b,display,ecu) == BaseFixture.pick(display,ecu,b) : Z.Integer}:
  {==}
