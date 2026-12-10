import Base
import ./SourceFixture.bend as Source
import ./Family.bend as Family
import ./Reference.bend as Reference
import ./Roles.bend as Roles
import ./Cojoining.bend as Cojoining
import ./Live.bend as Live
import ./Occurrence.bend as Occurrence
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../shape/Slots.bend as Slots

# The alternate assignment keeps the complete local carriers and all reference
# targets, but incorrectly resolves every source class to its own owner.
def vertex(+owner: Nat,slot: Family.Classes(Nat,Source.family(),owner)) -> Nat:
  match slot:
    case Family.ClassBox{Slots.HeadClass{}}: owner
    case Family.ClassBox{Slots.SourceClass{present}}: owner
    case Family.ClassBox{Slots.TargetClass{present}}: Reference.get(Nat,Reference.target(Nat,Family.reference(Nat,Source.row(owner))),owner)

def code() -> Roles.Code<Nat,Nat,Source.family()>:
  Roles.Code{c => slot => vertex(c,slot)}

def live() -> Roles.Live(Nat,Nat,Source.family(),code()):
  c => slot => (vertex(c,slot),{==})

def is_zero(value: Nat) -> Bool:
  match value:
    case 0n: True{}
    case 1n+rest: False{}

# The moved graph and every local full binding remain well typed.
# [proof->req~clafer-mcs-disciplines~1]
def endpoints() -> Graph.ShapeValid(Nat,Occurrence.MapId<Nat,Source.family()>,Roles.graph(Nat,Nat,Source.family(),code())):
  Live.endpoints(Nat,Nat,Source.family(),code(),Source.live(),live(),Source.live(),live())

# [proof->req~clafer-mcs-disciplines~1]
def rejected(proof: Cojoining.Cojoining<Nat,Nat,Source.family(),code()>) -> Empty:
  match proof:
    case Cojoining.Cojoining{injective,surjective,parent,target}:
      Logic.false_true(Equal.cong(Nat,Bool,is_zero,1n,0n,parent(1n,0n,{==},Family.ClassBox{Slots.SourceClass{Unit{}}},{==})))
