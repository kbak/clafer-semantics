import Base
import ./SourceFixture.bend as Source
import ./Candidate.bend as Candidate
import ./Family.bend as Family
import ./Reference.bend as Reference
import ./Roles.bend as Roles
import ./Occurrence.bend as Occurrence
import ./Shared.bend as Shared
import ./Live.bend as Live
import ../shape/Slots.bend as Slots
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn

# Every role reads its actual owner and presence slot. An absent role has no
# executable constructor; the two reference targets form a genuine cycle.
def roles() -> Roles.Code<Nat,Nat,Source.family()>:
  Candidate.code()

# [proof->req~clafer-mcs-disciplines~1]
def live() -> Roles.Live(Nat,Nat,Source.family(),roles()):
  Candidate.live()

def shape() -> Graph.Shape<Nat,Occurrence.MapId<Nat,Source.family()>>:
  Roles.graph(Nat,Nat,Source.family(),roles())

# These callbacks execute the fixed full endpoints, including selected-super
# shared roles; no precomputed finite graph or observation table is supplied.
# [proof->req~clafer-mcs-disciplines~1]
def endpoints() -> Graph.ShapeValid(Nat,Occurrence.MapId<Nat,Source.family()>,shape()):
  Live.endpoints(Nat,Nat,Source.family(),roles(),Source.live(),live(),Source.live(),live())

# [proof->req~clafer-mcs-disciplines~1]
def local_valid(+owner: Nat) -> Graph.Valid(Family.Classes(Nat,Source.family(),owner),Family.Maps(Nat,Source.family(),owner),Nat,Occurrence.MapId<Nat,Source.family()>,Roles.local_graph(Nat,Source.family(),owner),shape(),Roles.binding(Nat,Nat,Source.family(),roles(),owner)):
  Roles.binding_valid(Nat,Nat,Source.family(),roles(),owner,live())

def head_map() -> Occurrence.MapId<Nat,Source.family()>:
  Occurrence.Ordinary{1n,Family.MapBox{Slots.HeadMap{Unit{}}}}

def parent_map() -> Occurrence.MapId<Nat,Source.family()>:
  Occurrence.Ordinary{1n,Family.MapBox{Slots.ParentMap{Unit{}}}}

def reference_map() -> Occurrence.MapId<Nat,Source.family()>:
  Occurrence.Ordinary{1n,Family.MapBox{Slots.DereferenceMap{Unit{}}}}

def target_map() -> Occurrence.MapId<Nat,Source.family()>:
  Occurrence.Ordinary{1n,Family.MapBox{Slots.TargetMap{Unit{},Unit{}}}}

def head_inclusion() -> Occurrence.MapId<Nat,Source.family()>:
  Occurrence.Inclusion{2n,Occurrence.SelectedBox{Shared.Head{}}}

def source_inclusion() -> Occurrence.MapId<Nat,Source.family()>:
  Occurrence.Inclusion{2n,Occurrence.SelectedBox{Shared.Source{Unit{},Unit{}}}}

def target_inclusion() -> Occurrence.MapId<Nat,Source.family()>:
  Occurrence.Inclusion{2n,Occurrence.SelectedBox{Shared.Target{Unit{},Unit{}}}}

def source_at(+shape: Graph.Shape<Nat,Occurrence.MapId<Nat,Source.family()>>,+edge: Occurrence.MapId<Nat,Source.family()>,valid: Graph.ShapeValid(Nat,Occurrence.MapId<Nat,Source.family()>,shape)) -> Nat:
  match shape:
    case Graph.Shape{source,target}:
      match valid:
        case (left,right): Fn.observe(Occurrence.MapId<Nat,Source.family()>,Nat,source,edge,left)

def target_at(+shape: Graph.Shape<Nat,Occurrence.MapId<Nat,Source.family()>>,+edge: Occurrence.MapId<Nat,Source.family()>,valid: Graph.ShapeValid(Nat,Occurrence.MapId<Nat,Source.family()>,shape)) -> Nat:
  match shape:
    case Graph.Shape{source,target}:
      match valid:
        case (left,right): Fn.observe(Occurrence.MapId<Nat,Source.family()>,Nat,target,edge,right)

def source(+edge: Occurrence.MapId<Nat,Source.family()>) -> Nat:
  source_at(shape(),edge,endpoints())

def target(+edge: Occurrence.MapId<Nat,Source.family()>) -> Nat:
  target_at(shape(),edge,endpoints())
