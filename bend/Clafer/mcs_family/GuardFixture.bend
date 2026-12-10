import Base
import ./Family.bend as Family
import ./Reference.bend as Reference
import ./SourceFixture.bend as Source
import ./Occurrence.bend as Occurrence
import ./Shared.bend as Shared
import ./Canonical.bend as Canonical
import ./Cojoining.bend as Cojoining
import ./Roles.bend as Roles
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# Raw data intentionally lacks family well-formedness: its parentless/basic
# subtype still has a selected super. Canonical cojoining never assumes WF.
def row(owner: Bool) -> Family.Row<Bool>:
  match owner:
    case False{}: Family.Row{None{},Reference.Basic{},Some{True{}},Syntax.SyntheticRoot{},False{},Name.Name{"Sing",{==}},Defaults.one(),Source.group()}
    case True{}: Family.Row{Some{False{}},Reference.Set{False{}},None{},Syntax.User{},False{},Name.Name{"same",{==}},Defaults.one(),Source.group()}

def family() -> Family.Code<Bool>:
  Family.Code{False{},Fn.Code{row}}

# Only the head is shared. Source and target require presence on BOTH sides.
# [proof->req~clafer-mcs-disciplines~1]
def head_only(+slot: Occurrence.At(Bool,family(),False{})) -> {slot == Occurrence.SelectedBox{Shared.Head{}} : Occurrence.At(Bool,family(),False{})}:
  match slot:
    case Occurrence.SelectedBox{Shared.Head{}}: {==}
    case Occurrence.SelectedBox{Shared.Source{absent,present}}:
      Index.absurd({Occurrence.SelectedBox{Shared.Source{absent,present}} == Occurrence.SelectedBox{Shared.Head{}} : Occurrence.At(Bool,family(),False{})},absent)
    case Occurrence.SelectedBox{Shared.Target{absent,present}}:
      Index.absurd({Occurrence.SelectedBox{Shared.Target{absent,present}} == Occurrence.SelectedBox{Shared.Head{}} : Occurrence.At(Bool,family(),False{})},absent)

# [proof->req~clafer-mcs-disciplines~1]
def cojoining() -> Cojoining.Cojoining<Bool,Bool,family(),Canonical.code(Bool,family())>:
  Canonical.cojoining(Bool,family())

# [proof->req~clafer-mcs-disciplines~1]
def endpoints() -> ({Roles.source_function(Bool,Bool,False{},row,c => slot => Canonical.vertex(Bool,False{},row,c,slot),Occurrence.Inclusion{False{},Occurrence.SelectedBox{Shared.Head{}}}) == False{} : Bool} &
  {Roles.target_function(Bool,Bool,False{},row,c => slot => Canonical.vertex(Bool,False{},row,c,slot),Occurrence.Inclusion{False{},Occurrence.SelectedBox{Shared.Head{}}}) == True{} : Bool}):
  ({==},{==})

# The same guards apply on the selected super side, independently of family WF.
def reverse_row(owner: Bool) -> Family.Row<Bool>:
  match owner:
    case False{}: Family.Row{Some{True{}},Reference.Set{True{}},Some{True{}},Syntax.User{},False{},Name.Name{"same",{==}},Defaults.one(),Source.group()}
    case True{}: Family.Row{None{},Reference.Basic{},None{},Syntax.SyntheticRoot{},False{},Name.Name{"Sing",{==}},Defaults.one(),Source.group()}

def reverse_family() -> Family.Code<Bool>:
  Family.Code{True{},Fn.Code{reverse_row}}

# [proof->req~clafer-mcs-disciplines~1]
def super_head_only(+slot: Occurrence.At(Bool,reverse_family(),False{})) -> {slot == Occurrence.SelectedBox{Shared.Head{}} : Occurrence.At(Bool,reverse_family(),False{})}:
  match slot:
    case Occurrence.SelectedBox{Shared.Head{}}: {==}
    case Occurrence.SelectedBox{Shared.Source{present,absent}}:
      Index.absurd({Occurrence.SelectedBox{Shared.Source{present,absent}} == Occurrence.SelectedBox{Shared.Head{}} : Occurrence.At(Bool,reverse_family(),False{})},absent)
    case Occurrence.SelectedBox{Shared.Target{present,absent}}:
      Index.absurd({Occurrence.SelectedBox{Shared.Target{present,absent}} == Occurrence.SelectedBox{Shared.Head{}} : Occurrence.At(Bool,reverse_family(),False{})},absent)
