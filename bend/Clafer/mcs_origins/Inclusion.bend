import Base
import ./Registry.bend as Registry
import ./Annotations.bend as Annotations
import ./Rules.bend as Rules
import ../mcs_family/Family.bend as Family
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Expected.bend as Expected
import ../mcs_descent/Metadata.bend as Source
import ../shape/Roles.bend as Local
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

def included(mode: Metadata.Mode) -> Bool:
  match mode:
    case Metadata.Ordinary{}: False{}
    case Metadata.Bag{}: False{}
    case Metadata.Inclusion{}: True{}

def ordinary_mode(+kind: Syntax.DeclKind,+role: Local.MapRole,given: {Local.mode(kind,role) == Metadata.Inclusion{} : Metadata.Mode}) -> Empty:
  match kind:
    case Syntax.Basic{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,included,Metadata.Ordinary{},Metadata.Inclusion{},given))
    case Syntax.ReferenceSet{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,included,Metadata.Ordinary{},Metadata.Inclusion{},given))
    case Syntax.ReferenceBag{}:
      match role:
        case Local.HeadArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,included,Metadata.Ordinary{},Metadata.Inclusion{},given))
        case Local.ParentArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,included,Metadata.Ordinary{},Metadata.Inclusion{},given))
        case Local.DereferenceArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,included,Metadata.Ordinary{},Metadata.Inclusion{},given))
        case Local.TargetArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,included,Metadata.Bag{},Metadata.Inclusion{},given))

def ordinary_row(-C: Data,+family: Family.Code<C>,+c: C,+map: Family.Maps(C,family,c),observed: Fn.RealizationAt(C,Family.Row<C>,Family.rows(C,family),c),
    given: Fn.At(Occurrence.MapId<C,family>,Metadata.Mode,Occurrence.modes(C,family),Occurrence.Ordinary{c,map},Metadata.Inclusion{})) -> Empty:
  match family:
    case Family.Code{root,Fn.Code{rows}}:
      match map:
        case Family.MapBox{slot}:
          match observed:
            case (row,equal):
              ordinary_mode(Reference.kind(C,Family.reference(C,row)),Expected.role(C,family,c,map),
                Equal.trans(Metadata.Mode,Local.mode(Reference.kind(C,Family.reference(C,row)),Expected.role(C,family,c,map)),
                  Local.mode(Reference.kind(C,Family.reference(C,rows(c))),Expected.role(C,family,c,map)),Metadata.Inclusion{},
                  Equal.cong(Family.Row<C>,Metadata.Mode,r => Local.mode(Reference.kind(C,Family.reference(C,r)),Expected.role(C,family,c,map)),row,rows(c),equal),
                  Equal.sym(Metadata.Mode,Metadata.Inclusion{},Local.mode(Reference.kind(C,Family.reference(C,rows(c))),Expected.role(C,family,c,map)),given)))

# Only genuine inclusion occurrences can have Inclusion mode; all ordinary
# roles are excluded from this branch, including bag composite-target maps.
# [proof->req~clafer-gluing-formalcd~1]
def named(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,+edge: Occurrence.MapId<C,family>,
    rule: Rules.Inclusion(C,V,CR,MR,family,labels),live: Family.Live(C,family),
    given: Metadata.ModeAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),edge,Metadata.Inclusion{})) ->
    Metadata.InclusionNameAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),edge):
  match family labels:
    case Family.Code{root,Fn.Code{rows}} Labels.Code{cr,mr,cn,Fn.Code{mn}}:
      match edge:
        case Occurrence.Ordinary{c,map}:
          Index.absurd(Metadata.InclusionNameAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),edge),
            ordinary_row(C,family,c,map,live(c),Equal.sym(Metadata.Mode,Occurrence.mode_function(C,root,rows,edge),Metadata.Inclusion{},given)))
        case Occurrence.Inclusion{c,slot}: rule(c,slot)
