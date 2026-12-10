import Base
import ./Code.bend as Labels
import ./Expected.bend as Expected
import ./Naming.bend as Naming
import ./Facts.bend as Facts
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../shape/Roles.bend as Local
import ../shape/Slots.bend as Slots
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# The target slot already contains the parent presence needed for a head map.
def is_target(role: Local.MapRole) -> Bool:
  match role:
    case Local.HeadArrow{}: False{}
    case Local.ParentArrow{}: False{}
    case Local.DereferenceArrow{}: False{}
    case Local.TargetArrow{}: True{}

# [proof->req~clafer-mcs-disciplines~1]
def head_for_target(-C: Data,+family: Family.Code<C>,+c: C,+target: Family.Maps(C,family,c),tag: Expected.RoleAt(C,family,c,target,Local.TargetArrow{})) ->
    &head: Family.Maps(C,family,c) -> Expected.RoleAt(C,family,c,head,Local.HeadArrow{}):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match target:
        case Family.MapBox{Slots.HeadMap{parent}}:
          Index.absurd((&head: Family.Maps(C,Family.Code{root,Fn.Code{lookup}},c) -> Expected.RoleAt(C,Family.Code{root,Fn.Code{lookup}},c,head,Local.HeadArrow{})),Logic.false_true(Equal.cong(Local.MapRole,Bool,is_target,Local.HeadArrow{},Local.TargetArrow{},tag)))
        case Family.MapBox{Slots.ParentMap{parent}}:
          Index.absurd((&head: Family.Maps(C,Family.Code{root,Fn.Code{lookup}},c) -> Expected.RoleAt(C,Family.Code{root,Fn.Code{lookup}},c,head,Local.HeadArrow{})),Logic.false_true(Equal.cong(Local.MapRole,Bool,is_target,Local.ParentArrow{},Local.TargetArrow{},tag)))
        case Family.MapBox{Slots.DereferenceMap{reference}}:
          Index.absurd((&head: Family.Maps(C,Family.Code{root,Fn.Code{lookup}},c) -> Expected.RoleAt(C,Family.Code{root,Fn.Code{lookup}},c,head,Local.HeadArrow{})),Logic.false_true(Equal.cong(Local.MapRole,Bool,is_target,Local.DereferenceArrow{},Local.TargetArrow{},tag)))
        case Family.MapBox{Slots.TargetMap{parent,reference}}:
          (Family.MapBox{Slots.HeadMap{parent}},{==})

def finish(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,+c: C,+target: Family.Maps(C,family,c),target_tag: Expected.RoleAt(C,family,c,target,Local.TargetArrow{}),
    found: &head: Family.Maps(C,family,c) -> Expected.RoleAt(C,family,c,head,Local.HeadArrow{})) ->
    &head: Family.Maps(C,family,c) -> (Expected.RoleAt(C,family,c,head,Local.HeadArrow{}) & Facts.TargetViaHead(C,family,Labels.map_names(V,Occurrence.MapId<C,family>,CR,MR,labels),c,target,head)):
  match found:
    case (head,tag):
      +head: Family.Maps(C,family,c) = head
      +tag: Expected.RoleAt(C,family,c,head,Local.HeadArrow{}) = tag
      (head,(tag,Facts.target_name_via_head(C,V,CR,MR,family,roles,labels,naming,c,target,head,target_tag,tag)))

# No family well-formedness/cojoining or extra presence premise is needed.
# [proof->req~clafer-mcs-disciplines~1]
def target_name_via_actual_head(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,+c: C,+target: Family.Maps(C,family,c),+tag: Expected.RoleAt(C,family,c,target,Local.TargetArrow{})) ->
    &head: Family.Maps(C,family,c) -> (Expected.RoleAt(C,family,c,head,Local.HeadArrow{}) & Facts.TargetViaHead(C,family,Labels.map_names(V,Occurrence.MapId<C,family>,CR,MR,labels),c,target,head)):
  finish(C,V,CR,MR,family,roles,labels,naming,c,target,tag,head_for_target(C,family,c,target,tag))
