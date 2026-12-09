import Base
import ./Family.bend as Family
import ./Reference.bend as Reference
import ./Occurrence.bend as Occurrence
import ./Shared.bend as Shared
import ./Inclusions.bend as Inclusions
import ./Canonical.bend as Canonical
import ../shape/Slots.bend as Slots
import ../shape/Roles.bend as Local
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic

def disabled(-flag: Bool,equal: {flag == False{} : Bool},slot: Slots.Enabled(flag)) -> Empty:
  %equal : Slots.Enabled(_)
  slot

def sub_source_selected(-C: Data,-root: C,-lookup: C -> Family.Row<C>,+c: C,+s: C,+slot: Occurrence.Selected(C,lookup,c,Some{s}),absent: Family.ParentAt(C,Family.Code{root,Fn.Code{lookup}},c,None{}),
    role: {Inclusions.selected_role(C,lookup,c,Some{s},slot) == Local.SourceRole{} : Local.ClassRole}) -> Empty:
  match slot:
    case Shared.Head{}: Logic.false_true(Equal.cong(Local.ClassRole,Bool,Canonical.is_source,Local.HeadRole{},Local.SourceRole{},role))
    case Shared.Source{p,q}: disabled(Reference.present(C,Family.parent(C,lookup(c))),Equal.cong(Maybe<&2,C>,Bool,Reference.present(C),Family.parent(C,lookup(c)),None{},absent),p)
    case Shared.Target{r,t}: Logic.false_true(Equal.cong(Local.ClassRole,Bool,Canonical.is_source,Local.TargetRole{},Local.SourceRole{},role))

# Selected-super observation identifies the existing occurrence; it does not
# impose family validity or require a forbidden slot to exist.
# [proof->req~clafer-mcs-disciplines~1]
def missing_sub_source(-C: Data,+family: Family.Code<C>,+c: C,+s: C,+selected: Family.SuperAt(C,family,c,Some{s}),+at: Occurrence.At(C,family,c),
    absent: Family.ParentAt(C,family,c,None{}),role: Inclusions.RoleAt(C,family,c,at,Local.SourceRole{})) -> Empty:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match at:
        case Occurrence.SelectedBox{slot}:
          +moved: Occurrence.Selected(C,lookup,c,Some{s}) = Inclusions.reindex(C,lookup,c,Family.super(C,lookup(c)),Some{s},selected,slot)
          sub_source_selected(C,root,lookup,c,s,moved,absent,
            Equal.trans(Local.ClassRole,Inclusions.selected_role(C,lookup,c,Some{s},moved),Inclusions.selected_role(C,lookup,c,Family.super(C,lookup(c)),slot),Local.SourceRole{},
              Inclusions.role_reindex(C,lookup,c,Family.super(C,lookup(c)),Some{s},selected,slot),role))

def super_source_selected(-C: Data,-root: C,-lookup: C -> Family.Row<C>,+c: C,+s: C,+slot: Occurrence.Selected(C,lookup,c,Some{s}),absent: Family.ParentAt(C,Family.Code{root,Fn.Code{lookup}},s,None{}),
    role: {Inclusions.selected_role(C,lookup,c,Some{s},slot) == Local.SourceRole{} : Local.ClassRole}) -> Empty:
  match slot:
    case Shared.Head{}: Logic.false_true(Equal.cong(Local.ClassRole,Bool,Canonical.is_source,Local.HeadRole{},Local.SourceRole{},role))
    case Shared.Source{p,q}: disabled(Reference.present(C,Family.parent(C,lookup(s))),Equal.cong(Maybe<&2,C>,Bool,Reference.present(C),Family.parent(C,lookup(s)),None{},absent),q)
    case Shared.Target{r,t}: Logic.false_true(Equal.cong(Local.ClassRole,Bool,Canonical.is_source,Local.TargetRole{},Local.SourceRole{},role))

# Selected-super observation identifies the existing occurrence; it does not
# impose family validity or require a forbidden slot to exist.
# [proof->req~clafer-mcs-disciplines~1]
def missing_super_source(-C: Data,+family: Family.Code<C>,+c: C,+s: C,+selected: Family.SuperAt(C,family,c,Some{s}),+at: Occurrence.At(C,family,c),
    absent: Family.ParentAt(C,family,s,None{}),role: Inclusions.RoleAt(C,family,c,at,Local.SourceRole{})) -> Empty:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match at:
        case Occurrence.SelectedBox{slot}:
          +moved: Occurrence.Selected(C,lookup,c,Some{s}) = Inclusions.reindex(C,lookup,c,Family.super(C,lookup(c)),Some{s},selected,slot)
          super_source_selected(C,root,lookup,c,s,moved,absent,
            Equal.trans(Local.ClassRole,Inclusions.selected_role(C,lookup,c,Some{s},moved),Inclusions.selected_role(C,lookup,c,Family.super(C,lookup(c)),slot),Local.SourceRole{},
              Inclusions.role_reindex(C,lookup,c,Family.super(C,lookup(c)),Some{s},selected,slot),role))

def sub_target_selected(-C: Data,-root: C,-lookup: C -> Family.Row<C>,+c: C,+s: C,+slot: Occurrence.Selected(C,lookup,c,Some{s}),absent: Family.ReferenceAt(C,Family.Code{root,Fn.Code{lookup}},c,Reference.Basic{}),
    role: {Inclusions.selected_role(C,lookup,c,Some{s},slot) == Local.TargetRole{} : Local.ClassRole}) -> Empty:
  match slot:
    case Shared.Head{}: Logic.false_true(Equal.cong(Local.ClassRole,Bool,Canonical.is_target,Local.HeadRole{},Local.TargetRole{},role))
    case Shared.Source{p,q}: Logic.false_true(Equal.cong(Local.ClassRole,Bool,Canonical.is_target,Local.SourceRole{},Local.TargetRole{},role))
    case Shared.Target{r,t}: disabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c)))),Equal.cong(Reference.Reference<C>,Bool,r => Local.reference(Reference.kind(C,r)),Family.reference(C,lookup(c)),Reference.Basic{},absent),r)

# Selected-super observation identifies the existing occurrence; it does not
# impose family validity or require a forbidden slot to exist.
# [proof->req~clafer-mcs-disciplines~1]
def missing_sub_target(-C: Data,+family: Family.Code<C>,+c: C,+s: C,+selected: Family.SuperAt(C,family,c,Some{s}),+at: Occurrence.At(C,family,c),
    absent: Family.ReferenceAt(C,family,c,Reference.Basic{}),role: Inclusions.RoleAt(C,family,c,at,Local.TargetRole{})) -> Empty:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match at:
        case Occurrence.SelectedBox{slot}:
          +moved: Occurrence.Selected(C,lookup,c,Some{s}) = Inclusions.reindex(C,lookup,c,Family.super(C,lookup(c)),Some{s},selected,slot)
          sub_target_selected(C,root,lookup,c,s,moved,absent,
            Equal.trans(Local.ClassRole,Inclusions.selected_role(C,lookup,c,Some{s},moved),Inclusions.selected_role(C,lookup,c,Family.super(C,lookup(c)),slot),Local.TargetRole{},
              Inclusions.role_reindex(C,lookup,c,Family.super(C,lookup(c)),Some{s},selected,slot),role))

def super_target_selected(-C: Data,-root: C,-lookup: C -> Family.Row<C>,+c: C,+s: C,+slot: Occurrence.Selected(C,lookup,c,Some{s}),absent: Family.ReferenceAt(C,Family.Code{root,Fn.Code{lookup}},s,Reference.Basic{}),
    role: {Inclusions.selected_role(C,lookup,c,Some{s},slot) == Local.TargetRole{} : Local.ClassRole}) -> Empty:
  match slot:
    case Shared.Head{}: Logic.false_true(Equal.cong(Local.ClassRole,Bool,Canonical.is_target,Local.HeadRole{},Local.TargetRole{},role))
    case Shared.Source{p,q}: Logic.false_true(Equal.cong(Local.ClassRole,Bool,Canonical.is_target,Local.SourceRole{},Local.TargetRole{},role))
    case Shared.Target{r,t}: disabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(s)))),Equal.cong(Reference.Reference<C>,Bool,r => Local.reference(Reference.kind(C,r)),Family.reference(C,lookup(s)),Reference.Basic{},absent),t)

# Selected-super observation identifies the existing occurrence; it does not
# impose family validity or require a forbidden slot to exist.
# [proof->req~clafer-mcs-disciplines~1]
def missing_super_target(-C: Data,+family: Family.Code<C>,+c: C,+s: C,+selected: Family.SuperAt(C,family,c,Some{s}),+at: Occurrence.At(C,family,c),
    absent: Family.ReferenceAt(C,family,s,Reference.Basic{}),role: Inclusions.RoleAt(C,family,c,at,Local.TargetRole{})) -> Empty:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match at:
        case Occurrence.SelectedBox{slot}:
          +moved: Occurrence.Selected(C,lookup,c,Some{s}) = Inclusions.reindex(C,lookup,c,Family.super(C,lookup(c)),Some{s},selected,slot)
          super_target_selected(C,root,lookup,c,s,moved,absent,
            Equal.trans(Local.ClassRole,Inclusions.selected_role(C,lookup,c,Some{s},moved),Inclusions.selected_role(C,lookup,c,Family.super(C,lookup(c)),slot),Local.TargetRole{},
              Inclusions.role_reindex(C,lookup,c,Family.super(C,lookup(c)),Some{s},selected,slot),role))
