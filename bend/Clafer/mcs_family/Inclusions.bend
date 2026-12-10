import Base
import ./Family.bend as Family
import ./Reference.bend as Reference
import ./Occurrence.bend as Occurrence
import ./Shared.bend as Shared
import ./Roles.bend as Roles
import ../shape/Slots.bend as Slots
import ../shape/Roles.bend as Local
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic

def reindex(-C: Data,-lookup: C -> Family.Row<C>,-c: C,-before: Maybe<&2,C>,-after: Maybe<&2,C>,same: {before == after : Maybe<&2,C>},
    slot: Occurrence.Selected(C,lookup,c,before)) -> Occurrence.Selected(C,lookup,c,after):
  %same : Occurrence.Selected(C,lookup,c,_)
  slot

def selected_role(-C: Data,-lookup: C -> Family.Row<C>,-c: C,+selected: Maybe<&2,C>,slot: Occurrence.Selected(C,lookup,c,selected)) -> Local.ClassRole:
  match selected:
    case None{}: Logic.absurd(Local.ClassRole,slot)
    case Some{s}: Shared.role(
      Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(Reference.present(C,Family.parent(C,lookup(s)))),
      Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c))))),Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(s))))),slot)

def role_reindex(-C: Data,-lookup: C -> Family.Row<C>,-c: C,-before: Maybe<&2,C>,-after: Maybe<&2,C>,+same: {before == after : Maybe<&2,C>},
    +slot: Occurrence.Selected(C,lookup,c,before)) -> {selected_role(C,lookup,c,after,reindex(C,lookup,c,before,after,same,slot)) == selected_role(C,lookup,c,before,slot) : Local.ClassRole}:
  %h@same : {selected_role(C,lookup,c,_,reindex(C,lookup,c,before,_,h,slot)) == selected_role(C,lookup,c,before,slot) : Local.ClassRole}
  {==}

def RoleAt(-C: Data,family: Family.Code<C>,-c: C,at: Occurrence.At(C,family,c),-role: Local.ClassRole) -> Data:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match at:
        case Occurrence.SelectedBox{slot}: {selected_role(C,lookup,c,Family.super(C,lookup(c)),slot) == role : Local.ClassRole}

# [proof->req~clafer-mcs-disciplines~1]
def no_super(-C: Data,+family: Family.Code<C>,+c: C,absent: Family.SuperAt(C,family,c,None{}),at: Occurrence.At(C,family,c)) -> Empty:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match at:
        case Occurrence.SelectedBox{slot}: reindex(C,lookup,c,Family.super(C,lookup(c)),None{},absent,slot)

# The selected super always shares the head, independent of family validity.
# [proof->req~clafer-mcs-disciplines~1]
def head(-C: Data,+family: Family.Code<C>,+c: C,+s: C,selected: Family.SuperAt(C,family,c,Some{s})) -> Occurrence.At(C,family,c):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      Occurrence.SelectedBox{reindex(C,lookup,c,Some{s},Family.super(C,lookup(c)),Equal.sym(Maybe<&2,C>,Family.super(C,lookup(c)),Some{s},selected),Shared.Head{})}

# [proof->req~clafer-mcs-disciplines~1]
def head_role(-C: Data,+family: Family.Code<C>,+c: C,+s: C,+selected: Family.SuperAt(C,family,c,Some{s})) -> RoleAt(C,family,c,head(C,family,c,s,selected),Local.HeadRole{}):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      role_reindex(C,lookup,c,Some{s},Family.super(C,lookup(c)),Equal.sym(Maybe<&2,C>,Family.super(C,lookup(c)),Some{s},selected),Shared.Head{})

# [proof->req~clafer-mcs-metamodel~1]
def head_owner(-C: Data,+family: Family.Code<C>,+c: C,+s: C,+selected: Family.SuperAt(C,family,c,Some{s})) ->
    {Occurrence.owner(C,family,Occurrence.Inclusion{c,head(C,family,c,s,selected)}) == c : C}:
  {==}

# [proof->req~clafer-mcs-disciplines~1]
def inclusion_mode(-C: Data,+family: Family.Code<C>,+c: C,+at: Occurrence.At(C,family,c)) ->
    Fn.At(Occurrence.MapId<C,family>,Metadata.Mode,Occurrence.modes(C,family),Occurrence.Inclusion{c,at},Metadata.Inclusion{}):
  match family:
    case Family.Code{root,Fn.Code{lookup}}: {==}

def is_ordinary(-C: Data,-family: Family.Code<C>,map: Occurrence.MapId<C,family>) -> Bool:
  match map:
    case Occurrence.Ordinary{c,slot}: True{}
    case Occurrence.Inclusion{c,slot}: False{}

# [proof->req~clafer-mcs-metamodel~1]
def ordinary_disjoint(-C: Data,-family: Family.Code<C>,-c: C,-slot: Family.Maps(C,family,c),-d: C,-included: Occurrence.At(C,family,d),
    same: {Occurrence.Ordinary{c,slot} == Occurrence.Inclusion{d,included} : Occurrence.MapId<C,family>}) -> Empty:
  Logic.false_true(Equal.cong(Occurrence.MapId<C,family>,Bool,is_ordinary(C,family),Occurrence.Inclusion{d,included},Occurrence.Ordinary{c,slot},
    Equal.sym(Occurrence.MapId<C,family>,Occurrence.Ordinary{c,slot},Occurrence.Inclusion{d,included},same)))

def selected_witness(-C: Data,-lookup: C -> Family.Row<C>,+c: C,+selected: Maybe<&2,C>,equal: {selected == Family.super(C,lookup(c)) : Maybe<&2,C>},
    slot: Occurrence.Selected(C,lookup,c,Family.super(C,lookup(c)))) -> &s: C -> {Family.super(C,lookup(c)) == Some{s} : Maybe<&2,C>}:
  match selected:
    case None{}:
      Logic.absurd(&s: C -> {Family.super(C,lookup(c)) == Some{s} : Maybe<&2,C>},
        reindex(C,lookup,c,Family.super(C,lookup(c)),None{},Equal.sym(Maybe<&2,C>,None{},Family.super(C,lookup(c)),equal),slot))
    case Some{s}: (s,Equal.sym(Maybe<&2,C>,Some{s},Family.super(C,lookup(c)),equal))

def observed_super(-C: Data,-lookup: C -> Family.Row<C>,+c: C,slot: Occurrence.Selected(C,lookup,c,Family.super(C,lookup(c))),
    row: Fn.RealizationAt(C,Family.Row<C>,Fn.Code{lookup},c)) -> &s: C -> {Family.super(C,lookup(c)) == Some{s} : Maybe<&2,C>}:
  match row:
    case (actual,equal): selected_witness(C,lookup,c,Family.super(C,actual),Equal.cong(Family.Row<C>,Maybe<&2,C>,Family.super(C),actual,lookup(c),equal),slot)

# Return the actual selected super of an existing inclusion occurrence using a
# live observation of the fixed family. This is not a supplied existence law.
# [proof->req~clafer-mcs-disciplines~1]
def selected_super(-C: Data,+family: Family.Code<C>,+c: C,at: Occurrence.At(C,family,c),rows: Family.Live(C,family)) ->
    &s: C -> Family.SuperAt(C,family,c,Some{s}):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match at:
        case Occurrence.SelectedBox{slot}: observed_super(C,lookup,c,slot,rows(c))

def source_path(-C: Data,-V: Data,-root: C,-lookup: C -> Family.Row<C>,-vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,
    -c: C,-before: Maybe<&2,C>,-after: Maybe<&2,C>,+same: {before == after : Maybe<&2,C>},+slot: Occurrence.Selected(C,lookup,c,before)) ->
    {Roles.source_inclusion(C,V,root,lookup,vertex,c,before,slot) == Roles.source_inclusion(C,V,root,lookup,vertex,c,after,reindex(C,lookup,c,before,after,same,slot)) : V}:
  %h@same : {Roles.source_inclusion(C,V,root,lookup,vertex,c,before,slot) == Roles.source_inclusion(C,V,root,lookup,vertex,c,_,reindex(C,lookup,c,before,_,h,slot)) : V}
  {==}

def target_path(-C: Data,-V: Data,-root: C,-lookup: C -> Family.Row<C>,-vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,
    -c: C,-before: Maybe<&2,C>,-after: Maybe<&2,C>,+same: {before == after : Maybe<&2,C>},+slot: Occurrence.Selected(C,lookup,c,before)) ->
    {Roles.target_inclusion(C,V,root,lookup,vertex,c,before,slot) == Roles.target_inclusion(C,V,root,lookup,vertex,c,after,reindex(C,lookup,c,before,after,same,slot)) : V}:
  %h@same : {Roles.target_inclusion(C,V,root,lookup,vertex,c,before,slot) == Roles.target_inclusion(C,V,root,lookup,vertex,c,_,reindex(C,lookup,c,before,_,h,slot)) : V}
  {==}

def Incidence(-C: Data,-V: Data,family: Family.Code<C>,roles: Roles.Code<C,V,family>,-c: C,-s: C,selected: Family.SuperAt(C,family,c,Some{s}),at: Occurrence.At(C,family,c)) -> Type:
  match family roles:
    case Family.Code{root,Fn.Code{lookup}} Roles.Code{vertex}:
      match at:
        case Occurrence.SelectedBox{slot}:
          ({Roles.source_function(C,V,root,lookup,vertex,Occurrence.Inclusion{c,Occurrence.SelectedBox{slot}}) ==
            vertex(c,Roles.sub_slot(C,lookup,c,s,reindex(C,lookup,c,Family.super(C,lookup(c)),Some{s},selected,slot))) : V} &
           {Roles.target_function(C,V,root,lookup,vertex,Occurrence.Inclusion{c,Occurrence.SelectedBox{slot}}) ==
            vertex(s,Roles.super_slot(C,lookup,c,s,reindex(C,lookup,c,Family.super(C,lookup(c)),Some{s},selected,slot))) : V})

# Both endpoints of the actual original inclusion occurrence are fixed by its
# owner, selected super and shared role, including arbitrary slot assignments.
# [proof->req~clafer-mcs-disciplines~1]
def incidence(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+c: C,+s: C,+selected: Family.SuperAt(C,family,c,Some{s}),+at: Occurrence.At(C,family,c)) ->
    Incidence(C,V,family,roles,c,s,selected,at):
  match family roles:
    case Family.Code{root,Fn.Code{lookup}} Roles.Code{vertex}:
      match at:
        case Occurrence.SelectedBox{slot}:
          (source_path(C,V,root,lookup,vertex,c,Family.super(C,lookup(c)),Some{s},selected,slot),
           target_path(C,V,root,lookup,vertex,c,Family.super(C,lookup(c)),Some{s},selected,slot))
