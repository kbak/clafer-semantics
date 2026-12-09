import Base
import ./Family.bend as Family
import ./Occurrence.bend as Occurrence
import ./Reference.bend as Reference
import ./Roles.bend as Roles
import ../shape/Slots.bend as Slots
import ../shape/Roles.bend as Local
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# Derive graph execution from actual row and slot observations. Every callback
# realizes the same fixed description; none supplies a semantic validity oracle.

def source_selected(-C: Data,-V: Data,-root: C,-lookup: C -> Family.Row<C>,-vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,+c: C,+selected: Maybe<&2,C>,+slot: Occurrence.Selected(C,lookup,c,selected),
    live: Roles.Live(C,V,Family.Code{root,Fn.Code{lookup}},Roles.Code{vertex})) -> &v: V -> {v == Roles.source_inclusion(C,V,root,lookup,vertex,c,selected,slot) : V}:
  match selected:
    case None{}: Index.absurd(&v: V -> {v == Roles.source_inclusion(C,V,root,lookup,vertex,c,None{},slot) : V},slot)
    case Some{s}: live(c,Roles.sub_slot(C,lookup,c,s,slot))

def source_rewrite(-C: Data,-V: Data,-root: C,-lookup: C -> Family.Row<C>,-vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,+c: C,-expected: Family.Row<C>,+actual: Family.Row<C>,+equal: {actual == expected : Family.Row<C>},
    live: Roles.Live(C,V,Family.Code{root,Fn.Code{lookup}},Roles.Code{vertex})) ->
    @+slot: Occurrence.Selected(C,lookup,c,Family.super(C,expected)) -> &v: V -> {v == Roles.source_inclusion(C,V,root,lookup,vertex,c,Family.super(C,expected),slot) : V}:
  %equal : @+slot: Occurrence.Selected(C,lookup,c,Family.super(C,_)) -> &v: V -> {v == Roles.source_inclusion(C,V,root,lookup,vertex,c,Family.super(C,_),slot) : V}
  slot => source_selected(C,V,root,lookup,vertex,c,Family.super(C,actual),slot,live)

def source_observed(-C: Data,-V: Data,-root: C,-lookup: C -> Family.Row<C>,-vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,+c: C,+slot: Occurrence.Selected(C,lookup,c,Family.super(C,lookup(c))),
    row: Fn.RealizationAt(C,Family.Row<C>,Fn.Code{lookup},c),live: Roles.Live(C,V,Family.Code{root,Fn.Code{lookup}},Roles.Code{vertex})) ->
    &v: V -> {v == Roles.source_inclusion(C,V,root,lookup,vertex,c,Family.super(C,lookup(c)),slot) : V}:
  match row:
    case (actual,equal): source_rewrite(C,V,root,lookup,vertex,c,lookup(c),actual,equal,live)(slot)

def source_at(-C: Data,-V: Data,-root: C,-lookup: C -> Family.Row<C>,-vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,+map: Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,rows: Fn.Realizes(C,Family.Row<C>,Fn.Code{lookup}),
    live: Roles.Live(C,V,Family.Code{root,Fn.Code{lookup}},Roles.Code{vertex})) -> &v: V -> {v == Roles.source_function(C,V,root,lookup,vertex,map) : V}:
  match map:
    case Occurrence.Ordinary{c,Family.MapBox{slot}}:
      live(c,Family.ClassBox{Slots.source(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot)})
    case Occurrence.Inclusion{c,Occurrence.SelectedBox{slot}}:
      source_observed(C,V,root,lookup,vertex,c,slot,rows(c),live)

def target_selected(-C: Data,-V: Data,-root: C,-lookup: C -> Family.Row<C>,-vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,+c: C,+selected: Maybe<&2,C>,+slot: Occurrence.Selected(C,lookup,c,selected),
    live: Roles.Live(C,V,Family.Code{root,Fn.Code{lookup}},Roles.Code{vertex})) -> &v: V -> {v == Roles.target_inclusion(C,V,root,lookup,vertex,c,selected,slot) : V}:
  match selected:
    case None{}: Index.absurd(&v: V -> {v == Roles.target_inclusion(C,V,root,lookup,vertex,c,None{},slot) : V},slot)
    case Some{s}: live(s,Roles.super_slot(C,lookup,c,s,slot))

def target_rewrite(-C: Data,-V: Data,-root: C,-lookup: C -> Family.Row<C>,-vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,+c: C,-expected: Family.Row<C>,+actual: Family.Row<C>,+equal: {actual == expected : Family.Row<C>},
    live: Roles.Live(C,V,Family.Code{root,Fn.Code{lookup}},Roles.Code{vertex})) ->
    @+slot: Occurrence.Selected(C,lookup,c,Family.super(C,expected)) -> &v: V -> {v == Roles.target_inclusion(C,V,root,lookup,vertex,c,Family.super(C,expected),slot) : V}:
  %equal : @+slot: Occurrence.Selected(C,lookup,c,Family.super(C,_)) -> &v: V -> {v == Roles.target_inclusion(C,V,root,lookup,vertex,c,Family.super(C,_),slot) : V}
  slot => target_selected(C,V,root,lookup,vertex,c,Family.super(C,actual),slot,live)

def target_observed(-C: Data,-V: Data,-root: C,-lookup: C -> Family.Row<C>,-vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,+c: C,+slot: Occurrence.Selected(C,lookup,c,Family.super(C,lookup(c))),
    row: Fn.RealizationAt(C,Family.Row<C>,Fn.Code{lookup},c),live: Roles.Live(C,V,Family.Code{root,Fn.Code{lookup}},Roles.Code{vertex})) ->
    &v: V -> {v == Roles.target_inclusion(C,V,root,lookup,vertex,c,Family.super(C,lookup(c)),slot) : V}:
  match row:
    case (actual,equal): target_rewrite(C,V,root,lookup,vertex,c,lookup(c),actual,equal,live)(slot)

def target_at(-C: Data,-V: Data,-root: C,-lookup: C -> Family.Row<C>,-vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,+map: Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,rows: Fn.Realizes(C,Family.Row<C>,Fn.Code{lookup}),
    live: Roles.Live(C,V,Family.Code{root,Fn.Code{lookup}},Roles.Code{vertex})) -> &v: V -> {v == Roles.target_function(C,V,root,lookup,vertex,map) : V}:
  match map:
    case Occurrence.Ordinary{c,Family.MapBox{slot}}:
      live(c,Family.ClassBox{Slots.target(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot)})
    case Occurrence.Inclusion{c,Occurrence.SelectedBox{slot}}:
      target_observed(C,V,root,lookup,vertex,c,slot,rows(c),live)

# Independent copies of same-function observations are affine resources only.
# [proof->req~clafer-mcs-disciplines~1]
def endpoints(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    source_rows: Family.Live(C,family),source_slots: Roles.Live(C,V,family,roles),
    target_rows: Family.Live(C,family),target_slots: Roles.Live(C,V,family,roles)) -> Roles.Endpoints(C,V,family,roles):
  match family roles:
    case Family.Code{root,Fn.Code{lookup}} Roles.Code{vertex}:
      (map => source_at(C,V,root,lookup,vertex,map,source_rows,source_slots),map => target_at(C,V,root,lookup,vertex,map,target_rows,target_slots))
