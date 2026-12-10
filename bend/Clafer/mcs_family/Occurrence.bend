import Base
import ./Family.bend as Family
import ./Reference.bend as Reference
import ./Shared.bend as Shared
import ../shape/Recipe.bend as Recipe
import ../shape/Slots.bend as Slots
import ../shape/Roles.bend as Roles
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# Selected-super indexing is computational. None has no inclusion occurrence.
def Selected(-C: Data,-lookup: C -> Family.Row<C>,-c: C,selected: Maybe<&2,C>) -> Data:
  match selected:
    case None{}: Empty
    case Some{s}: Shared.Class<Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(Reference.present(C,Family.parent(C,lookup(s)))),
      Slots.Enabled(Roles.reference(Reference.kind(C,Family.reference(C,lookup(c))))),Slots.Enabled(Roles.reference(Reference.kind(C,Family.reference(C,lookup(s)))))>

type SelectedBox<-C: Data,-lookup: C -> Family.Row<C>,-c: C> is Data:
  SelectedBox{+slot: Selected(C,lookup,c,Family.super(C,lookup(c)))}

def At(-C: Data,family: Family.Code<C>,c: C) -> Data:
  match family:
    case Family.Code{root,Fn.Code{lookup}}: SelectedBox<C,lookup,c>

# Ordinary/inclusion occurrences are disjoint original identities, independently
# of equal endpoints, displayed names, or later resolved referents.
# [impl->req~clafer-mcs-metamodel~1]
type MapId<-C: Data,-family: Family.Code<C>> is Data:
  Ordinary{+owner: C,+slot: Family.Maps(C,family,owner)}
  Inclusion{+owner: C,+slot: At(C,family,owner)}

def owner(-C: Data,-family: Family.Code<C>,map: MapId<C,family>) -> C:
  match map:
    case Ordinary{c,slot}: c
    case Inclusion{c,slot}: c

def ordinary(-C: Data,-family: Family.Code<C>,+c: C,slot: Family.Maps(C,family,c)) -> MapId<C,family>:
  Ordinary{c,slot}

# [proof->req~clafer-mcs-metamodel~1]
def owner_unique(-C: Data,-family: Family.Code<C>,-first: MapId<C,family>,-second: MapId<C,family>,same: {first == second : MapId<C,family>}) ->
    {owner(C,family,first) == owner(C,family,second) : C}:
  Equal.cong(MapId<C,family>,C,owner(C,family),first,second,same)

def mode_function(-C: Data,-root: C,lookup: C -> Family.Row<C>,map: MapId<C,Family.Code{root,Fn.Code{lookup}}>) -> Metadata.Mode:
  match map:
    case Ordinary{c,Family.MapBox{slot}}:
      Roles.mode(Reference.kind(C,Family.reference(C,lookup(c))),Roles.map_role(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(Roles.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot))
    case Inclusion{c,slot}: Metadata.Inclusion{}

def modes(-C: Data,family: Family.Code<C>) -> Fn.Code<MapId<C,family>,Metadata.Mode>:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      Fn.Code{mode_function(C,root,lookup)}
