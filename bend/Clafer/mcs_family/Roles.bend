import Base
import ./Family.bend as Family
import ./Reference.bend as Reference
import ./Occurrence.bend as Occurrence
import ./Shared.bend as Shared
import ../shape/Slots.bend as Slots
import ../shape/Roles.bend as Local
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index

# Raw class-slot assignments over arbitrary class-role vertices.
# [impl->req~clafer-mcs-disciplines~1]
type Code<-C: Data,-V: Data,-family: Family.Code<C>> is Data:
  Code{-vertex: @c: C -> Family.Classes(C,family,c) -> V}

def head(-C: Data,+family: Family.Code<C>,c: C) -> Family.Classes(C,family,c):
  match family:
    case Family.Code{root,Fn.Code{lookup}}: Family.ClassBox{Slots.HeadClass{}}

def heads(-C: Data,-V: Data,-family: Family.Code<C>,roles: Code<C,V,family>) -> Fn.Code<C,V>:
  match roles:
    case Code{vertex}: Fn.Code{c => vertex(c,head(C,family,c))}

def Live(-C: Data,-V: Data,-family: Family.Code<C>,roles: Code<C,V,family>) -> Type:
  match roles:
    case Code{vertex}: @+c: C -> @+slot: Family.Classes(C,family,c) -> &v: V -> {v == vertex(c,slot) : V}

def sub_slot(-C: Data,-lookup: C -> Family.Row<C>,-c: C,-s: C,
    slot: Occurrence.Selected(C,lookup,c,Some{s})) -> Family.ClassBox<C,lookup,c>:
  Family.ClassBox{Shared.sub(
    Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(Reference.present(C,Family.parent(C,lookup(s)))),
    Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c))))),Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(s))))),slot)}

def super_slot(-C: Data,-lookup: C -> Family.Row<C>,-c: C,-s: C,
    slot: Occurrence.Selected(C,lookup,c,Some{s})) -> Family.ClassBox<C,lookup,s>:
  Family.ClassBox{Shared.sup(
    Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(Reference.present(C,Family.parent(C,lookup(s)))),
    Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c))))),Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(s))))),slot)}

def source_inclusion(-C: Data,-V: Data,-root: C,-lookup: C -> Family.Row<C>,
    vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,+c: C,+selected: Maybe<&2,C>,
    slot: Occurrence.Selected(C,lookup,c,selected)) -> V:
  match selected:
    case None{}: Index.absurd(V,slot)
    case Some{s}: vertex(c,sub_slot(C,lookup,c,s,slot))

def target_inclusion(-C: Data,-V: Data,-root: C,-lookup: C -> Family.Row<C>,
    vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,+c: C,+selected: Maybe<&2,C>,
    slot: Occurrence.Selected(C,lookup,c,selected)) -> V:
  match selected:
    case None{}: Index.absurd(V,slot)
    case Some{s}: vertex(s,super_slot(C,lookup,c,s,slot))

def source_function(-C: Data,-V: Data,-root: C,lookup: C -> Family.Row<C>,
    vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,
    map: Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>) -> V:
  match map:
    case Occurrence.Ordinary{c,Family.MapBox{slot}}:
      vertex(c,Family.ClassBox{Slots.source(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot)})
    case Occurrence.Inclusion{c,Occurrence.SelectedBox{slot}}:
      source_inclusion(C,V,root,lookup,vertex,c,Family.super(C,lookup(c)),slot)

def target_function(-C: Data,-V: Data,-root: C,lookup: C -> Family.Row<C>,
    vertex: @c: C -> Family.Classes(C,Family.Code{root,Fn.Code{lookup}},c) -> V,
    map: Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>) -> V:
  match map:
    case Occurrence.Ordinary{c,Family.MapBox{slot}}:
      vertex(c,Family.ClassBox{Slots.target(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot)})
    case Occurrence.Inclusion{c,Occurrence.SelectedBox{slot}}:
      target_inclusion(C,V,root,lookup,vertex,c,Family.super(C,lookup(c)),slot)

# The total edge carrier is the original occurrence identity, including parallel
# maps. Both endpoint functions are determined by the fixed slot assignment.
# [impl->req~clafer-mcs-disciplines~1]
def graph(-C: Data,-V: Data,+family: Family.Code<C>,roles: Code<C,V,family>) -> Graph.Shape<V,Occurrence.MapId<C,family>>:
  match family roles:
    case Family.Code{root,Fn.Code{lookup}} Code{vertex}:
      Graph.Shape{Fn.Code{source_function(C,V,root,lookup,vertex)},Fn.Code{target_function(C,V,root,lookup,vertex)}}

# Pure execution evidence for those same two fixed total functions. This adds
# no incidence/cojoining/model premise and is available for every ordinary map.
def Endpoints(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Code<C,V,family>) -> Type:
  Graph.ShapeValid(V,Occurrence.MapId<C,family>,graph(C,V,family,roles))

# [proof->req~clafer-mcs-disciplines~1]
def graph_valid(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Code<C,V,family>,live: Endpoints(C,V,family,roles)) ->
    Graph.ShapeValid(V,Occurrence.MapId<C,family>,graph(C,V,family,roles)):
  live

# Boxed local graphs are the exact existing Shape graphs with both carriers
# wrapped uniformly; the wrappers carry no proof or extra occurrence identity.
def local_source(-C: Data,+family: Family.Code<C>,-c: C,map: Family.Maps(C,family,c)) -> Family.Classes(C,family,c):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match map:
        case Family.MapBox{slot}:
          Family.ClassBox{Slots.source(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot)}

def local_target(-C: Data,+family: Family.Code<C>,-c: C,map: Family.Maps(C,family,c)) -> Family.Classes(C,family,c):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match map:
        case Family.MapBox{slot}:
          Family.ClassBox{Slots.target(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot)}

def local_graph(-C: Data,+family: Family.Code<C>,-c: C) -> Graph.Shape<Family.Classes(C,family,c),Family.Maps(C,family,c)>:
  Graph.Shape{Fn.Code{local_source(C,family,c)},Fn.Code{local_target(C,family,c)}}

# [proof->req~clafer-mcs-disciplines~1]
def local_graph_valid(-C: Data,+family: Family.Code<C>,-c: C) -> Graph.ShapeValid(Family.Classes(C,family,c),Family.Maps(C,family,c),local_graph(C,family,c)):
  (map => (local_source(C,family,c,map),{==}),map => (local_target(C,family,c,map),{==}))

# [impl->req~clafer-mcs-disciplines~1]
def binding(-C: Data,-V: Data,+family: Family.Code<C>,roles: Code<C,V,family>,-c: C) ->
    Graph.Code<Family.Classes(C,family,c),Family.Maps(C,family,c),V,Occurrence.MapId<C,family>>:
  match roles:
    case Code{vertex}: Graph.Code{Fn.Code{slot => vertex(c,slot)},Fn.Code{slot => Occurrence.Ordinary{c,slot}}}

def binding_at(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Code<C,V,family>,+c: C,+slot: Family.Maps(C,family,c)) ->
    Graph.EdgeAt(Family.Classes(C,family,c),Family.Maps(C,family,c),V,Occurrence.MapId<C,family>,local_graph(C,family,c),graph(C,V,family,roles),binding(C,V,family,roles,c),slot):
  match family roles:
    case Family.Code{root,Fn.Code{lookup}} Code{vertex}:
      match slot:
        case Family.MapBox{map}: (Occurrence.Ordinary{c,Family.MapBox{map}},({==},({==},{==})))

# [proof->req~clafer-mcs-disciplines~1]
def binding_valid(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Code<C,V,family>,+c: C,live: Live(C,V,family,roles)) ->
    Graph.Valid(Family.Classes(C,family,c),Family.Maps(C,family,c),V,Occurrence.MapId<C,family>,local_graph(C,family,c),graph(C,V,family,roles),binding(C,V,family,roles,c)):
  match roles:
    case Code{vertex}: (slot => live(c,slot),slot => binding_at(C,V,family,Code{vertex},c,slot))

def SameEndpoints(-V: Data,-E: Data,shape: Graph.Shape<V,E>,-first: E,-second: E) -> Type:
  match shape:
    case Graph.Shape{Fn.Code{source},Fn.Code{target}}:
      ({source(first) == source(second) : V} & {target(first) == target(second) : V})

# An original map-role identity determines both endpoints. No names or labels
# are used to obtain the same endpoints, and equal endpoints do not merge maps.
# [proof->req~clafer-mcs-disciplines~1]
def arrow_identity(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Code<C,V,family>,-first: Occurrence.MapId<C,family>,-second: Occurrence.MapId<C,family>,
    +same: {first == second : Occurrence.MapId<C,family>}) -> SameEndpoints(V,Occurrence.MapId<C,family>,graph(C,V,family,roles),first,second):
  match family roles:
    case Family.Code{root,Fn.Code{lookup}} Code{vertex}:
      (Equal.cong(Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,V,source_function(C,V,root,lookup,vertex),first,second,same),
       Equal.cong(Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,V,target_function(C,V,root,lookup,vertex),first,second,same))
