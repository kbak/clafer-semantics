import Base
import ../mcs_family/Family.bend as Family
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Occurrence.bend as Occurrence
import ../shape/Recipe.bend as Recipe
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# The same row equality is copyable data; observation supplies it once.
def RowAt(-C: Data,family: Family.Code<C>,-c: C,-row: Family.Row<C>) -> Data:
  match family:
    case Family.Code{root,Fn.Code{lookup}}: {row == lookup(c) : Family.Row<C>}

def row_at(-C: Data,+family: Family.Code<C>,+c: C,+row: Family.Row<C>,observed: Fn.At(C,Family.Row<C>,Family.rows(C,family),c,row)) -> RowAt(C,family,c,row):
  match family:
    case Family.Code{root,Fn.Code{lookup}}: observed

# Full local Shape bindings use an actual observation of the same family row.
# Equality transport changes only the role index, retaining both map actions.
def transport(-C: Data,-row: Family.Row<C>,-expected: Family.Row<C>,+same: {row == expected : Family.Row<C>}) ->
    Graph.Code<Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.Classes(Family.shape(C,expected)),Recipe.Maps(Family.shape(C,expected))>:
  %same : Graph.Code<Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.Classes(Family.shape(C,_)),Recipe.Maps(Family.shape(C,_))>
  Graph.identity(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)))

def transport_valid(-C: Data,-row: Family.Row<C>,-expected: Family.Row<C>,+same: {row == expected : Family.Row<C>}) ->
    Graph.Valid(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.Classes(Family.shape(C,expected)),Recipe.Maps(Family.shape(C,expected)),
      Recipe.graph(Family.shape(C,row)),Recipe.graph(Family.shape(C,expected)),transport(C,row,expected,same)):
  %h@same : Graph.Valid(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.Classes(Family.shape(C,_)),Recipe.Maps(Family.shape(C,_)),
    Recipe.graph(Family.shape(C,row)),Recipe.graph(Family.shape(C,_)),transport(C,row,_,h))
  Graph.valid_identity(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.graph(Family.shape(C,row)))

def wrap(-C: Data,-lookup: C -> Family.Row<C>,-c: C) ->
    Graph.Code<Recipe.Classes(Family.shape(C,lookup(c))),Recipe.Maps(Family.shape(C,lookup(c))),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>>:
  Graph.Code{Fn.Code{slot => Family.ClassBox{slot}},Fn.Code{slot => Family.MapBox{slot}}}

def wrap_valid(-C: Data,-root: C,-lookup: C -> Family.Row<C>,-c: C) ->
    Graph.Valid(Recipe.Classes(Family.shape(C,lookup(c))),Recipe.Maps(Family.shape(C,lookup(c))),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,
      Recipe.graph(Family.shape(C,lookup(c))),Roles.local_graph(C,Family.Code{root,Fn.Code{lookup}},c),wrap(C,lookup,c)):
  (slot => (Family.ClassBox{slot},{==}),slot => (Family.MapBox{slot},({==},({==},{==}))))

def local(-C: Data,+family: Family.Code<C>,+c: C,+row: Family.Row<C>,+same: RowAt(C,family,c,row)) ->
    Graph.Code<Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Family.Classes(C,family,c),Family.Maps(C,family,c)>:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      Graph.compose(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.Classes(Family.shape(C,lookup(c))),Recipe.Maps(Family.shape(C,lookup(c))),
        Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,transport(C,row,lookup(c),same),wrap(C,lookup,c))

def local_valid(-C: Data,+family: Family.Code<C>,+c: C,+row: Family.Row<C>,+same: RowAt(C,family,c,row)) ->
    Graph.Valid(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Family.Classes(C,family,c),Family.Maps(C,family,c),
      Recipe.graph(Family.shape(C,row)),Roles.local_graph(C,family,c),local(C,family,c,row,same)):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      Graph.valid_compose(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Recipe.Classes(Family.shape(C,lookup(c))),Recipe.Maps(Family.shape(C,lookup(c))),
        Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,Recipe.graph(Family.shape(C,row)),Recipe.graph(Family.shape(C,lookup(c))),Roles.local_graph(C,Family.Code{root,Fn.Code{lookup}},c),
        transport(C,row,lookup(c),same),wrap(C,lookup,c),transport_valid(C,row,lookup(c),same),wrap_valid(C,root,lookup,c))

# [impl->req~clafer-mcs-formulas~1]
def binding(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+c: C,+row: Family.Row<C>,
    +same: RowAt(C,family,c,row)) ->
    Graph.Code<Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),V,Occurrence.MapId<C,family>>:
  Graph.compose(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Family.Classes(C,family,c),Family.Maps(C,family,c),V,Occurrence.MapId<C,family>,
    local(C,family,c,row,same),Roles.binding(C,V,family,roles,c))

# [proof->req~clafer-mcs-formulas~1]
def valid(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+c: C,+row: Family.Row<C>,
    +same: RowAt(C,family,c,row),live: Roles.Live(C,V,family,roles)) ->
    Graph.Valid(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),V,Occurrence.MapId<C,family>,
      Recipe.graph(Family.shape(C,row)),Roles.graph(C,V,family,roles),binding(C,V,family,roles,c,row,same)):
  Graph.valid_compose(Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),Family.Classes(C,family,c),Family.Maps(C,family,c),V,Occurrence.MapId<C,family>,
    Recipe.graph(Family.shape(C,row)),Roles.local_graph(C,family,c),Roles.graph(C,V,family,roles),local(C,family,c,row,same),Roles.binding(C,V,family,roles,c),
    local_valid(C,family,c,row,same),Roles.binding_valid(C,V,family,roles,c,live))
