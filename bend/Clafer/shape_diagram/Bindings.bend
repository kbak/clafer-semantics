import Base
import ../shape/Recipe.bend as Recipe
import ../shape/Roles.bend as Roles
import ../shape/Slots.bend as Slots
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Figure16/Table4: complete role assignments of each local predicate.
# Guard slots are exact presence data and do not identify formulas by symbol.
def inverse_vertex(-recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),vertex: Arity.Opposite) -> Recipe.Classes(recipe):
  match vertex:
    case Arity.Left{}: Slots.SourceClass{parent}
    case Arity.Right{}: Slots.HeadClass{}

def inverse_edge(-recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),edge: Bool) -> Recipe.Maps(recipe):
  match edge:
    case False{}: Slots.HeadMap{parent}
    case True{}: Slots.ParentMap{parent}

# [impl->req~clafer-individual-shapes~1]
def inverse(-recipe: Recipe.Code,-parent: Slots.Enabled(Recipe.parent(recipe))) -> Graph.Code<Arity.Opposite,Bool,Recipe.Classes(recipe),Recipe.Maps(recipe)>:
  Graph.Code{Fn.Code{inverse_vertex(recipe,parent)},Fn.Code{inverse_edge(recipe,parent)}}

def inverse_at(-recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+edge: Bool) ->
    Graph.EdgeAt(Arity.Opposite,Bool,Recipe.Classes(recipe),Recipe.Maps(recipe),Arity.opposite(),Recipe.graph(recipe),inverse(recipe,parent),edge):
  match edge:
    case False{}: (Slots.HeadMap{parent},({==},({==},{==})))
    case True{}: (Slots.ParentMap{parent},({==},({==},{==})))

# [proof->req~clafer-individual-shapes~1]
def inverse_valid(-recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe))) ->
    Graph.Valid(Arity.Opposite,Bool,Recipe.Classes(recipe),Recipe.Maps(recipe),Arity.opposite(),Recipe.graph(recipe),inverse(recipe,parent)):
  (vertex => (inverse_vertex(recipe,parent,vertex),{==}),edge => inverse_at(recipe,parent,edge))

def triangle_vertex(-recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe))),vertex: Arity.Triangle) -> Recipe.Classes(recipe):
  match vertex:
    case Arity.First{}: Slots.SourceClass{parent}
    case Arity.Middle{}: Slots.HeadClass{}
    case Arity.Last{}: Slots.TargetClass{reference}

def triangle_edge(-recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe))),edge: Arity.TriangleEdge) -> Recipe.Maps(recipe):
  match edge:
    case Arity.FirstArrow{}: Slots.HeadMap{parent}
    case Arity.SecondArrow{}: Slots.DereferenceMap{reference}
    case Arity.DirectArrow{}: Slots.TargetMap{parent,reference}

# [impl->req~clafer-individual-shapes~1]
def triangle(-recipe: Recipe.Code,-parent: Slots.Enabled(Recipe.parent(recipe)),-reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) -> Graph.Code<Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(recipe),Recipe.Maps(recipe)>:
  Graph.Code{Fn.Code{triangle_vertex(recipe,parent,reference)},Fn.Code{triangle_edge(recipe,parent,reference)}}

def triangle_at(-recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe))),+edge: Arity.TriangleEdge) ->
    Graph.EdgeAt(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(recipe),Recipe.Maps(recipe),Arity.triangle(),Recipe.graph(recipe),triangle(recipe,parent,reference),edge):
  match edge:
    case Arity.FirstArrow{}: (Slots.HeadMap{parent},({==},({==},{==})))
    case Arity.SecondArrow{}: (Slots.DereferenceMap{reference},({==},({==},{==})))
    case Arity.DirectArrow{}: (Slots.TargetMap{parent,reference},({==},({==},{==})))

# [proof->req~clafer-individual-shapes~1]
def triangle_valid(-recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    Graph.Valid(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(recipe),Recipe.Maps(recipe),Arity.triangle(),Recipe.graph(recipe),triangle(recipe,parent,reference)):
  (vertex => (triangle_vertex(recipe,parent,reference,vertex),{==}),edge => triangle_at(recipe,parent,reference,edge))

def key_member(-recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe))),index: Index.At(2n)) -> Recipe.Classes(recipe):
  match index:
    case Index.ZeroIndex{}: Slots.SourceClass{parent}
    case Index.NextIndex{Index.ZeroIndex{}}: Slots.TargetClass{reference}
    case Index.NextIndex{Index.NextIndex{empty}}: Index.absurd(Recipe.Classes(recipe),empty)

def key_vertex(-recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe))),vertex: Arity.Fan<Index.At(2n)>) -> Recipe.Classes(recipe):
  match vertex:
    case Arity.Center{}: Slots.HeadClass{}
    case Arity.Member{index}: key_member(recipe,parent,reference,index)

def key_edge(-recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe))),index: Index.At(2n)) -> Recipe.Maps(recipe):
  match index:
    case Index.ZeroIndex{}: Slots.ParentMap{parent}
    case Index.NextIndex{Index.ZeroIndex{}}: Slots.DereferenceMap{reference}
    case Index.NextIndex{Index.NextIndex{empty}}: Index.absurd(Recipe.Maps(recipe),empty)

# [impl->req~clafer-individual-shapes~1]
def key(-recipe: Recipe.Code,-parent: Slots.Enabled(Recipe.parent(recipe)),-reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(recipe),Recipe.Maps(recipe)>:
  Graph.Code{Fn.Code{key_vertex(recipe,parent,reference)},Fn.Code{key_edge(recipe,parent,reference)}}

def key_at(-recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe))),+edge: Index.At(2n)) ->
    Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(recipe),Recipe.Maps(recipe),Arity.fan_out(2n),Recipe.graph(recipe),key(recipe,parent,reference),edge):
  match edge:
    case Index.ZeroIndex{}: (Slots.ParentMap{parent},({==},({==},{==})))
    case Index.NextIndex{Index.ZeroIndex{}}: (Slots.DereferenceMap{reference},({==},({==},{==})))
    case Index.NextIndex{Index.NextIndex{empty}}:
      Index.absurd(Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(recipe),Recipe.Maps(recipe),Arity.fan_out(2n),Recipe.graph(recipe),key(recipe,parent,reference),edge),empty)

# [proof->req~clafer-individual-shapes~1]
def key_valid(-recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(recipe),Recipe.Maps(recipe),Arity.fan_out(2n),Recipe.graph(recipe),key(recipe,parent,reference)):
  (vertex => (key_vertex(recipe,parent,reference,vertex),{==}),edge => key_at(recipe,parent,reference,edge))
