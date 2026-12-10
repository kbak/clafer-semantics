import Base
import ./Bindings.bend as Bindings
import ./Metadata.bend as MetaData
import ./Basic.bend as Basic
import ../shape/Recipe.bend as Recipe
import ../shape/Roles.bend as Roles
import ../shape/Slots.bend as Slots
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index

# Immutable complete binding actions; endpoint and edge identities are separate.
# SoSyM Figure 16/Table 4 and Clafer.Shape.Diagram.

# [proof->req~clafer-individual-shapes~1]
def inverse_left(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe))) ->
    Fn.At(Arity.Opposite,Recipe.Classes(recipe),Graph.vertex_code(Arity.Opposite,Bool,Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.inverse(recipe,parent)),Arity.Left{},Slots.SourceClass{parent}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def inverse_right(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe))) ->
    Fn.At(Arity.Opposite,Recipe.Classes(recipe),Graph.vertex_code(Arity.Opposite,Bool,Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.inverse(recipe,parent)),Arity.Right{},Slots.HeadClass{}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def inverse_head(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe))) ->
    Fn.At(Bool,Recipe.Maps(recipe),Graph.edge_code(Arity.Opposite,Bool,Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.inverse(recipe,parent)),False{},Slots.HeadMap{parent}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def inverse_parent(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe))) ->
    Fn.At(Bool,Recipe.Maps(recipe),Graph.edge_code(Arity.Opposite,Bool,Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.inverse(recipe,parent)),True{},Slots.ParentMap{parent}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def triangle_first(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    Fn.At(Arity.Triangle,Recipe.Classes(recipe),Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.triangle(recipe,parent,reference)),Arity.First{},Slots.SourceClass{parent}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def triangle_middle(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    Fn.At(Arity.Triangle,Recipe.Classes(recipe),Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.triangle(recipe,parent,reference)),Arity.Middle{},Slots.HeadClass{}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def triangle_last(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    Fn.At(Arity.Triangle,Recipe.Classes(recipe),Graph.vertex_code(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.triangle(recipe,parent,reference)),Arity.Last{},Slots.TargetClass{reference}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def triangle_head(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    Fn.At(Arity.TriangleEdge,Recipe.Maps(recipe),Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.triangle(recipe,parent,reference)),Arity.FirstArrow{},Slots.HeadMap{parent}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def triangle_deref(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    Fn.At(Arity.TriangleEdge,Recipe.Maps(recipe),Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.triangle(recipe,parent,reference)),Arity.SecondArrow{},Slots.DereferenceMap{reference}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def triangle_target(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    Fn.At(Arity.TriangleEdge,Recipe.Maps(recipe),Graph.edge_code(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.triangle(recipe,parent,reference)),Arity.DirectArrow{},Slots.TargetMap{parent,reference}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def key_center(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    Fn.At(Arity.Fan<Index.At(2n)>,Recipe.Classes(recipe),Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.key(recipe,parent,reference)),Arity.Center{},Slots.HeadClass{}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def key_source(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    Fn.At(Arity.Fan<Index.At(2n)>,Recipe.Classes(recipe),Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.key(recipe,parent,reference)),Arity.Member{Index.ZeroIndex{}},Slots.SourceClass{parent}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def key_target(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    Fn.At(Arity.Fan<Index.At(2n)>,Recipe.Classes(recipe),Graph.vertex_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.key(recipe,parent,reference)),Arity.Member{Index.NextIndex{Index.ZeroIndex{}}},Slots.TargetClass{reference}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def key_parent(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    Fn.At(Index.At(2n),Recipe.Maps(recipe),Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.key(recipe,parent,reference)),Index.ZeroIndex{},Slots.ParentMap{parent}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def key_deref(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    Fn.At(Index.At(2n),Recipe.Maps(recipe),Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(recipe),Recipe.Maps(recipe),Bindings.key(recipe,parent,reference)),Index.NextIndex{Index.ZeroIndex{}},Slots.DereferenceMap{reference}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def head_name(+recipe: Recipe.Code) -> Name.Same(MetaData.class_name(recipe,Slots.HeadClass{}),Recipe.name(recipe)):
  {==}

# [proof->req~clafer-individual-shapes~1]
def source_name(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe))) -> Name.Same(MetaData.class_name(recipe,Slots.SourceClass{parent}),Name.Name{"source",{==}}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def target_name(+recipe: Recipe.Code,+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) -> Name.Same(MetaData.class_name(recipe,Slots.TargetClass{reference}),Name.Name{"target",{==}}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def head_map_name(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe))) -> Name.Same(MetaData.map_name(recipe,Slots.HeadMap{parent}),Recipe.name(recipe)):
  {==}

# [proof->req~clafer-individual-shapes~1]
def parent_map_name(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe))) -> Name.Same(MetaData.map_name(recipe,Slots.ParentMap{parent}),Name.Name{"parent",{==}}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def deref_map_name(+recipe: Recipe.Code,+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) -> Name.Same(MetaData.map_name(recipe,Slots.DereferenceMap{reference}),Name.Name{"dref",{==}}):
  {==}
