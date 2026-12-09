import Base
import ./SourceFixture.bend as Source
import ./BankFixture.bend as Original
import ./PositiveFixture.bend as Positive
import ./FamilyValidFixture.bend as FamilyValid
import ./Bundle.bend as Bundle
import ./Local.bend as Local
import ./LocalBinding.bend as LocalBinding
import ../mcs_labels/SourceFixture.bend as Host
import ../mcs_labels/NameFixture.bend as Names
import ../mcs_labels/PositiveFixture.bend as Naming
import ../mcs_family/Family.bend as Family
import ../mcs_family/Canonical.bend as Canonical
import ../shape/Recipe.bend as Recipe
import ../shape_diagram/Declarations.bend as ShapeDeclarations
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# The same family, role graph, labels, and original formula bank supply all
# four structural disciplines. This is independent of semantic satisfaction.
# [impl->req~clafer-mcs-formulas~1]
def code() -> Bundle.Code<Host.Owner,Host.Owner,Bool,Host.ClassRef,Host.MapRef,Unit,Source.vertices,Source.arrows>:
  Bundle.Code{Host.family(),Host.roles(),Names.code(),Original.code()}

# [proof->req~clafer-mcs-formulas~1]
def valid() -> Bundle.Valid(Host.Owner,Host.Owner,Bool,Host.ClassRef,Host.MapRef,Unit,Source.vertices,Source.arrows,code()):
  Bundle.ValidParts{FamilyValid.valid(),Canonical.cojoining(Host.Owner,Host.family()),Naming.valid(),Positive.valid()}

# [proof->req~clafer-mcs-formulas~1]
def model() -> Bundle.Model<Host.Owner,Host.Owner,Bool,Host.ClassRef,Host.MapRef,Unit,Source.vertices,Source.arrows,Source.arity>:
  Bundle.Model{code(),Source.endpoints(),Original.admission(),valid()}

def retained(model: Bundle.Model<Host.Owner,Host.Owner,Bool,Host.ClassRef,Host.MapRef,Unit,Source.vertices,Source.arrows,Source.arity>) -> Bundle.Code<Host.Owner,Host.Owner,Bool,Host.ClassRef,Host.MapRef,Unit,Source.vertices,Source.arrows>:
  match model:
    case Bundle.Model{code,endpoints,bindings,valid}: code

# [proof->req~clafer-mcs-formulas~1]
def retained_code() -> {retained(model()) == code() : Bundle.Code<Host.Owner,Host.Owner,Bool,Host.ClassRef,Host.MapRef,Unit,Source.vertices,Source.arrows>}:
  {==}

def row() -> Family.Row<Host.Owner>:
  Host.row(Host.BasicOwner{})

def row_at() -> LocalBinding.RowAt(Host.Owner,Host.family(),Host.BasicOwner{},row()):
  {==}

def recipe() -> Recipe.Code:
  Family.shape(Host.Owner,row())

def item() -> ShapeDeclarations.Declaration<recipe()>:
  ShapeDeclarations.HeadMultiplicity{Unit{}}

def local_binding() -> Graph.Code<Recipe.Classes(recipe()),Recipe.Maps(recipe()),Host.Owner,Host.Maps()>:
  LocalBinding.binding(Host.Owner,Host.Owner,Host.family(),Host.roles(),Host.BasicOwner{},row(),row_at())

def original() -> Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe()),Recipe.Maps(recipe())>:
  ShapeDeclarations.declaration(recipe(),item())

def image() -> Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Host.Owner,Host.Maps()>:
  Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe()),Recipe.Maps(recipe()),Host.Owner,Host.Maps(),original(),local_binding())

# The local declaration image is its own exact full-formula bank, rather than
# a claim that the independent two-formula bank contains every Shape default.
# [proof->req~clafer-mcs-formulas~1]
def local_declared() -> Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Host.Owner,Host.Maps(),Source.graph(),Local.declarations(Host.Owner,Host.Owner,Host.family(),Host.roles(),Host.BasicOwner{},row(),row_at()),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Host.Owner,Host.Maps(),image()),Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Host.Owner,Host.Maps(),image())):
  Local.indexed(Host.Owner,Host.Owner,Host.family(),Host.roles(),Host.BasicOwner{},row(),row_at(),item(),Canonical.live(Host.Owner,Host.family(),Host.live()))

# Every action of this actual unary binding is fixed, including both vertices.
# [proof->req~clafer-mcs-formulas~1]
def local_edge() -> Fn.At(Unit,Host.Maps(),Graph.edge_code(Arity.Unary,Unit,Host.Owner,Host.Maps(),Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Host.Owner,Host.Maps(),image())),Unit{},Source.first()):
  {==}

# [proof->req~clafer-mcs-formulas~1]
def local_source() -> Fn.At(Arity.Unary,Host.Owner,Graph.vertex_code(Arity.Unary,Unit,Host.Owner,Host.Maps(),Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Host.Owner,Host.Maps(),image())),Arity.Source{},Host.Root{}):
  {==}

# [proof->req~clafer-mcs-formulas~1]
def local_target() -> Fn.At(Arity.Unary,Host.Owner,Graph.vertex_code(Arity.Unary,Unit,Host.Owner,Host.Maps(),Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Host.Owner,Host.Maps(),image())),Arity.Target{},Host.BasicOwner{}):
  {==}
