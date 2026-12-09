import Base
import ./Declarations.bend as Declarations
import ./Metadata.bend as MetaData
import ../shape/Recipe.bend as Recipe
import ../shape/Roles.bend as Roles
import ../shape/Realization.bend as Realization
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

# SoSyM §5.2/Table 4. The local diagram accepts every syntactic interval.
# Well-formedness here does not assert model existence or source AST validity.
# [impl->req~clafer-individual-shapes~1]
def raw(+recipe: Recipe.Code) -> Raw.Raw<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Empty>:
  Raw.Raw{Diagram.Object{Recipe.graph(recipe),Roles.graph_valid(Recipe.kind(recipe),Recipe.parent(recipe)),Declarations.declarations(recipe),
    p => b => c => same => member => Declarations.respects(recipe,p,b,c,same,member)},MetaData.code(recipe)}

# [proof->req~clafer-individual-shapes~1]
def inclusion(+recipe: Recipe.Code,+edge: Recipe.Maps(recipe),proof: Metadata.ModeAt(Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,MetaData.code(recipe),edge,Metadata.Inclusion{})) ->
    Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Declarations.declarations(recipe),Builtin.Inclusion{},Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Recipe.Classes(recipe),Recipe.Maps(recipe),Builtins.code(),Recipe.graph(recipe),edge)):
  Index.absurd(Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Declarations.declarations(recipe),Builtin.Inclusion{},Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Recipe.Classes(recipe),Recipe.Maps(recipe),Builtins.code(),Recipe.graph(recipe),edge)),MetaData.no_inclusion(recipe,edge,proof))

# [proof->req~formalcd-declarations~1]
# [proof->req~clafer-individual-shapes~1]
def ordinary(+recipe: Recipe.Code,+edge: Recipe.Maps(recipe),proof: Metadata.ModeAt(Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,MetaData.code(recipe),edge,Metadata.Ordinary{})) ->
    Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Declarations.declarations(recipe),Builtin.SetValued{},Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Recipe.Classes(recipe),Recipe.Maps(recipe),Builtins.code(),Recipe.graph(recipe),edge)):
  +proof: {Realization.expected(recipe,edge) == Metadata.Ordinary{} : Metadata.Mode} = proof
  (Declarations.valid(recipe,Declarations.OrdinaryDefault{edge,proof}),Declarations.indexed(recipe,Declarations.OrdinaryDefault{edge,proof}))

def defaults(+recipe: Recipe.Code) -> Raw.Defaults<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,Builtins.code(),Recipe.graph(recipe),Declarations.declarations(recipe),MetaData.code(recipe)>:
  Raw.Defaults{edge => proof => inclusion(recipe,edge,proof),edge => proof => ordinary(recipe,edge,proof)}

# [proof->req~clafer-individual-shapes~1]
def well_formed(+recipe: Recipe.Code) -> Raw.WellFormed(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,MetaData.registry(),Builtins.code(),raw(recipe)):
  (MetaData.naming(recipe),defaults(recipe))

# [impl->req~clafer-individual-shapes~1]
def diagram(+recipe: Recipe.Code) -> Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,MetaData.registry(),Builtins.code()>:
  Supported.build(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,MetaData.registry(),Builtins.code(),Builtins.valid(),Raw.CD{raw(recipe),well_formed(recipe)})

# [proof->req~clafer-individual-shapes~1]
def realization(+recipe: Recipe.Code) -> Realization.ForRaw(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,recipe,raw(recipe)):
  Realization.Realization{Graph.identity(Recipe.Classes(recipe),Recipe.Maps(recipe)),
    (Graph.valid_identity(Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe)),edge => {==})}

# [proof->req~clafer-individual-shapes~1]
def supported_realization(+recipe: Recipe.Code) -> Realization.ForSupported(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,MetaData.registry(),Builtins.code(),recipe,diagram(recipe)):
  realization(recipe)
