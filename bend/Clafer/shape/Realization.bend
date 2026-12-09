import Base
import ./Recipe.bend as Recipe
import ./Slots.bend as Slots
import ./Roles.bend as Roles
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Code.bend as Vocabulary

def expected(+recipe: Recipe.Code,edge: Recipe.Maps(recipe)) -> Metadata.Mode:
  Roles.mode(Recipe.kind(recipe),Roles.map_role(Slots.Enabled(Recipe.parent(recipe)),Slots.Enabled(Roles.reference(Recipe.kind(recipe))),edge))

# Mode equality is about the actual edge action of the fixed full graph map.
# The target carrier, declarations, names and resolved referents are arbitrary.
# [impl->req~clafer-individual-shapes~1]
def Modes(-V: Data,-E: Data,-Id: Data,+recipe: Recipe.Code,
    metadata: Metadata.Code<V,E,Id>,binding: Graph.Code<Recipe.Classes(recipe),Recipe.Maps(recipe),V,E>) -> Type:
  match metadata binding:
    case Metadata.Code{names,maps,predefined,Fn.Code{mode}} Graph.Code{vertices,Fn.Code{edges}}:
      @+edge: Recipe.Maps(recipe) -> {mode(edges(edge)) == expected(recipe,edge) : Metadata.Mode}

def Valid(-V: Data,-E: Data,-Id: Data,+recipe: Recipe.Code,+target: Graph.Shape<V,E>,+metadata: Metadata.Code<V,E,Id>,
    +binding: Graph.Code<Recipe.Classes(recipe),Recipe.Maps(recipe),V,E>) -> Type:
  Graph.Valid(Recipe.Classes(recipe),Recipe.Maps(recipe),V,E,Recipe.graph(recipe),target,binding) & Modes(V,E,Id,recipe,metadata,binding)

type Realization<-V: Data,-E: Data,-Id: Data,-recipe: Recipe.Code,-target: Graph.Shape<V,E>,-metadata: Metadata.Code<V,E,Id>> is Type:
  Realization{+binding: Graph.Code<Recipe.Classes(recipe),Recipe.Maps(recipe),V,E>,valid: Valid(V,E,Id,recipe,target,metadata,binding)}

# Exactly the existing Raw context, without assuming it is a semantic model.
def ForRaw(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,-V: Data,-E: Data,-Id: Data,+recipe: Recipe.Code,
    raw: Raw.Raw<S,A,R,V,E,Id>) -> Type:
  match raw:
    case Raw.Raw{Diagram.Object{shape,live,P,respects},metadata}:
      Realization<V,E,Id,recipe,shape,metadata>

def ForSupported(-S: Data,-A: @p: S -> Data,-R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>,-include: Builtin.Symbol -> S,
    -V: Data,-E: Data,-Id: Data,-registry: Metadata.Registry<Id>,-vocabulary: Vocabulary.Code<S,A,R,include>,+recipe: Recipe.Code,
    cd: Supported.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>) -> Type:
  match cd:
    case Supported.Supported{supported,Raw.CD{raw,well_formed}}: ForRaw(S,A,R,V,E,Id,recipe,raw)

# [proof->req~clafer-individual-shapes~1]
def graph_valid(-V: Data,-E: Data,-Id: Data,+recipe: Recipe.Code,+target: Graph.Shape<V,E>,+metadata: Metadata.Code<V,E,Id>,
    +binding: Graph.Code<Recipe.Classes(recipe),Recipe.Maps(recipe),V,E>,valid: Valid(V,E,Id,recipe,target,metadata,binding)) ->
    Graph.Valid(Recipe.Classes(recipe),Recipe.Maps(recipe),V,E,Recipe.graph(recipe),target,binding):
  match valid:
    case (graph,modes): graph

# [proof->req~clafer-individual-shapes~1]
def modes(-V: Data,-E: Data,-Id: Data,+recipe: Recipe.Code,+target: Graph.Shape<V,E>,+metadata: Metadata.Code<V,E,Id>,
    +binding: Graph.Code<Recipe.Classes(recipe),Recipe.Maps(recipe),V,E>,valid: Valid(V,E,Id,recipe,target,metadata,binding)) -> Modes(V,E,Id,recipe,metadata,binding):
  match valid:
    case (graph,modes): modes

# Live observations preserve their exact original mapping and target mode.
def mode_at(-V: Data,-E: Data,-Id: Data,+recipe: Recipe.Code,+metadata: Metadata.Code<V,E,Id>,
    +binding: Graph.Code<Recipe.Classes(recipe),Recipe.Maps(recipe),V,E>,+edge: Recipe.Maps(recipe),+mapped: E,
    same: Fn.At(Recipe.Maps(recipe),E,Graph.edge_code(Recipe.Classes(recipe),Recipe.Maps(recipe),V,E,binding),edge,mapped),
    proof: Modes(V,E,Id,recipe,metadata,binding)) -> Metadata.ModeAt(V,E,Id,metadata,mapped,expected(recipe,edge)):
  match metadata binding:
    case Metadata.Code{names,maps,predefined,Fn.Code{mode}} Graph.Code{vertices,Fn.Code{edges}}:
      Equal.trans(Metadata.Mode,mode(mapped),mode(edges(edge)),expected(recipe,edge),Equal.cong(E,Metadata.Mode,mode,mapped,edges(edge),same),proof(edge))
