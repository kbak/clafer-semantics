import Base
import ./Fan.bend as Fan
import ../inherited_realization/Core.bend as InhCore
import ../compile_groups/Support.bend as GroupSupport
import ../compile_groups/Groups.bend as Groups
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Bridge.bend as Bridge
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/Labels.bend as CompileLabels
import ../compile_local/Id.bend as LocalId
import ../compile_basic/Compile.bend as Compile
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bank.bend as Bank
import ../mcs_gluing/Code.bend as Gluing
import ../mcs_gluing/Translate.bend as Translate
import ../mcs_gluing/Declarations.bend as GluingDecls
import ../mcs_descent/Metadata.bend as MetadataDescent
import ../mcs_descent/Defaults.bend as DefaultsDescent
import ../mcs_descent/Raw.bend as RawDescent
import ../mcs_origins/Registry.bend as Registry
import ../../FormalCD/descent/Defaults.bend as GenericDefaults
import ../../FormalCD/structure/Arrow.bend as SchemaArrow
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Raw.bend as RawCD
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Code.bend as Vocabulary
import ../../FormalCD/vocabulary/Embed.bend as Embed
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/FormulaEquality.bend as FormulaEquality
import ../../FormalCD/disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §5.5, §6.2.3–5, B.4–B.5, Appendices 5–6 (Clafer.Compile.Realization lines 83–203):
# explicit-abstract cover/disjoint declarations, realized ordinary-field group declarations,
# complete realized vocabulary and bank retaining #65 augmentation, defaults descent and
# FormalCD gluing reusing Groups, model descent, interpretation, and model reflection.

# ============================================================================
# Section 1: Explicit Abstract & Realized Field Identifiers, Vocabulary Extension
# ============================================================================

# [impl->req~clafer-compile-realization~1]
type ExplicitId<-ast: Traversal.AST, -rf: Occurrence.At(ast)> is Data:
  ExplicitId{
    +val: Occurrence.At(ast),
    +explicit: {InhCore.explicit_abstract_at(EffCore.entry_count(ast),InhCore.of_ast(ast,rf),val) == True{} : Bool}
  }

def explicit_val(-ast: Traversal.AST, -rf: Occurrence.At(ast), p: ExplicitId<ast,rf>) -> Occurrence.At(ast):
  match p:
    case ExplicitId{v,e}: v

def explicit_prop(-ast: Traversal.AST, -rf: Occurrence.At(ast), +p: ExplicitId<ast,rf>) ->
    {InhCore.explicit_abstract_at(EffCore.entry_count(ast),InhCore.of_ast(ast,rf),explicit_val(ast,rf,p)) == True{} : Bool}:
  match p:
    case ExplicitId{v,e}: e

# [impl->req~clafer-compile-realization~1]
type FieldId<-ast: Traversal.AST, -rf: Occurrence.At(ast)> is Data:
  FieldId{
    +val: Occurrence.At(ast),
    +is_abs: {Family.abstract(Occurrence.At(ast),CompileFamily.row_at(ast,val)) == True{} : Bool},
    +not_exp: {InhCore.explicit_abstract_at(EffCore.entry_count(ast),InhCore.of_ast(ast,rf),val) == False{} : Bool}
  }

def field_val(-ast: Traversal.AST, -rf: Occurrence.At(ast), p: FieldId<ast,rf>) -> Occurrence.At(ast):
  match p:
    case FieldId{v,a,ne}: v

def field_abs(-ast: Traversal.AST, -rf: Occurrence.At(ast), +p: FieldId<ast,rf>) ->
    {Family.abstract(Occurrence.At(ast),CompileFamily.row_at(ast,field_val(ast,rf,p))) == True{} : Bool}:
  match p:
    case FieldId{v,a,ne}: a

def field_not_explicit(-ast: Traversal.AST, -rf: Occurrence.At(ast), +p: FieldId<ast,rf>) ->
    {InhCore.explicit_abstract_at(EffCore.entry_count(ast),InhCore.of_ast(ast,rf),field_val(ast,rf,p)) == False{} : Bool}:
  match p:
    case FieldId{v,a,ne}: ne

def field_vertices(+ast: Traversal.AST, +rf: Occurrence.At(ast), p: FieldId<ast,rf>) -> Data:
  GroupSupport.Vertex(Occurrence.At(ast),CompileFamily.family_code(ast,rf),field_val(ast,rf,p))

def field_edges(+ast: Traversal.AST, +rf: Occurrence.At(ast), p: FieldId<ast,rf>) -> Data:
  GroupSupport.Edge<Occurrence.At(ast),CompileFamily.family_code(ast,rf),field_val(ast,rf,p)>

# [impl->req~clafer-compile-realization~1]
def RealizedExtraSymbol(+ast: Traversal.AST, +rf: Occurrence.At(ast)) -> Data:
  Either<&2,&2,Groups.GroupExtraSymbol(ast,rf),FieldId<ast,rf>>

def realized_extra_vertices(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), s: RealizedExtraSymbol(ast,rf)) -> Data:
  match s:
    case Inl{g}: Groups.group_extra_vertices(ast,rf,attachments,g)
    case Inr{p}: field_vertices(ast,rf,p)

def realized_extra_edges(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), s: RealizedExtraSymbol(ast,rf)) -> Data:
  match s:
    case Inl{g}: Groups.group_extra_edges(ast,rf,attachments,g)
    case Inr{p}: field_edges(ast,rf,p)

def realized_extra_source(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    s: RealizedExtraSymbol(ast,rf),
    e: realized_extra_edges(ast,rf,attachments,s)) ->
    realized_extra_vertices(ast,rf,attachments,s):
  match s:
    case Inl{g}: Groups.group_extra_source(ast,rf,attachments,g,e)
    case Inr{p}:
      GroupSupport.edge_source(Occurrence.At(ast),CompileFamily.family_code(ast,rf),field_val(ast,rf,p),e)

def realized_extra_target(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    s: RealizedExtraSymbol(ast,rf),
    e: realized_extra_edges(ast,rf,attachments,s)) ->
    realized_extra_vertices(ast,rf,attachments,s):
  match s:
    case Inl{g}: Groups.group_extra_target(ast,rf,attachments,g,e)
    case Inr{p}:
      GroupSupport.edge_target(Occurrence.At(ast),CompileFamily.family_code(ast,rf),field_val(ast,rf,p),e)

# [impl->req~clafer-compile-realization~1]
def realized_extra_code(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    Extension.Extra<RealizedExtraSymbol(ast,rf),
      realized_extra_vertices(ast,rf,attachments),
      realized_extra_edges(ast,rf,attachments)>:
  Extension.Extra{
    s => e => realized_extra_source(ast,rf,attachments,s,e),
    s => e => realized_extra_target(ast,rf,attachments,s,e)
  }

def RealizedSymbols(+ast: Traversal.AST, +rf: Occurrence.At(ast)) -> Data:
  Extension.Symbols(RealizedExtraSymbol(ast,rf))

def RealizedVocabVertices(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    @p: RealizedSymbols(ast,rf) -> Data:
  Extension.vertices(RealizedExtraSymbol(ast,rf),realized_extra_vertices(ast,rf,attachments))

def RealizedVocabEdges(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    @p: RealizedSymbols(ast,rf) -> Data:
  Extension.edges(RealizedExtraSymbol(ast,rf),realized_extra_edges(ast,rf,attachments))

def realized_vocab_arity(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    @p: RealizedSymbols(ast,rf) ->
      Graph.Shape<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p)>:
  Extension.shape(RealizedExtraSymbol(ast,rf),
    realized_extra_vertices(ast,rf,attachments),
    realized_extra_edges(ast,rf,attachments),
    realized_extra_code(ast,rf,attachments))

# [impl->req~clafer-compile-realization~1]
def realized_vocabulary_code(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    Vocabulary.Code<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Extension.include(RealizedExtraSymbol(ast,rf))>:
  Extension.code(RealizedExtraSymbol(ast,rf),
    realized_extra_vertices(ast,rf,attachments),
    realized_extra_edges(ast,rf,attachments))

# [proof->req~clafer-compile-realization~1]
def realized_vocabulary_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    Vocabulary.Valid<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Extension.include(RealizedExtraSymbol(ast,rf)),
      realized_vocabulary_code(ast,rf,attachments)>:
  Extension.valid(RealizedExtraSymbol(ast,rf),
    realized_extra_vertices(ast,rf,attachments),
    realized_extra_edges(ast,rf,attachments),
    realized_extra_code(ast,rf,attachments))

def realized_extra_arity_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), +s: RealizedExtraSymbol(ast,rf)) ->
    (&actual: Graph.Shape<realized_extra_vertices(ast,rf,attachments,s),
        realized_extra_edges(ast,rf,attachments,s)> ->
      ({actual == Extension.extra_shape(RealizedExtraSymbol(ast,rf),
          realized_extra_vertices(ast,rf,attachments),
          realized_extra_edges(ast,rf,attachments),
          realized_extra_code(ast,rf,attachments),s) :
          Graph.Shape<realized_extra_vertices(ast,rf,attachments,s),
            realized_extra_edges(ast,rf,attachments,s)>} &
       Graph.ShapeValid(realized_extra_vertices(ast,rf,attachments,s),
         realized_extra_edges(ast,rf,attachments,s),actual))):
  match s:
    case Inl{g}: Groups.group_extra_arity_at(ast,rf,attachments,g)
    case Inr{p}:
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,rf)
      +pv: Occurrence.At(ast) = field_val(ast,rf,p)
      (GroupSupport.arity_shape(Occurrence.At(ast),fam,pv),
       ({==},GroupSupport.arity_shape_valid(Occurrence.At(ast),fam,pv)))

# [proof->req~clafer-compile-realization~1]
def realized_vocabulary_signature(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    Diagram.Signature<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments)>:
  Extension.signature(RealizedExtraSymbol(ast,rf),
    realized_extra_vertices(ast,rf,attachments),
    realized_extra_edges(ast,rf,attachments),
    realized_extra_code(ast,rf,attachments),
    Diagram.Signature{s => realized_extra_arity_at(ast,rf,attachments,s)})

# ============================================================================
# Section 2: Promotion, Abstract/Field Formulas & Complete Realized Bank
# ============================================================================

# [impl->req~clafer-compile-realization~1]
def promote_symbol(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    sym: Groups.GroupSymbols(ast,rf)) -> RealizedSymbols(ast,rf):
  match sym:
    case Inl{p}: Inl{p}
    case Inr{q}: Inr{Inl{q}}

def promote_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -V: Data, -E: Data,
    +sym: Groups.GroupSymbols(ast,rf),
    b: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(sym),
      Groups.GroupVocabEdges(ast,rf,attachments)(sym),V,E>) ->
    Formula.Code<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),V,E>:
  match sym:
    case Inl{p}: Formula.Formula{Inl{p},b}
    case Inr{q}: Formula.Formula{Inr{Inl{q}},b}

# [impl->req~clafer-compile-realization~1]
def promote(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -V: Data, -E: Data,
    f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),V,E>) ->
    Formula.Code<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),V,E>:
  match f:
    case Formula.Formula{sym,b}:
      promote_at(ast,rf,attachments,V,E,sym,b)

def promote_valid_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -V: Data, -E: Data,
    +shape: Graph.Shape<V,E>,
    +sym: Groups.GroupSymbols(ast,rf),
    +b: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(sym),
      Groups.GroupVocabEdges(ast,rf,attachments)(sym),V,E>,
    fv: Graph.Valid(Groups.GroupVocabVertices(ast,rf,attachments)(sym),
      Groups.GroupVocabEdges(ast,rf,attachments)(sym),V,E,
      Groups.group_vocab_arity(ast,rf,attachments)(sym),shape,b)) ->
    Formula.Valid(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),V,E,shape,
      promote_at(ast,rf,attachments,V,E,sym,b)):
  match sym:
    case Inl{p}: fv
    case Inr{q}: fv

# [proof->req~clafer-compile-realization~1]
def promote_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -V: Data, -E: Data,
    +shape: Graph.Shape<V,E>,
    +f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),V,E>,
    fv: Formula.Valid(Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),Groups.group_vocab_arity(ast,rf,attachments),V,E,shape,f)) ->
    Formula.Valid(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),V,E,shape,
      promote(ast,rf,attachments,V,E,f)):
  match f:
    case Formula.Formula{sym,b}:
      promote_valid_at(ast,rf,attachments,V,E,shape,sym,b,fv)

def promote_same_refl(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -V: Data, -E: Data,
    +p: Groups.GroupSymbols(ast,rf),
    +b: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(p),
      Groups.GroupVocabEdges(ast,rf,attachments)(p),V,E>,
    +c: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(p),
      Groups.GroupVocabEdges(ast,rf,attachments)(p),V,E>,
    same: Graph.Same(Groups.GroupVocabVertices(ast,rf,attachments)(p),
      Groups.GroupVocabEdges(ast,rf,attachments)(p),V,E,b,c)) ->
    Formula.Same(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),V,E,
      promote_at(ast,rf,attachments,V,E,p,b),
      promote_at(ast,rf,attachments,V,E,p,c)):
  match p:
    case Inl{bi}: ({==},same)
    case Inr{g}: ({==},same)

def promote_same_path(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -V: Data, -E: Data,
    +p: Groups.GroupSymbols(ast,rf), -q: Groups.GroupSymbols(ast,rf),
    +e: {p == q : Groups.GroupSymbols(ast,rf)},
    +b: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(p),
      Groups.GroupVocabEdges(ast,rf,attachments)(p),V,E>) ->
    @+c: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(q),
      Groups.GroupVocabEdges(ast,rf,attachments)(q),V,E> ->
    Graph.Same(Groups.GroupVocabVertices(ast,rf,attachments)(q),
      Groups.GroupVocabEdges(ast,rf,attachments)(q),V,E,
      Formula.cast(Groups.GroupSymbols(ast,rf),
        Groups.GroupVocabVertices(ast,rf,attachments),
        Groups.GroupVocabEdges(ast,rf,attachments),V,E,p,q,e,b),c) ->
    Formula.Same(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),V,E,
      promote_at(ast,rf,attachments,V,E,p,b),
      promote_at(ast,rf,attachments,V,E,q,c)):
  %h@e :
    @+c: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(_),
      Groups.GroupVocabEdges(ast,rf,attachments)(_),V,E> ->
    Graph.Same(Groups.GroupVocabVertices(ast,rf,attachments)(_),
      Groups.GroupVocabEdges(ast,rf,attachments)(_),V,E,
      Formula.cast(Groups.GroupSymbols(ast,rf),
        Groups.GroupVocabVertices(ast,rf,attachments),
        Groups.GroupVocabEdges(ast,rf,attachments),V,E,p,_,h,b),c) ->
    Formula.Same(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),V,E,
      promote_at(ast,rf,attachments,V,E,p,b),
      promote_at(ast,rf,attachments,V,E,_,c))
  c => same => promote_same_refl(ast,rf,attachments,V,E,p,b,c,same)

def promote_same(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -V: Data, -E: Data,
    +f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),V,E>,
    +g: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),V,E>,
    same: Formula.Same(Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),V,E,f,g)) ->
    Formula.Same(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),V,E,
      promote(ast,rf,attachments,V,E,f),
      promote(ast,rf,attachments,V,E,g)):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (e,maps): promote_same_path(ast,rf,attachments,V,E,p,q,e,b,c,maps)

def embed_realized_builtin(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>) ->
    Formula.Code<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>:
  match f:
    case Formula.Formula{p,b}:
      Formula.Formula{
        Inl{p},
        Embed.binding(RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),
          RealizedVocabEdges(ast,rf,attachments),
          Extension.include(RealizedExtraSymbol(ast,rf)),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          realized_vocabulary_code(ast,rf,attachments),p,b)
      }

def embed_realized_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    fv: Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      f)) ->
    Formula.Valid(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      embed_realized_builtin(ast,rf,attachments,f)):
  match f:
    case Formula.Formula{p,b}:
      +p: Builtin.Symbol = p
      +b: Graph.Code<Arity.vertices(p),Arity.edges(p),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = b
      Embed.valid_at(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        realized_vocab_arity(ast,rf,attachments),
        Extension.include(RealizedExtraSymbol(ast,rf)),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
        realized_vocabulary_code(ast,rf,attachments),p,b,
        Extension.at(RealizedExtraSymbol(ast,rf),
          realized_extra_vertices(ast,rf,attachments),
          realized_extra_edges(ast,rf,attachments),
          realized_extra_code(ast,rf,attachments),p),
        fv)

# [impl->req~clafer-compile-realization~1]
def abstract_formula(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +p: ExplicitId<ast,rf>, disjoint: Bool) ->
    Formula.Code<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>:
  match disjoint:
    case False{}:
      embed_realized_builtin(ast,rf,attachments,
        Fan.ast_cover_formula(ast,rf,explicit_val(ast,rf,p)))
    case True{}:
      embed_realized_builtin(ast,rf,attachments,
        Fan.ast_disjoint_formula(ast,rf,explicit_val(ast,rf,p)))

# [proof->req~clafer-compile-realization~1]
def abstract_formula_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +p: ExplicitId<ast,rf>, +disjoint: Bool) ->
    Formula.Valid(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      abstract_formula(ast,rf,attachments,p,disjoint)):
  match disjoint:
    case False{}:
      embed_realized_valid(ast,rf,attachments,
        Fan.ast_cover_formula(ast,rf,explicit_val(ast,rf,p)),
        Fan.ast_cover_formula_valid(ast,rf,explicit_val(ast,rf,p)))
    case True{}:
      embed_realized_valid(ast,rf,attachments,
        Fan.ast_disjoint_formula(ast,rf,explicit_val(ast,rf,p)),
        Fan.ast_disjoint_formula_valid(ast,rf,explicit_val(ast,rf,p)))

# [impl->req~clafer-compile-realization~1]
def field_formula(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), +p: FieldId<ast,rf>) ->
    Formula.Code<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>:
  Formula.Formula{
    Inr{Inr{p}},
    GroupSupport.binding_code(Occurrence.At(ast),CompileFamily.family_code(ast,rf),field_val(ast,rf,p))
  }

# [proof->req~clafer-compile-realization~1]
def field_formula_valid(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), +p: FieldId<ast,rf>) ->
    Formula.Valid(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      field_formula(ast,rf,attachments,p)):
  GroupSupport.binding_valid(Occurrence.At(ast),CompileFamily.family_code(ast,rf),field_val(ast,rf,p))

# [impl->req~clafer-compile-realization~1]
type RealizedFormulaId<-ast: Traversal.AST, -rf: Occurrence.At(ast)> is Data:
  FromComplete{+id: Groups.CompleteFormulaId(ast,rf)}
  FromAbstract{+exp: ExplicitId<ast,rf>, +disjoint: Bool}
  FromField{+fld: FieldId<ast,rf>}

def realized_owner(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    fid: RealizedFormulaId<ast,rf>) -> Occurrence.At(ast):
  match fid:
    case FromComplete{q}: Groups.complete_owner(ast,rf,q)
    case FromAbstract{p,disjoint}: explicit_val(ast,rf,p)
    case FromField{p}: field_val(ast,rf,p)

# [impl->req~clafer-compile-realization~1]
def realized_formula_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +fid: RealizedFormulaId<ast,rf>) ->
    Formula.Code<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>:
  match fid:
    case FromComplete{q}:
      promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Groups.complete_formula_at(ast,rf,hnodup,attachments,q))
    case FromAbstract{p,disjoint}:
      abstract_formula(ast,rf,attachments,p,disjoint)
    case FromField{p}:
      field_formula(ast,rf,attachments,p)

# [impl->req~clafer-compile-realization~1]
def realized_bank(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),
      Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,
      RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments)>:
  BankCode.Code{
    Fn.Code{fid => realized_owner(ast,rf,fid)},
    fid => realized_formula_at(ast,rf,hnodup,attachments,fid)
  }

def realized_admit_complete(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: Groups.CompleteFormulaId(ast,rf),
    comp_at: Bank.At(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Groups.CompleteFormulaId(ast,rf),
      Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Groups.group_vocab_arity(ast,rf,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      Groups.complete_bank(ast,rf,hnodup,attachments),q)) ->
    Bank.At(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,
      RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      realized_bank(ast,rf,hnodup,attachments),
      FromComplete{q}):
  match comp_at:
    case (f_comp,(heq,fv)):
      +f_comp: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
        Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = f_comp
      (promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),f_comp),
       (Equal.cong(
          Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
            Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
          Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
            RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
          x => promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),x),
          f_comp,Groups.complete_formula_at(ast,rf,hnodup,attachments,q),heq),
        promote_valid(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
            CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
          f_comp,fv)))

def realized_bank_admitted_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +fid: RealizedFormulaId<ast,rf>) ->
    Bank.At(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,
      RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      realized_bank(ast,rf,hnodup,attachments),fid):
  match fid:
    case FromComplete{q}:
      realized_admit_complete(ast,rf,hnodup,attachments,q,
        Groups.complete_admitted_at(ast,rf,hnodup,attachments,q))
    case FromAbstract{p,disjoint}:
      (abstract_formula(ast,rf,attachments,p,disjoint),
       ({==},abstract_formula_valid(ast,rf,attachments,p,disjoint)))
    case FromField{p}:
      (field_formula(ast,rf,attachments,p),
       ({==},field_formula_valid(ast,rf,attachments,p)))

# [proof->req~clafer-compile-realization~1]
def realized_bank_admitted(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    Bank.Admission(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,
      RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      realized_bank(ast,rf,hnodup,attachments)):
  fid => realized_bank_admitted_at(ast,rf,hnodup,attachments,fid)

# ============================================================================
# Section 3: Declaration Completeness & Cover/Disjoint/Field Witnesses
# ============================================================================

def RealizedDecomposition(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +sym: RealizedSymbols(ast,rf),
    +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
      RealizedVocabEdges(ast,rf,attachments)(sym),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>) -> Type:
  Either<&1,&1,
    &q: Groups.CompleteFormulaId(ast,rf) ->
      Formula.Same(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Groups.complete_formula_at(ast,rf,hnodup,attachments,q)),
        Formula.Formula{sym,b}),
    Either<&1,&1,
      &p: ExplicitId<ast,rf> -> &disjoint: Bool ->
        Formula.Same(RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),
          RealizedVocabEdges(ast,rf,attachments),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          abstract_formula(ast,rf,attachments,p,disjoint),
          Formula.Formula{sym,b}),
      &p: FieldId<ast,rf> ->
        Formula.Same(RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),
          RealizedVocabEdges(ast,rf,attachments),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          field_formula(ast,rf,attachments,p),
          Formula.Formula{sym,b})>>

# [proof->req~clafer-compile-realization~1]
def declarations_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +sym: RealizedSymbols(ast,rf),
    +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
      RealizedVocabEdges(ast,rf,attachments)(sym),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    mem: BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,
      RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_bank(ast,rf,hnodup,attachments),sym,b)) ->
    RealizedDecomposition(ast,rf,hnodup,attachments,sym,b):
  match mem:
    case (FromComplete{q},(f,(heq,same))):
      +q: Groups.CompleteFormulaId(ast,rf) = q
      +f: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = f
      +expected: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Groups.complete_formula_at(ast,rf,hnodup,attachments,q))
      Inl{(q,FormulaEquality.trans(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        expected,f,Formula.Formula{sym,b},
        Translate.equal_formula(RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),
          RealizedVocabEdges(ast,rf,attachments),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          expected,f,Equal.sym(
            Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
              RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
            f,expected,heq)),
        same))}
    case (FromAbstract{p,disjoint},(f,(heq,same))):
      +p: ExplicitId<ast,rf> = p
      +disjoint: Bool = disjoint
      +f: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = f
      +expected: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        abstract_formula(ast,rf,attachments,p,disjoint)
      Inr{Inl{(p,(disjoint,FormulaEquality.trans(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        expected,f,Formula.Formula{sym,b},
        Translate.equal_formula(RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),
          RealizedVocabEdges(ast,rf,attachments),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          expected,f,Equal.sym(
            Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
              RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
            f,expected,heq)),
        same)))}}
    case (FromField{p},(f,(heq,same))):
      +p: FieldId<ast,rf> = p
      +f: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = f
      +expected: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        field_formula(ast,rf,attachments,p)
      Inr{Inr{(p,FormulaEquality.trans(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        expected,f,Formula.Formula{sym,b},
        Translate.equal_formula(RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),
          RealizedVocabEdges(ast,rf,attachments),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          expected,f,Equal.sym(
            Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
              RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
            f,expected,heq)),
        same))}}

# [proof->req~clafer-compile-realization~1]
def declarations_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +sym: RealizedSymbols(ast,rf),
    +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
      RealizedVocabEdges(ast,rf,attachments)(sym),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    dec: RealizedDecomposition(ast,rf,hnodup,attachments,sym,b)) ->
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,
      RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_bank(ast,rf,hnodup,attachments),sym,b):
  match dec:
    case Inl{(q,same)}:
      +q: Groups.CompleteFormulaId(ast,rf) = q
      (FromComplete{q},(realized_formula_at(ast,rf,hnodup,attachments,FromComplete{q}),({==},same)))
    case Inr{Inl{(p,(disjoint,same))}}:
      +p: ExplicitId<ast,rf> = p
      +disjoint: Bool = disjoint
      (FromAbstract{p,disjoint},(abstract_formula(ast,rf,attachments,p,disjoint),({==},same)))
    case Inr{Inr{(p,same)}}:
      +p: FieldId<ast,rf> = p
      (FromField{p},(field_formula(ast,rf,attachments,p),({==},same)))

def CoverDeclared(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +p: ExplicitId<ast,rf>) -> Type:
  Diagram.Declared(RealizedSymbols(ast,rf),
    RealizedVocabVertices(ast,rf,attachments),
    RealizedVocabEdges(ast,rf,attachments),
    realized_vocab_arity(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,
      RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_bank(ast,rf,hnodup,attachments)),
    Inl{Builtin.Cover{Fan.ast_member_count(ast,rf,explicit_val(ast,rf,p))}},
    Embed.binding(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Extension.include(RealizedExtraSymbol(ast,rf)),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      realized_vocabulary_code(ast,rf,attachments),
      Builtin.Cover{Fan.ast_member_count(ast,rf,explicit_val(ast,rf,p))},
      Fan.ast_fan_binding(ast,rf,explicit_val(ast,rf,p))))

# [proof->req~clafer-compile-realization~1]
def cover_declared(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +p: ExplicitId<ast,rf>) ->
    CoverDeclared(ast,rf,hnodup,attachments,p):
  (abstract_formula_valid(ast,rf,attachments,p,False{}),
   BankCode.contains(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
     RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
     RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
     realized_bank(ast,rf,hnodup,attachments),
     FromAbstract{p,False{}},abstract_formula(ast,rf,attachments,p,False{}),{==}))

def DisjointDeclared(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +p: ExplicitId<ast,rf>) -> Type:
  Diagram.Declared(RealizedSymbols(ast,rf),
    RealizedVocabVertices(ast,rf,attachments),
    RealizedVocabEdges(ast,rf,attachments),
    realized_vocab_arity(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,
      RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_bank(ast,rf,hnodup,attachments)),
    Inl{Builtin.Disjoint{Fan.ast_member_count(ast,rf,explicit_val(ast,rf,p))}},
    Embed.binding(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Extension.include(RealizedExtraSymbol(ast,rf)),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      realized_vocabulary_code(ast,rf,attachments),
      Builtin.Disjoint{Fan.ast_member_count(ast,rf,explicit_val(ast,rf,p))},
      Fan.ast_fan_binding(ast,rf,explicit_val(ast,rf,p))))

# [proof->req~clafer-compile-realization~1]
def disjoint_declared(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +p: ExplicitId<ast,rf>) ->
    DisjointDeclared(ast,rf,hnodup,attachments,p):
  (abstract_formula_valid(ast,rf,attachments,p,True{}),
   BankCode.contains(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
     RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
     RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
     realized_bank(ast,rf,hnodup,attachments),
     FromAbstract{p,True{}},abstract_formula(ast,rf,attachments,p,True{}),{==}))

def FieldDeclared(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +p: FieldId<ast,rf>) -> Type:
  Diagram.Declared(RealizedSymbols(ast,rf),
    RealizedVocabVertices(ast,rf,attachments),
    RealizedVocabEdges(ast,rf,attachments),
    realized_vocab_arity(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,
      RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_bank(ast,rf,hnodup,attachments)),
    Inr{Inr{p}},
    GroupSupport.binding_code(Occurrence.At(ast),CompileFamily.family_code(ast,rf),field_val(ast,rf,p)))

# [proof->req~clafer-compile-realization~1]
def field_declared(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +p: FieldId<ast,rf>) ->
    FieldDeclared(ast,rf,hnodup,attachments,p):
  (field_formula_valid(ast,rf,attachments,p),
   BankCode.contains(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
     RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
     RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
     realized_bank(ast,rf,hnodup,attachments),
     FromField{p},field_formula(ast,rf,attachments,p),{==}))

# ============================================================================
# Section 4: Complete Effective Defaults, FormalCD Gluing & Compile Wrapper
# ============================================================================

def realized_default_inclusion_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +edge: Groups.GroupMapId(ast,rf),
    hm: Metadata.ModeAt(Occurrence.At(ast),Groups.GroupMapId(ast,rf),Registry.Id,
      MetadataDescent.code(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Registry.Id,CompileFamily.family_code(ast,rf),
        CompileLabels.labels_code(ast,rf),Groups.group_annotations(ast,rf)),
      edge,Metadata.Inclusion{})) ->
    Diagram.Declared(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      Inl{Builtin.Inclusion{}},
      SchemaArrow.inclusion(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        Extension.include(RealizedExtraSymbol(ast,rf)),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        realized_vocabulary_code(ast,rf,attachments),
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
        edge)):
  match edge:
    case FamOcc.Inclusion{c,slot}:
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,rf)
      +c: Occurrence.At(ast) = c
      +slot: FamOcc.SelectedBox<Occurrence.At(ast), u => CompileFamily.row_at(ast,u), c> = slot
      +lid: LocalId.LocalId<Occurrence.At(ast),fam> = LocalId.Inclusion{c,slot}
      (SchemaArrow.inclusion_valid(RealizedSymbols(ast,rf),
         RealizedVocabVertices(ast,rf,attachments),
         RealizedVocabEdges(ast,rf,attachments),
         realized_vocab_arity(ast,rf,attachments),
         Extension.include(RealizedExtraSymbol(ast,rf)),
         Occurrence.At(ast),Groups.GroupMapId(ast,rf),
         realized_vocabulary_code(ast,rf,attachments),
         Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,rf)),
         FamOcc.Inclusion{c,slot},
         Extension.at(RealizedExtraSymbol(ast,rf),
           realized_extra_vertices(ast,rf,attachments),
           realized_extra_edges(ast,rf,attachments),
           realized_extra_code(ast,rf,attachments),
           Builtin.Inclusion{}),
         Compile.role_endpoints(ast,rf)),
       (FromComplete{Inl{Inl{lid}}},
        (realized_formula_at(ast,rf,hnodup,attachments,FromComplete{Inl{Inl{lid}}}),
         ({==},
          ({==},
           Graph.identity_left(Arity.Unary,Unit,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
             SchemaArrow.inclusion(RealizedSymbols(ast,rf),
               RealizedVocabVertices(ast,rf,attachments),
               RealizedVocabEdges(ast,rf,attachments),
               Extension.include(RealizedExtraSymbol(ast,rf)),
               Occurrence.At(ast),Groups.GroupMapId(ast,rf),
               realized_vocabulary_code(ast,rf,attachments),
               Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,rf)),
               FamOcc.Inclusion{c,slot})))))))
    case FamOcc.Ordinary{c,Family.MapBox{slot}}:
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,rf)
      +c: Occurrence.At(ast) = c
      +row: Family.Row<Occurrence.At(ast)> = CompileFamily.row_at(ast,c)
      +k: Syntax.DeclKind = FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),row))
      +role: ShapeRoles.MapRole =
        ShapeRoles.map_role(
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),row))),
          Slots.Enabled(ShapeRoles.reference(k)),
          slot)
      Index.absurd(
        Diagram.Declared(RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),
          RealizedVocabEdges(ast,rf,attachments),
          realized_vocab_arity(ast,rf,attachments),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,rf)),
          BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
            RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
            RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
            realized_bank(ast,rf,hnodup,attachments)),
          Inl{Builtin.Inclusion{}},
          SchemaArrow.inclusion(RealizedSymbols(ast,rf),
            RealizedVocabVertices(ast,rf,attachments),
            RealizedVocabEdges(ast,rf,attachments),
            Extension.include(RealizedExtraSymbol(ast,rf)),
            Occurrence.At(ast),Groups.GroupMapId(ast,rf),
            realized_vocabulary_code(ast,rf,attachments),
            Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,rf)),
            FamOcc.Ordinary{c,Family.MapBox{slot}})),
        Groups.ordinary_map_not_inclusion(k,role,hm))

def realized_default_ordinary_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +edge: Groups.GroupMapId(ast,rf),
    hm: Metadata.ModeAt(Occurrence.At(ast),Groups.GroupMapId(ast,rf),Registry.Id,
      MetadataDescent.code(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Registry.Id,CompileFamily.family_code(ast,rf),
        CompileLabels.labels_code(ast,rf),Groups.group_annotations(ast,rf)),
      edge,Metadata.Ordinary{})) ->
    Diagram.Declared(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      Inl{Builtin.SetValued{}},
      SchemaArrow.set_valued(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        Extension.include(RealizedExtraSymbol(ast,rf)),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        realized_vocabulary_code(ast,rf,attachments),
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
        edge)):
  match edge:
    case FamOcc.Inclusion{c,slot}:
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,rf)
      Index.absurd(
        Diagram.Declared(RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),
          RealizedVocabEdges(ast,rf,attachments),
          realized_vocab_arity(ast,rf,attachments),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,rf)),
          BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
            RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
            RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
            realized_bank(ast,rf,hnodup,attachments)),
          Inl{Builtin.SetValued{}},
          SchemaArrow.set_valued(RealizedSymbols(ast,rf),
            RealizedVocabVertices(ast,rf,attachments),
            RealizedVocabEdges(ast,rf,attachments),
            Extension.include(RealizedExtraSymbol(ast,rf)),
            Occurrence.At(ast),Groups.GroupMapId(ast,rf),
            realized_vocabulary_code(ast,rf,attachments),
            Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,rf)),
            FamOcc.Inclusion{c,slot})),
        Logic.false_true(Equal.cong(Metadata.Mode,Bool,LocalId.is_ordinary,Metadata.Inclusion{},Metadata.Ordinary{},hm)))
    case FamOcc.Ordinary{c,map}:
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,rf)
      +c: Occurrence.At(ast) = c
      +map: Family.Maps(Occurrence.At(ast),fam,c) = map
      +ord: {LocalId.is_ordinary(FamOcc.mode_function(Occurrence.At(ast),CompileFamily.root_at(ast,rf),u => CompileFamily.row_at(ast,u),FamOcc.Ordinary{c,map})) == True{} : Bool} =
        Equal.cong(Metadata.Mode,Bool,LocalId.is_ordinary,
          FamOcc.mode_function(Occurrence.At(ast),CompileFamily.root_at(ast,rf),u => CompileFamily.row_at(ast,u),FamOcc.Ordinary{c,map}),
          Metadata.Ordinary{},hm)
      +lid: LocalId.LocalId<Occurrence.At(ast),fam> = LocalId.SetValued{c,map,ord}
      (SchemaArrow.set_valued_valid(RealizedSymbols(ast,rf),
         RealizedVocabVertices(ast,rf,attachments),
         RealizedVocabEdges(ast,rf,attachments),
         realized_vocab_arity(ast,rf,attachments),
         Extension.include(RealizedExtraSymbol(ast,rf)),
         Occurrence.At(ast),Groups.GroupMapId(ast,rf),
         realized_vocabulary_code(ast,rf,attachments),
         Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,rf)),
         FamOcc.Ordinary{c,map},
         Extension.at(RealizedExtraSymbol(ast,rf),
           realized_extra_vertices(ast,rf,attachments),
           realized_extra_edges(ast,rf,attachments),
           realized_extra_code(ast,rf,attachments),
           Builtin.SetValued{}),
         Compile.role_endpoints(ast,rf)),
       (FromComplete{Inl{Inl{lid}}},
        (realized_formula_at(ast,rf,hnodup,attachments,FromComplete{Inl{Inl{lid}}}),
         ({==},
          ({==},
           Graph.identity_left(Arity.Unary,Unit,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
             SchemaArrow.set_valued(RealizedSymbols(ast,rf),
               RealizedVocabVertices(ast,rf,attachments),
               RealizedVocabEdges(ast,rf,attachments),
               Extension.include(RealizedExtraSymbol(ast,rf)),
               Occurrence.At(ast),Groups.GroupMapId(ast,rf),
               realized_vocabulary_code(ast,rf,attachments),
               Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,rf)),
               FamOcc.Ordinary{c,map})))))))

# [proof->req~clafer-compile-realization~1]
def defaults(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    DefaultsDescent.Source(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Extension.include(RealizedExtraSymbol(ast,rf)),
      Registry.Id,
      CompileFamily.family_code(ast,rf),
      CompileFamily.roles_code(ast,rf),
      CompileLabels.labels_code(ast,rf),
      Groups.group_annotations(ast,rf),
      Groups.group_image_code(ast,rf),
      realized_bank(ast,rf,hnodup,attachments),
      realized_vocabulary_code(ast,rf,attachments)):
  RawCD.Defaults{
    e => hm => realized_default_inclusion_at(ast,rf,hnodup,attachments,e,hm),
    e => hm => realized_default_ordinary_at(ast,rf,hnodup,attachments,e,hm)
  }

def realized_default_descent_inputs(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    DefaultsDescent.Inputs(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Extension.include(RealizedExtraSymbol(ast,rf)),
      Registry.Id,
      CompileFamily.family_code(ast,rf),
      CompileFamily.roles_code(ast,rf),
      CompileLabels.labels_code(ast,rf),
      Groups.group_annotations(ast,rf),
      Groups.group_image_code(ast,rf),
      realized_bank(ast,rf,hnodup,attachments),
      realized_vocabulary_code(ast,rf,attachments)):
  GenericDefaults.Inputs{
    Groups.group_maps_valid(ast,rf),
    Groups.group_maps_valid(ast,rf),
    Extension.at(RealizedExtraSymbol(ast,rf),
      realized_extra_vertices(ast,rf,attachments),
      realized_extra_edges(ast,rf,attachments),
      realized_extra_code(ast,rf,attachments),
      Builtin.Inclusion{}),
    Extension.at(RealizedExtraSymbol(ast,rf),
      realized_extra_vertices(ast,rf,attachments),
      realized_extra_edges(ast,rf,attachments),
      realized_extra_code(ast,rf,attachments),
      Builtin.Inclusion{}),
    Extension.at(RealizedExtraSymbol(ast,rf),
      realized_extra_vertices(ast,rf,attachments),
      realized_extra_edges(ast,rf,attachments),
      realized_extra_code(ast,rf,attachments),
      Builtin.SetValued{}),
    Extension.at(RealizedExtraSymbol(ast,rf),
      realized_extra_vertices(ast,rf,attachments),
      realized_extra_edges(ast,rf,attachments),
      realized_extra_code(ast,rf,attachments),
      Builtin.SetValued{}),
    Groups.group_target_live(ast,rf),
    Groups.group_target_live(ast,rf),
    Gluing.label_valid(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
      CompileLabels.labels_code(ast,rf),Groups.group_image_code(ast,rf),
      Groups.group_graph_inputs(ast,rf,hnodup)),
    Gluing.label_valid(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
      CompileLabels.labels_code(ast,rf),Groups.group_image_code(ast,rf),
      Groups.group_graph_inputs(ast,rf,hnodup))
  }

# [impl->req~clafer-compile-realization~1]
def glued_bank_code(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments)>:
  GluingDecls.bank(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
    Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
    RealizedVocabVertices(ast,rf,attachments),
    RealizedVocabEdges(ast,rf,attachments),
    CompileFamily.family_code(ast,rf),
    CompileFamily.roles_code(ast,rf),
    CompileLabels.labels_code(ast,rf),
    Groups.group_image_code(ast,rf),
    realized_bank(ast,rf,hnodup,attachments))

def GluedRealizedDiagram(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) -> Type:
  Supported.CD<RealizedSymbols(ast,rf),
    RealizedVocabVertices(ast,rf,attachments),
    RealizedVocabEdges(ast,rf,attachments),
    realized_vocab_arity(ast,rf,attachments),
    Extension.include(RealizedExtraSymbol(ast,rf)),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Registry.Id,Registry.registry(),
    realized_vocabulary_code(ast,rf,attachments)>

def glued_from_certified(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    cs: CompileLabels.CertifiedStructure<ast,rf>) ->
    GluedRealizedDiagram(ast,rf,attachments):
  match cs:
    case CompileLabels.CertifiedStructure{hnodup,hprim,hroot,huser,att1,wf,coj,nam,cr}:
      RawDescent.build(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        realized_vocab_arity(ast,rf,attachments),
        Extension.include(RealizedExtraSymbol(ast,rf)),
        Registry.Id,
        CompileFamily.family_code(ast,rf),
        CompileFamily.roles_code(ast,rf),
        CompileLabels.labels_code(ast,rf),
        Groups.group_annotations(ast,rf),
        Groups.group_image_code(ast,rf),
        realized_bank(ast,rf,hnodup,attachments),
        realized_vocabulary_code(ast,rf,attachments),
        Registry.registry(),
        realized_vocabulary_valid(ast,rf,attachments),
        Groups.group_target_live(ast,rf),
        Groups.group_compatible(ast,rf,hnodup),
        Groups.group_naming_descent_inputs(ast,rf,hnodup),
        Groups.group_source_naming(ast,rf,hnodup,hprim,hroot,huser,wf,nam),
        realized_default_descent_inputs(ast,rf,hnodup,attachments),
        defaults(ast,rf,hnodup,attachments),
        realized_vocabulary_signature(ast,rf,attachments),
        Groups.group_graph_inputs(ast,rf,hnodup),
        realized_bank_admitted(ast,rf,hnodup,attachments))

# [impl->req~clafer-compile-realization~1]
# [proof->req~clafer-compile-realization~1]
def glued(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    input: CompileInput.Input<ast>) ->
    GluedRealizedDiagram(ast,rf,attachments):
  glued_from_certified(ast,rf,attachments,CompileLabels.certify_structure(ast,rf,input))

def glued_admitted(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    Bank.Admission(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
        Groups.group_image_code(ast,rf)),
      glued_bank_code(ast,rf,hnodup,attachments)):
  GluingDecls.admission(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
    Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
    RealizedVocabVertices(ast,rf,attachments),
    RealizedVocabEdges(ast,rf,attachments),
    realized_vocab_arity(ast,rf,attachments),
    CompileFamily.family_code(ast,rf),
    CompileFamily.roles_code(ast,rf),
    CompileLabels.labels_code(ast,rf),
    Groups.group_image_code(ast,rf),
    realized_bank(ast,rf,hnodup,attachments),
    realized_vocabulary_signature(ast,rf,attachments),
    Groups.group_graph_inputs(ast,rf,hnodup),
    realized_bank_admitted(ast,rf,hnodup,attachments))

def realized_formulas_realizes(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    Fn.Realizes(RealizedFormulaId<ast,rf>,
      Formula.Code<RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
      BankCode.formulas(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments))):
  id => (realized_formula_at(ast,rf,hnodup,attachments,id),{==})

def GluedRealizedDecomposition(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +sym: RealizedSymbols(ast,rf),
    +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
      RealizedVocabEdges(ast,rf,attachments)(sym),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>) -> Type:
  &id: RealizedFormulaId<ast,rf> ->
    Formula.Same(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Formula.translate(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        realized_formula_at(ast,rf,hnodup,attachments,id),
        Groups.group_label(ast,rf)),
      Formula.Formula{sym,b})

def glued_preimage_dispatch(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +sym: RealizedSymbols(ast,rf),
    +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
      RealizedVocabEdges(ast,rf,attachments)(sym),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    pre: Translate.Preimage<Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      realized_bank(ast,rf,hnodup,attachments),
      Groups.group_label(ast,rf),
      Formula.Formula{sym,b}>) ->
    GluedRealizedDecomposition(ast,rf,hnodup,attachments,sym,b):
  match pre:
    case Translate.Witness{id,orig,hobs,heq}:
      +lbl: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Groups.group_label(ast,rf)
      +id: RealizedFormulaId<ast,rf> = id
      +orig: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = orig
      +target_f: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        realized_formula_at(ast,rf,hnodup,attachments,id)
      +htr_eq: {Formula.translate(RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
          RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),target_f,lbl) ==
        Formula.translate(RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
          RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),orig,lbl) :
        Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
          RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>} =
        Equal.cong(
          Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
            RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
          Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
            RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
          f => Formula.translate(RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
            RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
            Occurrence.At(ast),Groups.GroupMapId(ast,rf),f,lbl),
          target_f,orig,
          Equal.sym(
            Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
              RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
            orig,target_f,hobs))
      (id,
       FormulaEquality.trans(RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
         RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
         Formula.translate(RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
           RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
           Occurrence.At(ast),Groups.GroupMapId(ast,rf),target_f,lbl),
         Formula.translate(RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
           RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
           Occurrence.At(ast),Groups.GroupMapId(ast,rf),orig,lbl),
         Formula.Formula{sym,b},
         Translate.equal_formula(RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
           RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
           Formula.translate(RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
             RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
             Occurrence.At(ast),Groups.GroupMapId(ast,rf),target_f,lbl),
           Formula.translate(RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
             RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
             Occurrence.At(ast),Groups.GroupMapId(ast,rf),orig,lbl),
           htr_eq),
         heq))

# [proof->req~clafer-compile-realization~1]
def glued_declarations_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +sym: RealizedSymbols(ast,rf),
    +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
      RealizedVocabEdges(ast,rf,attachments)(sym),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    mem: BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      glued_bank_code(ast,rf,hnodup,attachments),sym,b)) ->
    GluedRealizedDecomposition(ast,rf,hnodup,attachments,sym,b):
  glued_preimage_dispatch(ast,rf,hnodup,attachments,sym,b,
    GluingDecls.declared_image(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
      CompileLabels.labels_code(ast,rf),Groups.group_image_code(ast,rf),
      realized_bank(ast,rf,hnodup,attachments),sym,b,
      realized_formulas_realizes(ast,rf,hnodup,attachments),mem))

# [proof->req~clafer-compile-realization~1]
def glued_declarations_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +sym: RealizedSymbols(ast,rf),
    +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
      RealizedVocabEdges(ast,rf,attachments)(sym),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    dec: GluedRealizedDecomposition(ast,rf,hnodup,attachments,sym,b)) ->
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      glued_bank_code(ast,rf,hnodup,attachments),sym,b):
  match dec:
    case (id,same):
      +id: RealizedFormulaId<ast,rf> = id
      GluingDecls.image_declared(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
        CompileLabels.labels_code(ast,rf),Groups.group_image_code(ast,rf),
        realized_bank(ast,rf,hnodup,attachments),sym,b,
        Translate.Witness{id,realized_formula_at(ast,rf,hnodup,attachments,id),{==},same})

# [impl->req~clafer-compile-realization~1]
type RealizedCompile<-ast: Traversal.AST, -rf: Occurrence.At(ast)> is Type:
  RealizedCompile{
    +attachments: CompileInput.Attachments(ast),
    augmented: Groups.Augmented<ast,rf>,
    +bank: BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),
      Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,
      RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments)>
  }

def compile_realized_from_structure(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    cs: CompileLabels.CertifiedStructure<ast,rf>) ->
    RealizedCompile<ast,rf>:
  match cs:
    case CompileLabels.CertifiedStructure{hnodup,hprim,hroot,huser,attachments,family_valid,cojoining,naming_valid,cr}:
      +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool} = hnodup
      +attachments: CompileInput.Attachments(ast) = attachments
      RealizedCompile{
        attachments,
        Groups.compile_augmented_from_structure(ast,rf,
          CompileLabels.CertifiedStructure{hnodup,hprim,hroot,huser,attachments,family_valid,cojoining,naming_valid,cr}),
        realized_bank(ast,rf,hnodup,attachments)
      }

# [impl->req~clafer-compile-realization~1]
def compile_realized(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    input: CompileInput.Input<ast>) -> RealizedCompile<ast,rf>:
  compile_realized_from_structure(ast,rf,CompileLabels.certify_structure(ast,rf,input))

def forget(-ast: Traversal.AST, -rf: Occurrence.At(ast), rc: RealizedCompile<ast,rf>) ->
    Groups.Augmented<ast,rf>:
  match rc:
    case RealizedCompile{att,aug,bk}: aug

def forget_recovers_augmented_cs(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    cs: CompileLabels.CertifiedStructure<ast,rf>) ->
    {forget(ast,rf,compile_realized_from_structure(ast,rf,cs)) ==
     Groups.compile_augmented_from_structure(ast,rf,cs) : Groups.Augmented<ast,rf>}:
  match cs:
    case CompileLabels.CertifiedStructure{hnodup,hprim,hroot,huser,attachments,family_valid,cojoining,naming_valid,cr}:
      {==}

# [proof->req~clafer-compile-realization~1]
def forget_recovers_augmented(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    input: CompileInput.Input<ast>) ->
    {forget(ast,rf,compile_realized(ast,rf,input)) ==
     Groups.compile_augmented(ast,rf,input) : Groups.Augmented<ast,rf>}:
  forget_recovers_augmented_cs(ast,rf,CompileLabels.certify_structure(ast,rf,input))

# ============================================================================
# Section 5: Model Descent, Realized Interpretation & Satisfaction Bridges
# ============================================================================

# [impl->req~clafer-compile-realization~1]
def descend(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>) ->
    Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>:
  Graph.compose(
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Vertex.Code<U>,Arrow.Code<U>,
    Groups.group_unlabel(ast,rf),
    Bridge.interpret_ast_code(ast,rf,U,s))

# [proof->req~clafer-compile-realization~1]
def descend_reduct(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>) ->
    Graph.Same(
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Graph.compose(
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Vertex.Code<U>,Arrow.Code<U>,
        Groups.group_label(ast,rf),
        descend(ast,rf,U,s)),
      Bridge.interpret_ast_code(ast,rf,U,s)):
  (v => {==}, e => {==})

# [impl->req~clafer-compile-realization~1]
def field_raw_meaning(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    p: FieldId<ast,rf>,
    d: Graph.Code<field_vertices(ast,rf,p),field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  GroupSupport.raw_meaning_at(Occurrence.At(ast),U,CompileFamily.family_code(ast,rf),field_val(ast,rf,p),d)

# [impl->req~clafer-compile-realization~1]
def field_meaning(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    p: FieldId<ast,rf>,
    d: Graph.Code<field_vertices(ast,rf,p),field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Witness.Evidence<FieldId<ast,rf>,field_vertices(ast,rf),field_edges(ast,rf),
    Vertex.Code<U>,Arrow.Code<U>,field_raw_meaning(ast,rf,U),p,d>

def introduce_field_meaning(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +p: FieldId<ast,rf>,
    +d: Graph.Code<field_vertices(ast,rf,p),field_edges(ast,rf,p),Vertex.Code<U>,Arrow.Code<U>>,
    raw: field_raw_meaning(ast,rf,U,p,d)) ->
    field_meaning(ast,rf,U,p,d):
  Witness.introduce(FieldId<ast,rf>,field_vertices(ast,rf),field_edges(ast,rf),
    Vertex.Code<U>,Arrow.Code<U>,field_raw_meaning(ast,rf,U),p,d,raw)

def field_meaning_respects(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data) ->
    Diagram.Extensional(FieldId<ast,rf>,field_vertices(ast,rf),field_edges(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,field_meaning(ast,rf,U)):
  Witness.respects(FieldId<ast,rf>,field_vertices(ast,rf),field_edges(ast,rf),
    Vertex.Code<U>,Arrow.Code<U>,field_raw_meaning(ast,rf,U))

def realized_extra_meaning(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    s: RealizedExtraSymbol(ast,rf),
    b: Graph.Code<realized_extra_vertices(ast,rf,attachments,s),
      realized_extra_edges(ast,rf,attachments,s),
      Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  match s:
    case Inl{g}: Groups.group_extra_meaning(ast,rf,attachments,U,authored,g,b)
    case Inr{p}: field_meaning(ast,rf,U,p,b)

def realized_extra_respects(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: RealizedExtraSymbol(ast,rf),
    +b1: Graph.Code<realized_extra_vertices(ast,rf,attachments,s),
      realized_extra_edges(ast,rf,attachments,s),Vertex.Code<U>,Arrow.Code<U>>,
    +b2: Graph.Code<realized_extra_vertices(ast,rf,attachments,s),
      realized_extra_edges(ast,rf,attachments,s),Vertex.Code<U>,Arrow.Code<U>>,
    same: Graph.Same(realized_extra_vertices(ast,rf,attachments,s),
      realized_extra_edges(ast,rf,attachments,s),Vertex.Code<U>,Arrow.Code<U>,b1,b2),
    sat: realized_extra_meaning(ast,rf,attachments,U,authored,s,b1)) ->
    realized_extra_meaning(ast,rf,attachments,U,authored,s,b2):
  match s:
    case Inl{g}: Groups.group_extra_respects(ast,rf,attachments,U,authored,authored_ext,g,b1,b2,same,sat)
    case Inr{p}: field_meaning_respects(ast,rf,U)(p,b1,b2,same,sat)

# [impl->req~clafer-compile-realization~1]
def realized_meaning(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type) ->
    @p: RealizedSymbols(ast,rf) ->
    @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
      RealizedVocabEdges(ast,rf,attachments)(p),Vertex.Code<U>,Arrow.Code<U>> -> Type:
  Extension.meaning(RealizedExtraSymbol(ast,rf),
    realized_extra_vertices(ast,rf,attachments),
    realized_extra_edges(ast,rf,attachments),
    Vertex.Code<U>,Arrow.Code<U>,
    Concrete.Meaning(U),
    realized_extra_meaning(ast,rf,attachments,U,authored))

def realized_meaning_respects(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored)) ->
    Diagram.Extensional(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Vertex.Code<U>,Arrow.Code<U>,
      realized_meaning(ast,rf,attachments,U,authored)):
  p => b1 => b2 => same => sat =>
    Extension.meaning_respects(
      RealizedExtraSymbol(ast,rf),
      realized_extra_vertices(ast,rf,attachments),
      realized_extra_edges(ast,rf,attachments),
      Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),
      realized_extra_meaning(ast,rf,attachments,U,authored),
      Concrete.respects(U),
      s => x1 => x2 => sm => st => realized_extra_respects(ast,rf,attachments,U,authored,authored_ext,s,x1,x2,sm,st),
      p,b1,b2,same,sat)

# [impl->req~clafer-compile-realization~1]
def realized_interpretation(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored)) ->
    Semantics.Interpretation<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Vertex.Code<U>,Arrow.Code<U>>:
  Extension.interpretation(RealizedExtraSymbol(ast,rf),
    realized_extra_vertices(ast,rf,attachments),
    realized_extra_edges(ast,rf,attachments),
    Vertex.Code<U>,Arrow.Code<U>,
    Ambient.shape(U),Ambient.shape_valid(U),
    Concrete.Meaning(U),
    realized_extra_meaning(ast,rf,attachments,U,authored),
    Concrete.respects(U),
    s => b1 => b2 => same => sat => realized_extra_respects(ast,rf,attachments,U,authored,authored_ext,s,b1,b2,same,sat))

def original_satisfaction_to_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>,
    +sym: Groups.GroupSymbols(ast,rf),
    +b: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(sym),
      Groups.GroupVocabEdges(ast,rf,attachments)(sym),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    sat: FormulaSatisfaction.At(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      realized_meaning(ast,rf,attachments,U,authored),m,
      promote_at(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),sym,b))) ->
    Semantics.CodeSatisfies(Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,rf,attachments,U,authored),sym,b,m):
  match sym:
    case Inl{bi}: sat
    case Inr{g}: sat

# [proof->req~clafer-compile-realization~1]
def original_satisfaction_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>,
    +f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    sat: FormulaSatisfaction.At(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      realized_meaning(ast,rf,attachments,U,authored),m,
      promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),f))) ->
    FormulaSatisfaction.At(Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,rf,attachments,U,authored),m,f):
  match f:
    case Formula.Formula{sym,b}:
      original_satisfaction_to_at(ast,rf,attachments,U,authored,m,sym,b,sat)

def original_satisfaction_of_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>,
    +sym: Groups.GroupSymbols(ast,rf),
    +b: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(sym),
      Groups.GroupVocabEdges(ast,rf,attachments)(sym),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    sat: Semantics.CodeSatisfies(Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,rf,attachments,U,authored),sym,b,m)) ->
    FormulaSatisfaction.At(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      realized_meaning(ast,rf,attachments,U,authored),m,
      promote_at(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),sym,b)):
  match sym:
    case Inl{bi}: sat
    case Inr{g}: sat

# [proof->req~clafer-compile-realization~1]
def original_satisfaction_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>,
    +f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    sat: FormulaSatisfaction.At(Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,rf,attachments,U,authored),m,f)) ->
    FormulaSatisfaction.At(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      realized_meaning(ast,rf,attachments,U,authored),m,
      promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),f)):
  match f:
    case Formula.Formula{sym,b}:
      original_satisfaction_of_at(ast,rf,attachments,U,authored,m,sym,b,sat)

# ============================================================================
# Section 6: Glued & Bank Model Reflection, Formula Extraction & Helpers
# ============================================================================

def glued_formula_declared_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +id: RealizedFormulaId<ast,rf>,
    +f: Formula.Code<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    +hf: {f == Formula.translate(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      realized_formula_at(ast,rf,hnodup,attachments,id),
      Groups.group_label(ast,rf)) :
      Formula.Code<RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf)>},
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
        Groups.group_image_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        glued_bank_code(ast,rf,hnodup,attachments)),
      meaning,m),
    at_id: Bank.At(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
        Groups.group_image_code(ast,rf)),
      glued_bank_code(ast,rf,hnodup,attachments),id)) ->
    FormulaSatisfaction.At(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      OmegaV,OmegaE,meaning,m,f):
  match f:
    case Formula.Formula{sym,b}:
      match at_id:
        case (+actual,(hobs,fv)):
          +sym: RealizedSymbols(ast,rf) = sym
          +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
            RealizedVocabEdges(ast,rf,attachments)(sym),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = b
          +tr_f: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
            RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
            Formula.translate(RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
              RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
              Occurrence.At(ast),Groups.GroupMapId(ast,rf),
              realized_formula_at(ast,rf,hnodup,attachments,id),Groups.group_label(ast,rf))
          +h_act_f: {actual == Formula.Formula{sym,b} :
            Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
              RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>} =
            Equal.trans(
              Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
                RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
              actual,tr_f,Formula.Formula{sym,b},hobs,
              Equal.sym(
                Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
                  RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
                Formula.Formula{sym,b},tr_f,hf))
          hm(sym,b,
            (Groups.cast_formula_valid_eq(RealizedSymbols(ast,rf),
               RealizedVocabVertices(ast,rf,attachments),
               RealizedVocabEdges(ast,rf,attachments),
               realized_vocab_arity(ast,rf,attachments),
               Occurrence.At(ast),Groups.GroupMapId(ast,rf),
               Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
                 Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
                 CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
                 Groups.group_image_code(ast,rf)),
               actual,Formula.Formula{sym,b},h_act_f,fv),
             (id,(Formula.Formula{sym,b},(hf,Formula.refl(RealizedSymbols(ast,rf),
               RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
               Occurrence.At(ast),Groups.GroupMapId(ast,rf),Formula.Formula{sym,b}))))))

def glued_formula_declared(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +id: RealizedFormulaId<ast,rf>,
    +f: Formula.Code<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    +hf: {f == Formula.translate(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      realized_formula_at(ast,rf,hnodup,attachments,id),
      Groups.group_label(ast,rf)) :
      Formula.Code<RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf)>},
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
        Groups.group_image_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        glued_bank_code(ast,rf,hnodup,attachments)),
      meaning,m)) ->
    FormulaSatisfaction.At(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      OmegaV,OmegaE,meaning,m,f):
  glued_formula_declared_at(ast,rf,hnodup,attachments,id,f,hf,OmegaV,OmegaE,meaning,m,hm,
    glued_admitted(ast,rf,hnodup,attachments)(id))

def bank_formula_declared_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +id: RealizedFormulaId<ast,rf>,
    +f: Formula.Code<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    +hf: {f == realized_formula_at(ast,rf,hnodup,attachments,id) :
      Formula.Code<RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf)>},
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      meaning,m),
    at_id: Bank.At(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      realized_bank(ast,rf,hnodup,attachments),id)) ->
    FormulaSatisfaction.At(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      OmegaV,OmegaE,meaning,m,f):
  match f:
    case Formula.Formula{sym,b}:
      match at_id:
        case (+actual,(hobs,fv)):
          +sym: RealizedSymbols(ast,rf) = sym
          +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
            RealizedVocabEdges(ast,rf,attachments)(sym),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = b
          +exp_f: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
            RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
            realized_formula_at(ast,rf,hnodup,attachments,id)
          +h_act_f: {actual == Formula.Formula{sym,b} :
            Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
              RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>} =
            Equal.trans(
              Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
                RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
              actual,exp_f,Formula.Formula{sym,b},hobs,
              Equal.sym(
                Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
                  RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
                Formula.Formula{sym,b},exp_f,hf))
          hm(sym,b,
            (Groups.cast_formula_valid_eq(RealizedSymbols(ast,rf),
               RealizedVocabVertices(ast,rf,attachments),
               RealizedVocabEdges(ast,rf,attachments),
               realized_vocab_arity(ast,rf,attachments),
               Occurrence.At(ast),Groups.GroupMapId(ast,rf),
               Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
                 CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
               actual,Formula.Formula{sym,b},h_act_f,fv),
             (id,(Formula.Formula{sym,b},(hf,Formula.refl(RealizedSymbols(ast,rf),
               RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
               Occurrence.At(ast),Groups.GroupMapId(ast,rf),Formula.Formula{sym,b}))))))

def bank_formula_declared(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +id: RealizedFormulaId<ast,rf>,
    +f: Formula.Code<RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    +hf: {f == realized_formula_at(ast,rf,hnodup,attachments,id) :
      Formula.Code<RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf)>},
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      meaning,m)) ->
    FormulaSatisfaction.At(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      OmegaV,OmegaE,meaning,m,f):
  bank_formula_declared_at(ast,rf,hnodup,attachments,id,f,hf,OmegaV,OmegaE,meaning,m,hm,
    realized_bank_admitted_at(ast,rf,hnodup,attachments,id))

# [proof->req~clafer-compile-realization~1]
def glued_model_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
        Groups.group_image_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        glued_bank_code(ast,rf,hnodup,attachments)),
      meaning,m)) ->
    Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      meaning,
      Graph.compose(Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
        Groups.group_label(ast,rf),m)):
  Model.restrict_holds(
    RealizedSymbols(ast,rf),
    RealizedVocabVertices(ast,rf,attachments),
    RealizedVocabEdges(ast,rf,attachments),
    realized_vocab_arity(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    OmegaV,OmegaE,
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
    Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
      Groups.group_image_code(ast,rf)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_bank(ast,rf,hnodup,attachments)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      glued_bank_code(ast,rf,hnodup,attachments)),
    meaning,
    Groups.group_label(ast,rf),m,
    p => b => dec =>
      Translate.preserves(
        Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_vocab_arity(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        realized_bank(ast,rf,hnodup,attachments),
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
        Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
          Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
          Groups.group_image_code(ast,rf)),
        Groups.group_label(ast,rf),
        realized_vocabulary_signature(ast,rf,attachments),
        Gluing.label_valid(
          Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
          Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
          CompileLabels.labels_code(ast,rf),Groups.group_image_code(ast,rf),
          Groups.group_graph_inputs(ast,rf,hnodup)),
        p,b,dec),
    hm)

def glued_model_of_pre(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    ext: Diagram.Extensional(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      OmegaV,OmegaE,meaning),
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      meaning,
      Graph.compose(Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
        Groups.group_label(ast,rf),m)),
    +sym: RealizedSymbols(ast,rf),
    +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
      RealizedVocabEdges(ast,rf,attachments)(sym),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    pre: GluedRealizedDecomposition(ast,rf,hnodup,attachments,sym,b)) ->
    Semantics.CodeSatisfies(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      OmegaV,OmegaE,meaning,sym,b,m):
  match pre:
    case (id,same):
      +id: RealizedFormulaId<ast,rf> = id
      +lbl: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Groups.group_label(ast,rf)
      +f0: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        realized_formula_at(ast,rf,hnodup,attachments,id)
      +ft: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Formula.translate(RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
          RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),f0,lbl)
      +gshape: Graph.Shape<Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
          Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
          Groups.group_image_code(ast,rf))
      +gbank: BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments)> =
        glued_bank_code(ast,rf,hnodup,attachments)
      FormulaSatisfaction.transport(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,ext,m,ft,Formula.Formula{sym,b},
        Groups.bank_at_to_live(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
          realized_vocab_arity(ast,rf,attachments),gshape,gbank,id,ft,{==},
          glued_admitted(ast,rf,hnodup,attachments)(id)),
        same,
        Groups.formula_translate_at_backward(RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
          Occurrence.At(ast),Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          OmegaV,OmegaE,meaning,f0,lbl,m,
          bank_formula_declared(ast,rf,hnodup,attachments,id,f0,{==},OmegaV,OmegaE,meaning,
            Graph.compose(Occurrence.At(ast),Groups.GroupMapId(ast,rf),
              Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,lbl,m),
            hm)))

def glued_model_of_step(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    ext: Diagram.Extensional(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      OmegaV,OmegaE,meaning),
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      meaning,
      Graph.compose(Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
        Groups.group_label(ast,rf),m)),
    +sym: RealizedSymbols(ast,rf),
    +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
      RealizedVocabEdges(ast,rf,attachments)(sym),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    dec: Diagram.Declared(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
        Groups.group_image_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        glued_bank_code(ast,rf,hnodup,attachments)),
      sym,b)) ->
    Semantics.CodeSatisfies(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      OmegaV,OmegaE,meaning,sym,b,m):
  match dec:
    case (b_valid,mem):
      glued_model_of_pre(ast,rf,hnodup,attachments,OmegaV,OmegaE,meaning,ext,m,hm,sym,b,
        glued_declarations_to(ast,rf,hnodup,attachments,sym,b,mem))

# [proof->req~clafer-compile-realization~1]
def glued_model_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    ext: Diagram.Extensional(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      OmegaV,OmegaE,meaning),
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      meaning,
      Graph.compose(Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
        Groups.group_label(ast,rf),m))) ->
    Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),
      RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
        Groups.group_image_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        glued_bank_code(ast,rf,hnodup,attachments)),
      meaning,m):
  sym => b => dec =>
    glued_model_of_step(ast,rf,hnodup,attachments,OmegaV,OmegaE,meaning,ext,m,hm,sym,b,dec)

# Transport of Model.IsModel on realized_bank across Graph.Same on models (single ext).
def formula_sat_both_path(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
    -V: Data, -E: Data, -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),OmegaV,OmegaE> -> Type,
    ext: Diagram.Extensional(S,A,R,OmegaV,OmegaE,meaning),
    +p: S, -q: S, +e: {p == q : S},
    +b: Graph.Code<A(p),R(p),V,E>,
    +m1: Graph.Code<V,E,OmegaV,OmegaE>, +m2: Graph.Code<V,E,OmegaV,OmegaE>,
    rb: Graph.Realizes(A(p),R(p),V,E,b),
    same_m: Graph.Same(V,E,OmegaV,OmegaE,m1,m2),
    sat: Semantics.CodeSatisfies(S,A,R,V,E,OmegaV,OmegaE,meaning,p,b,m1)) ->
    @+c: Graph.Code<A(q),R(q),V,E> ->
    Graph.Same(A(q),R(q),V,E,Formula.cast(S,A,R,V,E,p,q,e,b),c) ->
    Semantics.CodeSatisfies(S,A,R,V,E,OmegaV,OmegaE,meaning,q,c,m2):
  %h@e :
    @+c: Graph.Code<A(_),R(_),V,E> ->
    Graph.Same(A(_),R(_),V,E,Formula.cast(S,A,R,V,E,p,_,h,b),c) ->
    Semantics.CodeSatisfies(S,A,R,V,E,OmegaV,OmegaE,meaning,_,c,m2)
  c => same_bc =>
    Semantics.respects(S,A,R,V,E,OmegaV,OmegaE,meaning,ext,p,b,c,m1,m2,rb,same_bc,same_m,sat)

def formula_sat_both_respects(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
    -V: Data, -E: Data, -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),OmegaV,OmegaE> -> Type,
    ext: Diagram.Extensional(S,A,R,OmegaV,OmegaE,meaning),
    +f: Formula.Code<S,A,R,V,E>, +g: Formula.Code<S,A,R,V,E>,
    +m1: Graph.Code<V,E,OmegaV,OmegaE>, +m2: Graph.Code<V,E,OmegaV,OmegaE>,
    flive: FormulaSatisfaction.Live(S,A,R,V,E,f),
    same_fg: Formula.Same(S,A,R,V,E,f,g),
    same_m: Graph.Same(V,E,OmegaV,OmegaE,m1,m2),
    sat: FormulaSatisfaction.At(S,A,R,V,E,OmegaV,OmegaE,meaning,m1,f)) ->
    FormulaSatisfaction.At(S,A,R,V,E,OmegaV,OmegaE,meaning,m2,g):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same_fg:
        case (e,same_bc):
          formula_sat_both_path(S,A,R,V,E,OmegaV,OmegaE,meaning,ext,p,q,e,b,m1,m2,flive,same_m,sat,c,same_bc)

def bank_model_respects_step(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    ext: Diagram.Extensional(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      OmegaV,OmegaE,meaning),
    +m1: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    +m2: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    same_m: Graph.Same(Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,m1,m2),
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      meaning,m1),
    +sym: RealizedSymbols(ast,rf),
    +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
      RealizedVocabEdges(ast,rf,attachments)(sym),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    dec: Diagram.Declared(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      sym,b)) ->
    Semantics.CodeSatisfies(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,sym,b,m2):
  match dec:
    case (bv,(id,(f,(heq,same_fb)))):
      +id: RealizedFormulaId<ast,rf> = id
      +f: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = f
      +heq: {f == realized_formula_at(ast,rf,hnodup,attachments,id) :
        Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
          RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>} = heq
      +rshape: Graph.Shape<Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf))
      +rbank: BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments)> =
        realized_bank(ast,rf,hnodup,attachments)
      formula_sat_both_respects(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,ext,
        f,Formula.Formula{sym,b},m1,m2,
        Groups.bank_at_to_live(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
          realized_vocab_arity(ast,rf,attachments),rshape,rbank,id,f,heq,
          realized_bank_admitted_at(ast,rf,hnodup,attachments,id)),
        same_fb,same_m,
        bank_formula_declared(ast,rf,hnodup,attachments,id,f,heq,OmegaV,OmegaE,meaning,m1,hm))

def bank_model_respects(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    ext: Diagram.Extensional(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      OmegaV,OmegaE,meaning),
    +m1: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    +m2: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    same_m: Graph.Same(Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,m1,m2),
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      meaning,m1)) ->
    Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      meaning,m2):
  sym => b => dec =>
    bank_model_respects_step(ast,rf,hnodup,attachments,OmegaV,OmegaE,meaning,ext,m1,m2,same_m,hm,sym,b,dec)

# [proof->req~clafer-compile-realization~1]
def glued_model_descend_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
        Groups.group_image_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        glued_bank_code(ast,rf,hnodup,attachments)),
      meaning,descend(ast,rf,U,s))) ->
    Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      meaning,Bridge.interpret_ast_code(ast,rf,U,s)):
  glued_model_to(ast,rf,hnodup,attachments,Vertex.Code<U>,Arrow.Code<U>,meaning,
    descend(ast,rf,U,s),hm)

# [proof->req~clafer-compile-realization~1]
def glued_model_descend_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    ext: Diagram.Extensional(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      Vertex.Code<U>,Arrow.Code<U>,meaning),
    +s: Structural.Configuration<EffCore.entry_count(ast),U>,
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      meaning,Bridge.interpret_ast_code(ast,rf,U,s))) ->
    Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
        Groups.group_image_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        glued_bank_code(ast,rf,hnodup,attachments)),
      meaning,descend(ast,rf,U,s)):
  glued_model_of(ast,rf,hnodup,attachments,Vertex.Code<U>,Arrow.Code<U>,meaning,ext,
    descend(ast,rf,U,s),hm)

# Definitional satisfaction bridges for abstract_formula <-> Fan.ast_{cover,disjoint}_formula.
def abstract_cover_sat_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>,
    +p: ExplicitId<ast,rf>,
    sat: FormulaSatisfaction.At(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      realized_meaning(ast,rf,attachments,U,authored),m,
      abstract_formula(ast,rf,attachments,p,False{}))) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),m,
      Fan.ast_cover_formula(ast,rf,explicit_val(ast,rf,p))):
  match m:
    case Graph.Code{Fn.Code{mv},Fn.Code{me}}: sat

def abstract_cover_sat_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>,
    +p: ExplicitId<ast,rf>,
    sat: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),m,
      Fan.ast_cover_formula(ast,rf,explicit_val(ast,rf,p)))) ->
    FormulaSatisfaction.At(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      realized_meaning(ast,rf,attachments,U,authored),m,
      abstract_formula(ast,rf,attachments,p,False{})):
  match m:
    case Graph.Code{Fn.Code{mv},Fn.Code{me}}: sat

def abstract_disjoint_sat_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>,
    +p: ExplicitId<ast,rf>,
    sat: FormulaSatisfaction.At(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      realized_meaning(ast,rf,attachments,U,authored),m,
      abstract_formula(ast,rf,attachments,p,True{}))) ->
    FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),m,
      Fan.ast_disjoint_formula(ast,rf,explicit_val(ast,rf,p))):
  match m:
    case Graph.Code{Fn.Code{mv},Fn.Code{me}}: sat

def abstract_disjoint_sat_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>,
    +p: ExplicitId<ast,rf>,
    sat: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      Concrete.Meaning(U),m,
      Fan.ast_disjoint_formula(ast,rf,explicit_val(ast,rf,p)))) ->
    FormulaSatisfaction.At(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      realized_meaning(ast,rf,attachments,U,authored),m,
      abstract_formula(ast,rf,attachments,p,True{})):
  match m:
    case Graph.Code{Fn.Code{mv},Fn.Code{me}}: sat

# Helpers for Semantics.bend: complete_bank extraction & 3-part bank model assembly.
def bank_to_complete_model_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>,
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      realized_meaning(ast,rf,attachments,U,authored),m),
    +sym: Groups.GroupSymbols(ast,rf),
    +b: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(sym),
      Groups.GroupVocabEdges(ast,rf,attachments)(sym),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    dec: Diagram.Declared(Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
      Groups.group_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Groups.CompleteFormulaId(ast,rf),Groups.GroupSymbols(ast,rf),
        Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
        Groups.complete_bank(ast,rf,hnodup,attachments)),
      sym,b)) ->
    Semantics.CodeSatisfies(Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,rf,attachments,U,authored),sym,b,m):
  match sym:
    case Inl{bi}:
      match dec:
        case (bv,(q,(f,(heq,same_fb)))):
          +q: Groups.CompleteFormulaId(ast,rf) = q
          +f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
            Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = f
          +heq_p: {promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),f) ==
            realized_formula_at(ast,rf,hnodup,attachments,FromComplete{q}) :
            Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
              RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>} =
            Equal.cong(
              Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
                Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
              Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
                RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
              x => promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),x),
              f,Groups.complete_formula_at(ast,rf,hnodup,attachments,q),heq)
          hm(Inl{bi},b,
            (bv,
             (FromComplete{q},
              (promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),f),
               (heq_p,promote_same(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
                 f,Formula.Formula{Inl{bi},b},same_fb))))))
    case Inr{g}:
      match dec:
        case (bv,(q,(f,(heq,same_fb)))):
          +q: Groups.CompleteFormulaId(ast,rf) = q
          +f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
            Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = f
          +heq_p: {promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),f) ==
            realized_formula_at(ast,rf,hnodup,attachments,FromComplete{q}) :
            Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
              RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>} =
            Equal.cong(
              Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
                Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
              Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
                RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
              x => promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),x),
              f,Groups.complete_formula_at(ast,rf,hnodup,attachments,q),heq)
          hm(Inr{Inl{g}},b,
            (bv,
             (FromComplete{q},
              (promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),f),
               (heq_p,promote_same(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
                 f,Formula.Formula{Inr{g},b},same_fb))))))

def bank_to_complete_model(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>,
    hm: Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      realized_meaning(ast,rf,attachments,U,authored),m)) ->
    Model.IsModel(Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
      Groups.group_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Groups.CompleteFormulaId(ast,rf),Groups.GroupSymbols(ast,rf),
        Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
        Groups.complete_bank(ast,rf,hnodup,attachments)),
      Groups.group_meaning(ast,rf,attachments,U,authored),m):
  sym => b => dec =>
    bank_to_complete_model_at(ast,rf,hnodup,attachments,U,authored,m,hm,sym,b,dec)

def complete_formula_declared_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: Groups.CompleteFormulaId(ast,rf),
    +f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    +hf: {f == Groups.complete_formula_at(ast,rf,hnodup,attachments,q) :
      Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
        Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>},
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: Groups.GroupSymbols(ast,rf) ->
      @b: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(p),
        Groups.GroupVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    hm: Model.IsModel(Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
      Groups.group_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Groups.CompleteFormulaId(ast,rf),Groups.GroupSymbols(ast,rf),
        Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
        Groups.complete_bank(ast,rf,hnodup,attachments)),
      meaning,m),
    at_q: Bank.At(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Groups.CompleteFormulaId(ast,rf),Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
      Groups.group_vocab_arity(ast,rf,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      Groups.complete_bank(ast,rf,hnodup,attachments),q)) ->
    FormulaSatisfaction.At(Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,m,f):
  match f:
    case Formula.Formula{sym,b}:
      match at_q:
        case (+actual,(hobs,fv)):
          +sym: Groups.GroupSymbols(ast,rf) = sym
          +b: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(sym),
            Groups.GroupVocabEdges(ast,rf,attachments)(sym),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> = b
          +exp_f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
            Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
            Groups.complete_formula_at(ast,rf,hnodup,attachments,q)
          +h_act_f: {actual == Formula.Formula{sym,b} :
            Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
              Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>} =
            Equal.trans(
              Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
                Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
              actual,exp_f,Formula.Formula{sym,b},hobs,
              Equal.sym(
                Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
                  Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
                Formula.Formula{sym,b},exp_f,hf))
          hm(sym,b,
            (Groups.cast_formula_valid_eq(Groups.GroupSymbols(ast,rf),
               Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
               Groups.group_vocab_arity(ast,rf,attachments),
               Occurrence.At(ast),Groups.GroupMapId(ast,rf),
               Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
                 CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
               actual,Formula.Formula{sym,b},h_act_f,fv),
             (q,(Formula.Formula{sym,b},(hf,Formula.refl(Groups.GroupSymbols(ast,rf),
               Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
               Occurrence.At(ast),Groups.GroupMapId(ast,rf),Formula.Formula{sym,b}))))))

def complete_formula_declared(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: Groups.CompleteFormulaId(ast,rf),
    +f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
      Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    +hf: {f == Groups.complete_formula_at(ast,rf,hnodup,attachments,q) :
      Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
        Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>},
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: Groups.GroupSymbols(ast,rf) ->
      @b: Graph.Code<Groups.GroupVocabVertices(ast,rf,attachments)(p),
        Groups.GroupVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    hm: Model.IsModel(Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
      Groups.group_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Groups.CompleteFormulaId(ast,rf),Groups.GroupSymbols(ast,rf),
        Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
        Groups.complete_bank(ast,rf,hnodup,attachments)),
      meaning,m)) ->
    FormulaSatisfaction.At(Groups.GroupSymbols(ast,rf),
      Groups.GroupVocabVertices(ast,rf,attachments),Groups.GroupVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,m,f):
  complete_formula_declared_at(ast,rf,hnodup,attachments,q,f,hf,OmegaV,OmegaE,meaning,m,hm,
    Groups.complete_admitted_at(ast,rf,hnodup,attachments,q))

def bank_model_of_parts_step(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    ext: Diagram.Extensional(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      OmegaV,OmegaE,meaning),
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    sat_comp: @+q: Groups.CompleteFormulaId(ast,rf) ->
      FormulaSatisfaction.At(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,m,
        promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Groups.complete_formula_at(ast,rf,hnodup,attachments,q))),
    sat_abs: @+p: ExplicitId<ast,rf> -> @+disjoint: Bool ->
      FormulaSatisfaction.At(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,m,
        abstract_formula(ast,rf,attachments,p,disjoint)),
    sat_fld: @+p: FieldId<ast,rf> ->
      FormulaSatisfaction.At(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,m,
        field_formula(ast,rf,attachments,p)),
    +sym: RealizedSymbols(ast,rf),
    +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
      RealizedVocabEdges(ast,rf,attachments)(sym),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    dec: RealizedDecomposition(ast,rf,hnodup,attachments,sym,b)) ->
    Semantics.CodeSatisfies(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,sym,b,m):
  match dec:
    case Inl{(q,same)}:
      +rshape: Graph.Shape<Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf))
      +rbank: BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments)> =
        realized_bank(ast,rf,hnodup,attachments)
      +q: Groups.CompleteFormulaId(ast,rf) = q
      +f0: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Groups.complete_formula_at(ast,rf,hnodup,attachments,q))
      FormulaSatisfaction.transport(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,ext,m,f0,Formula.Formula{sym,b},
        Groups.bank_at_to_live(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
          realized_vocab_arity(ast,rf,attachments),rshape,rbank,FromComplete{q},f0,{==},
          realized_bank_admitted_at(ast,rf,hnodup,attachments,FromComplete{q})),
        same,sat_comp(q))
    case Inr{Inl{(p,(disjoint,same))}}:
      +rshape: Graph.Shape<Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf))
      +rbank: BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments)> =
        realized_bank(ast,rf,hnodup,attachments)
      +p: ExplicitId<ast,rf> = p
      +disjoint: Bool = disjoint
      +f0: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        abstract_formula(ast,rf,attachments,p,disjoint)
      FormulaSatisfaction.transport(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,ext,m,f0,Formula.Formula{sym,b},
        Groups.bank_at_to_live(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
          realized_vocab_arity(ast,rf,attachments),rshape,rbank,FromAbstract{p,disjoint},f0,{==},
          realized_bank_admitted_at(ast,rf,hnodup,attachments,FromAbstract{p,disjoint})),
        same,sat_abs(p,disjoint))
    case Inr{Inr{(p,same)}}:
      +rshape: Graph.Shape<Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf))
      +rbank: BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments)> =
        realized_bank(ast,rf,hnodup,attachments)
      +p: FieldId<ast,rf> = p
      +f0: Formula.Code<RealizedSymbols(ast,rf),RealizedVocabVertices(ast,rf,attachments),
        RealizedVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)> =
        field_formula(ast,rf,attachments,p)
      FormulaSatisfaction.transport(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,ext,m,f0,Formula.Formula{sym,b},
        Groups.bank_at_to_live(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
          RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
          realized_vocab_arity(ast,rf,attachments),rshape,rbank,FromField{p},f0,{==},
          realized_bank_admitted_at(ast,rf,hnodup,attachments,FromField{p})),
        same,sat_fld(p))

def bank_model_of_parts_dec(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    ext: Diagram.Extensional(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      OmegaV,OmegaE,meaning),
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    sat_comp: @+q: Groups.CompleteFormulaId(ast,rf) ->
      FormulaSatisfaction.At(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,m,
        promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Groups.complete_formula_at(ast,rf,hnodup,attachments,q))),
    sat_abs: @+p: ExplicitId<ast,rf> -> @+disjoint: Bool ->
      FormulaSatisfaction.At(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,m,
        abstract_formula(ast,rf,attachments,p,disjoint)),
    sat_fld: @+p: FieldId<ast,rf> ->
      FormulaSatisfaction.At(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,m,
        field_formula(ast,rf,attachments,p)),
    +sym: RealizedSymbols(ast,rf),
    +b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(sym),
      RealizedVocabEdges(ast,rf,attachments)(sym),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>,
    dec: Diagram.Declared(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      sym,b)) ->
    Semantics.CodeSatisfies(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,sym,b,m):
  match dec:
    case (bv,mem):
      bank_model_of_parts_step(ast,rf,hnodup,attachments,OmegaV,OmegaE,meaning,ext,m,
        sat_comp,sat_abs,sat_fld,sym,b,declarations_to(ast,rf,hnodup,attachments,sym,b,mem))

def bank_model_of_parts(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: RealizedSymbols(ast,rf) ->
      @b: Graph.Code<RealizedVocabVertices(ast,rf,attachments)(p),
        RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type,
    ext: Diagram.Extensional(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      OmegaV,OmegaE,meaning),
    +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>,
    sat_comp: @+q: Groups.CompleteFormulaId(ast,rf) ->
      FormulaSatisfaction.At(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,m,
        promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),
          Groups.complete_formula_at(ast,rf,hnodup,attachments,q))),
    sat_abs: @+p: ExplicitId<ast,rf> -> @+disjoint: Bool ->
      FormulaSatisfaction.At(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,m,
        abstract_formula(ast,rf,attachments,p,disjoint)),
    sat_fld: @+p: FieldId<ast,rf> ->
      FormulaSatisfaction.At(RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,meaning,m,
        field_formula(ast,rf,attachments,p))) ->
    Model.IsModel(RealizedSymbols(ast,rf),
      RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
      realized_vocab_arity(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        RealizedFormulaId<ast,rf>,RealizedSymbols(ast,rf),
        RealizedVocabVertices(ast,rf,attachments),RealizedVocabEdges(ast,rf,attachments),
        realized_bank(ast,rf,hnodup,attachments)),
      meaning,m):
  sym => b => dec =>
    bank_model_of_parts_dec(ast,rf,hnodup,attachments,OmegaV,OmegaE,meaning,ext,m,
      sat_comp,sat_abs,sat_fld,sym,b,dec)
