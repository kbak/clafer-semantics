import Base
import ./Support.bend as Support
import ../structural_semantics/Core.bend as Core
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/Labels.bend as CompileLabels
import ../compile_local/Id.bend as LocalId
import ../compile_local/Bank.bend as LocalBank
import ../compile_basic/Binding.bend as CompileBinding
import ../compile_basic/Compile.bend as Compile
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Lists.bend as Lists
import ../syntax/Traversal.bend as Traversal
import ../validity/Facts.bend as Facts
import ../validity/Occurrence.bend as Occurrence
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/WellFormed.bend as FamWF
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Naming.bend as MCSNaming
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bank.bend as Bank
import ../mcs_formulas/Bundle.bend as Bundle
import ../mcs_gluing/Code.bend as Gluing
import ../mcs_gluing/Translate.bend as Translate
import ../mcs_gluing/Declarations.bend as GluingDecls
import ../mcs_descent/Metadata.bend as MetadataDescent
import ../mcs_descent/Naming.bend as NamingDescent
import ../mcs_descent/Defaults.bend as DefaultsDescent
import ../mcs_descent/Raw.bend as RawDescent
import ../mcs_origins/Registry.bend as Registry
import ../mcs_origins/Rules.bend as OriginsRules
import ../mcs_origins/Annotations.bend as Annotations
import ../mcs_origins/Naming.bend as OriginsNaming
import ../mcs_origins/Construct.bend as Construct
import ../constraint_support/Support.bend as ConstraintSupport
import ../../FormalCD/descent/Defaults.bend as GenericDefaults
import ../../FormalCD/descent/Metadata.bend as GenericMetadata
import ../../FormalCD/descent/Naming.bend as GenericNaming
import ../../FormalCD/structure/Arrow.bend as SchemaArrow
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Raw.bend as RawCD
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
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
import ../../DPGraph/referent/Graph.bend as Referent
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM B.4 Definitions 8–10 and §6.2.5 (Clafer.Compile.Groups):
# Augmented Compile with generated concrete-owner group formulas (allowing
# zero-arrow supports without claiming Figure 23 TotalArgs on the complete bank),
# injective Compile referent gluing, derived FormalCD naming and complete
# effective defaults, exact glued declaration images, and model reflection.

# ============================================================================
# Section 1: Generated Group Bank & Extended Group Vocabulary
# ============================================================================

def GroupId(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) -> Data:
  Support.Id<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>

def GroupMapId(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) -> Data:
  FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>

def group_bank(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      GroupId(ast,root_fallback),
      GroupId(ast,root_fallback),
      Support.id_vertices(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)),
      Support.id_edges(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback))>:
  BankCode.Code{
    Fn.Code{p => Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p)},
    p => Support.formula(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p)
  }

def group_bank_admitted(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Bank.Admission(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      GroupId(ast,root_fallback),
      GroupId(ast,root_fallback),
      Support.id_vertices(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)),
      Support.id_edges(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)),
      Support.id_arity(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      group_bank(ast,root_fallback)):
  p =>
    (Support.formula(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
     ({==},Support.formula_valid(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p)))

def GroupExtraSymbol(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) -> Data:
  Either<&2,&2,CompileInput.ConstraintId<ast>,GroupId(ast,root_fallback)>

def group_extra_vertices(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), s: GroupExtraSymbol(ast,root_fallback)) -> Data:
  match s:
    case Inl{q}: Compile.extra_vertices(ast,attachments,q)
    case Inr{p}: Support.id_vertices(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p)

def group_extra_edges(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), s: GroupExtraSymbol(ast,root_fallback)) -> Data:
  match s:
    case Inl{q}: Compile.extra_edges(ast,attachments,q)
    case Inr{p}: Support.id_edges(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p)

def group_extra_source(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    s: GroupExtraSymbol(ast,root_fallback),
    e: group_extra_edges(ast,root_fallback,attachments,s)) ->
    group_extra_vertices(ast,root_fallback,attachments,s):
  match s:
    case Inl{q}: ConstraintSupport.map_source(CompileBinding.support_at(ast,attachments,q),e)
    case Inr{p}:
      Support.edge_source(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),
        Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),e)

def group_extra_target(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    s: GroupExtraSymbol(ast,root_fallback),
    e: group_extra_edges(ast,root_fallback,attachments,s)) ->
    group_extra_vertices(ast,root_fallback,attachments,s):
  match s:
    case Inl{q}: ConstraintSupport.map_target(CompileBinding.support_at(ast,attachments,q),e)
    case Inr{p}:
      Support.edge_target(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),
        Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),e)

def group_extra_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    Extension.Extra<GroupExtraSymbol(ast,root_fallback),
      group_extra_vertices(ast,root_fallback,attachments),
      group_extra_edges(ast,root_fallback,attachments)>:
  Extension.Extra{
    s => e => group_extra_source(ast,root_fallback,attachments,s,e),
    s => e => group_extra_target(ast,root_fallback,attachments,s,e)
  }

def GroupSymbols(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) -> Data:
  Extension.Symbols(GroupExtraSymbol(ast,root_fallback))

def GroupVocabVertices(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    @p: GroupSymbols(ast,root_fallback) -> Data:
  Extension.vertices(GroupExtraSymbol(ast,root_fallback),
    group_extra_vertices(ast,root_fallback,attachments))

def GroupVocabEdges(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    @p: GroupSymbols(ast,root_fallback) -> Data:
  Extension.edges(GroupExtraSymbol(ast,root_fallback),
    group_extra_edges(ast,root_fallback,attachments))

def group_vocab_arity(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    @p: GroupSymbols(ast,root_fallback) ->
      Graph.Shape<GroupVocabVertices(ast,root_fallback,attachments)(p),
        GroupVocabEdges(ast,root_fallback,attachments)(p)>:
  Extension.shape(GroupExtraSymbol(ast,root_fallback),
    group_extra_vertices(ast,root_fallback,attachments),
    group_extra_edges(ast,root_fallback,attachments),
    group_extra_code(ast,root_fallback,attachments))

def group_vocabulary_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    Vocabulary.Code<GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Extension.include(GroupExtraSymbol(ast,root_fallback))>:
  Extension.code(GroupExtraSymbol(ast,root_fallback),
    group_extra_vertices(ast,root_fallback,attachments),
    group_extra_edges(ast,root_fallback,attachments))

def group_vocabulary_valid(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    Vocabulary.Valid<GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Extension.include(GroupExtraSymbol(ast,root_fallback)),
      group_vocabulary_code(ast,root_fallback,attachments)>:
  Extension.valid(GroupExtraSymbol(ast,root_fallback),
    group_extra_vertices(ast,root_fallback,attachments),
    group_extra_edges(ast,root_fallback,attachments),
    group_extra_code(ast,root_fallback,attachments))

def group_extra_arity_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), +s: GroupExtraSymbol(ast,root_fallback)) ->
    (&actual: Graph.Shape<group_extra_vertices(ast,root_fallback,attachments,s),
        group_extra_edges(ast,root_fallback,attachments,s)> ->
      ({actual == Extension.extra_shape(GroupExtraSymbol(ast,root_fallback),
          group_extra_vertices(ast,root_fallback,attachments),
          group_extra_edges(ast,root_fallback,attachments),
          group_extra_code(ast,root_fallback,attachments),s) :
          Graph.Shape<group_extra_vertices(ast,root_fallback,attachments,s),
            group_extra_edges(ast,root_fallback,attachments,s)>} &
       Graph.ShapeValid(group_extra_vertices(ast,root_fallback,attachments,s),
         group_extra_edges(ast,root_fallback,attachments,s),actual))):
  match s:
    case Inl{q}:
      (ConstraintSupport.shape(CompileBinding.support_at(ast,attachments,q)),
       ({==},ConstraintSupport.shape_valid(CompileBinding.support_at(ast,attachments,q))))
    case Inr{p}:
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
      +pv: Occurrence.At(ast) = Support.id_val(Occurrence.At(ast),fam,p)
      (Support.arity_shape(Occurrence.At(ast),fam,pv),
       ({==},Support.arity_shape_valid(Occurrence.At(ast),fam,pv)))

def group_vocabulary_signature(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) ->
    Diagram.Signature<GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments)>:
  Extension.signature(GroupExtraSymbol(ast,root_fallback),
    group_extra_vertices(ast,root_fallback,attachments),
    group_extra_edges(ast,root_fallback,attachments),
    group_extra_code(ast,root_fallback,attachments),
    Diagram.Signature{s => group_extra_arity_at(ast,root_fallback,attachments,s)})

# ============================================================================
# Section 2: Promotion, Complete Bank & Augmented Compile
# ============================================================================

def promote_symbol(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    sym: Compile.Symbols(ast)) -> GroupSymbols(ast,root_fallback):
  match sym:
    case Inl{p}: Inl{p}
    case Inr{q}: Inr{Inl{q}}

def promote_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -V: Data, -E: Data,
    +sym: Compile.Symbols(ast),
    b: Graph.Code<Compile.VocabVertices(ast,attachments)(sym),
      Compile.VocabEdges(ast,attachments)(sym),V,E>) ->
    Formula.Code<GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),V,E>:
  match sym:
    case Inl{p}: Formula.Formula{Inl{p},b}
    case Inr{q}: Formula.Formula{Inr{Inl{q}},b}

def promote(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -V: Data, -E: Data,
    f: Formula.Code<Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),
      Compile.VocabEdges(ast,attachments),V,E>) ->
    Formula.Code<GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),V,E>:
  match f:
    case Formula.Formula{sym,b}:
      promote_at(ast,root_fallback,attachments,V,E,sym,b)

def promote_valid_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -V: Data, -E: Data,
    +shape: Graph.Shape<V,E>,
    +sym: Compile.Symbols(ast),
    +b: Graph.Code<Compile.VocabVertices(ast,attachments)(sym),
      Compile.VocabEdges(ast,attachments)(sym),V,E>,
    fv: Graph.Valid(Compile.VocabVertices(ast,attachments)(sym),
      Compile.VocabEdges(ast,attachments)(sym),V,E,
      Compile.vocab_arity(ast,attachments)(sym),shape,b)) ->
    Formula.Valid(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),V,E,shape,
      promote_at(ast,root_fallback,attachments,V,E,sym,b)):
  match sym:
    case Inl{p}: fv
    case Inr{q}: fv

def promote_valid(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -V: Data, -E: Data,
    +shape: Graph.Shape<V,E>,
    +f: Formula.Code<Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),
      Compile.VocabEdges(ast,attachments),V,E>,
    fv: Formula.Valid(Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),
      Compile.VocabEdges(ast,attachments),Compile.vocab_arity(ast,attachments),V,E,shape,f)) ->
    Formula.Valid(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),V,E,shape,
      promote(ast,root_fallback,attachments,V,E,f)):
  match f:
    case Formula.Formula{sym,b}:
      promote_valid_at(ast,root_fallback,attachments,V,E,shape,sym,b,fv)

# [impl->req~clafer-compile-formulas~1]
def generated_group(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), +p: GroupId(ast,root_fallback)) ->
    Formula.Code<GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>:
  +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
  Formula.Formula{
    Inr{Inr{p}},
    Support.binding_code(Occurrence.At(ast),fam,Support.id_val(Occurrence.At(ast),fam,p))
  }

def CompleteFormulaId(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) -> Data:
  Either<&2,&2,Compile.FormulaId(ast,root_fallback),GroupId(ast,root_fallback)>

def complete_owner(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    fid: CompleteFormulaId(ast,root_fallback)) -> Occurrence.At(ast):
  match fid:
    case Inl{q}: Compile.formula_owner(ast,root_fallback,q)
    case Inr{p}: Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p)

def complete_formula_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +fid: CompleteFormulaId(ast,root_fallback)) ->
    Formula.Code<GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>:
  match fid:
    case Inl{q}:
      promote(ast,root_fallback,attachments,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Compile.formula_at(ast,root_fallback,hnodup,attachments,q))
    case Inr{p}:
      generated_group(ast,root_fallback,attachments,p)

# B.4 declarations with owners; deliberately makes no Figure 23 TotalArgs claim.
def complete_bank(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments)>:
  BankCode.Code{
    Fn.Code{fid => complete_owner(ast,root_fallback,fid)},
    fid => complete_formula_at(ast,root_fallback,hnodup,attachments,fid)
  }

def complete_admit_orig(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +q: Compile.FormulaId(ast,root_fallback),
    orig_at: Bank.At(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Compile.FormulaId(ast,root_fallback),
      Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Compile.vocab_arity(ast,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      Compile.formulas_code(ast,root_fallback,hnodup,attachments),q)) ->
    Bank.At(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      complete_bank(ast,root_fallback,hnodup,attachments),
      Inl{q}):
  match orig_at:
    case (f_orig,(heq,fv)):
      +f_orig: Formula.Code<Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
        Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> = f_orig
      (promote(ast,root_fallback,attachments,Occurrence.At(ast),
         FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f_orig),
       (Equal.cong(
          Formula.Code<Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
            Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
          Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),
            GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
          x => promote(ast,root_fallback,attachments,Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,x),
          f_orig,Compile.formula_at(ast,root_fallback,hnodup,attachments,q),heq),
        promote_valid(ast,root_fallback,attachments,Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
            CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
          f_orig,fv)))

def complete_admitted_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +fid: CompleteFormulaId(ast,root_fallback)) ->
    Bank.At(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      complete_bank(ast,root_fallback,hnodup,attachments),fid):
  match fid:
    case Inl{q}:
      complete_admit_orig(ast,root_fallback,hnodup,attachments,q,
        Compile.formulas_admitted_at(ast,root_fallback,hnodup,attachments,q))
    case Inr{p}:
      +p: GroupId(ast,root_fallback) = p
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
      (generated_group(ast,root_fallback,attachments,p),
       ({==},Support.binding_valid(Occurrence.At(ast),fam,Support.id_val(Occurrence.At(ast),fam,p))))

def complete_admitted(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    Bank.Admission(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      complete_bank(ast,root_fallback,hnodup,attachments)):
  fid => complete_admitted_at(ast,root_fallback,hnodup,attachments,fid)

type Augmented<-ast: Traversal.AST, -root_fallback: Occurrence.At(ast)> is Type:
  Augmented{
    +attachments: CompileInput.Attachments(ast),
    structural: Bundle.Model<Occurrence.At(ast),Occurrence.At(ast),
      Compile.FormulaId(ast,root_fallback),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),
      Compile.VocabEdges(ast,attachments),Compile.vocab_arity(ast,attachments)>,
    +additional: BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      GroupId(ast,root_fallback),
      GroupId(ast,root_fallback),
      Support.id_vertices(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)),
      Support.id_edges(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback))>,
    +complete: BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments)>
  }

def compile_augmented_from_structure(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    cs: CompileLabels.CertifiedStructure<ast,root_fallback>) ->
    Augmented<ast,root_fallback>:
  match cs:
    case CompileLabels.CertifiedStructure{hnodup,hprim,hroot,huser,attachments,family_valid,cojoining,naming_valid,cr}:
      +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool} = hnodup
      +attachments: CompileInput.Attachments(ast) = attachments
      Augmented{
        attachments,
        Bundle.Model{
          Compile.compile_code(ast,root_fallback,hnodup,attachments),
          Compile.role_endpoints(ast,root_fallback),
          Compile.formulas_admitted(ast,root_fallback,hnodup,attachments),
          Bundle.ValidParts{
            family_valid,
            cojoining,
            naming_valid,
            Compile.formulas_well_formed(ast,root_fallback,hnodup,attachments)
          }
        },
        group_bank(ast,root_fallback),
        complete_bank(ast,root_fallback,hnodup,attachments)
      }

# [impl->req~clafer-compile-groups~1]
def compile_augmented(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    input: CompileInput.Input<ast>) -> Augmented<ast,root_fallback>:
  compile_augmented_from_structure(ast,root_fallback,CompileLabels.certify_structure(ast,root_fallback,input))

def CompiledMCS(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) -> Type:
  &att: CompileInput.Attachments(ast) ->
    Bundle.Model<Occurrence.At(ast),Occurrence.At(ast),
      Compile.FormulaId(ast,root_fallback),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Compile.Symbols(ast),Compile.VocabVertices(ast,att),
      Compile.VocabEdges(ast,att),Compile.vocab_arity(ast,att)>

def forget_augmented(-ast: Traversal.AST, -root_fallback: Occurrence.At(ast),
    aug: Augmented<ast,root_fallback>) ->
    CompiledMCS(ast,root_fallback):
  match aug:
    case Augmented{att,structural,additional,complete}:
      (att,structural)

# Declaration completeness of complete_bank.
def CompleteDecomposition(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +sym: GroupSymbols(ast,root_fallback),
    +b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(sym),
      GroupVocabEdges(ast,root_fallback,attachments)(sym),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>) -> Type:
  Either<&1,&1,
    &q: Compile.FormulaId(ast,root_fallback) ->
      Formula.Same(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        promote(ast,root_fallback,attachments,Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Compile.formula_at(ast,root_fallback,hnodup,attachments,q)),
        Formula.Formula{sym,b}),
    &p: GroupId(ast,root_fallback) ->
      Formula.Same(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        generated_group(ast,root_fallback,attachments,p),
        Formula.Formula{sym,b})>

def complete_declarations_to(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +sym: GroupSymbols(ast,root_fallback),
    +b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(sym),
      GroupVocabEdges(ast,root_fallback,attachments)(sym),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    mem: BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      complete_bank(ast,root_fallback,hnodup,attachments),sym,b)) ->
    CompleteDecomposition(ast,root_fallback,hnodup,attachments,sym,b):
  match mem:
    case (Inl{q},(f,(heq,same))):
      +q: Compile.FormulaId(ast,root_fallback) = q
      +f: Formula.Code<GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> = f
      +expected: Formula.Code<GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> =
        complete_formula_at(ast,root_fallback,hnodup,attachments,Inl{q})
      Inl{(q,FormulaEquality.trans(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        expected,f,Formula.Formula{sym,b},
        Translate.equal_formula(GroupSymbols(ast,root_fallback),
          GroupVocabVertices(ast,root_fallback,attachments),
          GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          expected,f,Equal.sym(
            Formula.Code<GroupSymbols(ast,root_fallback),
              GroupVocabVertices(ast,root_fallback,attachments),
              GroupVocabEdges(ast,root_fallback,attachments),
              Occurrence.At(ast),
              FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
            f,expected,heq)),
        same))}
    case (Inr{p},(f,(heq,same))):
      +p: GroupId(ast,root_fallback) = p
      +f: Formula.Code<GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> = f
      +expected: Formula.Code<GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>> =
        generated_group(ast,root_fallback,attachments,p)
      Inr{(p,FormulaEquality.trans(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        expected,f,Formula.Formula{sym,b},
        Translate.equal_formula(GroupSymbols(ast,root_fallback),
          GroupVocabVertices(ast,root_fallback,attachments),
          GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          expected,f,Equal.sym(
            Formula.Code<GroupSymbols(ast,root_fallback),
              GroupVocabVertices(ast,root_fallback,attachments),
              GroupVocabEdges(ast,root_fallback,attachments),
              Occurrence.At(ast),
              FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
            f,expected,heq)),
        same))}

def complete_declarations_of(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +sym: GroupSymbols(ast,root_fallback),
    +b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(sym),
      GroupVocabEdges(ast,root_fallback,attachments)(sym),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    dec: CompleteDecomposition(ast,root_fallback,hnodup,attachments,sym,b)) ->
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      complete_bank(ast,root_fallback,hnodup,attachments),sym,b):
  match dec:
    case Inl{(q,same)}:
      +q: Compile.FormulaId(ast,root_fallback) = q
      (Inl{q},(complete_formula_at(ast,root_fallback,hnodup,attachments,Inl{q}),({==},same)))
    case Inr{(p,same)}:
      +p: GroupId(ast,root_fallback) = p
      (Inr{p},(generated_group(ast,root_fallback,attachments,p),({==},same)))

def GroupDeclared(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +p: GroupId(ast,root_fallback)) -> Type:
  Diagram.Declared(GroupSymbols(ast,root_fallback),
    GroupVocabVertices(ast,root_fallback,attachments),
    GroupVocabEdges(ast,root_fallback,attachments),
    group_vocab_arity(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      complete_bank(ast,root_fallback,hnodup,attachments)),
    Inr{Inr{p}},
    Support.binding_code(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p)))

# [proof->req~clafer-compile-groups~1]
def group_declared(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +p: GroupId(ast,root_fallback)) ->
    GroupDeclared(ast,root_fallback,hnodup,attachments,p):
  +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
  (Support.binding_valid(Occurrence.At(ast),fam,Support.id_val(Occurrence.At(ast),fam,p)),
   BankCode.contains(Occurrence.At(ast),Occurrence.At(ast),
     FamOcc.MapId<Occurrence.At(ast),fam>,
     CompleteFormulaId(ast,root_fallback),
     GroupSymbols(ast,root_fallback),
     GroupVocabVertices(ast,root_fallback,attachments),
     GroupVocabEdges(ast,root_fallback,attachments),
     complete_bank(ast,root_fallback,hnodup,attachments),
     Inr{p},generated_group(ast,root_fallback,attachments,p),{==}))

def group_owner_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +p: GroupId(ast,root_fallback)) ->
    {complete_owner(ast,root_fallback,Inr{p}) ==
     Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p) :
     Occurrence.At(ast)}:
  {==}

def group_context_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +p: GroupId(ast,root_fallback)) ->
    {Support.bound_vertex(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),
       Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
       Support.context(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),
         Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p))) ==
     Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p) :
     Occurrence.At(ast)}:
  {==}

def embed_group_builtin(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>) ->
    Formula.Code<GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>:
  match f:
    case Formula.Formula{p,b}:
      Formula.Formula{
        Inl{p},
        Embed.binding(GroupSymbols(ast,root_fallback),
          GroupVocabVertices(ast,root_fallback,attachments),
          GroupVocabEdges(ast,root_fallback,attachments),
          Extension.include(GroupExtraSymbol(ast,root_fallback)),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          group_vocabulary_code(ast,root_fallback,attachments),p,b)
      }

def promote_embed(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>) ->
    {promote(ast,root_fallback,attachments,Occurrence.At(ast),
       FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
       Compile.embed_builtin_formula(ast,root_fallback,attachments,f)) ==
     embed_group_builtin(ast,root_fallback,attachments,f) :
     Formula.Code<GroupSymbols(ast,root_fallback),
       GroupVocabVertices(ast,root_fallback,attachments),
       GroupVocabEdges(ast,root_fallback,attachments),
       Occurrence.At(ast),
       FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>}:
  match f:
    case Formula.Formula{p,b}: {==}

# ============================================================================
# Section 3: Injective Compile Referent Gluing, Complete Defaults & FormalCD
# ============================================================================

def group_owners(+ast: Traversal.AST) -> Fn.Code<Occurrence.At(ast),Occurrence.At(ast)>:
  Fn.identity(Occurrence.At(ast))

def group_annotations(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Fn.Code<Occurrence.At(ast),Metadata.Annotation<Registry.Id>>:
  Annotations.code(Occurrence.At(ast),Occurrence.At(ast),
    CompileFamily.family_code(ast,root_fallback),group_owners(ast))

def group_classes_image(+ast: Traversal.AST) ->
    Image.Code<Occurrence.At(ast),Context.DeclId,Occurrence.At(ast)>:
  Image.Code{
    Fn.identity(Occurrence.At(ast)),
    Fn.Code{c => Lookup.source_id(ast,c)},
    Fn.identity(Occurrence.At(ast))
  }

def group_maps_image(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Image.Code<
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>:
  Image.Code{Fn.identity(GroupMapId(ast,root_fallback)),Fn.identity(GroupMapId(ast,root_fallback)),Fn.identity(GroupMapId(ast,root_fallback))}

def group_image_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Gluing.Code<Occurrence.At(ast),Occurrence.At(ast),
      Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback)>:
  Gluing.Code{group_classes_image(ast),group_maps_image(ast,root_fallback)}

def group_classes_valid(+ast: Traversal.AST,
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}) ->
    Image.Valid<Occurrence.At(ast),Context.DeclId,Occurrence.At(ast),
      Fn.Code{c => Lookup.source_id(ast,c)},group_classes_image(ast)>:
  Image.Valid{
    x => y => Image.Images{x,y,{==},{==}},
    x => (Lookup.source_id(ast,x),{==}),
    x => (x,{==}),
    x => y => Image.Factors{{==},{==}},
    x => y => same => Lookup.source_id_injective_cert(ast,hnodup,x,y,same),
    x => {==}
  }

def group_maps_valid(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Image.Valid<
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Fn.identity(FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>),
      group_maps_image(ast,root_fallback)>:
  Image.Valid{
    x => y => Image.Images{x,y,{==},{==}},
    x => (x,{==}),
    x => (x,{==}),
    x => y => Image.Factors{{==},{==}},
    x => y => same => same,
    x => {==}
  }

def pair_images_build(-A: Data, -B: Data, -ff: A -> B, -x: A, -y: A,
    rx: &bx: B -> {bx == ff(x) : B}, ry: &by: B -> {by == ff(y) : B}) ->
    Image.Images<A,B,Fn.Code{ff},x,y>:
  match rx:
    case (bx,hbx):
      match ry:
        case (by,hby):
          +bx: B = bx
          +by: B = by
          Image.Images{bx,by,Equal.sym(B,bx,ff(x),hbx),Equal.sym(B,by,ff(y),hby)}

def pair_realizes_of_realizes(-A: Data, -B: Data, +f: Fn.Code<A,B>,
    r1: Fn.Realizes(A,B,f), r2: Fn.Realizes(A,B,f)) -> Image.PairRealizes(A,B,f):
  match f:
    case Fn.Code{ff}:
      x => y =>
        pair_images_build(A,B,ff,x,y,r1(x),r2(y))

def roles_shape_src(-V: Data, -E: Data, g: Graph.Shape<V,E>) -> Fn.Code<E,V>:
  match g:
    case Graph.Shape{s,t}: s

def roles_shape_tgt(-V: Data, -E: Data, g: Graph.Shape<V,E>) -> Fn.Code<E,V>:
  match g:
    case Graph.Shape{s,t}: t

def role_pair_endpoints_shape(-V: Data, -E: Data, +g: Graph.Shape<V,E>,
    rs1: Fn.Realizes(E,V, roles_shape_src(V,E,g)),
    rt1: Fn.Realizes(E,V, roles_shape_tgt(V,E,g)),
    rs2: Fn.Realizes(E,V, roles_shape_src(V,E,g)),
    rt2: Fn.Realizes(E,V, roles_shape_tgt(V,E,g))) ->
    Referent.Endpoints(V,E,g):
  match g:
    case Graph.Shape{s,t}:
      (pair_realizes_of_realizes(E,V,s,rs1,rs2),
       pair_realizes_of_realizes(E,V,t,rt1,rt2))

def role_pair_endpoints_split(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    ep1: Roles.Endpoints(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
    ep2: Roles.Endpoints(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback))) ->
    Referent.Endpoints(Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback))):
  match ep1:
    case (rs1,rt1):
      match ep2:
        case (rs2,rt2):
          +g: Graph.Shape<Occurrence.At(ast),GroupMapId(ast,root_fallback)> = Roles.graph(Occurrence.At(ast),Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback))
          role_pair_endpoints_shape(Occurrence.At(ast),GroupMapId(ast,root_fallback),g,rs1,rt1,rs2,rt2)

def role_pair_endpoints(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Referent.Endpoints(Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback))):
  role_pair_endpoints_split(ast,root_fallback,
    Compile.role_endpoints(ast,root_fallback),
    Compile.role_endpoints(ast,root_fallback))

def incidence_on_identity_edges(-V: Data, -E: Data, -CR: Data,
    +ep: Fn.Code<E,V>, +fv: Fn.Code<V,CR>) ->
    (@+m: E -> @+n: E -> {m == n : E} -> Image.Same(E,CR,Fn.compose(E,V,CR,ep,fv),m,n)):
  match ep fv:
    case Fn.Code{fep} Fn.Code{ffv}:
      m => n => eq => Equal.cong(E,CR,x => ffv(fep(x)),m,n,eq)

def group_incidence(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Gluing.Incidence(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      CompileLabels.labels_code(ast,root_fallback)):
  +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
  +src_fn: Fn.Code<GroupMapId(ast,root_fallback),Occurrence.At(ast)> = roles_shape_src(Occurrence.At(ast),GroupMapId(ast,root_fallback),Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,root_fallback)))
  +tgt_fn: Fn.Code<GroupMapId(ast,root_fallback),Occurrence.At(ast)> = roles_shape_tgt(Occurrence.At(ast),GroupMapId(ast,root_fallback),Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,root_fallback)))
  (incidence_on_identity_edges(Occurrence.At(ast),GroupMapId(ast,root_fallback),Context.DeclId,src_fn,Fn.Code{c => Lookup.source_id(ast,c)}),
   incidence_on_identity_edges(Occurrence.At(ast),GroupMapId(ast,root_fallback),Context.DeclId,tgt_fn,Fn.Code{c => Lookup.source_id(ast,c)}))

def mode_congr_at(-C: Data, +fam: Family.Code<C>, +m: FamOcc.MapId<C,fam>, +n: FamOcc.MapId<C,fam>,
    h: {m == n : FamOcc.MapId<C,fam>}) ->
    Image.Same(FamOcc.MapId<C,fam>,Metadata.Mode,FamOcc.modes(C,fam),m,n):
  match fam:
    case Family.Code{root,Fn.Code{lookup}}:
      %h : {FamOcc.mode_function(C,root,lookup,m) == FamOcc.mode_function(C,root,lookup,_) : Metadata.Mode}
      {==}

def group_compatible(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}) ->
    MetadataDescent.Compatible<Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Registry.Id,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      CompileLabels.labels_code(ast,root_fallback),
      group_annotations(ast,root_fallback)>:
  +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
  MetadataDescent.Compatible{
    group_incidence(ast,root_fallback),
    GenericMetadata.Compatible{
      v => w => h =>
        Equal.cong(Occurrence.At(ast),String,c => Name.text(Syntax.name(Occurrence.declaration(ast,c))),v,w,
          Lookup.source_id_injective_cert(ast,hnodup,v,w,h)),
      m => n => h =>
        Equal.cong(GroupMapId(ast,root_fallback),String,e => Name.text(CompileLabels.map_name_at(ast,root_fallback,e)),m,n,h),
      v => w => h =>
        Equal.cong(Occurrence.At(ast),Metadata.Annotation<Registry.Id>,
          c => Registry.annotation(Syntax.origin(Occurrence.declaration(ast,c))),v,w,
          Lookup.source_id_injective_cert(ast,hnodup,v,w,h)),
      m => n => h =>
        mode_congr_at(Occurrence.At(ast),fam,m,n,h)
    }
  }

def group_graph_inputs(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}) ->
    Gluing.Inputs(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      CompileLabels.labels_code(ast,root_fallback),
      group_image_code(ast,root_fallback)):
  Referent.Inputs{
    group_classes_valid(ast,hnodup),
    group_classes_valid(ast,hnodup),
    group_classes_valid(ast,hnodup),
    group_maps_valid(ast,root_fallback),
    role_pair_endpoints(ast,root_fallback),
    group_incidence(ast,root_fallback)
  }

def group_target_live(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Graph.ShapeValid(Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        group_image_code(ast,root_fallback))):
  Gluing.graph_valid(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),
    CompileFamily.family_code(ast,root_fallback),
    CompileFamily.roles_code(ast,root_fallback),
    group_image_code(ast,root_fallback),
    Compile.role_endpoints(ast,root_fallback),
    Fn.realize_identity(GroupMapId(ast,root_fallback)),
    Fn.realize_identity(GroupMapId(ast,root_fallback)),
    Fn.realize_identity(Occurrence.At(ast)),
    Fn.realize_identity(Occurrence.At(ast)))

def group_label(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>:
  Gluing.label(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    CompileFamily.family_code(ast,root_fallback),
    group_image_code(ast,root_fallback))

def group_representative_label(+ast: Traversal.AST, +v: Occurrence.At(ast)) ->
    Image.SectionAt(Occurrence.At(ast),Context.DeclId,Occurrence.At(ast),
      group_classes_image(ast),v):
  {==}

def group_unlabel(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>:
  Graph.Code{
    Image.representative(Occurrence.At(ast),Context.DeclId,Occurrence.At(ast),group_classes_image(ast)),
    Image.representative(
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      group_maps_image(ast,root_fallback))
  }

def group_unlabel_valid(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Graph.Valid(Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        group_image_code(ast,root_fallback)),
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      group_unlabel(ast,root_fallback)):
  (v => (v,{==}),
   e => (e,({==},({==},{==}))))

def group_label_unlabel(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Graph.Same(Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Graph.compose(Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        group_label(ast,root_fallback),group_unlabel(ast,root_fallback)),
      Graph.identity(Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>)):
  (v => {==}, e => {==})

# Complete effective defaults retained in complete_bank (Clafer.Compile.complete_defaults).
def is_inclusion_mode(mode: Metadata.Mode) -> Bool:
  match mode:
    case Metadata.Inclusion{}: True{}
    case Metadata.Ordinary{}: False{}
    case Metadata.Bag{}: False{}

def ordinary_map_not_inclusion(+k: Syntax.DeclKind, +role: ShapeRoles.MapRole,
    hm: {ShapeRoles.mode(k,role) == Metadata.Inclusion{} : Metadata.Mode}) -> Empty:
  match k:
    case Syntax.Basic{}:
      match role:
        case ShapeRoles.HeadArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion_mode,Metadata.Ordinary{},Metadata.Inclusion{},hm))
        case ShapeRoles.ParentArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion_mode,Metadata.Ordinary{},Metadata.Inclusion{},hm))
        case ShapeRoles.DereferenceArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion_mode,Metadata.Ordinary{},Metadata.Inclusion{},hm))
        case ShapeRoles.TargetArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion_mode,Metadata.Ordinary{},Metadata.Inclusion{},hm))
    case Syntax.ReferenceSet{}:
      match role:
        case ShapeRoles.HeadArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion_mode,Metadata.Ordinary{},Metadata.Inclusion{},hm))
        case ShapeRoles.ParentArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion_mode,Metadata.Ordinary{},Metadata.Inclusion{},hm))
        case ShapeRoles.DereferenceArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion_mode,Metadata.Ordinary{},Metadata.Inclusion{},hm))
        case ShapeRoles.TargetArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion_mode,Metadata.Ordinary{},Metadata.Inclusion{},hm))
    case Syntax.ReferenceBag{}:
      match role:
        case ShapeRoles.HeadArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion_mode,Metadata.Ordinary{},Metadata.Inclusion{},hm))
        case ShapeRoles.ParentArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion_mode,Metadata.Ordinary{},Metadata.Inclusion{},hm))
        case ShapeRoles.DereferenceArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion_mode,Metadata.Ordinary{},Metadata.Inclusion{},hm))
        case ShapeRoles.TargetArrow{}: Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion_mode,Metadata.Bag{},Metadata.Inclusion{},hm))

def complete_default_inclusion_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +edge: FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    hm: Metadata.ModeAt(Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Registry.Id,
      MetadataDescent.code(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Registry.Id,CompileFamily.family_code(ast,root_fallback),
        CompileLabels.labels_code(ast,root_fallback),group_annotations(ast,root_fallback)),
      edge,Metadata.Inclusion{})) ->
    Diagram.Declared(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompleteFormulaId(ast,root_fallback),
        GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        complete_bank(ast,root_fallback,hnodup,attachments)),
      Inl{Builtin.Inclusion{}},
      SchemaArrow.inclusion(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Extension.include(GroupExtraSymbol(ast,root_fallback)),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        group_vocabulary_code(ast,root_fallback,attachments),
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
        edge)):
  match edge:
    case FamOcc.Inclusion{c,slot}:
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
      +c: Occurrence.At(ast) = c
      +slot: FamOcc.SelectedBox<Occurrence.At(ast), u => CompileFamily.row_at(ast,u), c> = slot
      +lid: LocalId.LocalId<Occurrence.At(ast),fam> = LocalId.Inclusion{c,slot}
      (SchemaArrow.inclusion_valid(GroupSymbols(ast,root_fallback),
         GroupVocabVertices(ast,root_fallback,attachments),
         GroupVocabEdges(ast,root_fallback,attachments),
         group_vocab_arity(ast,root_fallback,attachments),
         Extension.include(GroupExtraSymbol(ast,root_fallback)),
         Occurrence.At(ast),GroupMapId(ast,root_fallback),group_vocabulary_code(ast,root_fallback,attachments),
         Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,root_fallback)),
         FamOcc.Inclusion{c,slot},
         Extension.at(GroupExtraSymbol(ast,root_fallback),
           group_extra_vertices(ast,root_fallback,attachments),
           group_extra_edges(ast,root_fallback,attachments),
           group_extra_code(ast,root_fallback,attachments),
           Builtin.Inclusion{}),
         Compile.role_endpoints(ast,root_fallback)),
       (Inl{Inl{lid}},
        (complete_formula_at(ast,root_fallback,hnodup,attachments,Inl{Inl{lid}}),
         ({==},
          ({==},
           Graph.identity_left(Arity.Unary,Unit,Occurrence.At(ast),GroupMapId(ast,root_fallback),
             SchemaArrow.inclusion(GroupSymbols(ast,root_fallback),
               GroupVocabVertices(ast,root_fallback,attachments),
               GroupVocabEdges(ast,root_fallback,attachments),
               Extension.include(GroupExtraSymbol(ast,root_fallback)),
               Occurrence.At(ast),GroupMapId(ast,root_fallback),group_vocabulary_code(ast,root_fallback,attachments),
               Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,root_fallback)),
               FamOcc.Inclusion{c,slot})))))))
    case FamOcc.Ordinary{c,Family.MapBox{slot}}:
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
      +c: Occurrence.At(ast) = c
      +row: Family.Row<Occurrence.At(ast)> = CompileFamily.row_at(ast,c)
      +k: Syntax.DeclKind = FamilyRef.kind(Occurrence.At(ast),Family.reference(Occurrence.At(ast),row))
      +role: ShapeRoles.MapRole =
        ShapeRoles.map_role(
          Slots.Enabled(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),row))),
          Slots.Enabled(ShapeRoles.reference(k)),
          slot)
      Index.absurd(
        Diagram.Declared(GroupSymbols(ast,root_fallback),
          GroupVocabVertices(ast,root_fallback,attachments),
          GroupVocabEdges(ast,root_fallback,attachments),
          group_vocab_arity(ast,root_fallback,attachments),
          Occurrence.At(ast),GroupMapId(ast,root_fallback),Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,root_fallback)),
          BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),GroupMapId(ast,root_fallback),CompleteFormulaId(ast,root_fallback),
            GroupSymbols(ast,root_fallback),
            GroupVocabVertices(ast,root_fallback,attachments),
            GroupVocabEdges(ast,root_fallback,attachments),
            complete_bank(ast,root_fallback,hnodup,attachments)),
          Inl{Builtin.Inclusion{}},
          SchemaArrow.inclusion(GroupSymbols(ast,root_fallback),
            GroupVocabVertices(ast,root_fallback,attachments),
            GroupVocabEdges(ast,root_fallback,attachments),
            Extension.include(GroupExtraSymbol(ast,root_fallback)),
            Occurrence.At(ast),GroupMapId(ast,root_fallback),group_vocabulary_code(ast,root_fallback,attachments),
            Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,root_fallback)),
            FamOcc.Ordinary{c,Family.MapBox{slot}})),
        ordinary_map_not_inclusion(k,role,hm))

def complete_default_ordinary_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +edge: FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    hm: Metadata.ModeAt(Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Registry.Id,
      MetadataDescent.code(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Registry.Id,CompileFamily.family_code(ast,root_fallback),
        CompileLabels.labels_code(ast,root_fallback),group_annotations(ast,root_fallback)),
      edge,Metadata.Ordinary{})) ->
    Diagram.Declared(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompleteFormulaId(ast,root_fallback),
        GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        complete_bank(ast,root_fallback,hnodup,attachments)),
      Inl{Builtin.SetValued{}},
      SchemaArrow.set_valued(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Extension.include(GroupExtraSymbol(ast,root_fallback)),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        group_vocabulary_code(ast,root_fallback,attachments),
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
          CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
        edge)):
  match edge:
    case FamOcc.Inclusion{c,slot}:
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
      Index.absurd(
        Diagram.Declared(GroupSymbols(ast,root_fallback),
          GroupVocabVertices(ast,root_fallback,attachments),
          GroupVocabEdges(ast,root_fallback,attachments),
          group_vocab_arity(ast,root_fallback,attachments),
          Occurrence.At(ast),GroupMapId(ast,root_fallback),Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,root_fallback)),
          BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),GroupMapId(ast,root_fallback),CompleteFormulaId(ast,root_fallback),
            GroupSymbols(ast,root_fallback),
            GroupVocabVertices(ast,root_fallback,attachments),
            GroupVocabEdges(ast,root_fallback,attachments),
            complete_bank(ast,root_fallback,hnodup,attachments)),
          Inl{Builtin.SetValued{}},
          SchemaArrow.set_valued(GroupSymbols(ast,root_fallback),
            GroupVocabVertices(ast,root_fallback,attachments),
            GroupVocabEdges(ast,root_fallback,attachments),
            Extension.include(GroupExtraSymbol(ast,root_fallback)),
            Occurrence.At(ast),GroupMapId(ast,root_fallback),group_vocabulary_code(ast,root_fallback,attachments),
            Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,root_fallback)),
            FamOcc.Inclusion{c,slot})),
        Logic.false_true(Equal.cong(Metadata.Mode,Bool,LocalId.is_ordinary,Metadata.Inclusion{},Metadata.Ordinary{},hm)))
    case FamOcc.Ordinary{c,map}:
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
      +c: Occurrence.At(ast) = c
      +map: Family.Maps(Occurrence.At(ast),fam,c) = map
      +ord: {LocalId.is_ordinary(FamOcc.mode_function(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),u => CompileFamily.row_at(ast,u),FamOcc.Ordinary{c,map})) == True{} : Bool} =
        Equal.cong(Metadata.Mode,Bool,LocalId.is_ordinary,
          FamOcc.mode_function(Occurrence.At(ast),CompileFamily.root_at(ast,root_fallback),u => CompileFamily.row_at(ast,u),FamOcc.Ordinary{c,map}),
          Metadata.Ordinary{},hm)
      +lid: LocalId.LocalId<Occurrence.At(ast),fam> = LocalId.SetValued{c,map,ord}
      (SchemaArrow.set_valued_valid(GroupSymbols(ast,root_fallback),
         GroupVocabVertices(ast,root_fallback,attachments),
         GroupVocabEdges(ast,root_fallback,attachments),
         group_vocab_arity(ast,root_fallback,attachments),
         Extension.include(GroupExtraSymbol(ast,root_fallback)),
         Occurrence.At(ast),GroupMapId(ast,root_fallback),group_vocabulary_code(ast,root_fallback,attachments),
         Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,root_fallback)),
         FamOcc.Ordinary{c,map},
         Extension.at(GroupExtraSymbol(ast,root_fallback),
           group_extra_vertices(ast,root_fallback,attachments),
           group_extra_edges(ast,root_fallback,attachments),
           group_extra_code(ast,root_fallback,attachments),
           Builtin.SetValued{}),
         Compile.role_endpoints(ast,root_fallback)),
       (Inl{Inl{lid}},
        (complete_formula_at(ast,root_fallback,hnodup,attachments,Inl{Inl{lid}}),
         ({==},
          ({==},
           Graph.identity_left(Arity.Unary,Unit,Occurrence.At(ast),GroupMapId(ast,root_fallback),
             SchemaArrow.set_valued(GroupSymbols(ast,root_fallback),
               GroupVocabVertices(ast,root_fallback,attachments),
               GroupVocabEdges(ast,root_fallback,attachments),
               Extension.include(GroupExtraSymbol(ast,root_fallback)),
               Occurrence.At(ast),GroupMapId(ast,root_fallback),group_vocabulary_code(ast,root_fallback,attachments),
               Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,root_fallback)),
               FamOcc.Ordinary{c,map})))))))

# [proof->req~clafer-gluing-formalcd~1]
def complete_defaults(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    DefaultsDescent.Source(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Extension.include(GroupExtraSymbol(ast,root_fallback)),
      Registry.Id,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      CompileLabels.labels_code(ast,root_fallback),
      group_annotations(ast,root_fallback),
      group_image_code(ast,root_fallback),
      complete_bank(ast,root_fallback,hnodup,attachments),
      group_vocabulary_code(ast,root_fallback,attachments)):
  RawCD.Defaults{
    e => hm => complete_default_inclusion_at(ast,root_fallback,hnodup,attachments,e,hm),
    e => hm => complete_default_ordinary_at(ast,root_fallback,hnodup,attachments,e,hm)
  }

def group_naming_descent_inputs(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}) ->
    NamingDescent.Inputs(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileLabels.labels_code(ast,root_fallback),
      group_image_code(ast,root_fallback)):
  GenericNaming.Inputs{
    group_classes_valid(ast,hnodup),
    group_classes_valid(ast,hnodup),
    group_classes_valid(ast,hnodup),
    group_classes_valid(ast,hnodup),
    group_classes_valid(ast,hnodup),
    group_maps_valid(ast,root_fallback)
  }

def group_default_descent_inputs(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    DefaultsDescent.Inputs(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Extension.include(GroupExtraSymbol(ast,root_fallback)),
      Registry.Id,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      CompileLabels.labels_code(ast,root_fallback),
      group_annotations(ast,root_fallback),
      group_image_code(ast,root_fallback),
      complete_bank(ast,root_fallback,hnodup,attachments),
      group_vocabulary_code(ast,root_fallback,attachments)):
  GenericDefaults.Inputs{
    group_maps_valid(ast,root_fallback),
    group_maps_valid(ast,root_fallback),
    Extension.at(GroupExtraSymbol(ast,root_fallback),
      group_extra_vertices(ast,root_fallback,attachments),
      group_extra_edges(ast,root_fallback,attachments),
      group_extra_code(ast,root_fallback,attachments),
      Builtin.Inclusion{}),
    Extension.at(GroupExtraSymbol(ast,root_fallback),
      group_extra_vertices(ast,root_fallback,attachments),
      group_extra_edges(ast,root_fallback,attachments),
      group_extra_code(ast,root_fallback,attachments),
      Builtin.Inclusion{}),
    Extension.at(GroupExtraSymbol(ast,root_fallback),
      group_extra_vertices(ast,root_fallback,attachments),
      group_extra_edges(ast,root_fallback,attachments),
      group_extra_code(ast,root_fallback,attachments),
      Builtin.SetValued{}),
    Extension.at(GroupExtraSymbol(ast,root_fallback),
      group_extra_vertices(ast,root_fallback,attachments),
      group_extra_edges(ast,root_fallback,attachments),
      group_extra_code(ast,root_fallback,attachments),
      Builtin.SetValued{}),
    group_target_live(ast,root_fallback),
    group_target_live(ast,root_fallback),
    Gluing.label_valid(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      CompileLabels.labels_code(ast,root_fallback),
      group_image_code(ast,root_fallback),
      group_graph_inputs(ast,root_fallback,hnodup)),
    Gluing.label_valid(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      CompileLabels.labels_code(ast,root_fallback),
      group_image_code(ast,root_fallback),
      group_graph_inputs(ast,root_fallback,hnodup))
  }

# Reusable boolean certificate for SyntheticRoot uniqueness from a single
# FamWF.WellFormed witness, so glued_groups consumes one CompileInput.Input<ast>.
def root_origin_id_entry_ok(+root_id: Context.DeclId, +entry: Traversal.Located, orig: Syntax.Origin) -> Bool:
  match orig:
    case Syntax.SyntheticRoot{}: Facts.matches(Some{Lookup.entry_id(entry)},root_id)
    case Syntax.Primitive{d}: True{}
    case Syntax.User{}: True{}

def root_origin_id_ok(+root_id: Context.DeclId, +entry: Traversal.Located) -> Bool:
  root_origin_id_entry_ok(root_id,entry,Syntax.origin(Traversal.declaration(entry)))

def root_origin_ids_ok(+root_id: Context.DeclId, +xs: List<&2,Traversal.Located>) -> Bool:
  match xs:
    case []: True{}
    case x <> rest: Bool.and(root_origin_id_ok(root_id,x),root_origin_ids_ok(root_id,rest))

def root_origin_find_step(+root_id: Context.DeclId, +x: Traversal.Located, +rest: List<&2,Traversal.Located>,
    +b: Bool, hb: {root_origin_id_ok(root_id,x) == b : Bool},
    rec: Either<{root_origin_ids_ok(root_id,rest) == True{} : Bool},
      (&j: Lists.At(Traversal.Located,rest) -> {root_origin_id_ok(root_id,Lists.get(Traversal.Located,rest,j)) == False{} : Bool})>) ->
    Either<{root_origin_ids_ok(root_id,x <> rest) == True{} : Bool},
      (&i: Lists.At(Traversal.Located,x <> rest) -> {root_origin_id_ok(root_id,Lists.get(Traversal.Located,x <> rest,i)) == False{} : Bool})>:
  match b:
    case False{}: Inr{(Index.ZeroIndex{},hb)}
    case True{}:
      match rec:
        case Inl{hok}: Inl{Lookup.and_join(root_origin_id_ok(root_id,x),root_origin_ids_ok(root_id,rest),hb,hok)}
        case Inr{(j,hj)}: Inr{(Index.NextIndex{j},hj)}

def decide_root_origin_ids(+root_id: Context.DeclId, +xs: List<&2,Traversal.Located>) ->
    Either<{root_origin_ids_ok(root_id,xs) == True{} : Bool},
      (&i: Lists.At(Traversal.Located,xs) -> {root_origin_id_ok(root_id,Lists.get(Traversal.Located,xs,i)) == False{} : Bool})>:
  match xs:
    case []: Inl{{==}}
    case x <> rest:
      root_origin_find_step(root_id,x,rest,root_origin_id_ok(root_id,x),{==},decide_root_origin_ids(root_id,rest))

def refute_root_origin_id(+root_id: Context.DeclId, +entry: Traversal.Located, +orig: Syntax.Origin,
    +horig: {Syntax.origin(Traversal.declaration(entry)) == orig : Syntax.Origin},
    hbad: {root_origin_id_ok(root_id,entry) == False{} : Bool},
    at_root: {Syntax.origin(Traversal.declaration(entry)) == Syntax.SyntheticRoot{} : Syntax.Origin} ->
      {Lookup.entry_id(entry) == root_id : Context.DeclId}) -> Empty:
  match orig:
    case Syntax.SyntheticRoot{}:
      +hid: {Lookup.entry_id(entry) == root_id : Context.DeclId} = at_root(horig)
      +hmatch: {Facts.matches(Some{Lookup.entry_id(entry)},root_id) == True{} : Bool} =
        Facts.matches_complete(Some{Lookup.entry_id(entry)},root_id,
          Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,z => Some{z},Lookup.entry_id(entry),root_id,hid))
      +hok: {root_origin_id_ok(root_id,entry) == True{} : Bool} =
        Equal.trans(Bool,root_origin_id_ok(root_id,entry),
          Facts.matches(Some{Lookup.entry_id(entry)},root_id),True{},
          Equal.cong(Syntax.Origin,Bool,o => root_origin_id_entry_ok(root_id,entry,o),
            Syntax.origin(Traversal.declaration(entry)),Syntax.SyntheticRoot{},horig),
          hmatch)
      Logic.false_true(Equal.trans(Bool,False{},root_origin_id_ok(root_id,entry),True{},
        Equal.sym(Bool,root_origin_id_ok(root_id,entry),False{},hbad),hok))
    case Syntax.Primitive{d}:
      Logic.false_true(Equal.trans(Bool,False{},root_origin_id_ok(root_id,entry),True{},
        Equal.sym(Bool,root_origin_id_ok(root_id,entry),False{},hbad),
        Equal.cong(Syntax.Origin,Bool,o => root_origin_id_entry_ok(root_id,entry,o),
          Syntax.origin(Traversal.declaration(entry)),Syntax.Primitive{d},horig)))
    case Syntax.User{}:
      Logic.false_true(Equal.trans(Bool,False{},root_origin_id_ok(root_id,entry),True{},
        Equal.sym(Bool,root_origin_id_ok(root_id,entry),False{},hbad),
        Equal.cong(Syntax.Origin,Bool,o => root_origin_id_entry_ok(root_id,entry,o),
          Syntax.origin(Traversal.declaration(entry)),Syntax.User{},horig)))

def root_rule_forward(-C: Data, -fam: Family.Code<C>, -c: C,
    rule: (Family.OriginAt(C,fam,c,Syntax.SyntheticRoot{}) -> {c == Family.root(C,fam) : C}) &
      ({c == Family.root(C,fam) : C} -> Family.OriginAt(C,fam,c,Syntax.SyntheticRoot{})),
    horig: Family.OriginAt(C,fam,c,Syntax.SyntheticRoot{})) -> {c == Family.root(C,fam) : C}:
  match rule:
    case (fwd,bwd): fwd(horig)

def certify_root_origin_ids_use(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    res: Either<{root_origin_ids_ok(Lookup.source_id(ast,CompileFamily.root_at(ast,root_fallback)),Traversal.ast_entries(ast)) == True{} : Bool},
      (&i: Occurrence.At(ast) -> {root_origin_id_ok(Lookup.source_id(ast,CompileFamily.root_at(ast,root_fallback)),Occurrence.entry(ast,i)) == False{} : Bool})>,
    root_rule: @+c: Occurrence.At(ast) ->
      ((Family.OriginAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Syntax.SyntheticRoot{}) ->
          {c == CompileFamily.root_at(ast,root_fallback) : Occurrence.At(ast)}) &
        ({c == CompileFamily.root_at(ast,root_fallback) : Occurrence.At(ast)} ->
          Family.OriginAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Syntax.SyntheticRoot{})))) ->
    {root_origin_ids_ok(Lookup.source_id(ast,CompileFamily.root_at(ast,root_fallback)),Traversal.ast_entries(ast)) == True{} : Bool}:
  match res:
    case Inl{ok}: ok
    case Inr{(bad_i,hbad)}:
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      +rid: Context.DeclId = Lookup.source_id(ast,r0)
      +bad_i: Occurrence.At(ast) = bad_i
      +entry: Traversal.Located = Occurrence.entry(ast,bad_i)
      Index.absurd(
        {root_origin_ids_ok(rid,Traversal.ast_entries(ast)) == True{} : Bool},
        refute_root_origin_id(rid,entry,Syntax.origin(Traversal.declaration(entry)),{==},hbad,
          horig => Equal.cong(Occurrence.At(ast),Context.DeclId,k => Lookup.source_id(ast,k),
            bad_i,r0,root_rule_forward(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),bad_i,root_rule(bad_i),horig))))

def root_origin_id_at(+root_id: Context.DeclId, +xs: List<&2,Traversal.Located>,
    +hok: {root_origin_ids_ok(root_id,xs) == True{} : Bool}, +i: Lists.At(Traversal.Located,xs)) ->
    {root_origin_id_ok(root_id,Lists.get(Traversal.Located,xs,i)) == True{} : Bool}:
  match xs:
    case []: Index.absurd({root_origin_id_ok(root_id,Lists.get(Traversal.Located,[],i)) == True{} : Bool},i)
    case x <> rest:
      match i:
        case Index.ZeroIndex{}: Lookup.and_left(root_origin_id_ok(root_id,x),root_origin_ids_ok(root_id,rest),hok)
        case Index.NextIndex{j}: root_origin_id_at(root_id,rest,Lookup.and_right(root_origin_id_ok(root_id,x),root_origin_ids_ok(root_id,rest),hok),j)

def opt_decl_id_get(+fallback: Context.DeclId, m: Maybe<&2,Context.DeclId>) -> Context.DeclId:
  match m:
    case None{}: fallback
    case Some{x}: x

def some_decl_id_inj(+a: Context.DeclId, +b: Context.DeclId, h: {Some{a} == Some{b} : Maybe<&2,Context.DeclId>}) ->
    {a == b : Context.DeclId}:
  Equal.cong(Maybe<&2,Context.DeclId>,Context.DeclId,
    m => opt_decl_id_get(a,m),Some{a},Some{b},h)

def root_eq_from_cert(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +hok: {root_origin_ids_ok(Lookup.source_id(ast,CompileFamily.root_at(ast,root_fallback)),Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast),
    horig: Family.OriginAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Syntax.SyntheticRoot{})) ->
    {c == CompileFamily.root_at(ast,root_fallback) : Occurrence.At(ast)}:
  +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
  +rid: Context.DeclId = Lookup.source_id(ast,r0)
  +entry: Traversal.Located = Occurrence.entry(ast,c)
  +h_entry: {root_origin_id_ok(rid,entry) == True{} : Bool} =
    root_origin_id_at(rid,Traversal.ast_entries(ast),hok,c)
  +h_match: {Facts.matches(Some{Lookup.entry_id(entry)},rid) == True{} : Bool} =
    Equal.trans(Bool,Facts.matches(Some{Lookup.entry_id(entry)},rid),root_origin_id_ok(rid,entry),True{},
      Equal.cong(Syntax.Origin,Bool,o => root_origin_id_entry_ok(rid,entry,o),
        Syntax.SyntheticRoot{},Syntax.origin(Traversal.declaration(entry)),
        Equal.sym(Syntax.Origin,Syntax.origin(Traversal.declaration(entry)),Syntax.SyntheticRoot{},horig)),
      h_entry)
  +hid: {Lookup.source_id(ast,c) == rid : Context.DeclId} =
    some_decl_id_inj(Lookup.entry_id(entry),rid,Facts.matches_sound(Some{Lookup.entry_id(entry)},rid,h_match))
  Lookup.source_id_injective_cert(ast,hnodup,c,r0,hid)

def group_unique_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +hok: {root_origin_ids_ok(Lookup.source_id(ast,CompileFamily.root_at(ast,root_fallback)),Traversal.ast_entries(ast)) == True{} : Bool},
    primitive_unique: @+c: Occurrence.At(ast) -> @+d: Occurrence.At(ast) -> @+dom: Syntax.PrimitiveDomain ->
      Family.OriginAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Syntax.Primitive{dom}) ->
      Family.OriginAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),d,Syntax.Primitive{dom}) ->
      {c == d : Occurrence.At(ast)},
    +c: Occurrence.At(ast), +d: Occurrence.At(ast), +i: Registry.Id,
    a: Family.OriginAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),c,Registry.origin(Metadata.Predefined{i})),
    b: Family.OriginAt(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),d,Registry.origin(Metadata.Predefined{i}))) ->
    {c == d : Occurrence.At(ast)}:
  match i:
    case Registry.Sing{}:
      +r0: Occurrence.At(ast) = CompileFamily.root_at(ast,root_fallback)
      Equal.trans(Occurrence.At(ast),c,r0,d,
        root_eq_from_cert(ast,root_fallback,hnodup,hok,c,a),
        Equal.sym(Occurrence.At(ast),d,r0,root_eq_from_cert(ast,root_fallback,hnodup,hok,d,b)))
    case Registry.Primitive{dom}:
      primitive_unique(c,d,dom,a,b)

def group_unique_from_wf(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    wf: FamWF.WellFormed<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>) ->
    OriginsRules.Unique(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)):
  match wf:
    case FamWF.WellFormed{ro,rs,ps,ud,pa,na,ik,ip,pr,sr,vb}:
      +rid: Context.DeclId = Lookup.source_id(ast,CompileFamily.root_at(ast,root_fallback))
      +hok: {root_origin_ids_ok(rid,Traversal.ast_entries(ast)) == True{} : Bool} =
        certify_root_origin_ids_use(ast,root_fallback,decide_root_origin_ids(rid,Traversal.ast_entries(ast)),ro)
      c => d => i => a => b => group_unique_at(ast,root_fallback,hnodup,hok,ud,c,d,i,a,b)

def group_owner_observation(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +v: Occurrence.At(ast)) ->
    Annotations.At(Occurrence.At(ast),Occurrence.At(ast),
      Roles.heads(Occurrence.At(ast),Occurrence.At(ast),
        CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
      group_owners(ast),v):
  (v,({==},{==}))

def group_source_naming(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +hprim: {CompileInput.prim_shapes_ok(Traversal.ast_root(ast),Traversal.ast_entries(ast)) == True{} : Bool},
    +hroot: {CompileLabels.root_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
    +huser: {CompileLabels.user_names_ok(Traversal.ast_entries(ast)) == True{} : Bool},
    wf: FamWF.WellFormed<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    nam: MCSNaming.Naming<Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      CompileLabels.labels_code(ast,root_fallback)>) ->
    NamingDescent.Source(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Registry.Id,
      CompileFamily.family_code(ast,root_fallback),
      CompileLabels.labels_code(ast,root_fallback),
      group_annotations(ast,root_fallback),
      Registry.registry()):
  +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
  +roles: Roles.Code<Occurrence.At(ast),Occurrence.At(ast),fam> = CompileFamily.roles_code(ast,root_fallback)
  +labels: Labels.Code<Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),fam>,Context.DeclId,FamOcc.MapId<Occurrence.At(ast),fam>> = CompileLabels.labels_code(ast,root_fallback)
  OriginsNaming.assemble(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,FamOcc.MapId<Occurrence.At(ast),fam>,fam,roles,labels,group_owners(ast),
    OriginsRules.names(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,FamOcc.MapId<Occurrence.At(ast),fam>,fam,roles,labels,nam),
    group_unique_from_wf(ast,root_fallback,hnodup,wf),
    v => group_owner_observation(ast,root_fallback,v),
    v => group_owner_observation(ast,root_fallback,v),
    v => group_owner_observation(ast,root_fallback,v),
    v => group_owner_observation(ast,root_fallback,v),
    CompileFamily.family_live(ast,root_fallback),
    CompileFamily.family_live(ast,root_fallback),
    CompileFamily.family_live(ast,root_fallback),
    CompileFamily.family_live(ast,root_fallback),
    CompileFamily.family_live(ast,root_fallback),
    CompileLabels.naming_from_certs(ast,root_fallback,hprim,hroot,huser))

# Glued declaration bank over the glued target graph (Clafer.Compile.gluedGroups.declarations).
def glued_bank_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments)>:
  GluingDecls.bank(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    CompleteFormulaId(ast,root_fallback),
    GroupSymbols(ast,root_fallback),
    GroupVocabVertices(ast,root_fallback,attachments),
    GroupVocabEdges(ast,root_fallback,attachments),
    CompileFamily.family_code(ast,root_fallback),
    CompileFamily.roles_code(ast,root_fallback),
    CompileLabels.labels_code(ast,root_fallback),
    group_image_code(ast,root_fallback),
    complete_bank(ast,root_fallback,hnodup,attachments))

def glued_groups_from_certified(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    cs: CompileLabels.CertifiedStructure<ast,root_fallback>) ->
    Supported.CD<GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Extension.include(GroupExtraSymbol(ast,root_fallback)),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Registry.Id,
      Registry.registry(),
      group_vocabulary_code(ast,root_fallback,attachments)>:
  match cs:
    case CompileLabels.CertifiedStructure{hnodup,hprim,hroot,huser,att1,wf,coj,nam,cr}:
      +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
      RawDescent.build(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),
        CompleteFormulaId(ast,root_fallback),
        GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        group_vocab_arity(ast,root_fallback,attachments),
        Extension.include(GroupExtraSymbol(ast,root_fallback)),
        Registry.Id,
        fam,
        CompileFamily.roles_code(ast,root_fallback),
        CompileLabels.labels_code(ast,root_fallback),
        group_annotations(ast,root_fallback),
        group_image_code(ast,root_fallback),
        complete_bank(ast,root_fallback,hnodup,attachments),
        group_vocabulary_code(ast,root_fallback,attachments),
        Registry.registry(),
        group_vocabulary_valid(ast,root_fallback,attachments),
        group_target_live(ast,root_fallback),
        group_compatible(ast,root_fallback,hnodup),
        group_naming_descent_inputs(ast,root_fallback,hnodup),
        group_source_naming(ast,root_fallback,hnodup,hprim,hroot,huser,wf,nam),
        group_default_descent_inputs(ast,root_fallback,hnodup,attachments),
        complete_defaults(ast,root_fallback,hnodup,attachments),
        group_vocabulary_signature(ast,root_fallback,attachments),
        group_graph_inputs(ast,root_fallback,hnodup),
        complete_admitted(ast,root_fallback,hnodup,attachments))

def GluedGroupsDiagram(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast)) -> Type:
  Supported.CD<GroupSymbols(ast,root_fallback),
    GroupVocabVertices(ast,root_fallback,attachments),
    GroupVocabEdges(ast,root_fallback,attachments),
    group_vocab_arity(ast,root_fallback,attachments),
    Extension.include(GroupExtraSymbol(ast,root_fallback)),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Registry.Id,
    Registry.registry(),
    group_vocabulary_code(ast,root_fallback,attachments)>

# [impl->req~clafer-compile-groups~1]
# [impl->req~clafer-gluing-formalcd~1]
def glued_groups(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast),
    input: CompileInput.Input<ast>) ->
    GluedGroupsDiagram(ast,root_fallback,attachments):
  glued_groups_from_certified(ast,root_fallback,attachments,
    CompileLabels.certify_structure(ast,root_fallback,input))

def glued_admitted(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    Bank.Admission(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        group_image_code(ast,root_fallback)),
      glued_bank_code(ast,root_fallback,hnodup,attachments)):
  GluingDecls.admission(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    CompleteFormulaId(ast,root_fallback),
    GroupSymbols(ast,root_fallback),
    GroupVocabVertices(ast,root_fallback,attachments),
    GroupVocabEdges(ast,root_fallback,attachments),
    group_vocab_arity(ast,root_fallback,attachments),
    CompileFamily.family_code(ast,root_fallback),
    CompileFamily.roles_code(ast,root_fallback),
    CompileLabels.labels_code(ast,root_fallback),
    group_image_code(ast,root_fallback),
    complete_bank(ast,root_fallback,hnodup,attachments),
    group_vocabulary_signature(ast,root_fallback,attachments),
    group_graph_inputs(ast,root_fallback,hnodup),
    complete_admitted(ast,root_fallback,hnodup,attachments))

def complete_formulas_realizes(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast)) ->
    Fn.Realizes(CompleteFormulaId(ast,root_fallback),
      Formula.Code<GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
      BankCode.formulas(Occurrence.At(ast),Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompleteFormulaId(ast,root_fallback),
        GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        complete_bank(ast,root_fallback,hnodup,attachments))):
  id => (complete_formula_at(ast,root_fallback,hnodup,attachments,id),{==})

# ============================================================================
# Section 4: Exact Glued Declaration Image, Group Interpretation & Model Iff
# ============================================================================

def glued_preimage_dispatch(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +sym: GroupSymbols(ast,root_fallback),
    +b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(sym),
      GroupVocabEdges(ast,root_fallback,attachments)(sym),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    pre: Translate.Preimage<Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      complete_bank(ast,root_fallback,hnodup,attachments),
      group_label(ast,root_fallback),
      Formula.Formula{sym,b}>) ->
    Either<
      (&q: Compile.FormulaId(ast,root_fallback) ->
        Formula.Same(GroupSymbols(ast,root_fallback),
          GroupVocabVertices(ast,root_fallback,attachments),
          GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Formula.translate(GroupSymbols(ast,root_fallback),
            GroupVocabVertices(ast,root_fallback,attachments),
            GroupVocabEdges(ast,root_fallback,attachments),
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            promote(ast,root_fallback,attachments,Occurrence.At(ast),
              FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
              Compile.formula_at(ast,root_fallback,hnodup,attachments,q)),
            group_label(ast,root_fallback)),
          Formula.Formula{sym,b})),
      (&p: GroupId(ast,root_fallback) ->
        Formula.Same(GroupSymbols(ast,root_fallback),
          GroupVocabVertices(ast,root_fallback,attachments),
          GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Formula.translate(GroupSymbols(ast,root_fallback),
            GroupVocabVertices(ast,root_fallback,attachments),
            GroupVocabEdges(ast,root_fallback,attachments),
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            generated_group(ast,root_fallback,attachments,p),
            group_label(ast,root_fallback)),
          Formula.Formula{sym,b}))>:
  match pre:
    case Translate.Witness{id,orig,hobs,heq}:
      match id:
        case Inl{q}:
          +lbl: Graph.Code<Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback)> = group_label(ast,root_fallback)
          +orig: Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)> = orig
          +q: Compile.FormulaId(ast,root_fallback) = q
          +target_f: Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)> =
            promote(ast,root_fallback,attachments,Occurrence.At(ast),GroupMapId(ast,root_fallback),Compile.formula_at(ast,root_fallback,hnodup,attachments,q))
          +htr_eq: {Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),target_f,lbl) == Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),orig,lbl) : Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)>} =
            Equal.cong(Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)>,Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)>,
              f => Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),f,lbl),target_f,orig,
              Equal.sym(Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)>,orig,target_f,hobs))
          Inl{(q,FormulaEquality.trans(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),
            Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),target_f,lbl),
            Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),orig,lbl),
            Formula.Formula{sym,b},
            Translate.equal_formula(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),target_f,lbl),Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),orig,lbl),htr_eq),
            heq))}
        case Inr{p}:
          +lbl: Graph.Code<Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback)> = group_label(ast,root_fallback)
          +orig: Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)> = orig
          +p: GroupId(ast,root_fallback) = p
          +target_g: Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)> = generated_group(ast,root_fallback,attachments,p)
          +htr_eq: {Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),target_g,lbl) == Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),orig,lbl) : Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)>} =
            Equal.cong(Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)>,Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)>,
              f => Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),f,lbl),target_g,orig,
              Equal.sym(Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)>,orig,target_g,hobs))
          Inr{(p,FormulaEquality.trans(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),
            Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),target_g,lbl),
            Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),orig,lbl),
            Formula.Formula{sym,b},
            Translate.equal_formula(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),target_g,lbl),Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),orig,lbl),htr_eq),
            heq))}

# [proof->req~clafer-gluing-declarations~1]
def glued_declarations_to(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +sym: GroupSymbols(ast,root_fallback),
    +b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(sym),
      GroupVocabEdges(ast,root_fallback,attachments)(sym),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    mem: BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      glued_bank_code(ast,root_fallback,hnodup,attachments),sym,b)) ->
    Either<
      (&q: Compile.FormulaId(ast,root_fallback) ->
        Formula.Same(GroupSymbols(ast,root_fallback),
          GroupVocabVertices(ast,root_fallback,attachments),
          GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Formula.translate(GroupSymbols(ast,root_fallback),
            GroupVocabVertices(ast,root_fallback,attachments),
            GroupVocabEdges(ast,root_fallback,attachments),
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            promote(ast,root_fallback,attachments,Occurrence.At(ast),
              FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
              Compile.formula_at(ast,root_fallback,hnodup,attachments,q)),
            group_label(ast,root_fallback)),
          Formula.Formula{sym,b})),
      (&p: GroupId(ast,root_fallback) ->
        Formula.Same(GroupSymbols(ast,root_fallback),
          GroupVocabVertices(ast,root_fallback,attachments),
          GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Formula.translate(GroupSymbols(ast,root_fallback),
            GroupVocabVertices(ast,root_fallback,attachments),
            GroupVocabEdges(ast,root_fallback,attachments),
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            generated_group(ast,root_fallback,attachments,p),
            group_label(ast,root_fallback)),
          Formula.Formula{sym,b}))>:
  glued_preimage_dispatch(ast,root_fallback,hnodup,attachments,sym,b,
    GluingDecls.declared_image(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      CompileLabels.labels_code(ast,root_fallback),
      group_image_code(ast,root_fallback),
      complete_bank(ast,root_fallback,hnodup,attachments),
      sym,b,complete_formulas_realizes(ast,root_fallback,hnodup,attachments),mem))

# [proof->req~clafer-gluing-declarations~1]
def glued_declarations_of(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +sym: GroupSymbols(ast,root_fallback),
    +b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(sym),
      GroupVocabEdges(ast,root_fallback,attachments)(sym),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    dec: Either<
      (&q: Compile.FormulaId(ast,root_fallback) ->
        Formula.Same(GroupSymbols(ast,root_fallback),
          GroupVocabVertices(ast,root_fallback,attachments),
          GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Formula.translate(GroupSymbols(ast,root_fallback),
            GroupVocabVertices(ast,root_fallback,attachments),
            GroupVocabEdges(ast,root_fallback,attachments),
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            promote(ast,root_fallback,attachments,Occurrence.At(ast),
              FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
              Compile.formula_at(ast,root_fallback,hnodup,attachments,q)),
            group_label(ast,root_fallback)),
          Formula.Formula{sym,b})),
      (&p: GroupId(ast,root_fallback) ->
        Formula.Same(GroupSymbols(ast,root_fallback),
          GroupVocabVertices(ast,root_fallback,attachments),
          GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Formula.translate(GroupSymbols(ast,root_fallback),
            GroupVocabVertices(ast,root_fallback,attachments),
            GroupVocabEdges(ast,root_fallback,attachments),
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            generated_group(ast,root_fallback,attachments,p),
            group_label(ast,root_fallback)),
          Formula.Formula{sym,b}))>) ->
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      glued_bank_code(ast,root_fallback,hnodup,attachments),sym,b):
  match dec:
    case Inl{(q,same)}:
      +q: Compile.FormulaId(ast,root_fallback) = q
      GluingDecls.image_declared(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),
        CompleteFormulaId(ast,root_fallback),
        GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        CompileLabels.labels_code(ast,root_fallback),
        group_image_code(ast,root_fallback),
        complete_bank(ast,root_fallback,hnodup,attachments),sym,b,
        Translate.Witness{Inl{q},complete_formula_at(ast,root_fallback,hnodup,attachments,Inl{q}),{==},same})
    case Inr{(p,same)}:
      +p: GroupId(ast,root_fallback) = p
      GluingDecls.image_declared(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),
        CompleteFormulaId(ast,root_fallback),
        GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        CompileLabels.labels_code(ast,root_fallback),
        group_image_code(ast,root_fallback),
        complete_bank(ast,root_fallback,hnodup,attachments),sym,b,
        Translate.Witness{Inr{p},generated_group(ast,root_fallback,attachments,p),{==},same})

# [proof->req~clafer-compile-groups~1]
def GluedGroupDeclared(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +p: GroupId(ast,root_fallback)) -> Type:
  Diagram.Declared(GroupSymbols(ast,root_fallback),
    GroupVocabVertices(ast,root_fallback,attachments),
    GroupVocabEdges(ast,root_fallback,attachments),
    group_vocab_arity(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      group_image_code(ast,root_fallback)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      glued_bank_code(ast,root_fallback,hnodup,attachments)),
    Inr{Inr{p}},
    Graph.compose(
      GroupVocabVertices(ast,root_fallback,attachments)(Inr{Inr{p}}),
      GroupVocabEdges(ast,root_fallback,attachments)(Inr{Inr{p}}),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Support.binding_code(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),
        Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p)),
      group_label(ast,root_fallback)))

def glued_group_declared(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +p: GroupId(ast,root_fallback)) ->
    GluedGroupDeclared(ast,root_fallback,hnodup,attachments,p):
  +fam: Family.Code<Occurrence.At(ast)> = CompileFamily.family_code(ast,root_fallback)
  Translate.preserves(Occurrence.At(ast),Occurrence.At(ast),GroupMapId(ast,root_fallback),CompleteFormulaId(ast,root_fallback),
    GroupSymbols(ast,root_fallback),
    GroupVocabVertices(ast,root_fallback,attachments),
    GroupVocabEdges(ast,root_fallback,attachments),
    group_vocab_arity(ast,root_fallback,attachments),
    Occurrence.At(ast),GroupMapId(ast,root_fallback),complete_bank(ast,root_fallback,hnodup,attachments),
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),fam,CompileFamily.roles_code(ast,root_fallback)),
    Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),fam,CompileFamily.roles_code(ast,root_fallback),group_image_code(ast,root_fallback)),
    group_label(ast,root_fallback),
    group_vocabulary_signature(ast,root_fallback,attachments),
    Gluing.label_valid(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),fam,CompileFamily.roles_code(ast,root_fallback),
      CompileLabels.labels_code(ast,root_fallback),group_image_code(ast,root_fallback),
      group_graph_inputs(ast,root_fallback,hnodup)),
    Inr{Inr{p}},
    Support.binding_code(Occurrence.At(ast),fam,Support.id_val(Occurrence.At(ast),fam,p)),
    group_declared(ast,root_fallback,hnodup,attachments,p))

# Three-way semantic dispatch over Builtin + ConstraintId + GroupId (Clafer.Compile.groupInterpretation).
def group_extra_meaning(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    s: GroupExtraSymbol(ast,root_fallback),
    b: Graph.Code<group_extra_vertices(ast,root_fallback,attachments,s),
      group_extra_edges(ast,root_fallback,attachments,s),
      Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  match s:
    case Inl{q}: authored(q,b)
    case Inr{p}: Support.meaning(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,b)

def group_extra_respects(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored),
    +s: GroupExtraSymbol(ast,root_fallback),
    +b1: Graph.Code<group_extra_vertices(ast,root_fallback,attachments,s),
      group_extra_edges(ast,root_fallback,attachments,s),Vertex.Code<U>,Arrow.Code<U>>,
    +b2: Graph.Code<group_extra_vertices(ast,root_fallback,attachments,s),
      group_extra_edges(ast,root_fallback,attachments,s),Vertex.Code<U>,Arrow.Code<U>>,
    same: Graph.Same(group_extra_vertices(ast,root_fallback,attachments,s),
      group_extra_edges(ast,root_fallback,attachments,s),Vertex.Code<U>,Arrow.Code<U>,b1,b2),
    sat: group_extra_meaning(ast,root_fallback,attachments,U,authored,s,b1)) ->
    group_extra_meaning(ast,root_fallback,attachments,U,authored,s,b2):
  match s:
    case Inl{q}: authored_ext(q,b1,b2,same,sat)
    case Inr{p}: Support.meaning_respects(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),p,b1,b2,same,sat)

def group_meaning(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type) ->
    @p: GroupSymbols(ast,root_fallback) ->
    @b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(p),
      GroupVocabEdges(ast,root_fallback,attachments)(p),Vertex.Code<U>,Arrow.Code<U>> -> Type:
  Extension.meaning(GroupExtraSymbol(ast,root_fallback),
    group_extra_vertices(ast,root_fallback,attachments),
    group_extra_edges(ast,root_fallback,attachments),
    Vertex.Code<U>,Arrow.Code<U>,
    Concrete.Meaning(U),
    group_extra_meaning(ast,root_fallback,attachments,U,authored))

# [impl->req~clafer-compile-groups~1]
def group_interpretation(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
      Vertex.Code<U>,Arrow.Code<U>,authored)) ->
    Semantics.Interpretation<GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Vertex.Code<U>,Arrow.Code<U>>:
  Extension.interpretation(GroupExtraSymbol(ast,root_fallback),
    group_extra_vertices(ast,root_fallback,attachments),
    group_extra_edges(ast,root_fallback,attachments),
    Vertex.Code<U>,Arrow.Code<U>,
    Ambient.shape(U),Ambient.shape_valid(U),
    Concrete.Meaning(U),
    group_extra_meaning(ast,root_fallback,attachments,U,authored),
    Concrete.respects(U),
    s => b1 => b2 => same => sat => group_extra_respects(ast,root_fallback,attachments,U,authored,authored_ext,s,b1,b2,same,sat))

def orig_meaning(+ast: Traversal.AST, +attachments: CompileInput.Attachments(ast), -U: Data,
    authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type) ->
    @p: Compile.Symbols(ast) ->
    @b: Graph.Code<Compile.VocabVertices(ast,attachments)(p),
      Compile.VocabEdges(ast,attachments)(p),Vertex.Code<U>,Arrow.Code<U>> -> Type:
  Extension.meaning(CompileInput.ConstraintId<ast>,
    Compile.extra_vertices(ast,attachments),
    Compile.extra_edges(ast,attachments),
    Vertex.Code<U>,Arrow.Code<U>,
    Concrete.Meaning(U),
    authored)

def original_satisfaction_to_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>>,
    +sym: Compile.Symbols(ast),
    +b: Graph.Code<Compile.VocabVertices(ast,attachments)(sym),
      Compile.VocabEdges(ast,attachments)(sym),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    sat: FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      group_meaning(ast,root_fallback,attachments,U,authored),m,
      promote_at(ast,root_fallback,attachments,Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,sym,b))) ->
    Semantics.CodeSatisfies(Compile.Symbols(ast),
      Compile.VocabVertices(ast,attachments),
      Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      orig_meaning(ast,attachments,U,authored),sym,b,m):
  match sym:
    case Inl{bi}: sat
    case Inr{q}: sat

# Existing meanings are unchanged, including ordinary authored constraints whose
# owners are abstract (Clafer.Compile.original_satisfaction).
# [proof->req~clafer-compile-groups~1]
def original_satisfaction_to(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>>,
    +f: Formula.Code<Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    sat: FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      group_meaning(ast,root_fallback,attachments,U,authored),m,
      promote(ast,root_fallback,attachments,Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f))) ->
    FormulaSatisfaction.At(Compile.Symbols(ast),
      Compile.VocabVertices(ast,attachments),
      Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      orig_meaning(ast,attachments,U,authored),m,f):
  match f:
    case Formula.Formula{sym,b}:
      original_satisfaction_to_at(ast,root_fallback,attachments,U,authored,m,sym,b,sat)

def original_satisfaction_of_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>>,
    +sym: Compile.Symbols(ast),
    +b: Graph.Code<Compile.VocabVertices(ast,attachments)(sym),
      Compile.VocabEdges(ast,attachments)(sym),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    sat: Semantics.CodeSatisfies(Compile.Symbols(ast),
      Compile.VocabVertices(ast,attachments),
      Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      orig_meaning(ast,attachments,U,authored),sym,b,m)) ->
    FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      group_meaning(ast,root_fallback,attachments,U,authored),m,
      promote_at(ast,root_fallback,attachments,Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,sym,b)):
  match sym:
    case Inl{bi}: sat
    case Inr{q}: sat

# [proof->req~clafer-compile-groups~1]
def original_satisfaction_of(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +attachments: CompileInput.Attachments(ast), -U: Data,
    -authored: @q: CompileInput.ConstraintId<ast> ->
      @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type,
    +m: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>>,
    +f: Formula.Code<Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    sat: FormulaSatisfaction.At(Compile.Symbols(ast),
      Compile.VocabVertices(ast,attachments),
      Compile.VocabEdges(ast,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      orig_meaning(ast,attachments,U,authored),m,f)) ->
    FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      group_meaning(ast,root_fallback,attachments,U,authored),m,
      promote(ast,root_fallback,attachments,Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f)):
  match f:
    case Formula.Formula{sym,b}:
      original_satisfaction_of_at(ast,root_fallback,attachments,U,authored,m,sym,b,sat)

def formula_translate_at_forward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
    -V: Data, -E: Data, -W: Data, -F: Data, -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),OmegaV,OmegaE> -> Type,
    +f: Formula.Code<S,A,R,V,E>, +lbl: Graph.Code<V,E,W,F>, +m: Graph.Code<W,F,OmegaV,OmegaE>,
    sat: FormulaSatisfaction.At(S,A,R,W,F,OmegaV,OmegaE,meaning,m,Formula.translate(S,A,R,V,E,W,F,f,lbl))) ->
    FormulaSatisfaction.At(S,A,R,V,E,OmegaV,OmegaE,meaning,Graph.compose(V,E,W,F,OmegaV,OmegaE,lbl,m),f):
  match f:
    case Formula.Formula{p,b}:
      Semantics.translate_forward(S,A,R,V,E,W,F,OmegaV,OmegaE,meaning,p,b,lbl,m,sat)

def formula_translate_at_backward(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
    -V: Data, -E: Data, -W: Data, -F: Data, -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: S -> @b: Graph.Code<A(p),R(p),OmegaV,OmegaE> -> Type,
    +f: Formula.Code<S,A,R,V,E>, +lbl: Graph.Code<V,E,W,F>, +m: Graph.Code<W,F,OmegaV,OmegaE>,
    sat: FormulaSatisfaction.At(S,A,R,V,E,OmegaV,OmegaE,meaning,Graph.compose(V,E,W,F,OmegaV,OmegaE,lbl,m),f)) ->
    FormulaSatisfaction.At(S,A,R,W,F,OmegaV,OmegaE,meaning,m,Formula.translate(S,A,R,V,E,W,F,f,lbl)):
  match f:
    case Formula.Formula{p,b}:
      Semantics.translate_backward(S,A,R,V,E,W,F,OmegaV,OmegaE,meaning,p,b,lbl,m,sat)

def formula_valid_to_live(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -shape: Graph.Shape<V,E>,
    +f: Formula.Code<S,A,R,V,E>, fv: Formula.Valid(S,A,R,arity,V,E,shape,f)) ->
    FormulaSatisfaction.Live(S,A,R,V,E,f):
  match f:
    case Formula.Formula{p,b}:
      Graph.realizes(A(p),R(p),V,E,arity(p),shape,b,fv)

def bank_at_to_live(-C: Data, -V: Data, -E: Data, -F: Data, -S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>, -shape: Graph.Shape<V,E>,
    +bank: BankCode.Code<C,V,E,F,S,A,R>, +id: F, +expected: Formula.Code<S,A,R,V,E>,
    heq: Fn.At(F,Formula.Code<S,A,R,V,E>,BankCode.formulas(C,V,E,F,S,A,R,bank),id,expected),
    at: Bank.At(C,V,E,F,S,A,R,arity,shape,bank,id)) ->
    FormulaSatisfaction.Live(S,A,R,V,E,expected):
  match bank:
    case BankCode.Code{owners,formulas}:
      match at:
        case (+actual,(hobs,fv)):
          +h_act_exp: {actual == expected : Formula.Code<S,A,R,V,E>} =
            Equal.trans(Formula.Code<S,A,R,V,E>,actual,formulas(id),expected,
              hobs,Equal.sym(Formula.Code<S,A,R,V,E>,expected,formulas(id),heq))
          %h_act_exp : FormulaSatisfaction.Live(S,A,R,V,E,_)
          formula_valid_to_live(S,A,R,arity,V,E,shape,actual,fv)

def cast_formula_valid_eq(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
    -arity: @p: S -> Graph.Shape<A(p),R(p)>, -V: Data, -E: Data, -shape: Graph.Shape<V,E>,
    -f1: Formula.Code<S,A,R,V,E>, -f2: Formula.Code<S,A,R,V,E>,
    eq: {f1 == f2 : Formula.Code<S,A,R,V,E>}, fv: Formula.Valid(S,A,R,arity,V,E,shape,f1)) ->
    Formula.Valid(S,A,R,arity,V,E,shape,f2):
  %eq : Formula.Valid(S,A,R,arity,V,E,shape,_)
  fv

def glued_formula_declared_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    +id: CompleteFormulaId(ast,root_fallback),
    +f: Formula.Code<GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    +hf: {f == Formula.translate(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      complete_formula_at(ast,root_fallback,hnodup,attachments,id),
      group_label(ast,root_fallback)) :
      Formula.Code<GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>},
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: GroupSymbols(ast,root_fallback) ->
      @b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(p),
        GroupVocabEdges(ast,root_fallback,attachments)(p),OmegaV,OmegaE> -> Type,
    +m: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE>,
    hm: Model.IsModel(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        group_image_code(ast,root_fallback)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompleteFormulaId(ast,root_fallback),
        GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        glued_bank_code(ast,root_fallback,hnodup,attachments)),
      meaning,m),
    at_id: Bank.At(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        group_image_code(ast,root_fallback)),
      glued_bank_code(ast,root_fallback,hnodup,attachments),id)) ->
    FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE,meaning,m,f):
  match f:
    case Formula.Formula{sym,b}:
      match at_id:
        case (+actual,(hobs,fv)):
          +sym: GroupSymbols(ast,root_fallback) = sym
          +b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(sym),GroupVocabEdges(ast,root_fallback,attachments)(sym),Occurrence.At(ast),GroupMapId(ast,root_fallback)> = b
          +h_act_f: {actual == Formula.Formula{sym,b} : Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)>} =
            Equal.trans(Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)>,
              actual,
              Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),complete_formula_at(ast,root_fallback,hnodup,attachments,id),group_label(ast,root_fallback)),
              Formula.Formula{sym,b},hobs,Equal.sym(Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)>,Formula.Formula{sym,b},
                Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),complete_formula_at(ast,root_fallback,hnodup,attachments,id),group_label(ast,root_fallback)),hf))
          hm(sym,b,(cast_formula_valid_eq(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),group_vocab_arity(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),
              Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback),group_image_code(ast,root_fallback)),
              actual,Formula.Formula{sym,b},h_act_f,fv),(id,(Formula.Formula{sym,b},(hf,Formula.refl(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Formula.Formula{sym,b}))))))

def glued_formula_declared(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    admitted: Bank.Admission(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        group_image_code(ast,root_fallback)),
      glued_bank_code(ast,root_fallback,hnodup,attachments)),
    +id: CompleteFormulaId(ast,root_fallback),
    +f: Formula.Code<GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    +hf: {f == Formula.translate(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      complete_formula_at(ast,root_fallback,hnodup,attachments,id),
      group_label(ast,root_fallback)) :
      Formula.Code<GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>},
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: GroupSymbols(ast,root_fallback) ->
      @b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(p),
        GroupVocabEdges(ast,root_fallback,attachments)(p),OmegaV,OmegaE> -> Type,
    +m: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE>,
    hm: Model.IsModel(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        group_image_code(ast,root_fallback)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompleteFormulaId(ast,root_fallback),
        GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        glued_bank_code(ast,root_fallback,hnodup,attachments)),
      meaning,m)) ->
    FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE,meaning,m,f):
  glued_formula_declared_at(ast,root_fallback,hnodup,attachments,id,f,hf,OmegaV,OmegaE,meaning,m,hm,admitted(id))

# Exact image gives reflection as well as preservation for the complete diagram;
# both original and generated components must be satisfied (Clafer.Compile.glued_model_iff).
# [proof->req~clafer-compile-groups~1]
# [proof->req~clafer-gluing-declarations~1]
def glued_model_to(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: GroupSymbols(ast,root_fallback) ->
      @b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(p),
        GroupVocabEdges(ast,root_fallback,attachments)(p),OmegaV,OmegaE> -> Type,
    +m: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE>,
    hm1: Model.IsModel(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        group_image_code(ast,root_fallback)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompleteFormulaId(ast,root_fallback),
        GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        glued_bank_code(ast,root_fallback,hnodup,attachments)),
      meaning,m),
    hm2: Model.IsModel(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        group_image_code(ast,root_fallback)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompleteFormulaId(ast,root_fallback),
        GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        glued_bank_code(ast,root_fallback,hnodup,attachments)),
      meaning,m)) ->
    (@+q: Compile.FormulaId(ast,root_fallback) ->
      FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        OmegaV,OmegaE,meaning,
        Graph.compose(Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          OmegaV,OmegaE,group_label(ast,root_fallback),m),
        promote(ast,root_fallback,attachments,Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Compile.formula_at(ast,root_fallback,hnodup,attachments,q)))) &
    (@+p: GroupId(ast,root_fallback) ->
      FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        OmegaV,OmegaE,meaning,
        Graph.compose(Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          OmegaV,OmegaE,group_label(ast,root_fallback),m),
        generated_group(ast,root_fallback,attachments,p))):
  +lbl: Graph.Code<Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback)> = group_label(ast,root_fallback)
  (q =>
     formula_translate_at_forward(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),OmegaV,OmegaE,meaning,
       promote(ast,root_fallback,attachments,Occurrence.At(ast),GroupMapId(ast,root_fallback),Compile.formula_at(ast,root_fallback,hnodup,attachments,q)),
       lbl,m,
       glued_formula_declared(ast,root_fallback,hnodup,attachments,glued_admitted(ast,root_fallback,hnodup,attachments),Inl{q},
         Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),promote(ast,root_fallback,attachments,Occurrence.At(ast),GroupMapId(ast,root_fallback),Compile.formula_at(ast,root_fallback,hnodup,attachments,q)),lbl),
         {==},OmegaV,OmegaE,meaning,m,hm1)),
   p =>
     formula_translate_at_forward(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),OmegaV,OmegaE,meaning,
       generated_group(ast,root_fallback,attachments,p),
       lbl,m,
       glued_formula_declared(ast,root_fallback,hnodup,attachments,glued_admitted(ast,root_fallback,hnodup,attachments),Inr{p},
         Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),generated_group(ast,root_fallback,attachments,p),lbl),
         {==},OmegaV,OmegaE,meaning,m,hm2)))

def glued_model_of_union(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    admitted: Bank.Admission(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        group_image_code(ast,root_fallback)),
      glued_bank_code(ast,root_fallback,hnodup,attachments)),
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: GroupSymbols(ast,root_fallback) ->
      @b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(p),
        GroupVocabEdges(ast,root_fallback,attachments)(p),OmegaV,OmegaE> -> Type,
    ext: Diagram.Extensional(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      OmegaV,OmegaE,meaning),
    +m: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE>,
    sat_orig: @+q: Compile.FormulaId(ast,root_fallback) ->
      FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        OmegaV,OmegaE,meaning,
        Graph.compose(Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          OmegaV,OmegaE,group_label(ast,root_fallback),m),
        promote(ast,root_fallback,attachments,Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Compile.formula_at(ast,root_fallback,hnodup,attachments,q))),
    sat_grp: @+p: GroupId(ast,root_fallback) ->
      FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        OmegaV,OmegaE,meaning,
        Graph.compose(Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          OmegaV,OmegaE,group_label(ast,root_fallback),m),
        generated_group(ast,root_fallback,attachments,p)),
    +sym: GroupSymbols(ast,root_fallback),
    +b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(sym),
      GroupVocabEdges(ast,root_fallback,attachments)(sym),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    un: Either<
      (&q: Compile.FormulaId(ast,root_fallback) ->
        Formula.Same(GroupSymbols(ast,root_fallback),
          GroupVocabVertices(ast,root_fallback,attachments),
          GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Formula.translate(GroupSymbols(ast,root_fallback),
            GroupVocabVertices(ast,root_fallback,attachments),
            GroupVocabEdges(ast,root_fallback,attachments),
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            promote(ast,root_fallback,attachments,Occurrence.At(ast),
              FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
              Compile.formula_at(ast,root_fallback,hnodup,attachments,q)),
            group_label(ast,root_fallback)),
          Formula.Formula{sym,b})),
      (&p: GroupId(ast,root_fallback) ->
        Formula.Same(GroupSymbols(ast,root_fallback),
          GroupVocabVertices(ast,root_fallback,attachments),
          GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Formula.translate(GroupSymbols(ast,root_fallback),
            GroupVocabVertices(ast,root_fallback,attachments),
            GroupVocabEdges(ast,root_fallback,attachments),
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            generated_group(ast,root_fallback,attachments,p),
            group_label(ast,root_fallback)),
          Formula.Formula{sym,b}))>) ->
    Semantics.CodeSatisfies(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE,meaning,sym,b,m):
  match un:
    case Inl{(q,same)}:
      +lbl: Graph.Code<Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback)> = group_label(ast,root_fallback)
      +gshape: Graph.Shape<Occurrence.At(ast),GroupMapId(ast,root_fallback)> = Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback),group_image_code(ast,root_fallback))
      +gbank: BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),GroupMapId(ast,root_fallback),CompleteFormulaId(ast,root_fallback),GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments)> = glued_bank_code(ast,root_fallback,hnodup,attachments)
      +q: Compile.FormulaId(ast,root_fallback) = q
      +f0: Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)> = promote(ast,root_fallback,attachments,Occurrence.At(ast),GroupMapId(ast,root_fallback),Compile.formula_at(ast,root_fallback,hnodup,attachments,q))
      +ft: Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)> = Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),f0,lbl)
      FormulaSatisfaction.transport(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),OmegaV,OmegaE,meaning,ext,m,ft,Formula.Formula{sym,b},
        bank_at_to_live(Occurrence.At(ast),Occurrence.At(ast),GroupMapId(ast,root_fallback),CompleteFormulaId(ast,root_fallback),GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),group_vocab_arity(ast,root_fallback,attachments),gshape,gbank,Inl{q},ft,{==},admitted(Inl{q})),
        same,
        formula_translate_at_backward(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),OmegaV,OmegaE,meaning,f0,lbl,m,sat_orig(q)))
    case Inr{(p,same)}:
      +lbl: Graph.Code<Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback)> = group_label(ast,root_fallback)
      +gshape: Graph.Shape<Occurrence.At(ast),GroupMapId(ast,root_fallback)> = Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback),group_image_code(ast,root_fallback))
      +gbank: BankCode.Code<Occurrence.At(ast),Occurrence.At(ast),GroupMapId(ast,root_fallback),CompleteFormulaId(ast,root_fallback),GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments)> = glued_bank_code(ast,root_fallback,hnodup,attachments)
      +p: GroupId(ast,root_fallback) = p
      +g0: Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)> = generated_group(ast,root_fallback,attachments,p)
      +gt: Formula.Code<GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback)> = Formula.translate(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),g0,lbl)
      FormulaSatisfaction.transport(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),OmegaV,OmegaE,meaning,ext,m,gt,Formula.Formula{sym,b},
        bank_at_to_live(Occurrence.At(ast),Occurrence.At(ast),GroupMapId(ast,root_fallback),CompleteFormulaId(ast,root_fallback),GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),group_vocab_arity(ast,root_fallback,attachments),gshape,gbank,Inr{p},gt,{==},admitted(Inr{p})),
        same,
        formula_translate_at_backward(GroupSymbols(ast,root_fallback),GroupVocabVertices(ast,root_fallback,attachments),GroupVocabEdges(ast,root_fallback,attachments),Occurrence.At(ast),GroupMapId(ast,root_fallback),Occurrence.At(ast),GroupMapId(ast,root_fallback),OmegaV,OmegaE,meaning,g0,lbl,m,sat_grp(p)))
def glued_model_of_step(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    admitted: Bank.Admission(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompleteFormulaId(ast,root_fallback),
      GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        group_image_code(ast,root_fallback)),
      glued_bank_code(ast,root_fallback,hnodup,attachments)),
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: GroupSymbols(ast,root_fallback) ->
      @b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(p),
        GroupVocabEdges(ast,root_fallback,attachments)(p),OmegaV,OmegaE> -> Type,
    ext: Diagram.Extensional(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      OmegaV,OmegaE,meaning),
    +m: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE>,
    sat_orig: @+q: Compile.FormulaId(ast,root_fallback) ->
      FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        OmegaV,OmegaE,meaning,
        Graph.compose(Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          OmegaV,OmegaE,group_label(ast,root_fallback),m),
        promote(ast,root_fallback,attachments,Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Compile.formula_at(ast,root_fallback,hnodup,attachments,q))),
    sat_grp: @+p: GroupId(ast,root_fallback) ->
      FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        OmegaV,OmegaE,meaning,
        Graph.compose(Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          OmegaV,OmegaE,group_label(ast,root_fallback),m),
        generated_group(ast,root_fallback,attachments,p)),
    +sym: GroupSymbols(ast,root_fallback),
    +b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(sym),
      GroupVocabEdges(ast,root_fallback,attachments)(sym),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>,
    dec: Diagram.Declared(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        group_image_code(ast,root_fallback)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompleteFormulaId(ast,root_fallback),
        GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        glued_bank_code(ast,root_fallback,hnodup,attachments)),
      sym,b)) ->
    Semantics.CodeSatisfies(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE,meaning,sym,b,m):
  match dec:
    case (b_valid,mem):
      glued_model_of_union(ast,root_fallback,hnodup,attachments,admitted,OmegaV,OmegaE,meaning,ext,m,sat_orig,sat_grp,sym,b,
        glued_declarations_to(ast,root_fallback,hnodup,attachments,sym,b,mem))

# [proof->req~clafer-compile-groups~1]
# [proof->req~clafer-gluing-declarations~1]
def glued_model_of(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +attachments: CompileInput.Attachments(ast),
    -OmegaV: Data, -OmegaE: Data,
    -meaning: @p: GroupSymbols(ast,root_fallback) ->
      @b: Graph.Code<GroupVocabVertices(ast,root_fallback,attachments)(p),
        GroupVocabEdges(ast,root_fallback,attachments)(p),OmegaV,OmegaE> -> Type,
    ext: Diagram.Extensional(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      OmegaV,OmegaE,meaning),
    +m: Graph.Code<Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE>,
    sat_orig: @+q: Compile.FormulaId(ast,root_fallback) ->
      FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        OmegaV,OmegaE,meaning,
        Graph.compose(Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          OmegaV,OmegaE,group_label(ast,root_fallback),m),
        promote(ast,root_fallback,attachments,Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Compile.formula_at(ast,root_fallback,hnodup,attachments,q))),
    sat_grp: @+p: GroupId(ast,root_fallback) ->
      FormulaSatisfaction.At(GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        OmegaV,OmegaE,meaning,
        Graph.compose(Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          OmegaV,OmegaE,group_label(ast,root_fallback),m),
        generated_group(ast,root_fallback,attachments,p))) ->
    Model.IsModel(GroupSymbols(ast,root_fallback),
      GroupVocabVertices(ast,root_fallback,attachments),
      GroupVocabEdges(ast,root_fallback,attachments),
      group_vocab_arity(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE,
      Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompileFamily.family_code(ast,root_fallback),
        CompileFamily.roles_code(ast,root_fallback),
        group_image_code(ast,root_fallback)),
      BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        CompleteFormulaId(ast,root_fallback),
        GroupSymbols(ast,root_fallback),
        GroupVocabVertices(ast,root_fallback,attachments),
        GroupVocabEdges(ast,root_fallback,attachments),
        glued_bank_code(ast,root_fallback,hnodup,attachments)),
      meaning,m):
  sym => b => dec =>
    glued_model_of_step(ast,root_fallback,hnodup,attachments,glued_admitted(ast,root_fallback,hnodup,attachments),OmegaV,OmegaE,meaning,ext,m,sat_orig,sat_grp,sym,b,dec)

