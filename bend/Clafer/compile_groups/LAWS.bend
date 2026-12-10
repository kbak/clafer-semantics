import Base
import ./Support.bend as Support
import ./Groups.bend as Groups
import ./Semantics.bend as Semantics
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../structural_semantics/Core.bend as Core
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/AbstractMultiplicity.bend as AbstractMultiplicity
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Bridge.bend as Bridge
import ../structural_semantics/Normalization.bend as Normalization
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/Labels.bend as CompileLabels
import ../compile_basic/Compile.bend as Compile
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../shape/Slots.bend as Slots
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bank.bend as Bank
import ../mcs_gluing/Code.bend as Gluing
import ../mcs_descent/Defaults.bend as DefaultsDescent
import ../mcs_origins/Registry.bend as Registry
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/multiplicity/BatchedIso.bend as BatchedIso
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as DPGSemantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §4.2.1, §6.2.2, §6.2.5, B.4 Definitions 8–10 and Appendix 3; D6 rule:
# independent effective group meaning, generated group vocabulary/formulas,
# complete formula bank, injective Compile referent gluing, derived FormalCD
# naming and complete effective defaults, exact glued declaration images, and
# model satisfaction preservation/reflection.

# ============================================================================
# Section 1: Group Arity, Binding & Independent Group Meaning (Support.bend)
# ============================================================================

# [proof->req~clafer-compile-groups~1]
law child_to:
  for -C: Data
  for +family: Family.Code<C>
  for +p: C
  for +c: C
  for ex: &k: Support.Child<C,family,p> -> {Support.child_decl(C,family,p,k) == c : C}
  (&s: C -> (Support.Ancestor<C,family,p,s> & Family.ParentAt(C,family,c,Some{s})))

# [proof->req~clafer-compile-groups~1]
law child_of:
  for -C: Data
  for +family: Family.Code<C>
  for +p: C
  for +c: C
  for ex: &s: C -> (Support.Ancestor<C,family,p,s> & Family.ParentAt(C,family,c,Some{s}))
  (&k: Support.Child<C,family,p> -> {Support.child_decl(C,family,p,k) == c : C})

# [proof->req~clafer-compile-groups~1]
law formula_valid:
  for -C: Data
  for +family: Family.Code<C>
  for +gid: Support.Id<C,family>
  (Formula.Valid(Support.Id<C,family>,Support.id_vertices(C,family),Support.id_edges(C,family),
    Support.id_arity(C,family),C,FamOcc.MapId<C,family>,
    Roles.graph(C,C,family,Canonical.code(C,family)),
    Support.formula(C,family,gid)))

# ============================================================================
# Section 2: Augmented Compile, Complete Bank, Glued FormalCD & Model Iff
# ============================================================================

# [proof->req~clafer-compile-groups~1]
# [proof->req~clafer-compile-formulas~1]
law complete_admitted:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  (Bank.Admission(Occurrence.At(ast),Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Groups.CompleteFormulaId(ast,root_fallback),
    Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Groups.group_vocab_arity(ast,root_fallback,attachments),
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,root_fallback),CompileFamily.roles_code(ast,root_fallback)),
    Groups.complete_bank(ast,root_fallback,hnodup,attachments)))

# [proof->req~clafer-compile-groups~1]
# [proof->req~clafer-compile-formulas~1]
law complete_declarations_to:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +sym: Groups.GroupSymbols(ast,root_fallback)
  for +b: Graph.Code<Groups.GroupVocabVertices(ast,root_fallback,attachments)(sym),
    Groups.GroupVocabEdges(ast,root_fallback,attachments)(sym),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>
  for mem: BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Groups.CompleteFormulaId(ast,root_fallback),
    Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Groups.complete_bank(ast,root_fallback,hnodup,attachments),sym,b)
  (Groups.CompleteDecomposition(ast,root_fallback,hnodup,attachments,sym,b))

# [proof->req~clafer-compile-groups~1]
# [proof->req~clafer-compile-formulas~1]
law complete_declarations_of:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +sym: Groups.GroupSymbols(ast,root_fallback)
  for +b: Graph.Code<Groups.GroupVocabVertices(ast,root_fallback,attachments)(sym),
    Groups.GroupVocabEdges(ast,root_fallback,attachments)(sym),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>
  for dec: Groups.CompleteDecomposition(ast,root_fallback,hnodup,attachments,sym,b)
  (BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Groups.CompleteFormulaId(ast,root_fallback),
    Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Groups.complete_bank(ast,root_fallback,hnodup,attachments),sym,b))

# [proof->req~clafer-compile-groups~1]
law group_declared:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +p: Groups.GroupId(ast,root_fallback)
  (Groups.GroupDeclared(ast,root_fallback,hnodup,attachments,p))

# [proof->req~clafer-compile-groups~1]
law group_owner_eq:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +p: Groups.GroupId(ast,root_fallback)
  ({Groups.complete_owner(ast,root_fallback,Inr{p}) ==
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p) :
    Occurrence.At(ast)})

# [proof->req~clafer-compile-groups~1]
law group_context_eq:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +p: Groups.GroupId(ast,root_fallback)
  ({Support.bound_vertex(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p),
      Support.context(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),
        Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p))) ==
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),p) :
    Occurrence.At(ast)})

# [proof->req~clafer-compile-formulas~1]
law promote_embed:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +attachments: CompileInput.Attachments(ast)
  for +f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>
  ({Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Compile.embed_builtin_formula(ast,root_fallback,attachments,f)) ==
    Groups.embed_group_builtin(ast,root_fallback,attachments,f) :
    Formula.Code<Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>})

# [proof->req~clafer-gluing-declarations~1]
law group_label_unlabel:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  (Graph.Same(Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Graph.compose(Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Groups.group_label(ast,root_fallback),Groups.group_unlabel(ast,root_fallback)),
    Graph.identity(Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>)))

# [proof->req~clafer-gluing-formalcd~1]
law complete_defaults:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  (DefaultsDescent.Source(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Groups.CompleteFormulaId(ast,root_fallback),
    Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Groups.group_vocab_arity(ast,root_fallback,attachments),
    Extension.include(Groups.GroupExtraSymbol(ast,root_fallback)),
    Registry.Id,
    CompileFamily.family_code(ast,root_fallback),
    CompileFamily.roles_code(ast,root_fallback),
    CompileLabels.labels_code(ast,root_fallback),
    Groups.group_annotations(ast,root_fallback),
    Groups.group_image_code(ast,root_fallback),
    Groups.complete_bank(ast,root_fallback,hnodup,attachments),
    Groups.group_vocabulary_code(ast,root_fallback,attachments)))

# [proof->req~clafer-compile-groups~1]
# [proof->req~clafer-gluing-formalcd~1]
law glued_groups_well_formed:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +attachments: CompileInput.Attachments(ast)
  for input: CompileInput.Input<ast>
  (Groups.GluedGroupsDiagram(ast,root_fallback,attachments))

# [proof->req~clafer-gluing-declarations~1]
law glued_declarations_to:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +sym: Groups.GroupSymbols(ast,root_fallback)
  for +b: Graph.Code<Groups.GroupVocabVertices(ast,root_fallback,attachments)(sym),
    Groups.GroupVocabEdges(ast,root_fallback,attachments)(sym),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>
  for mem: BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Groups.CompleteFormulaId(ast,root_fallback),
    Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Groups.glued_bank_code(ast,root_fallback,hnodup,attachments),sym,b)
  (Either<
    (&q: Compile.FormulaId(ast,root_fallback) ->
      Formula.Same(Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Formula.translate(Groups.GroupSymbols(ast,root_fallback),
          Groups.GroupVocabVertices(ast,root_fallback,attachments),
          Groups.GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            Compile.formula_at(ast,root_fallback,hnodup,attachments,q)),
          Groups.group_label(ast,root_fallback)),
        Formula.Formula{sym,b})),
    (&p: Groups.GroupId(ast,root_fallback) ->
      Formula.Same(Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Formula.translate(Groups.GroupSymbols(ast,root_fallback),
          Groups.GroupVocabVertices(ast,root_fallback,attachments),
          Groups.GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Groups.generated_group(ast,root_fallback,attachments,p),
          Groups.group_label(ast,root_fallback)),
        Formula.Formula{sym,b}))>)

# [proof->req~clafer-gluing-declarations~1]
law glued_declarations_of:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +sym: Groups.GroupSymbols(ast,root_fallback)
  for +b: Graph.Code<Groups.GroupVocabVertices(ast,root_fallback,attachments)(sym),
    Groups.GroupVocabEdges(ast,root_fallback,attachments)(sym),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>
  for dec: Either<
    (&q: Compile.FormulaId(ast,root_fallback) ->
      Formula.Same(Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Formula.translate(Groups.GroupSymbols(ast,root_fallback),
          Groups.GroupVocabVertices(ast,root_fallback,attachments),
          Groups.GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
            FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
            Compile.formula_at(ast,root_fallback,hnodup,attachments,q)),
          Groups.group_label(ast,root_fallback)),
        Formula.Formula{sym,b})),
    (&p: Groups.GroupId(ast,root_fallback) ->
      Formula.Same(Groups.GroupSymbols(ast,root_fallback),
        Groups.GroupVocabVertices(ast,root_fallback,attachments),
        Groups.GroupVocabEdges(ast,root_fallback,attachments),
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Formula.translate(Groups.GroupSymbols(ast,root_fallback),
          Groups.GroupVocabVertices(ast,root_fallback,attachments),
          Groups.GroupVocabEdges(ast,root_fallback,attachments),
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Occurrence.At(ast),
          FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
          Groups.generated_group(ast,root_fallback,attachments,p),
          Groups.group_label(ast,root_fallback)),
        Formula.Formula{sym,b}))>
  (BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Groups.CompleteFormulaId(ast,root_fallback),
    Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Groups.glued_bank_code(ast,root_fallback,hnodup,attachments),sym,b))

# [proof->req~clafer-compile-groups~1]
law glued_group_declared:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +p: Groups.GroupId(ast,root_fallback)
  (Groups.GluedGroupDeclared(ast,root_fallback,hnodup,attachments,p))

# [proof->req~clafer-compile-groups~1]
law original_satisfaction_to:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type
  for +m: Graph.Code<Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>>
  for +f: Formula.Code<Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
    Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>
  for sat: FormulaSatisfaction.At(Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Groups.group_meaning(ast,root_fallback,attachments,U,authored),m,
    Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f))
  (FormulaSatisfaction.At(Compile.Symbols(ast),
    Compile.VocabVertices(ast,attachments),
    Compile.VocabEdges(ast,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Groups.orig_meaning(ast,attachments,U,authored),m,f))

# [proof->req~clafer-compile-groups~1]
law original_satisfaction_of:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type
  for +m: Graph.Code<Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>>
  for +f: Formula.Code<Compile.Symbols(ast),Compile.VocabVertices(ast,attachments),Compile.VocabEdges(ast,attachments),
    Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>>
  for sat: FormulaSatisfaction.At(Compile.Symbols(ast),
    Compile.VocabVertices(ast,attachments),
    Compile.VocabEdges(ast,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Groups.orig_meaning(ast,attachments,U,authored),m,f)
  (FormulaSatisfaction.At(Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Groups.group_meaning(ast,root_fallback,attachments,U,authored),m,
    Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,f)))

# [proof->req~clafer-compile-groups~1]
# [proof->req~clafer-gluing-declarations~1]
law glued_model_to:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for -OmegaV: Data
  for -OmegaE: Data
  for -meaning: @p: Groups.GroupSymbols(ast,root_fallback) ->
    @b: Graph.Code<Groups.GroupVocabVertices(ast,root_fallback,attachments)(p),
      Groups.GroupVocabEdges(ast,root_fallback,attachments)(p),OmegaV,OmegaE> -> Type
  for +m: Graph.Code<Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    OmegaV,OmegaE>
  for hm1: Model.IsModel(Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Groups.group_vocab_arity(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    OmegaV,OmegaE,
    Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      Groups.group_image_code(ast,root_fallback)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Groups.CompleteFormulaId(ast,root_fallback),
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Groups.glued_bank_code(ast,root_fallback,hnodup,attachments)),
    meaning,m)
  for hm2: Model.IsModel(Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Groups.group_vocab_arity(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    OmegaV,OmegaE,
    Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      Groups.group_image_code(ast,root_fallback)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Groups.CompleteFormulaId(ast,root_fallback),
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Groups.glued_bank_code(ast,root_fallback,hnodup,attachments)),
    meaning,m)
  ((@+q: Compile.FormulaId(ast,root_fallback) ->
    FormulaSatisfaction.At(Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE,meaning,
      Graph.compose(Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        OmegaV,OmegaE,Groups.group_label(ast,root_fallback),m),
      Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Compile.formula_at(ast,root_fallback,hnodup,attachments,q)))) &
   (@+p: Groups.GroupId(ast,root_fallback) ->
    FormulaSatisfaction.At(Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE,meaning,
      Graph.compose(Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        OmegaV,OmegaE,Groups.group_label(ast,root_fallback),m),
      Groups.generated_group(ast,root_fallback,attachments,p))))

# [proof->req~clafer-compile-groups~1]
# [proof->req~clafer-gluing-declarations~1]
law glued_model_of:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for -OmegaV: Data
  for -OmegaE: Data
  for -meaning: @p: Groups.GroupSymbols(ast,root_fallback) ->
    @b: Graph.Code<Groups.GroupVocabVertices(ast,root_fallback,attachments)(p),
      Groups.GroupVocabEdges(ast,root_fallback,attachments)(p),OmegaV,OmegaE> -> Type
  for ext: Diagram.Extensional(Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    OmegaV,OmegaE,meaning)
  for +m: Graph.Code<Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    OmegaV,OmegaE>
  for sat_orig: @+q: Compile.FormulaId(ast,root_fallback) ->
    FormulaSatisfaction.At(Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE,meaning,
      Graph.compose(Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        OmegaV,OmegaE,Groups.group_label(ast,root_fallback),m),
      Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Compile.formula_at(ast,root_fallback,hnodup,attachments,q)))
  for sat_grp: @+p: Groups.GroupId(ast,root_fallback) ->
    FormulaSatisfaction.At(Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      OmegaV,OmegaE,meaning,
      Graph.compose(Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        OmegaV,OmegaE,Groups.group_label(ast,root_fallback),m),
      Groups.generated_group(ast,root_fallback,attachments,p))
  (Model.IsModel(Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Groups.group_vocab_arity(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    OmegaV,OmegaE,
    Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      Groups.group_image_code(ast,root_fallback)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Groups.CompleteFormulaId(ast,root_fallback),
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Groups.glued_bank_code(ast,root_fallback,hnodup,attachments)),
    meaning,m))

# ============================================================================
# Section 3: Relational Group Semantics, Certificate & Descended Model Iff
# ============================================================================

# [proof->req~clafer-compile-groups~1]
law head_relation_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +c: Index.At(n)
  for +present: Slots.Enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,c)))
  for +x: U
  for +y: U
  for +e: FamOcc.MapId<Index.At(n),Core.core_family(n,m)>
  for +he: {e == FamOcc.Ordinary{c,Family.MapBox{Slots.HeadMap{present}}} : FamOcc.MapId<Index.At(n),Core.core_family(n,m)>}
  for mem: Structural.Member<Pair.LinkPair<U,U>,
    Normalization.ambient_vertex(U,Interpret.interpret_edge(n,U,m,s,e)),Pair.LinkPair{x,y}>
  (Structural.InContains(n,U,s,c,x,y))

# [proof->req~clafer-compile-groups~1]
law head_relation_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for typed: Structural.Typed(n,U,m,s)
  for +c: Index.At(n)
  for +present: Slots.Enabled(FamilyRef.present(Index.At(n),Core.row_parent(n,m,c)))
  for +x: U
  for +y: U
  for +e: FamOcc.MapId<Index.At(n),Core.core_family(n,m)>
  for +he: {e == FamOcc.Ordinary{c,Family.MapBox{Slots.HeadMap{present}}} : FamOcc.MapId<Index.At(n),Core.core_family(n,m)>}
  for +hcont: Structural.InContains(n,U,s,c,x,y)
  (Structural.Member<Pair.LinkPair<U,U>,
    Normalization.ambient_vertex(U,Interpret.interpret_edge(n,U,m,s,e)),Pair.LinkPair{x,y}>)

# [proof->req~clafer-compile-groups~1]
law objects_interpret_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +p: Index.At(n)
  for +x: U
  for +y: U
  for obj: Support.Objects(Index.At(n),U,Core.core_family(n,m),p,Semantics.core_group_diagram(n,U,m,s,p),x,y)
  (Support.ChildObjects(n,U,Core.core_family(n,m),s,p,x,y))

# [proof->req~clafer-compile-groups~1]
law objects_interpret_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for typed: Structural.Typed(n,U,m,s)
  for +p: Index.At(n)
  for +x: U
  for +y: U
  for ch: Support.ChildObjects(n,U,Core.core_family(n,m),s,p,x,y)
  (Support.Objects(Index.At(n),U,Core.core_family(n,m),p,Semantics.core_group_diagram(n,U,m,s,p),x,y))

# [proof->req~clafer-compile-groups~1]
law raw_satisfies_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +gid: Support.Id<Index.At(n),Core.core_family(n,m)>
  for bct: Semantics.BatchChildTyped(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))
  for raw: Support.raw_meaning(Index.At(n),U,Core.core_family(n,m),gid,
    Semantics.core_group_diagram(n,U,m,s,Support.id_val(Index.At(n),Core.core_family(n,m),gid)))
  (Support.Holds(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid)))

# [proof->req~clafer-compile-groups~1]
law raw_satisfies_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +gid: Support.Id<Index.At(n),Core.core_family(n,m)>
  for bct: Semantics.BatchChildTyped(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))
  for holds: Support.Holds(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))
  (Support.raw_meaning(Index.At(n),U,Core.core_family(n,m),gid,
    Semantics.core_group_diagram(n,U,m,s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))))

# [proof->req~clafer-compile-groups~1]
law satisfies_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +gid: Support.Id<Index.At(n),Core.core_family(n,m)>
  for bct: Semantics.BatchChildTyped(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))
  for holds: Support.Holds(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))
  (DPGSemantics.CodeSatisfies(
    Support.Id<Index.At(n),Core.core_family(n,m)>,
    Support.id_vertices(Index.At(n),Core.core_family(n,m)),
    Support.id_edges(Index.At(n),Core.core_family(n,m)),
    Index.At(n),
    FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Support.meaning(Index.At(n),U,Core.core_family(n,m)),
    gid,
    Support.binding_code(Index.At(n),Core.core_family(n,m),Support.id_val(Index.At(n),Core.core_family(n,m),gid)),
    Interpret.interpret_code(n,U,m,s)))

# [proof->req~clafer-compile-groups~1]
law cert_satisfies_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +gid: Support.Id<Index.At(n),Core.core_family(n,m)>
  for bct: Semantics.BatchChildTyped(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))
  for cert: Semantics.Certificate<Index.At(n),U,Core.core_family(n,m),gid,
    Semantics.core_group_diagram(n,U,m,s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))>
  (Support.Holds(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid)))

# [proof->req~clafer-compile-groups~1]
law cert_satisfies_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +gid: Support.Id<Index.At(n),Core.core_family(n,m)>
  for bct: Semantics.BatchChildTyped(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))
  for holds: Support.Holds(n,U,Core.core_family(n,m),s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))
  (Semantics.Certificate<Index.At(n),U,Core.core_family(n,m),gid,
    Semantics.core_group_diagram(n,U,m,s,Support.id_val(Index.At(n),Core.core_family(n,m),gid))>)

# [proof->req~clafer-compile-groups~1]
law finite_bounds_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +p: Index.At(n)
  for holds: Support.Holds(n,U,Core.core_family(n,m),s,p)
  for +x: U
  for +k: Nat
  for e1: BatchedIso.Iso<Unit,Unit,
    Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
    Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
    Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))>
  for e2: BatchedIso.Iso<Unit,Unit,
    Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
    Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
    Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))>
  for hx: Structural.InHead(n,U,s,p,x)
  (AbstractMultiplicity.CountInRange(Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),k))

# [proof->req~clafer-compile-groups~1]
law finite_bounds_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +p: Index.At(n)
  for cnts: @+x: U -> Structural.InHead(n,U,s,p,x) ->
    (&k: Nat ->
      (BatchedIso.Iso<Unit,Unit,
        Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
        Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
        Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))> &
       (BatchedIso.Iso<Unit,Unit,
         Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>,Index.At(k),U,Index.At(k),
         Embedding.point(Support.ChildObjectsFiber<n,U,Core.core_family(n,m),s,p,x>),Embedding.point(Index.At(k)),
         Support.child_objects_key(n,U,Core.core_family(n,m),s,p,x),Fn.identity(Index.At(k))> &
        AbstractMultiplicity.CountInRange(Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),k))))
  (Support.Holds(n,U,Core.core_family(n,m),s,p))

# [proof->req~clafer-compile-groups~1]
law direct_child_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +p: Index.At(n)
  for no_inherited: @+a: Index.At(n) -> Support.Ancestor<Index.At(n),Core.core_family(n,m),p,a> ->
    ({a == p : Index.At(n)} -> Empty) ->
    @+c: Index.At(n) -> {Core.row_parent(n,m,c) == Some{a} : Maybe<&2,Index.At(n)>} -> Empty
  for +x: U
  for +y: U
  for ch: Support.ChildObjects(n,U,Core.core_family(n,m),s,p,x,y)
  (Semantics.DirectChild(n,U,m,s,p,x,y))

# [proof->req~clafer-compile-groups~1]
law direct_child_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +p: Index.At(n)
  for +x: U
  for +y: U
  for dc: Semantics.DirectChild(n,U,m,s,p,x,y)
  (Support.ChildObjects(n,U,Core.core_family(n,m),s,p,x,y))

# [proof->req~clafer-compile-groups~1]
law empty_children:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +p: Index.At(n)
  for is_empty: Support.Child<Index.At(n),Core.core_family(n,m),p> -> Empty
  for +x: U
  for +y: U
  for ch: Support.ChildObjects(n,U,Core.core_family(n,m),s,p,x,y)
  (Empty)

# [proof->req~clafer-compile-groups~1]
law empty_holds_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +p: Index.At(n)
  for is_empty1: @+x: U -> Support.Child<Index.At(n),Core.core_family(n,m),p> -> Empty
  for is_empty2: @+x: U -> Support.Child<Index.At(n),Core.core_family(n,m),p> -> Empty
  for holds: Support.Holds(n,U,Core.core_family(n,m),s,p)
  (@+x: U -> Structural.InHead(n,U,s,p,x) ->
    AbstractMultiplicity.CountInRange(Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),0n))

# [proof->req~clafer-compile-groups~1]
law empty_holds_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +p: Index.At(n)
  for is_empty1: @+x: U -> Support.Child<Index.At(n),Core.core_family(n,m),p> -> Empty
  for is_empty2: @+x: U -> Support.Child<Index.At(n),Core.core_family(n,m),p> -> Empty
  for cnts: @+x: U -> Structural.InHead(n,U,s,p,x) ->
    AbstractMultiplicity.CountInRange(Defaults.group_range(Syntax.effective_group(Family.group(Index.At(n),Core.row_at(n,m,p)))),0n)
  (Support.Holds(n,U,Core.core_family(n,m),s,p))

# [proof->req~clafer-gluing-declarations~1]
law descend_groups_reduct:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for -U: Data
  for +s: Structural.Configuration<Core.entry_count(ast),U>
  (Graph.Same(
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Graph.compose(
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_label(ast,root_fallback),
      Semantics.descend_groups(ast,root_fallback,U,s)),
    Bridge.interpret_ast_code(ast,root_fallback,U,s)))

# [proof->req~clafer-compile-groups~1]
law generated_group_cert_to:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for -U: Data
  for +s: Structural.Configuration<Core.entry_count(ast),U>
  for +gid: Groups.GroupId(ast,root_fallback)
  for bct: Semantics.BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))
  for cert: Semantics.Certificate<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),gid,
    Semantics.ast_group_diagram(ast,root_fallback,U,s,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))>
  (Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)))

# [proof->req~clafer-compile-groups~1]
law generated_group_of:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type
  for +s: Structural.Configuration<Core.entry_count(ast),U>
  for +gid: Groups.GroupId(ast,root_fallback)
  for bct: Semantics.BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))
  for holds: Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))
  (FormulaSatisfaction.At(
    Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Groups.group_meaning(ast,root_fallback,attachments,U,authored),
    Bridge.interpret_ast_code(ast,root_fallback,U,s),
    Groups.generated_group(ast,root_fallback,attachments,gid)))

# [proof->req~clafer-compile-groups~1]
law glued_group_of:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type
  for +s: Structural.Configuration<Core.entry_count(ast),U>
  for +m: Graph.Code<Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,Vertex.Code<U>,Arrow.Code<U>>
  for realizes: Graph.Same(
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Graph.compose(
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_label(ast,root_fallback),m),
    Bridge.interpret_ast_code(ast,root_fallback,U,s))
  for +gid: Groups.GroupId(ast,root_fallback)
  for bct: Semantics.BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))
  for holds: Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))
  (FormulaSatisfaction.At(
    Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Groups.group_meaning(ast,root_fallback,attachments,U,authored),
    m,
    Formula.translate(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Groups.generated_group(ast,root_fallback,attachments,gid),
      Groups.group_label(ast,root_fallback))))

# [proof->req~clafer-compile-groups~1]
law glued_group_cert_to:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for -U: Data
  for +s: Structural.Configuration<Core.entry_count(ast),U>
  for +m: Graph.Code<Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,Vertex.Code<U>,Arrow.Code<U>>
  for +gid: Groups.GroupId(ast,root_fallback)
  for same: Graph.Same(
    Support.id_vertices(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid),
    Support.id_edges(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid),
    Vertex.Code<U>,Arrow.Code<U>,
    Semantics.glued_group_diagram(ast,root_fallback,U,m,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    Semantics.ast_group_diagram(ast,root_fallback,U,s,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)))
  for hs_ctx: Semantics.HeadSame(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid),
    Semantics.ast_group_diagram(ast,root_fallback,U,s,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    Semantics.glued_group_diagram(ast,root_fallback,U,m,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)))
  for hs_forth: Semantics.HeadSame(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid),
    Semantics.glued_group_diagram(ast,root_fallback,U,m,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    Semantics.ast_group_diagram(ast,root_fallback,U,s,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)))
  for hs_back: Semantics.HeadSame(Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid),
    Semantics.ast_group_diagram(ast,root_fallback,U,s,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)),
    Semantics.glued_group_diagram(ast,root_fallback,U,m,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)))
  for bct: Semantics.BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))
  for cert: Semantics.Certificate<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),gid,
    Semantics.glued_group_diagram(ast,root_fallback,U,m,Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))>
  (Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)))

# [proof->req~clafer-compile-groups~1]
law descended_group_of:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type
  for +s: Structural.Configuration<Core.entry_count(ast),U>
  for +gid: Groups.GroupId(ast,root_fallback)
  for bct: Semantics.BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))
  for holds: Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))
  (FormulaSatisfaction.At(
    Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Groups.group_meaning(ast,root_fallback,attachments,U,authored),
    Semantics.descend_groups(ast,root_fallback,U,s),
    Formula.translate(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Groups.generated_group(ast,root_fallback,attachments,gid),
      Groups.group_label(ast,root_fallback))))

# [proof->req~clafer-compile-groups~1]
law descended_group_cert_to:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for -U: Data
  for +s: Structural.Configuration<Core.entry_count(ast),U>
  for +gid: Groups.GroupId(ast,root_fallback)
  for bct: Semantics.BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))
  for cert: Semantics.Certificate<Occurrence.At(ast),U,CompileFamily.family_code(ast,root_fallback),gid,
    Semantics.glued_group_diagram(ast,root_fallback,U,Semantics.descend_groups(ast,root_fallback,U,s),
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))>
  (Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
    Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid)))

# [proof->req~clafer-gluing-declarations~1]
# [proof->req~clafer-compile-groups~1]
law descended_model_to:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type
  for authored_ext1: Diagram.Extensional(CompileInput.ConstraintId<ast>,
    Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
    Vertex.Code<U>,Arrow.Code<U>,authored)
  for authored_ext2: Diagram.Extensional(CompileInput.ConstraintId<ast>,
    Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
    Vertex.Code<U>,Arrow.Code<U>,authored)
  for +s: Structural.Configuration<Core.entry_count(ast),U>
  for hm1: Model.IsModel(
    Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Groups.group_vocab_arity(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      Groups.group_image_code(ast,root_fallback)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Groups.CompleteFormulaId(ast,root_fallback),
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Groups.glued_bank_code(ast,root_fallback,hnodup,attachments)),
    Groups.group_meaning(ast,root_fallback,attachments,U,authored),
    Semantics.descend_groups(ast,root_fallback,U,s))
  for hm2: Model.IsModel(
    Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Groups.group_vocab_arity(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      Groups.group_image_code(ast,root_fallback)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Groups.CompleteFormulaId(ast,root_fallback),
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Groups.glued_bank_code(ast,root_fallback,hnodup,attachments)),
    Groups.group_meaning(ast,root_fallback,attachments,U,authored),
    Semantics.descend_groups(ast,root_fallback,U,s))
  ((@+q: Compile.FormulaId(ast,root_fallback) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      Bridge.interpret_ast_code(ast,root_fallback,U,s),
      Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Compile.formula_at(ast,root_fallback,hnodup,attachments,q)))) &
   (@+gid: Groups.GroupId(ast,root_fallback) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      Bridge.interpret_ast_code(ast,root_fallback,U,s),
      Groups.generated_group(ast,root_fallback,attachments,gid))))

# [proof->req~clafer-gluing-declarations~1]
# [proof->req~clafer-compile-groups~1]
law descended_model_of:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type
  for authored_ext1: Diagram.Extensional(CompileInput.ConstraintId<ast>,
    Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
    Vertex.Code<U>,Arrow.Code<U>,authored)
  for authored_ext2: Diagram.Extensional(CompileInput.ConstraintId<ast>,
    Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
    Vertex.Code<U>,Arrow.Code<U>,authored)
  for authored_ext3: Diagram.Extensional(CompileInput.ConstraintId<ast>,
    Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
    Vertex.Code<U>,Arrow.Code<U>,authored)
  for +s: Structural.Configuration<Core.entry_count(ast),U>
  for sat_orig: @+q: Compile.FormulaId(ast,root_fallback) ->
    FormulaSatisfaction.At(
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_meaning(ast,root_fallback,attachments,U,authored),
      Bridge.interpret_ast_code(ast,root_fallback,U,s),
      Groups.promote(ast,root_fallback,attachments,Occurrence.At(ast),
        FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
        Compile.formula_at(ast,root_fallback,hnodup,attachments,q)))
  for bcts: @+gid: Groups.GroupId(ast,root_fallback) ->
    Semantics.BatchChildTyped(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))
  for holds_grp: @+gid: Groups.GroupId(ast,root_fallback) ->
    Support.Holds(Core.entry_count(ast),U,CompileFamily.family_code(ast,root_fallback),s,
      Support.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback),gid))
  (Model.IsModel(
    Groups.GroupSymbols(ast,root_fallback),
    Groups.GroupVocabVertices(ast,root_fallback,attachments),
    Groups.GroupVocabEdges(ast,root_fallback,attachments),
    Groups.group_vocab_arity(ast,root_fallback,attachments),
    Occurrence.At(ast),
    FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
    Vertex.Code<U>,Arrow.Code<U>,
    Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      CompileFamily.family_code(ast,root_fallback),
      CompileFamily.roles_code(ast,root_fallback),
      Groups.group_image_code(ast,root_fallback)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),
      FamOcc.MapId<Occurrence.At(ast),CompileFamily.family_code(ast,root_fallback)>,
      Groups.CompleteFormulaId(ast,root_fallback),
      Groups.GroupSymbols(ast,root_fallback),
      Groups.GroupVocabVertices(ast,root_fallback,attachments),
      Groups.GroupVocabEdges(ast,root_fallback,attachments),
      Groups.glued_bank_code(ast,root_fallback,hnodup,attachments)),
    Groups.group_meaning(ast,root_fallback,attachments,U,authored),
    Semantics.descend_groups(ast,root_fallback,U,s)))

# ============================================================================
# Section 4: Concrete Witnesses, Single-Site Candidate Gate & Observations
# ============================================================================

# [proof->req~clafer-compile-groups~1]
law empty_no_support_arrows:
  for +gc: Syntax.GroupCard
  for e: Support.Edge<Occurrence.At(Source.empty_ast(gc)),
    CompileFamily.family_code(Source.empty_ast(gc),Source.e0()),Source.e0()>
  (Empty)

# [proof->req~clafer-compile-groups~1]
law empty_no_role_maps:
  for +gc: Syntax.GroupCard
  for m: FamOcc.MapId<Occurrence.At(Source.empty_ast(gc)),
    CompileFamily.family_code(Source.empty_ast(gc),Source.e0())>
  (Empty)

# [proof->req~clafer-compile-groups~1]
law candidate_selected_optional_fibers:
  (Fixture.AllChildrenOptional(2n,Candidate.selected_config()))

# [proof->req~clafer-compile-groups~1]
law candidate_selected_exact:
  (Fixture.OverlapGluedSat(Candidate.preserve_shared_identity()))

# [itest->req~clafer-compile-groups~1]
law observations:
  ({Comparison.main() ==
    [1n,1n,1n,0n,1n,1n,1n,0n,0n,1n,1n,1n,1n,1n,1n,0n,0n,1n,0n,1n,1n,0n,1n,1n,0n,1n,1n,0n,1n,0n,1n,1n,1n,1n,1n] :
    List<&2,Nat>})
