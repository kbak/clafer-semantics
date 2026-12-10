import Base
import ./Fan.bend as Fan
import ./Bank.bend as Bank
import ./Semantics.bend as Semantics
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../inherited_realization/Core.bend as InhCore
import ../compile_groups/Support.bend as GroupSupport
import ../compile_groups/Groups.bend as Groups
import ../compile_groups/Semantics.bend as GroupSemantics
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Bridge.bend as Bridge
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/Labels.bend as CompileLabels
import ../compile_basic/Compile.bend as Compile
import ../syntax/Context.bend as Context
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bank.bend as FormulaBank
import ../mcs_gluing/Code.bend as Gluing
import ../mcs_descent/Defaults.bend as DefaultsDescent
import ../mcs_origins/Registry.bend as Registry
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §5.5, §6.2.3–5, B.4–B.5 and Appendices 5–6 (Clafer.Compile.Realization):
# constructive direct-subtype fan bindings, built-in cover/disjoint formulas,
# realized ordinary-field group declarations, complete realized bank and FormalCD
# gluing retaining #65 augmentation, model descent and reflection, whole-model
# correspondence, single-site candidate gate, and executable observation agreement.

# ============================================================================
# Section 1: Fan Bindings & Built-in Cover/Disjoint Formulas (Fan.bend)
# ============================================================================

# [proof->req~clafer-compile-realization~1]
law fan_binding_valid:
  for +n: Nat
  for +fam: Family.Code<Index.At(n)>
  for +tab: Fan.SuperTable(n,fam)
  for +d: Index.At(n)
  (Graph.Valid(Arity.Fan<Index.At(Fan.member_count(n,fam,tab,d))>,Index.At(Fan.member_count(n,fam,tab,d)),
    Index.At(n),FamOcc.MapId<Index.At(n),fam>,
    Arity.fan_in(Fan.member_count(n,fam,tab,d)),
    Roles.graph(Index.At(n),Index.At(n),fam,Canonical.code(Index.At(n),fam)),
    Fan.fan_binding(n,fam,tab,d)))

# [proof->req~clafer-compile-realization~1]
law cover_formula_valid:
  for +n: Nat
  for +fam: Family.Code<Index.At(n)>
  for +tab: Fan.SuperTable(n,fam)
  for +d: Index.At(n)
  (Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
    Index.At(n),FamOcc.MapId<Index.At(n),fam>,
    Roles.graph(Index.At(n),Index.At(n),fam,Canonical.code(Index.At(n),fam)),
    Fan.cover_formula(n,fam,tab,d)))

# [proof->req~clafer-compile-realization~1]
law disjoint_formula_valid:
  for +n: Nat
  for +fam: Family.Code<Index.At(n)>
  for +tab: Fan.SuperTable(n,fam)
  for +d: Index.At(n)
  (Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
    Index.At(n),FamOcc.MapId<Index.At(n),fam>,
    Roles.graph(Index.At(n),Index.At(n),fam,Canonical.code(Index.At(n),fam)),
    Fan.disjoint_formula(n,fam,tab,d)))

# [proof->req~clafer-compile-realization~1]
law cover_to:
  for +n: Nat
  for -U: Data
  for +eff: EffCore.Core<n>
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  for sat: FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
    Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>,Vertex.Code<U>,Arrow.Code<U>,
    Concrete.Meaning(U),Interpret.interpret_code(n,U,eff,s),Fan.core_cover_formula(n,eff,d))
  (Structural.AbstractCoverAt(n,U,eff,s,d))

# [proof->req~clafer-compile-realization~1]
law cover_of:
  for +n: Nat
  for -U: Data
  for +eff: EffCore.Core<n>
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  for adms: Structural.Copies(4n,Structural.Admitted(n,U,s))
  for cov: Structural.AbstractCoverAt(n,U,eff,s,d)
  (FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
    Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>,Vertex.Code<U>,Arrow.Code<U>,
    Concrete.Meaning(U),Interpret.interpret_code(n,U,eff,s),Fan.core_cover_formula(n,eff,d)))

# [proof->req~clafer-compile-realization~1]
law disjoint_to:
  for +n: Nat
  for -U: Data
  for +eff: EffCore.Core<n>
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  for inh: Structural.Inherits(n,U,eff,s)
  for cert: Fan.DisjointCert<U,Fan.core_member_count(n,eff,d),
    Graph.compose(Arity.Fan<Index.At(Fan.core_member_count(n,eff,d))>,Index.At(Fan.core_member_count(n,eff,d)),
      Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>,Vertex.Code<U>,Arrow.Code<U>,
      Fan.core_fan_binding(n,eff,d),Interpret.interpret_code(n,U,eff,s))>
  (Structural.AbstractDisjointAt(n,U,eff,s,d))

# [proof->req~clafer-compile-realization~1]
law disjoint_of:
  for +n: Nat
  for -U: Data
  for +eff: EffCore.Core<n>
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  for adms: Structural.Copies(4n,Structural.Admitted(n,U,s))
  for disj: Structural.AbstractDisjointAt(n,U,eff,s,d)
  (FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
    Index.At(n),FamOcc.MapId<Index.At(n),EffCore.core_family(n,eff)>,Vertex.Code<U>,Arrow.Code<U>,
    Concrete.Meaning(U),Interpret.interpret_code(n,U,eff,s),Fan.core_disjoint_formula(n,eff,d)))

# ============================================================================
# Section 2: Realized Bank, Gluing, Descent & Model Reflection (Bank.bend)
# ============================================================================

# [proof->req~clafer-compile-realization~1]
law bank_admitted:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  (FormulaBank.Admission(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Bank.RealizedFormulaId<ast,rf>,
    Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    Bank.realized_vocab_arity(ast,rf,attachments),
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
    Bank.realized_bank(ast,rf,hnodup,attachments)))

# [proof->req~clafer-compile-realization~1]
law declarations_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +sym: Bank.RealizedSymbols(ast,rf)
  for +b: Graph.Code<Bank.RealizedVocabVertices(ast,rf,attachments)(sym),
    Bank.RealizedVocabEdges(ast,rf,attachments)(sym),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf)>
  for mem: BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Bank.RealizedFormulaId<ast,rf>,
    Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    Bank.realized_bank(ast,rf,hnodup,attachments),sym,b)
  (Bank.RealizedDecomposition(ast,rf,hnodup,attachments,sym,b))

# [proof->req~clafer-compile-realization~1]
law declarations_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +sym: Bank.RealizedSymbols(ast,rf)
  for +b: Graph.Code<Bank.RealizedVocabVertices(ast,rf,attachments)(sym),
    Bank.RealizedVocabEdges(ast,rf,attachments)(sym),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf)>
  for dec: Bank.RealizedDecomposition(ast,rf,hnodup,attachments,sym,b)
  (BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Bank.RealizedFormulaId<ast,rf>,
    Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    Bank.realized_bank(ast,rf,hnodup,attachments),sym,b))

# [proof->req~clafer-compile-realization~1]
law cover_declared:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +p: Bank.ExplicitId<ast,rf>
  (Bank.CoverDeclared(ast,rf,hnodup,attachments,p))

# [proof->req~clafer-compile-realization~1]
law disjoint_declared:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +p: Bank.ExplicitId<ast,rf>
  (Bank.DisjointDeclared(ast,rf,hnodup,attachments,p))

# [proof->req~clafer-compile-realization~1]
law field_declared:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +p: Bank.FieldId<ast,rf>
  (Bank.FieldDeclared(ast,rf,hnodup,attachments,p))

# [proof->req~clafer-compile-realization~1]
law defaults:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  (DefaultsDescent.Source(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
    Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Bank.RealizedFormulaId<ast,rf>,Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    Bank.realized_vocab_arity(ast,rf,attachments),
    Extension.include(Bank.RealizedExtraSymbol(ast,rf)),
    Registry.Id,
    CompileFamily.family_code(ast,rf),
    CompileFamily.roles_code(ast,rf),
    CompileLabels.labels_code(ast,rf),
    Groups.group_annotations(ast,rf),
    Groups.group_image_code(ast,rf),
    Bank.realized_bank(ast,rf,hnodup,attachments),
    Bank.realized_vocabulary_code(ast,rf,attachments)))

# [proof->req~clafer-compile-realization~1]
law glued_well_formed:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +attachments: CompileInput.Attachments(ast)
  for input: CompileInput.Input<ast>
  (Bank.GluedRealizedDiagram(ast,rf,attachments))

# [proof->req~clafer-compile-realization~1]
law glued_declarations_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +sym: Bank.RealizedSymbols(ast,rf)
  for +b: Graph.Code<Bank.RealizedVocabVertices(ast,rf,attachments)(sym),
    Bank.RealizedVocabEdges(ast,rf,attachments)(sym),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf)>
  for mem: BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Bank.RealizedFormulaId<ast,rf>,Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),Bank.RealizedVocabEdges(ast,rf,attachments),
    Bank.glued_bank_code(ast,rf,hnodup,attachments),sym,b)
  (Bank.GluedRealizedDecomposition(ast,rf,hnodup,attachments,sym,b))

# [proof->req~clafer-compile-realization~1]
law glued_declarations_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +sym: Bank.RealizedSymbols(ast,rf)
  for +b: Graph.Code<Bank.RealizedVocabVertices(ast,rf,attachments)(sym),
    Bank.RealizedVocabEdges(ast,rf,attachments)(sym),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf)>
  for dec: Bank.GluedRealizedDecomposition(ast,rf,hnodup,attachments,sym,b)
  (BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Bank.RealizedFormulaId<ast,rf>,Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),Bank.RealizedVocabEdges(ast,rf,attachments),
    Bank.glued_bank_code(ast,rf,hnodup,attachments),sym,b))

# [proof->req~clafer-compile-realization~1]
law descend_reduct:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for -U: Data
  for +s: Structural.Configuration<EffCore.entry_count(ast),U>
  (Graph.Same(
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Vertex.Code<U>,Arrow.Code<U>,
    Graph.compose(
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Groups.group_label(ast,rf),
      Bank.descend(ast,rf,U,s)),
    Bridge.interpret_ast_code(ast,rf,U,s)))

# [proof->req~clafer-compile-realization~1]
law original_satisfaction_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type
  for +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>
  for +f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
    Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>
  for sat: FormulaSatisfaction.At(Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Vertex.Code<U>,Arrow.Code<U>,
    Bank.realized_meaning(ast,rf,attachments,U,authored),m,
    Bank.promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),f))
  (FormulaSatisfaction.At(Groups.GroupSymbols(ast,rf),
    Groups.GroupVocabVertices(ast,rf,attachments),
    Groups.GroupVocabEdges(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Vertex.Code<U>,Arrow.Code<U>,
    Groups.group_meaning(ast,rf,attachments,U,authored),m,f))

# [proof->req~clafer-compile-realization~1]
law original_satisfaction_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),Vertex.Code<U>,Arrow.Code<U>> -> Type
  for +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),Vertex.Code<U>,Arrow.Code<U>>
  for +f: Formula.Code<Groups.GroupSymbols(ast,rf),Groups.GroupVocabVertices(ast,rf,attachments),
    Groups.GroupVocabEdges(ast,rf,attachments),Occurrence.At(ast),Groups.GroupMapId(ast,rf)>
  for sat: FormulaSatisfaction.At(Groups.GroupSymbols(ast,rf),
    Groups.GroupVocabVertices(ast,rf,attachments),
    Groups.GroupVocabEdges(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Vertex.Code<U>,Arrow.Code<U>,
    Groups.group_meaning(ast,rf,attachments,U,authored),m,f)
  (FormulaSatisfaction.At(Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Vertex.Code<U>,Arrow.Code<U>,
    Bank.realized_meaning(ast,rf,attachments,U,authored),m,
    Bank.promote(ast,rf,attachments,Occurrence.At(ast),Groups.GroupMapId(ast,rf),f)))

# [proof->req~clafer-compile-realization~1]
law glued_model_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for -OmegaV: Data
  for -OmegaE: Data
  for -meaning: @p: Bank.RealizedSymbols(ast,rf) ->
    @b: Graph.Code<Bank.RealizedVocabVertices(ast,rf,attachments)(p),
      Bank.RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type
  for +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>
  for hm: Model.IsModel(Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    Bank.realized_vocab_arity(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
    Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
      Groups.group_image_code(ast,rf)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Bank.RealizedFormulaId<ast,rf>,Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),Bank.RealizedVocabEdges(ast,rf,attachments),
      Bank.glued_bank_code(ast,rf,hnodup,attachments)),
    meaning,m)
  (Model.IsModel(Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    Bank.realized_vocab_arity(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Bank.RealizedFormulaId<ast,rf>,Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),Bank.RealizedVocabEdges(ast,rf,attachments),
      Bank.realized_bank(ast,rf,hnodup,attachments)),
    meaning,
    Graph.compose(Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Groups.group_label(ast,rf),m)))

# [proof->req~clafer-compile-realization~1]
law glued_model_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for -OmegaV: Data
  for -OmegaE: Data
  for -meaning: @p: Bank.RealizedSymbols(ast,rf) ->
    @b: Graph.Code<Bank.RealizedVocabVertices(ast,rf,attachments)(p),
      Bank.RealizedVocabEdges(ast,rf,attachments)(p),OmegaV,OmegaE> -> Type
  for ext: Diagram.Extensional(Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    OmegaV,OmegaE,meaning)
  for +m: Graph.Code<Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE>
  for hm: Model.IsModel(Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    Bank.realized_vocab_arity(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
    Roles.graph(Occurrence.At(ast),Occurrence.At(ast),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Bank.RealizedFormulaId<ast,rf>,Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),Bank.RealizedVocabEdges(ast,rf,attachments),
      Bank.realized_bank(ast,rf,hnodup,attachments)),
    meaning,
    Graph.compose(Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
      Groups.group_label(ast,rf),m))
  (Model.IsModel(Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    Bank.realized_vocab_arity(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),OmegaV,OmegaE,
    Gluing.graph(Occurrence.At(ast),Occurrence.At(ast),Context.DeclId,
      Groups.GroupMapId(ast,rf),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      CompileFamily.family_code(ast,rf),CompileFamily.roles_code(ast,rf),
      Groups.group_image_code(ast,rf)),
    BankCode.Member(Occurrence.At(ast),Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Bank.RealizedFormulaId<ast,rf>,Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),Bank.RealizedVocabEdges(ast,rf,attachments),
      Bank.glued_bank_code(ast,rf,hnodup,attachments)),
    meaning,m))

# ============================================================================
# Section 3: Field, Abstract, Bank, Correspondence & Whole-Model (Semantics.bend)
# ============================================================================

# [proof->req~clafer-compile-realization~1]
law field_cert_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for -U: Data
  for +s: Structural.Configuration<EffCore.entry_count(ast),U>
  for +p: Bank.FieldId<ast,rf>
  for bct: GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,
    CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p))
  for cert: Semantics.FieldCert<ast,rf,U,p,
    GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p))>
  (GroupSupport.Holds(EffCore.entry_count(ast),U,
    CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p)))

# [proof->req~clafer-compile-realization~1]
law field_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
      Vertex.Code<U>,Arrow.Code<U>> -> Type
  for +s: Structural.Configuration<EffCore.entry_count(ast),U>
  for +p: Bank.FieldId<ast,rf>
  for bct: GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,
    CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p))
  for holds: GroupSupport.Holds(EffCore.entry_count(ast),U,
    CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p))
  (FormulaSatisfaction.At(
    Bank.RealizedSymbols(ast,rf),
    Bank.RealizedVocabVertices(ast,rf,attachments),
    Bank.RealizedVocabEdges(ast,rf,attachments),
    Occurrence.At(ast),Groups.GroupMapId(ast,rf),
    Vertex.Code<U>,Arrow.Code<U>,
    Bank.realized_meaning(ast,rf,attachments,U,authored),
    Bridge.interpret_ast_code(ast,rf,U,s),
    Bank.field_formula(ast,rf,attachments,p)))

# [proof->req~clafer-compile-realization~1]
law abstract_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
      Vertex.Code<U>,Arrow.Code<U>> -> Type
  for +s: Structural.Configuration<EffCore.entry_count(ast),U>
  for inh: Structural.Inherits(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)
  for sat_cov: @+p: Bank.ExplicitId<ast,rf> ->
    FormulaSatisfaction.At(
      Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),
      Bank.RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Bank.realized_meaning(ast,rf,attachments,U,authored),
      Bridge.interpret_ast_code(ast,rf,U,s),
      Bank.abstract_formula(ast,rf,attachments,p,False{}))
  for certs_disj: @+p: Bank.ExplicitId<ast,rf> ->
    Fan.DisjointCert<U,Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)),
      Graph.compose(
        Arity.Fan<Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)))>,
        Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p))),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Vertex.Code<U>,Arrow.Code<U>,
        Fan.ast_fan_binding(ast,rf,Bank.explicit_val(ast,rf,p)),
        Bridge.interpret_ast_code(ast,rf,U,s))>
  (InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s))

# [proof->req~clafer-compile-realization~1]
law abstract_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
      Vertex.Code<U>,Arrow.Code<U>> -> Type
  for +s: Structural.Configuration<EffCore.entry_count(ast),U>
  for adms: Structural.Copies(4n,Structural.Admitted(EffCore.entry_count(ast),U,s))
  for abs: InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s)
  (@+p: Bank.ExplicitId<ast,rf> -> @+disjoint: Bool ->
    FormulaSatisfaction.At(
      Bank.RealizedSymbols(ast,rf),
      Bank.RealizedVocabVertices(ast,rf,attachments),
      Bank.RealizedVocabEdges(ast,rf,attachments),
      Occurrence.At(ast),Groups.GroupMapId(ast,rf),
      Vertex.Code<U>,Arrow.Code<U>,
      Bank.realized_meaning(ast,rf,attachments,U,authored),
      Bridge.interpret_ast_code(ast,rf,U,s),
      Bank.abstract_formula(ast,rf,attachments,p,disjoint)))

# [proof->req~clafer-compile-realization~1]
law bank_model_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
      Vertex.Code<U>,Arrow.Code<U>> -> Type
  for +s: Structural.Configuration<EffCore.entry_count(ast),U>
  for inh: Structural.Inherits(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)
  for certs_disj: @+p: Bank.ExplicitId<ast,rf> ->
    Fan.DisjointCert<U,Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)),
      Graph.compose(
        Arity.Fan<Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)))>,
        Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p))),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Vertex.Code<U>,Arrow.Code<U>,
        Fan.ast_fan_binding(ast,rf,Bank.explicit_val(ast,rf,p)),
        Bridge.interpret_ast_code(ast,rf,U,s))>
  for bcts_fld: @+p: Bank.FieldId<ast,rf> ->
    GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,
      CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p))
  for certs_fld: @+p: Bank.FieldId<ast,rf> ->
    Semantics.FieldCert<ast,rf,U,p,
      GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p))>
  for hm1: Semantics.RealizedBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s))
  for hm2: Semantics.RealizedBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s))
  (Semantics.CompleteBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s)) &
   (InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s) &
    (@+p: Bank.FieldId<ast,rf> ->
      GroupSupport.Holds(EffCore.entry_count(ast),U,
        CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p)))))

# [proof->req~clafer-compile-realization~1]
law bank_model_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
      Vertex.Code<U>,Arrow.Code<U>> -> Type
  for authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
    Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
    Vertex.Code<U>,Arrow.Code<U>,authored)
  for +s: Structural.Configuration<EffCore.entry_count(ast),U>
  for adms_abs: Structural.Copies(4n,Structural.Admitted(EffCore.entry_count(ast),U,s))
  for bcts_fld: @+p: Bank.FieldId<ast,rf> ->
    GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,
      CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p))
  for ho: Semantics.CompleteBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s))
  for ha: InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s)
  for hf: @+p: Bank.FieldId<ast,rf> ->
    GroupSupport.Holds(EffCore.entry_count(ast),U,
      CompileFamily.family_code(ast,rf),s,Bank.field_val(ast,rf,p))
  (Semantics.RealizedBankIsModel(ast,rf,hnodup,attachments,U,authored,Bridge.interpret_ast_code(ast,rf,U,s)))

# [proof->req~clafer-compile-realization~1]
law correspondence_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
      Vertex.Code<U>,Arrow.Code<U>> -> Type
  for +s: Structural.Configuration<EffCore.entry_count(ast),U>
  for selected: InhCore.Selected(EffCore.entry_count(ast),InhCore.of_ast(ast,rf))
  for typeds_main: Structural.Copies(5n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s))
  for typeds_p: Structural.Copies(12n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s))
  for typeds_r: Structural.Copies(12n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s))
  for adms: Structural.Copies(8n,Structural.Admitted(EffCore.entry_count(ast),U,s))
  for bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast),U,s)
  for bcts: @+d: Occurrence.At(ast) ->
    GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d)
  for certs_disj: @+p: Bank.ExplicitId<ast,rf> ->
    Fan.DisjointCert<U,Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)),
      Graph.compose(
        Arity.Fan<Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)))>,
        Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p))),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Vertex.Code<U>,Arrow.Code<U>,
        Fan.ast_fan_binding(ast,rf,Bank.explicit_val(ast,rf,p)),
        Bridge.interpret_ast_code(ast,rf,U,s))>
  for certs_fld: @+p: Bank.FieldId<ast,rf> ->
    Semantics.FieldCert<ast,rf,U,p,GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p))>
  for certs_grp: @+gid: Groups.GroupId(ast,rf) ->
    GroupSemantics.Certificate<Occurrence.At(ast),U,CompileFamily.family_code(ast,rf),gid,
      GroupSemantics.ast_group_diagram(ast,rf,U,s,
        GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid))>
  for hms_main: Structural.Copies(5n,Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)))
  for hms_p: Structural.Copies(6n,Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)))
  for hms_r: Structural.Copies(6n,Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)))
  for hm_inh: Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))
  for hm_auth: Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))
  for hm_cov: Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))
  (Bridge.LocalConditions(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
   (Semantics.AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s) &
    (InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s) &
     InhCore.Groups(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s))))

# [proof->req~clafer-compile-realization~1]
law correspondence_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
      Vertex.Code<U>,Arrow.Code<U>> -> Type
  for authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
    Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
    Vertex.Code<U>,Arrow.Code<U>,authored)
  for +s: Structural.Configuration<EffCore.entry_count(ast),U>
  for selected: InhCore.Selected(EffCore.entry_count(ast),InhCore.of_ast(ast,rf))
  for typeds: Structural.Copies(3n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s))
  for adms: Structural.Copies(13n,Structural.Admitted(EffCore.entry_count(ast),U,s))
  for bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast),U,s)
  for bdt1: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)
  for bdt2: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)
  for bcts: @+d: Occurrence.At(ast) ->
    GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d)
  for locs: Structural.Copies(4n,Bridge.LocalConditions(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s))
  for hc: Semantics.AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s)
  for ha: InhCore.Abstracts(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s)
  for hg: InhCore.Groups(EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s)
  (Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)))

# [proof->req~clafer-compile-realization~1]
law whole_model_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
      Vertex.Code<U>,Arrow.Code<U>> -> Type
  for +s: Structural.Configuration<EffCore.entry_count(ast),U>
  for selected: InhCore.Selected(EffCore.entry_count(ast),InhCore.of_ast(ast,rf))
  for typeds_main: Structural.Copies(5n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s))
  for typeds_p: Structural.Copies(12n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s))
  for typeds_r: Structural.Copies(12n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s))
  for adms: Structural.Copies(8n,Structural.Admitted(EffCore.entry_count(ast),U,s))
  for bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast),U,s)
  for bcts: @+d: Occurrence.At(ast) ->
    GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d)
  for certs_disj: @+p: Bank.ExplicitId<ast,rf> ->
    Fan.DisjointCert<U,Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)),
      Graph.compose(
        Arity.Fan<Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p)))>,
        Index.At(Fan.ast_member_count(ast,rf,Bank.explicit_val(ast,rf,p))),
        Occurrence.At(ast),Groups.GroupMapId(ast,rf),
        Vertex.Code<U>,Arrow.Code<U>,
        Fan.ast_fan_binding(ast,rf,Bank.explicit_val(ast,rf,p)),
        Bridge.interpret_ast_code(ast,rf,U,s))>
  for certs_fld: @+p: Bank.FieldId<ast,rf> ->
    Semantics.FieldCert<ast,rf,U,p,GroupSemantics.ast_group_diagram(ast,rf,U,s,Bank.field_val(ast,rf,p))>
  for certs_grp: @+gid: Groups.GroupId(ast,rf) ->
    GroupSemantics.Certificate<Occurrence.At(ast),U,CompileFamily.family_code(ast,rf),gid,
      GroupSemantics.ast_group_diagram(ast,rf,U,s,
        GroupSupport.id_val(Occurrence.At(ast),CompileFamily.family_code(ast,rf),gid))>
  for hms_main: Structural.Copies(5n,Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)))
  for hms_p: Structural.Copies(6n,Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)))
  for hms_r: Structural.Copies(6n,Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)))
  for hm_inh: Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))
  for hm_auth: Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))
  for lhs: Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
    (Structural.Rooted(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
     (Structural.DeclarationDisjoint(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
      Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s))))
  (InhCore.Satisfies<EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s> &
   Semantics.AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s))

# [proof->req~clafer-compile-realization~1]
law whole_model_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for -U: Data
  for -authored: @q: CompileInput.ConstraintId<ast> ->
    @b: Graph.Code<Compile.extra_vertices(ast,attachments,q),Compile.extra_edges(ast,attachments,q),
      Vertex.Code<U>,Arrow.Code<U>> -> Type
  for authored_ext: Diagram.Extensional(CompileInput.ConstraintId<ast>,
    Compile.extra_vertices(ast,attachments),Compile.extra_edges(ast,attachments),
    Vertex.Code<U>,Arrow.Code<U>,authored)
  for +s: Structural.Configuration<EffCore.entry_count(ast),U>
  for selected: InhCore.Selected(EffCore.entry_count(ast),InhCore.of_ast(ast,rf))
  for typeds: Structural.Copies(3n,Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s))
  for adms: Structural.Copies(13n,Structural.Admitted(EffCore.entry_count(ast),U,s))
  for bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast),U,s)
  for bdt1: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)
  for bdt2: Interpret.BatchDerefTargets(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s)
  for bcts: @+d: Occurrence.At(ast) ->
    GroupSemantics.BatchChildTyped(EffCore.entry_count(ast),U,CompileFamily.family_code(ast,rf),s,d)
  for locs_extra: Structural.Copies(3n,Bridge.LocalConditions(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s))
  for rhs: InhCore.Satisfies<EffCore.entry_count(ast),U,InhCore.of_ast(ast,rf),s> &
    Semantics.AuthoredHolds(ast,rf,hnodup,attachments,U,authored,s)
  (Structural.Typed(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
   (Structural.Rooted(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
    (Structural.DeclarationDisjoint(EffCore.entry_count(ast),U,EffCore.erase_code(ast,rf),s) &
     Semantics.GluedRealizedIsModel(ast,rf,hnodup,attachments,U,authored,Bank.descend(ast,rf,U,s)))))

# ============================================================================
# Section 4: Forgetfulness, Single-Site Candidate Gate & Observations
# ============================================================================

# [proof->req~clafer-compile-realization~1]
law forget_recovers_augmented:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for input: CompileInput.Input<ast>
  ({Bank.forget(ast,rf,Bank.compile_realized(ast,rf,input)) ==
    Groups.compile_augmented(ast,rf,input) : Groups.Augmented<ast,rf>})

# [proof->req~clafer-compile-realization~1]
law candidate_selected_base:
  (Fixture.BaseObligationsFor(Candidate.selected_config()))

# [proof->req~clafer-compile-realization~1]
law candidate_selected_exact:
  (Semantics.GluedRealizedIsModel(
     Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments(),
     Index.At(4n),Fixture.empty_authored,
     Bank.descend(Candidate.ast(),Candidate.d_sing(),Index.At(4n),Candidate.selected_config())))

# [itest->req~clafer-compile-groups~1]
law observations:
  ({Comparison.main() == [1n,1n,1n,1n,1n,1n,1n,0n,0n,0n,1n,1n] : List<&2,Nat>})
