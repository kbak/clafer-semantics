import Base
import ./Admissible.bend as Adm
import ../compile_basic/Binding.bend as CompileBinding
import ../compile_basic/Compile.bend as Compile
import ../compile_groups/Groups.bend as Groups
import ../compile_groups/Semantics.bend as GroupSemantics
import ../compile_groups/Support.bend as GroupSupport
import ../compile_local/Bank.bend as LocalBank
import ../compile_local/Id.bend as LocalId
import ../compile_realization/Bank.bend as RealizationBank
import ../compile_realization/Fan.bend as Fan
import ../compile_realization/Semantics.bend as RealizationSemantics
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Labels.bend as CompileLabels
import ../compile_structure/Lookup.bend as Lookup
import ../constraint_integer/Binding.bend as Binding
import ../constraint_predicates/Predicate.bend as Predicate
import ../constraint_support/Support.bend as Support
import ../constraint_typing/Constraint.bend as Constraint
import ../inherited_realization/Core.bend as InhCore
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_gluing/Code.bend as Gluing
import ../mcs_gluing/Translate.bend as Translate
import ../structural_semantics/Bridge.bend as StructBridge
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Structural.bend as Structural
import ../syntax/Context.bend as Context
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../../FormalCD/disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../FormalCD/integer/Realization.bend as R
import ../../FormalCD/vocabulary/Embed.bend as Embed
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/FormulaEquality.bend as FormulaEquality
import ../../FormalCD/vocabulary/Meaning.bend as VocabMeaning
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as AmbientBinding
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §6.2.2–§6.2.5, B.4 Definition 10, B.5, Appendix 4 (D.4) and Appendices 5–6
# (Clafer.Compile.ConstraintMeaning lines 177–280; Clafer.BendCompileConstraintMeaning):
# derived authored constraint interpretation and extensionality, canonical compiled
# and realized interpretations, formula-level constraint equivalence, glued authored
# constraint declaration and satisfaction equivalence, compiled bank decomposition,
# configuration-level AuthoredHolds <-> SourceHolds bridge, and selected whole-model
# correspondence.

# ============================================================================
# Section 1: Authored Meaning, Extensionality & Compiled/Realized Interpretations
# ============================================================================

# Explicit per-constraint external-binder domain supply (mirrors Lean `domains`).
def DomainsFor(+ast: Traversal.AST, +att: CompileInput.Attachments(ast)) -> Type:
  @+q: CompileInput.ConstraintId<ast> ->
    Constraint.Domains<
      Constraint.constraint_support(CompileInput.constraint_at(ast, att, q)),
      Constraint.constraint_locals(CompileInput.constraint_at(ast, att, q))>

def constraint_at_fn(+ast: Traversal.AST, +att: CompileInput.Attachments(ast),
    q: CompileInput.ConstraintId<ast>) -> Constraint.Constraint:
  CompileInput.constraint_at(ast, att, q)

def domains_at_fn(+ast: Traversal.AST, +att: CompileInput.Attachments(ast),
    domains: DomainsFor(ast, att),
    q: CompileInput.ConstraintId<ast>) ->
    Constraint.Domains<
      Constraint.constraint_support(constraint_at_fn(ast, att, q)),
      Constraint.constraint_locals(constraint_at_fn(ast, att, q))>:
  domains(q)

# Derived extensional DPGraph predicate meaning for authored constraints of `att`
# with explicit external domains `domains` and integer realization `r`.
# Mirrors Clafer.Compile.ConstraintMeaning.authored / BendCompileConstraintMeaning.bendAuthored
# (SoSyM §6.2.2, B.5, Appendix 4 D.4).
# [impl->req~clafer-constraint-preservation~1]
def authored(+ast: Traversal.AST, +att: CompileInput.Attachments(ast),
    -domains: DomainsFor(ast, att), -U: Data, -r: R.Code<U>,
    q: CompileInput.ConstraintId<ast>,
    b: Graph.Code<Compile.extra_vertices(ast, att, q),
                  Compile.extra_edges(ast, att, q),
                  Vertex.Code<U>, Arrow.Code<U>>) -> Type:
  Predicate.predicate_meaning(
    CompileInput.ConstraintId<ast>,
    constraint_at_fn(ast, att),
    domains_at_fn(ast, att, domains),
    U, r, q, b)

# Extensionality of the derived authored constraint meaning.
# [proof->req~clafer-constraint-preservation~1]
def authored_ext(+ast: Traversal.AST, +att: CompileInput.Attachments(ast),
    -domains: DomainsFor(ast, att), -U: Data, -r: R.Code<U>) ->
    Diagram.Extensional(
      CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast, att),
      Compile.extra_edges(ast, att),
      Vertex.Code<U>, Arrow.Code<U>,
      authored(ast, att, domains, U, r)):
  q => b1 => b2 => same => sat =>
    Predicate.predicate_respects(
      CompileInput.ConstraintId<ast>,
      constraint_at_fn(ast, att),
      domains_at_fn(ast, att, domains),
      U, r)(q, b1, b2, same, sat)

# Derived DPGraph interpretation over the authored constraint signature.
# [impl->req~clafer-constraint-preservation~1]
def authored_interpretation(+ast: Traversal.AST, +att: CompileInput.Attachments(ast),
    -domains: DomainsFor(ast, att), -U: Data, -r: R.Code<U>) ->
    Semantics.Interpretation<
      CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast, att),
      Compile.extra_edges(ast, att),
      Vertex.Code<U>, Arrow.Code<U>>:
  Semantics.Interpretation{
    AmbientBinding.shape(U),
    AmbientBinding.shape_valid(U),
    authored(ast, att, domains, U, r),
    authored_ext(ast, att, domains, U, r)
  }

# Canonical meaning of the structural `Compile.vocabulary` combining built-in
# DPGraph predicates with `authored`.
# Mirrors Clafer.Compile.ConstraintMeaning.interpretation (SoSyM §6.2.2–§6.2.4, B.5).
# [impl->req~clafer-constraint-preservation~1]
def compile_meaning(+ast: Traversal.AST, +att: CompileInput.Attachments(ast),
    -domains: DomainsFor(ast, att), -U: Data, -r: R.Code<U>) ->
    @p: Compile.Symbols(ast) ->
    @b: Graph.Code<Compile.VocabVertices(ast, att)(p),
                   Compile.VocabEdges(ast, att)(p),
                   Vertex.Code<U>, Arrow.Code<U>> -> Type:
  Groups.orig_meaning(ast, att, U, authored(ast, att, domains, U, r))

# [proof->req~clafer-constraint-preservation~1]
def compile_meaning_ext(+ast: Traversal.AST, +att: CompileInput.Attachments(ast),
    -domains: DomainsFor(ast, att), -U: Data, -r: R.Code<U>) ->
    Diagram.Extensional(
      Compile.Symbols(ast),
      Compile.VocabVertices(ast, att),
      Compile.VocabEdges(ast, att),
      Vertex.Code<U>, Arrow.Code<U>,
      compile_meaning(ast, att, domains, U, r)):
  p => b1 => b2 => same => sat =>
    Extension.meaning_respects(
      CompileInput.ConstraintId<ast>,
      Compile.extra_vertices(ast, att),
      Compile.extra_edges(ast, att),
      Vertex.Code<U>, Arrow.Code<U>,
      Concrete.Meaning(U),
      authored(ast, att, domains, U, r),
      Concrete.respects(U),
      authored_ext(ast, att, domains, U, r),
      p, b1, b2, same, sat)

# Canonical DPGraph interpretation of `Compile.vocabulary` combining built-in
# predicates and derived authored constraint meanings (never caller-supplied truth).
# Mirrors Clafer.Compile.ConstraintMeaning.interpretation / BendCompileConstraintMeaning.bendInterpretation.
# [impl->req~clafer-constraint-preservation~1]
def compile_interpretation(+ast: Traversal.AST, +att: CompileInput.Attachments(ast),
    -domains: DomainsFor(ast, att), -U: Data, -r: R.Code<U>) ->
    Semantics.Interpretation<
      Compile.Symbols(ast),
      Compile.VocabVertices(ast, att),
      Compile.VocabEdges(ast, att),
      Vertex.Code<U>, Arrow.Code<U>>:
  Extension.interpretation(
    CompileInput.ConstraintId<ast>,
    Compile.extra_vertices(ast, att),
    Compile.extra_edges(ast, att),
    Vertex.Code<U>, Arrow.Code<U>,
    AmbientBinding.shape(U),
    AmbientBinding.shape_valid(U),
    Concrete.Meaning(U),
    authored(ast, att, domains, U, r),
    Concrete.respects(U),
    authored_ext(ast, att, domains, U, r))

# Realized (built-in + authored + concrete-group + realized-field) meaning and
# interpretation instantiated with derived `authored` (SoSyM §6.2.3–§6.2.5, Appendices 5–6).
# [impl->req~clafer-constraint-preservation~1]
def realized_meaning(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>) ->
    @p: RealizationBank.RealizedSymbols(ast, rf) ->
    @b: Graph.Code<RealizationBank.RealizedVocabVertices(ast, rf, att)(p),
                   RealizationBank.RealizedVocabEdges(ast, rf, att)(p),
                   Vertex.Code<U>, Arrow.Code<U>> -> Type:
  RealizationBank.realized_meaning(ast, rf, att, U, authored(ast, att, domains, U, r))

# [impl->req~clafer-constraint-preservation~1]
def realized_interpretation(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>) ->
    Semantics.Interpretation<
      RealizationBank.RealizedSymbols(ast, rf),
      RealizationBank.RealizedVocabVertices(ast, rf, att),
      RealizationBank.RealizedVocabEdges(ast, rf, att),
      Vertex.Code<U>, Arrow.Code<U>>:
  RealizationBank.realized_interpretation(ast, rf, att, U,
    authored(ast, att, domains, U, r),
    authored_ext(ast, att, domains, U, r))

# ============================================================================
# Section 2: Formula-Level Constraint Equivalence (`constraint_to`, `constraint_of`)
# ============================================================================

# Copyable-equality extensional certificate for an authored constraint formula at `m`.
# [impl->req~clafer-constraint-preservation~1]
def ConstraintCert(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +q: CompileInput.ConstraintId<ast>) -> Type:
  Predicate.PredicateCert<U,
    CompileInput.constraint_at(ast, att, q),
    domains(q), r,
    Graph.compose(
      Support.Vertex(CompileBinding.support_at(ast, att, q)),
      Support.Edge(CompileBinding.support_at(ast, att, q)),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      CompileBinding.binding_code(ast, rf, hnodup, att, q), m)>

# A ConstraintCert introduces satisfaction of Compile.formula_at(..., Inr{q}) under compile_meaning.
def constraint_cert_to_sat(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +q: CompileInput.ConstraintId<ast>,
    cert: ConstraintCert(ast, rf, hnodup, att, domains, U, r, m, q)) ->
    FormulaSatisfaction.At(
      Compile.Symbols(ast),
      Compile.VocabVertices(ast, att),
      Compile.VocabEdges(ast, att),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      compile_meaning(ast, att, domains, U, r), m,
      Compile.formula_at(ast, rf, hnodup, att, Inr{q})):
  Predicate.cert_to_meaning(
    CompileInput.ConstraintId<ast>,
    constraint_at_fn(ast, att),
    domains_at_fn(ast, att, domains),
    U, r, q,
    Graph.compose(
      Support.Vertex(CompileBinding.support_at(ast, att, q)),
      Support.Edge(CompileBinding.support_at(ast, att, q)),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      CompileBinding.binding_code(ast, rf, hnodup, att, q), m),
    cert)

# Direct elimination of raw Compile formula satisfaction into RetainedMeaning
# (for concrete refutations without an external ConstraintCert).
def constraint_retain(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +q: CompileInput.ConstraintId<ast>,
    sat: FormulaSatisfaction.At(
           Compile.Symbols(ast),
           Compile.VocabVertices(ast, att),
           Compile.VocabEdges(ast, att),
           Occurrence.At(ast), Adm.RoleMapId(ast, rf),
           Vertex.Code<U>, Arrow.Code<U>,
           compile_meaning(ast, att, domains, U, r), m,
           Compile.formula_at(ast, rf, hnodup, att, Inr{q}))) ->
    Predicate.RetainedMeaning<U,
      CompileInput.constraint_at(ast, att, q),
      domains(q), r,
      Graph.compose(
        Support.Vertex(CompileBinding.support_at(ast, att, q)),
        Support.Edge(CompileBinding.support_at(ast, att, q)),
        Occurrence.At(ast), Adm.RoleMapId(ast, rf),
        Vertex.Code<U>, Arrow.Code<U>,
        CompileBinding.binding_code(ast, rf, hnodup, att, q), m)>:
  Predicate.retain_predicate_meaning(
    CompileInput.ConstraintId<ast>,
    constraint_at_fn(ast, att),
    domains_at_fn(ast, att, domains),
    U, r, q,
    Graph.compose(
      Support.Vertex(CompileBinding.support_at(ast, att, q)),
      Support.Edge(CompileBinding.support_at(ast, att, q)),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      CompileBinding.binding_code(ast, rf, hnodup, att, q), m),
    sat)

# Forward formula-level equivalence: an extensional certificate for the compiled
# authored constraint formula at `m` implies independent source truth on
# `support_model_code` (via `arity_binding`).
# Mirrors Clafer.Compile.ConstraintMeaning.constraint_iff (mp) (SoSyM §6.2.2–§6.2.4, D.4).
# [proof->req~clafer-constraint-preservation~1]
def constraint_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +ep: Adm.ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    cert: ConstraintCert(ast, rf, hnodup, att, domains, U, r, m, q)) ->
    Predicate.ConstraintHolds(U,
      CompileInput.constraint_at(ast, att, q),
      domains(q), r,
      Adm.support_model_code(ast, rf, hnodup, att, U, m, ep, q)):
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +sm: Binding.ModelCode<s, U> = Adm.support_model_code(ast, rf, hnodup, att, U, m, ep, q)
  +b_comp: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>> =
    Graph.compose(Support.Vertex(s), Support.Edge(s),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      CompileBinding.binding_code(ast, rf, hnodup, att, q), m)
  +gpw_inv: Predicate.GraphPointwiseEq(s, U, b_comp, Binding.to_graph_code(s, U, sm)) =
    Predicate.graph_pointwise_eq_sym(s, U,
      Binding.to_graph_code(s, U, sm), b_comp,
      Adm.arity_binding(ast, rf, hnodup, att, U, m, ep, q))
  Predicate.predicate_cert_to(U,
    CompileInput.constraint_at(ast, att, q),
    domains(q), r, sm,
    Predicate.cert_transport(U,
      CompileInput.constraint_at(ast, att, q),
      domains(q), r,
      b_comp, Binding.to_graph_code(s, U, sm), gpw_inv, cert))

# Construct a copyable-equality ConstraintCert from source truth + admissibility.
def constraint_cert_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +ep: Adm.ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    rv: R.Valid(U, r),
    adm_o: Adm.AdmissibleOracle(ast, rf, U, r, m),
    mod_o: Adm.ModelAdmittedOracle(ast, rf, U, m),
    holds: Predicate.ConstraintHolds(U,
             CompileInput.constraint_at(ast, att, q),
             domains(q), r,
             Adm.support_model_code(ast, rf, hnodup, att, U, m, ep, q))) ->
    ConstraintCert(ast, rf, hnodup, att, domains, U, r, m, q):
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +sm: Binding.ModelCode<s, U> = Adm.support_model_code(ast, rf, hnodup, att, U, m, ep, q)
  +b_comp: Graph.Code<Support.Vertex(s), Support.Edge(s), Vertex.Code<U>, Arrow.Code<U>> =
    Graph.compose(Support.Vertex(s), Support.Edge(s),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      CompileBinding.binding_code(ast, rf, hnodup, att, q), m)
  Predicate.cert_transport(U,
    CompileInput.constraint_at(ast, att, q),
    domains(q), r,
    Binding.to_graph_code(s, U, sm), b_comp,
    Adm.arity_binding(ast, rf, hnodup, att, U, m, ep, q),
    Predicate.predicate_cert_of(U,
      CompileInput.constraint_at(ast, att, q),
      domains(q), r, sm,
      Adm.support_model_binding(ast, rf, hnodup, att, U, r, m, ep, q, rv, adm_o, mod_o),
      Adm.support_coherent(ast, rf, hnodup, att, U, m, ep, q),
      holds))

# Backward formula-level equivalence: independent source truth on `support_model_code`
# under admissibility implies satisfaction of Compile.formula_at(..., Inr{q}).
# Mirrors Clafer.Compile.ConstraintMeaning.constraint_iff (mpr) (SoSyM §6.2.2–§6.2.4, D.4).
# [proof->req~clafer-constraint-preservation~1]
def constraint_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +ep: Adm.ModelEndpoints<ast, rf, U, m>,
    +q: CompileInput.ConstraintId<ast>,
    rv: R.Valid(U, r),
    adm_o: Adm.AdmissibleOracle(ast, rf, U, r, m),
    mod_o: Adm.ModelAdmittedOracle(ast, rf, U, m),
    holds: Predicate.ConstraintHolds(U,
             CompileInput.constraint_at(ast, att, q),
             domains(q), r,
             Adm.support_model_code(ast, rf, hnodup, att, U, m, ep, q))) ->
    FormulaSatisfaction.At(
      Compile.Symbols(ast),
      Compile.VocabVertices(ast, att),
      Compile.VocabEdges(ast, att),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      compile_meaning(ast, att, domains, U, r), m,
      Compile.formula_at(ast, rf, hnodup, att, Inr{q})):
  constraint_cert_to_sat(ast, rf, hnodup, att, domains, U, r, m, q,
    constraint_cert_of(ast, rf, hnodup, att, domains, U, r, m, ep, q, rv, adm_o, mod_o, holds))

# ============================================================================
# Section 3: Glued Authored Constraint Declaration & Satisfaction Equivalence
# ============================================================================

# Reduct of a glued candidate `m` along `Groups.group_label`.
def reduct(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    m: Adm.RoleModelCode(ast, rf, U)) -> Adm.RoleModelCode(ast, rf, U):
  Graph.compose(
    Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    Vertex.Code<U>, Arrow.Code<U>,
    Groups.group_label(ast, rf), m)

# Doubly-promoted authored constraint formula in the realized vocabulary.
# [impl->req~clafer-constraint-preservation~1]
def promoted_constraint_formula(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>) ->
    Formula.Code<
      RealizationBank.RealizedSymbols(ast, rf),
      RealizationBank.RealizedVocabVertices(ast, rf, att),
      RealizationBank.RealizedVocabEdges(ast, rf, att),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf)>:
  RealizationBank.promote(ast, rf, att, Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    Groups.promote(ast, rf, att, Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Compile.formula_at(ast, rf, hnodup, att, Inr{q})))

# Glued authored constraint formula translated along `Groups.group_label`.
# [impl->req~clafer-constraint-preservation~1]
def glued_constraint_formula(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>) ->
    Formula.Code<
      RealizationBank.RealizedSymbols(ast, rf),
      RealizationBank.RealizedVocabVertices(ast, rf, att),
      RealizationBank.RealizedVocabEdges(ast, rf, att),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf)>:
  Formula.translate(
    RealizationBank.RealizedSymbols(ast, rf),
    RealizationBank.RealizedVocabVertices(ast, rf, att),
    RealizationBank.RealizedVocabEdges(ast, rf, att),
    Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    promoted_constraint_formula(ast, rf, hnodup, att, q),
    Groups.group_label(ast, rf))

def glued_constraint_binding(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>) ->
    Graph.Code<
      Support.Vertex(CompileBinding.support_at(ast, att, q)),
      Support.Edge(CompileBinding.support_at(ast, att, q)),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf)>:
  Graph.compose(
    Support.Vertex(CompileBinding.support_at(ast, att, q)),
    Support.Edge(CompileBinding.support_at(ast, att, q)),
    Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    CompileBinding.binding_code(ast, rf, hnodup, att, q),
    Groups.group_label(ast, rf))

# Declaration witness type for a glued authored constraint occurrence in
# `RealizationBank.glued_bank_code`, retaining its complete support binding.
def GluedConstraintDeclared(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>) -> Type:
  Diagram.Declared(
    RealizationBank.RealizedSymbols(ast, rf),
    RealizationBank.RealizedVocabVertices(ast, rf, att),
    RealizationBank.RealizedVocabEdges(ast, rf, att),
    RealizationBank.realized_vocab_arity(ast, rf, att),
    Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    Gluing.graph(Occurrence.At(ast), Occurrence.At(ast), Context.DeclId,
      Adm.RoleMapId(ast, rf), Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      CompileFamily.family_code(ast, rf), CompileFamily.roles_code(ast, rf),
      Groups.group_image_code(ast, rf)),
    BankCode.Member(Occurrence.At(ast), Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      RealizationBank.RealizedFormulaId<ast, rf>,
      RealizationBank.RealizedSymbols(ast, rf),
      RealizationBank.RealizedVocabVertices(ast, rf, att),
      RealizationBank.RealizedVocabEdges(ast, rf, att),
      RealizationBank.glued_bank_code(ast, rf, hnodup, att)),
    Inr{Inl{Inl{q}}},
    glued_constraint_binding(ast, rf, hnodup, att, q))

# Every promoted and translated authored constraint occurrence is declared in
# the glued realized FormalCD bank with its exact arity and full support binding.
# Mirrors Clafer.Compile.ConstraintMeaning.glued_constraint_declared (SoSyM B.4 Def. 10, §6.2.5).
# [proof->req~clafer-constraint-preservation~1]
def glued_constraint_declared(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast),
    +q: CompileInput.ConstraintId<ast>) ->
    GluedConstraintDeclared(ast, rf, hnodup, att, q):
  +s: Support.Support = CompileBinding.support_at(ast, att, q)
  +gb: Graph.Code<Support.Vertex(s), Support.Edge(s), Occurrence.At(ast), Adm.RoleMapId(ast, rf)> =
    glued_constraint_binding(ast, rf, hnodup, att, q)
  (Graph.valid_compose(
     Support.Vertex(s), Support.Edge(s),
     Occurrence.At(ast), Adm.RoleMapId(ast, rf),
     Occurrence.At(ast), Adm.RoleMapId(ast, rf),
     Support.shape(s),
     Adm.RoleGraph(ast, rf),
     Gluing.graph(Occurrence.At(ast), Occurrence.At(ast), Context.DeclId,
       Adm.RoleMapId(ast, rf), Occurrence.At(ast), Adm.RoleMapId(ast, rf),
       CompileFamily.family_code(ast, rf), CompileFamily.roles_code(ast, rf),
       Groups.group_image_code(ast, rf)),
     CompileBinding.binding_code(ast, rf, hnodup, att, q),
     Groups.group_label(ast, rf),
     CompileBinding.binding_valid(ast, rf, hnodup, att, q),
     Gluing.label_valid(
       Occurrence.At(ast), Occurrence.At(ast), Context.DeclId,
       Adm.RoleMapId(ast, rf), Occurrence.At(ast), Adm.RoleMapId(ast, rf),
       CompileFamily.family_code(ast, rf), CompileFamily.roles_code(ast, rf),
       CompileLabels.labels_code(ast, rf), Groups.group_image_code(ast, rf),
       Groups.group_graph_inputs(ast, rf, hnodup))),
   RealizationBank.glued_declarations_of(ast, rf, hnodup, att,
     Inr{Inl{Inl{q}}}, gb,
     (RealizationBank.FromComplete{Inl{Inr{q}}},
      Formula.refl(
        RealizationBank.RealizedSymbols(ast, rf),
        RealizationBank.RealizedVocabVertices(ast, rf, att),
        RealizationBank.RealizedVocabEdges(ast, rf, att),
        Occurrence.At(ast), Adm.RoleMapId(ast, rf),
        Formula.Formula{Inr{Inl{Inl{q}}}, gb}))))

# Copyable-equality certificate on the glued binding `Graph.compose(glued_constraint_binding, m)`.
# [impl->req~clafer-constraint-preservation~1]
def GluedConstraintCert(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +q: CompileInput.ConstraintId<ast>) -> Type:
  Predicate.PredicateCert<U,
    CompileInput.constraint_at(ast, att, q),
    domains(q), r,
    Graph.compose(
      Support.Vertex(CompileBinding.support_at(ast, att, q)),
      Support.Edge(CompileBinding.support_at(ast, att, q)),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      glued_constraint_binding(ast, rf, hnodup, att, q), m)>

def glued_cert_to_reduct_cert_aux(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data,
    -cq: Constraint.Constraint,
    -doms: Constraint.Domains<Constraint.constraint_support(cq), Constraint.constraint_locals(cq)>,
    -r: R.Code<U>,
    +b: Graph.Code<Support.Vertex(Constraint.constraint_support(cq)),
                   Support.Edge(Constraint.constraint_support(cq)), V, E>,
    +lbl: Graph.Code<V, E, W, F>,
    +m: Graph.Code<W, F, Vertex.Code<U>, Arrow.Code<U>>,
    cert: Predicate.PredicateCert<U, cq, doms, r,
            Graph.compose(
              Support.Vertex(Constraint.constraint_support(cq)),
              Support.Edge(Constraint.constraint_support(cq)),
              W, F, Vertex.Code<U>, Arrow.Code<U>,
              Graph.compose(
                Support.Vertex(Constraint.constraint_support(cq)),
                Support.Edge(Constraint.constraint_support(cq)),
                V, E, W, F, b, lbl),
              m)>) ->
    Predicate.PredicateCert<U, cq, doms, r,
      Graph.compose(
        Support.Vertex(Constraint.constraint_support(cq)),
        Support.Edge(Constraint.constraint_support(cq)),
        V, E, Vertex.Code<U>, Arrow.Code<U>,
        b, Graph.compose(V, E, W, F, Vertex.Code<U>, Arrow.Code<U>, lbl, m))>:
  match b lbl m:
    case Graph.Code{Fn.Code{bv}, Fn.Code{be}} Graph.Code{Fn.Code{lv}, Fn.Code{le}} Graph.Code{Fn.Code{mv}, Fn.Code{me}}:
      cert

def glued_cert_to_reduct_cert(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +q: CompileInput.ConstraintId<ast>,
    cert: GluedConstraintCert(ast, rf, hnodup, att, domains, U, r, m, q)) ->
    ConstraintCert(ast, rf, hnodup, att, domains, U, r, reduct(ast, rf, U, m), q):
  glued_cert_to_reduct_cert_aux(
    Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    Occurrence.At(ast), Adm.RoleMapId(ast, rf), U,
    CompileInput.constraint_at(ast, att, q),
    domains(q), r,
    CompileBinding.binding_code(ast, rf, hnodup, att, q),
    Groups.group_label(ast, rf), m, cert)

def glued_cert_to_sat(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +q: CompileInput.ConstraintId<ast>,
    cert: GluedConstraintCert(ast, rf, hnodup, att, domains, U, r, m, q)) ->
    FormulaSatisfaction.At(
      RealizationBank.RealizedSymbols(ast, rf),
      RealizationBank.RealizedVocabVertices(ast, rf, att),
      RealizationBank.RealizedVocabEdges(ast, rf, att),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      realized_meaning(ast, rf, att, domains, U, r), m,
      glued_constraint_formula(ast, rf, hnodup, att, q)):
  Groups.formula_translate_at_backward(
    RealizationBank.RealizedSymbols(ast, rf),
    RealizationBank.RealizedVocabVertices(ast, rf, att),
    RealizationBank.RealizedVocabEdges(ast, rf, att),
    Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    Vertex.Code<U>, Arrow.Code<U>,
    realized_meaning(ast, rf, att, domains, U, r),
    promoted_constraint_formula(ast, rf, hnodup, att, q),
    Groups.group_label(ast, rf), m,
    RealizationBank.original_satisfaction_of(ast, rf, att, U,
      authored(ast, att, domains, U, r),
      reduct(ast, rf, U, m),
      Groups.promote(ast, rf, att, Occurrence.At(ast), Adm.RoleMapId(ast, rf),
        Compile.formula_at(ast, rf, hnodup, att, Inr{q})),
      Groups.original_satisfaction_of(ast, rf, att, U,
        authored(ast, att, domains, U, r),
        reduct(ast, rf, U, m),
        Compile.formula_at(ast, rf, hnodup, att, Inr{q}),
        constraint_cert_to_sat(ast, rf, hnodup, att, domains, U, r,
          reduct(ast, rf, U, m), q,
          glued_cert_to_reduct_cert(ast, rf, hnodup, att, domains, U, r, m, q, cert)))))

# Forward glued formula-level equivalence: a certificate for the glued authored
# constraint occurrence at target candidate `m` implies independent source truth
# on the exact reduct `reduct(m) = Graph.compose(group_label, m)`.
# Mirrors Clafer.Compile.ConstraintMeaning.glued_constraint_iff (mp) (SoSyM §6.2.5, B.5).
# [proof->req~clafer-constraint-preservation~1]
def glued_constraint_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +ep: Adm.ModelEndpoints<ast, rf, U, reduct(ast, rf, U, m)>,
    +q: CompileInput.ConstraintId<ast>,
    cert: GluedConstraintCert(ast, rf, hnodup, att, domains, U, r, m, q)) ->
    Predicate.ConstraintHolds(U,
      CompileInput.constraint_at(ast, att, q),
      domains(q), r,
      Adm.support_model_code(ast, rf, hnodup, att, U, reduct(ast, rf, U, m), ep, q)):
  constraint_to(ast, rf, hnodup, att, domains, U, r,
    reduct(ast, rf, U, m), ep, q,
    glued_cert_to_reduct_cert(ast, rf, hnodup, att, domains, U, r, m, q, cert))

# Backward glued formula-level equivalence: independent source truth on
# `support_model_code` of the reduct `reduct(m)` under admissibility implies
# satisfaction of the glued authored constraint formula at `m` under `realized_meaning`.
# Mirrors Clafer.Compile.ConstraintMeaning.glued_constraint_iff (mpr) (SoSyM §6.2.5, B.5).
# [proof->req~clafer-constraint-preservation~1]
def glued_constraint_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +ep: Adm.ModelEndpoints<ast, rf, U, reduct(ast, rf, U, m)>,
    +q: CompileInput.ConstraintId<ast>,
    rv: R.Valid(U, r),
    adm_o: Adm.AdmissibleOracle(ast, rf, U, r, reduct(ast, rf, U, m)),
    mod_o: Adm.ModelAdmittedOracle(ast, rf, U, reduct(ast, rf, U, m)),
    holds: Predicate.ConstraintHolds(U,
             CompileInput.constraint_at(ast, att, q),
             domains(q), r,
             Adm.support_model_code(ast, rf, hnodup, att, U, reduct(ast, rf, U, m), ep, q))) ->
    FormulaSatisfaction.At(
      RealizationBank.RealizedSymbols(ast, rf),
      RealizationBank.RealizedVocabVertices(ast, rf, att),
      RealizationBank.RealizedVocabEdges(ast, rf, att),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      realized_meaning(ast, rf, att, domains, U, r), m,
      glued_constraint_formula(ast, rf, hnodup, att, q)):
  Groups.formula_translate_at_backward(
    RealizationBank.RealizedSymbols(ast, rf),
    RealizationBank.RealizedVocabVertices(ast, rf, att),
    RealizationBank.RealizedVocabEdges(ast, rf, att),
    Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    Vertex.Code<U>, Arrow.Code<U>,
    realized_meaning(ast, rf, att, domains, U, r),
    promoted_constraint_formula(ast, rf, hnodup, att, q),
    Groups.group_label(ast, rf), m,
    RealizationBank.original_satisfaction_of(ast, rf, att, U,
      authored(ast, att, domains, U, r),
      reduct(ast, rf, U, m),
      Groups.promote(ast, rf, att, Occurrence.At(ast), Adm.RoleMapId(ast, rf),
        Compile.formula_at(ast, rf, hnodup, att, Inr{q})),
      Groups.original_satisfaction_of(ast, rf, att, U,
        authored(ast, att, domains, U, r),
        reduct(ast, rf, U, m),
        Compile.formula_at(ast, rf, hnodup, att, Inr{q}),
        constraint_of(ast, rf, hnodup, att, domains, U, r,
          reduct(ast, rf, U, m), ep, q, rv, adm_o, mod_o, holds))))

# Direct extraction of RetainedMeaning from a glued formula satisfaction or
# full GluedRealizedIsModel (used by negative witnesses without ConstraintCert).
def glued_constraint_sat_retain(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +q: CompileInput.ConstraintId<ast>,
    sat: FormulaSatisfaction.At(
           RealizationBank.RealizedSymbols(ast, rf),
           RealizationBank.RealizedVocabVertices(ast, rf, att),
           RealizationBank.RealizedVocabEdges(ast, rf, att),
           Occurrence.At(ast), Adm.RoleMapId(ast, rf),
           Vertex.Code<U>, Arrow.Code<U>,
           realized_meaning(ast, rf, att, domains, U, r), m,
           glued_constraint_formula(ast, rf, hnodup, att, q))) ->
    Predicate.RetainedMeaning<U,
      CompileInput.constraint_at(ast, att, q),
      domains(q), r,
      Graph.compose(
        Support.Vertex(CompileBinding.support_at(ast, att, q)),
        Support.Edge(CompileBinding.support_at(ast, att, q)),
        Occurrence.At(ast), Adm.RoleMapId(ast, rf),
        Vertex.Code<U>, Arrow.Code<U>,
        CompileBinding.binding_code(ast, rf, hnodup, att, q),
        reduct(ast, rf, U, m))>:
  constraint_retain(ast, rf, hnodup, att, domains, U, r, reduct(ast, rf, U, m), q,
    Groups.original_satisfaction_to(ast, rf, att, U,
      authored(ast, att, domains, U, r),
      reduct(ast, rf, U, m),
      Compile.formula_at(ast, rf, hnodup, att, Inr{q}),
      RealizationBank.original_satisfaction_to(ast, rf, att, U,
        authored(ast, att, domains, U, r),
        reduct(ast, rf, U, m),
        Groups.promote(ast, rf, att, Occurrence.At(ast), Adm.RoleMapId(ast, rf),
          Compile.formula_at(ast, rf, hnodup, att, Inr{q})),
        Groups.formula_translate_at_forward(
          RealizationBank.RealizedSymbols(ast, rf),
          RealizationBank.RealizedVocabVertices(ast, rf, att),
          RealizationBank.RealizedVocabEdges(ast, rf, att),
          Occurrence.At(ast), Adm.RoleMapId(ast, rf),
          Occurrence.At(ast), Adm.RoleMapId(ast, rf),
          Vertex.Code<U>, Arrow.Code<U>,
          realized_meaning(ast, rf, att, domains, U, r),
          promoted_constraint_formula(ast, rf, hnodup, att, q),
          Groups.group_label(ast, rf), m, sat))))

def glued_model_constraint_retain(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +q: CompileInput.ConstraintId<ast>,
    hm: RealizationSemantics.GluedRealizedIsModel(
          ast, rf, hnodup, att, U, authored(ast, att, domains, U, r), m)) ->
    Predicate.RetainedMeaning<U,
      CompileInput.constraint_at(ast, att, q),
      domains(q), r,
      Graph.compose(
        Support.Vertex(CompileBinding.support_at(ast, att, q)),
        Support.Edge(CompileBinding.support_at(ast, att, q)),
        Occurrence.At(ast), Adm.RoleMapId(ast, rf),
        Vertex.Code<U>, Arrow.Code<U>,
        CompileBinding.binding_code(ast, rf, hnodup, att, q),
        reduct(ast, rf, U, m))>:
  glued_constraint_sat_retain(ast, rf, hnodup, att, domains, U, r, m, q,
    RealizationBank.glued_formula_declared(ast, rf, hnodup, att,
      RealizationBank.FromComplete{Inl{Inr{q}}},
      glued_constraint_formula(ast, rf, hnodup, att, q),
      {==},
      Vertex.Code<U>, Arrow.Code<U>,
      realized_meaning(ast, rf, att, domains, U, r),
      m, hm))

def glued_descend_constraint_retain(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +s: Structural.Configuration<EffCore.entry_count(ast), U>,
    +q: CompileInput.ConstraintId<ast>,
    hm: RealizationSemantics.GluedRealizedIsModel(
          ast, rf, hnodup, att, U, authored(ast, att, domains, U, r),
          RealizationBank.descend(ast, rf, U, s))) ->
    Predicate.RetainedMeaning<U,
      CompileInput.constraint_at(ast, att, q),
      domains(q), r,
      Graph.compose(
        Support.Vertex(CompileBinding.support_at(ast, att, q)),
        Support.Edge(CompileBinding.support_at(ast, att, q)),
        Occurrence.At(ast), Adm.RoleMapId(ast, rf),
        Vertex.Code<U>, Arrow.Code<U>,
        CompileBinding.binding_code(ast, rf, hnodup, att, q),
        StructBridge.interpret_ast_code(ast, rf, U, s))>:
  constraint_retain(ast, rf, hnodup, att, domains, U, r,
    StructBridge.interpret_ast_code(ast, rf, U, s), q,
    Groups.original_satisfaction_to(ast, rf, att, U,
      authored(ast, att, domains, U, r),
      StructBridge.interpret_ast_code(ast, rf, U, s),
      Compile.formula_at(ast, rf, hnodup, att, Inr{q}),
      RealizationSemantics.authored_holds_of_complete(ast, rf, hnodup, att, U,
        authored(ast, att, domains, U, r), s,
        RealizationBank.bank_to_complete_model(ast, rf, hnodup, att, U,
          authored(ast, att, domains, U, r),
          StructBridge.interpret_ast_code(ast, rf, U, s),
          RealizationBank.glued_model_descend_to(ast, rf, hnodup, att, U,
            realized_meaning(ast, rf, att, domains, U, r), s, hm)))(q)))

# ============================================================================
# Section 4: SourceHolds & Compiled Bank Equivalence (`compiled_model_{to,of}`)
# ============================================================================

# Simultaneous independent satisfaction of every attached source constraint
# on `support_model_code` of `m`.
# Mirrors Clafer.Compile.ConstraintMeaning.SourceHolds / BendCompileConstraintMeaning.BendSourceHolds.
# [impl->req~clafer-constraint-preservation~1]
def SourceHolds(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +ep: Adm.ModelEndpoints<ast, rf, U, m>) -> Type:
  @+q: CompileInput.ConstraintId<ast> ->
    Predicate.ConstraintHolds(U,
      CompileInput.constraint_at(ast, att, q),
      domains(q), r,
      Adm.support_model_code(ast, rf, hnodup, att, U, m, ep, q))

# Modelhood of `m` for the combined compiled formula bank `Compile.formulas_code`
# under `compile_meaning`.
# [impl->req~clafer-constraint-preservation~1]
def CompiledIsModel(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U)) -> Type:
  Model.IsModel(
    Compile.Symbols(ast),
    Compile.VocabVertices(ast, att),
    Compile.VocabEdges(ast, att),
    Compile.vocab_arity(ast, att),
    Occurrence.At(ast), Adm.RoleMapId(ast, rf),
    Vertex.Code<U>, Arrow.Code<U>,
    Adm.RoleGraph(ast, rf),
    BankCode.Member(Occurrence.At(ast), Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Compile.FormulaId(ast, rf),
      Compile.Symbols(ast),
      Compile.VocabVertices(ast, att),
      Compile.VocabEdges(ast, att),
      Compile.formulas_code(ast, rf, hnodup, att)),
    compile_meaning(ast, att, domains, U, r), m)

def compile_embed_builtin_sat_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +p: Builtin.Symbol,
    +b: Graph.Code<Arity.vertices(p), Arity.edges(p), Occurrence.At(ast), Adm.RoleMapId(ast, rf)>,
    sat: Semantics.CodeSatisfies(
           Compile.Symbols(ast),
           Compile.VocabVertices(ast, att),
           Compile.VocabEdges(ast, att),
           Occurrence.At(ast), Adm.RoleMapId(ast, rf),
           Vertex.Code<U>, Arrow.Code<U>,
           compile_meaning(ast, att, domains, U, r),
           Inl{p},
           Embed.binding(
             Compile.Symbols(ast),
             Compile.VocabVertices(ast, att),
             Compile.VocabEdges(ast, att),
             Extension.include(CompileInput.ConstraintId<ast>),
             Occurrence.At(ast), Adm.RoleMapId(ast, rf),
             Compile.vocabulary_code(ast, att), p, b),
           m)) ->
    Semantics.CodeSatisfies(
      Builtin.Symbol, Arity.vertices, Arity.edges,
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      Concrete.Meaning(U), p, b, m):
  Extension.recover_forward(
    CompileInput.ConstraintId<ast>,
    Compile.extra_vertices(ast, att),
    Compile.extra_edges(ast, att),
    Vertex.Code<U>, Arrow.Code<U>,
    Concrete.Meaning(U),
    authored(ast, att, domains, U, r),
    Concrete.respects(U), p,
    Graph.compose(Arity.vertices(p), Arity.edges(p),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>, b, m),
    VocabMeaning.satisfies_forward(
      Compile.Symbols(ast),
      Compile.VocabVertices(ast, att),
      Compile.VocabEdges(ast, att),
      Extension.include(CompileInput.ConstraintId<ast>),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      Compile.vocabulary_code(ast, att),
      compile_meaning(ast, att, domains, U, r),
      p, b, m, sat))

def compile_embed_builtin_sat_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +f: Formula.Code<Builtin.Symbol, Arity.vertices, Arity.edges,
          Occurrence.At(ast), Adm.RoleMapId(ast, rf)>,
    sat: FormulaSatisfaction.At(
           Builtin.Symbol, Arity.vertices, Arity.edges,
           Occurrence.At(ast), Adm.RoleMapId(ast, rf),
           Vertex.Code<U>, Arrow.Code<U>,
           Concrete.Meaning(U), m, f)) ->
    FormulaSatisfaction.At(
      Compile.Symbols(ast),
      Compile.VocabVertices(ast, att),
      Compile.VocabEdges(ast, att),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      compile_meaning(ast, att, domains, U, r), m,
      Compile.embed_builtin_formula(ast, rf, att, f)):
  match f:
    case Formula.Formula{p, b}:
      +p: Builtin.Symbol = p
      +b: Graph.Code<Arity.vertices(p), Arity.edges(p), Occurrence.At(ast), Adm.RoleMapId(ast, rf)> = b
      VocabMeaning.satisfies_backward(
        Compile.Symbols(ast),
        Compile.VocabVertices(ast, att),
        Compile.VocabEdges(ast, att),
        Extension.include(CompileInput.ConstraintId<ast>),
        Occurrence.At(ast), Adm.RoleMapId(ast, rf),
        Vertex.Code<U>, Arrow.Code<U>,
        Compile.vocabulary_code(ast, att),
        compile_meaning(ast, att, domains, U, r),
        p, b, m,
        Extension.recover_backward(
          CompileInput.ConstraintId<ast>,
          Compile.extra_vertices(ast, att),
          Compile.extra_edges(ast, att),
          Vertex.Code<U>, Arrow.Code<U>,
          Concrete.Meaning(U),
          authored(ast, att, domains, U, r),
          Concrete.respects(U), p,
          Graph.compose(Arity.vertices(p), Arity.edges(p),
            Occurrence.At(ast), Adm.RoleMapId(ast, rf),
            Vertex.Code<U>, Arrow.Code<U>, b, m),
          sat))

def compiled_model_to_local_at(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    hm: CompiledIsModel(ast, rf, hnodup, att, domains, U, r, m),
    +p: Builtin.Symbol,
    +b: Graph.Code<Arity.vertices(p), Arity.edges(p), Occurrence.At(ast), Adm.RoleMapId(ast, rf)>,
    dec: Diagram.Declared(
           Builtin.Symbol, Arity.vertices, Arity.edges, Arity.shape,
           Occurrence.At(ast), Adm.RoleMapId(ast, rf),
           Adm.RoleGraph(ast, rf),
           BankCode.Member(Occurrence.At(ast), Occurrence.At(ast), Adm.RoleMapId(ast, rf),
             LocalId.LocalId<Occurrence.At(ast), CompileFamily.family_code(ast, rf)>,
             Builtin.Symbol, Arity.vertices, Arity.edges,
             LocalBank.code(Occurrence.At(ast), CompileFamily.family_code(ast, rf))),
           p, b)) ->
    Semantics.CodeSatisfies(
      Builtin.Symbol, Arity.vertices, Arity.edges,
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      Concrete.Meaning(U), p, b, m):
  match dec:
    case (bv, (lid, (f_loc, (heq, same)))):
      +lid: LocalId.LocalId<Occurrence.At(ast), CompileFamily.family_code(ast, rf)> = lid
      +f_loc: Formula.Code<Builtin.Symbol, Arity.vertices, Arity.edges,
                Occurrence.At(ast), Adm.RoleMapId(ast, rf)> = f_loc
      +eb: Graph.Code<Compile.VocabVertices(ast, att)(Inl{p}),
                      Compile.VocabEdges(ast, att)(Inl{p}),
                      Occurrence.At(ast), Adm.RoleMapId(ast, rf)> =
        Embed.binding(
          Compile.Symbols(ast),
          Compile.VocabVertices(ast, att),
          Compile.VocabEdges(ast, att),
          Extension.include(CompileInput.ConstraintId<ast>),
          Occurrence.At(ast), Adm.RoleMapId(ast, rf),
          Compile.vocabulary_code(ast, att), p, b)
      compile_embed_builtin_sat_to(ast, rf, att, domains, U, r, m, p, b,
        hm(Inl{p}, eb,
          (Compile.embed_builtin_valid(ast, rf, att, Formula.Formula{p, b}, bv),
           (Inl{lid},
            (Compile.embed_builtin_formula(ast, rf, att, f_loc),
             (Equal.cong(
                Formula.Code<Builtin.Symbol, Arity.vertices, Arity.edges,
                  Occurrence.At(ast), Adm.RoleMapId(ast, rf)>,
                Formula.Code<Compile.Symbols(ast), Compile.VocabVertices(ast, att),
                  Compile.VocabEdges(ast, att), Occurrence.At(ast), Adm.RoleMapId(ast, rf)>,
                x => Compile.embed_builtin_formula(ast, rf, att, x),
                f_loc,
                LocalBank.formula_at(Occurrence.At(ast), CompileFamily.root_at(ast, rf),
                  u => CompileFamily.row_at(ast, u), lid),
                heq),
              Compile.embed_formula_same(ast, rf, att, f_loc, Formula.Formula{p, b}, same)))))))

def compiled_model_to_local(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    hm: CompiledIsModel(ast, rf, hnodup, att, domains, U, r, m)) ->
    Adm.LocalASTIsModel(ast, rf, U, m):
  p => b => dec =>
    compiled_model_to_local_at(ast, rf, hnodup, att, domains, U, r, m, hm, p, b, dec)

def compiled_model_to_authored(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    hm: CompiledIsModel(ast, rf, hnodup, att, domains, U, r, m),
    +q: CompileInput.ConstraintId<ast>) ->
    FormulaSatisfaction.At(
      Compile.Symbols(ast),
      Compile.VocabVertices(ast, att),
      Compile.VocabEdges(ast, att),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      compile_meaning(ast, att, domains, U, r), m,
      Compile.formula_at(ast, rf, hnodup, att, Inr{q})):
  hm(Inr{q},
    CompileBinding.binding_code(ast, rf, hnodup, att, q),
    (CompileBinding.binding_valid(ast, rf, hnodup, att, q),
     Compile.constraint_declared(ast, rf, hnodup, att, q)))

# Forward compiled bank equivalence: CompiledIsModel + ConstraintCert family
# decomposes into LocalASTIsModel and SourceHolds.
# Mirrors Clafer.Compile.ConstraintMeaning.compiled_model_iff (mp) (SoSyM §6.2.4, B.5).
# [proof->req~clafer-constraint-preservation~1]
def compiled_model_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +ep: Adm.ModelEndpoints<ast, rf, U, m>,
    hm: CompiledIsModel(ast, rf, hnodup, att, domains, U, r, m),
    certs: @+q: CompileInput.ConstraintId<ast> ->
      ConstraintCert(ast, rf, hnodup, att, domains, U, r, m, q)) ->
    (Adm.LocalASTIsModel(ast, rf, U, m) &
     SourceHolds(ast, rf, hnodup, att, domains, U, r, m, ep)):
  (compiled_model_to_local(ast, rf, hnodup, att, domains, U, r, m, hm),
   q => constraint_to(ast, rf, hnodup, att, domains, U, r, m, ep, q, certs(q)))

def local_ast_sat_at_formula(+ast: Traversal.AST, +rf: Occurrence.At(ast), -U: Data,
    +m: Adm.RoleModelCode(ast, rf, U),
    hl: Adm.LocalASTIsModel(ast, rf, U, m),
    +lid: LocalId.LocalId<Occurrence.At(ast), CompileFamily.family_code(ast, rf)>,
    +f_loc: Formula.Code<Builtin.Symbol, Arity.vertices, Arity.edges,
              Occurrence.At(ast), Adm.RoleMapId(ast, rf)>,
    +hf: {f_loc == LocalBank.formula_at(Occurrence.At(ast), CompileFamily.root_at(ast, rf),
           u => CompileFamily.row_at(ast, u), lid) :
         Formula.Code<Builtin.Symbol, Arity.vertices, Arity.edges,
           Occurrence.At(ast), Adm.RoleMapId(ast, rf)>}) ->
    FormulaSatisfaction.At(
      Builtin.Symbol, Arity.vertices, Arity.edges,
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      Concrete.Meaning(U), m, f_loc):
  match f_loc:
    case Formula.Formula{p, b}:
      +p: Builtin.Symbol = p
      +b: Graph.Code<Arity.vertices(p), Arity.edges(p), Occurrence.At(ast), Adm.RoleMapId(ast, rf)> = b
      +f0: Formula.Code<Builtin.Symbol, Arity.vertices, Arity.edges,
             Occurrence.At(ast), Adm.RoleMapId(ast, rf)> =
        LocalBank.formula_at(Occurrence.At(ast), CompileFamily.root_at(ast, rf),
          u => CompileFamily.row_at(ast, u), lid)
      hl(p, b,
        (Groups.cast_formula_valid_eq(
           Builtin.Symbol, Arity.vertices, Arity.edges, Arity.shape,
           Occurrence.At(ast), Adm.RoleMapId(ast, rf), Adm.RoleGraph(ast, rf),
           f0, Formula.Formula{p, b},
           Equal.sym(
             Formula.Code<Builtin.Symbol, Arity.vertices, Arity.edges,
               Occurrence.At(ast), Adm.RoleMapId(ast, rf)>,
             Formula.Formula{p, b}, f0, hf),
           StructBridge.ast_local_formula_valid(ast, rf, lid)),
         BankCode.contains(Occurrence.At(ast), Occurrence.At(ast), Adm.RoleMapId(ast, rf),
           LocalId.LocalId<Occurrence.At(ast), CompileFamily.family_code(ast, rf)>,
           Builtin.Symbol, Arity.vertices, Arity.edges,
           LocalBank.code(Occurrence.At(ast), CompileFamily.family_code(ast, rf)),
           lid, Formula.Formula{p, b}, hf)))

def compiled_model_of_id(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +ep: Adm.ModelEndpoints<ast, rf, U, m>,
    rv: R.Valid(U, r),
    adm_o: Adm.AdmissibleOracle(ast, rf, U, r, m),
    mod_o: Adm.ModelAdmittedOracle(ast, rf, U, m),
    hl: Adm.LocalASTIsModel(ast, rf, U, m),
    hs: SourceHolds(ast, rf, hnodup, att, domains, U, r, m, ep),
    +fid: Compile.FormulaId(ast, rf)) ->
    FormulaSatisfaction.At(
      Compile.Symbols(ast),
      Compile.VocabVertices(ast, att),
      Compile.VocabEdges(ast, att),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      compile_meaning(ast, att, domains, U, r), m,
      Compile.formula_at(ast, rf, hnodup, att, fid)):
  match fid:
    case Inl{lid}:
      +f_loc: Formula.Code<Builtin.Symbol, Arity.vertices, Arity.edges,
                Occurrence.At(ast), Adm.RoleMapId(ast, rf)> =
        LocalBank.formula_at(Occurrence.At(ast), CompileFamily.root_at(ast, rf),
          u => CompileFamily.row_at(ast, u), lid)
      compile_embed_builtin_sat_of(ast, rf, att, domains, U, r, m, f_loc,
        local_ast_sat_at_formula(ast, rf, U, m, hl, lid, f_loc, {==}))
    case Inr{q}:
      constraint_of(ast, rf, hnodup, att, domains, U, r, m, ep, q, rv, adm_o, mod_o, hs(q))

def compiled_model_of_step(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +ep: Adm.ModelEndpoints<ast, rf, U, m>,
    rv: R.Valid(U, r),
    adm_o: Adm.AdmissibleOracle(ast, rf, U, r, m),
    mod_o: Adm.ModelAdmittedOracle(ast, rf, U, m),
    hl: Adm.LocalASTIsModel(ast, rf, U, m),
    hs: SourceHolds(ast, rf, hnodup, att, domains, U, r, m, ep),
    +sym: Compile.Symbols(ast),
    +b: Graph.Code<Compile.VocabVertices(ast, att)(sym),
                   Compile.VocabEdges(ast, att)(sym),
                   Occurrence.At(ast), Adm.RoleMapId(ast, rf)>,
    dec: Diagram.Declared(
           Compile.Symbols(ast),
           Compile.VocabVertices(ast, att),
           Compile.VocabEdges(ast, att),
           Compile.vocab_arity(ast, att),
           Occurrence.At(ast), Adm.RoleMapId(ast, rf),
           Adm.RoleGraph(ast, rf),
           BankCode.Member(Occurrence.At(ast), Occurrence.At(ast), Adm.RoleMapId(ast, rf),
             Compile.FormulaId(ast, rf),
             Compile.Symbols(ast),
             Compile.VocabVertices(ast, att),
             Compile.VocabEdges(ast, att),
             Compile.formulas_code(ast, rf, hnodup, att)),
           sym, b)) ->
    Semantics.CodeSatisfies(
      Compile.Symbols(ast),
      Compile.VocabVertices(ast, att),
      Compile.VocabEdges(ast, att),
      Occurrence.At(ast), Adm.RoleMapId(ast, rf),
      Vertex.Code<U>, Arrow.Code<U>,
      compile_meaning(ast, att, domains, U, r), sym, b, m):
  match dec:
    case (bv, (fid, (f, (heq, same)))):
      +fid: Compile.FormulaId(ast, rf) = fid
      +f: Formula.Code<Compile.Symbols(ast), Compile.VocabVertices(ast, att),
            Compile.VocabEdges(ast, att), Occurrence.At(ast), Adm.RoleMapId(ast, rf)> = f
      +f_exp: Formula.Code<Compile.Symbols(ast), Compile.VocabVertices(ast, att),
                Compile.VocabEdges(ast, att), Occurrence.At(ast), Adm.RoleMapId(ast, rf)> =
        Compile.formula_at(ast, rf, hnodup, att, fid)
      FormulaSatisfaction.transport(
        Compile.Symbols(ast),
        Compile.VocabVertices(ast, att),
        Compile.VocabEdges(ast, att),
        Occurrence.At(ast), Adm.RoleMapId(ast, rf),
        Vertex.Code<U>, Arrow.Code<U>,
        compile_meaning(ast, att, domains, U, r),
        compile_meaning_ext(ast, att, domains, U, r),
        m, f_exp, Formula.Formula{sym, b},
        Groups.bank_at_to_live(
          Occurrence.At(ast), Occurrence.At(ast), Adm.RoleMapId(ast, rf),
          Compile.FormulaId(ast, rf),
          Compile.Symbols(ast), Compile.VocabVertices(ast, att), Compile.VocabEdges(ast, att),
          Compile.vocab_arity(ast, att), Adm.RoleGraph(ast, rf),
          Compile.formulas_code(ast, rf, hnodup, att),
          fid, f_exp, {==},
          Compile.formulas_admitted_at(ast, rf, hnodup, att, fid)),
        FormulaEquality.trans(
          Compile.Symbols(ast), Compile.VocabVertices(ast, att), Compile.VocabEdges(ast, att),
          Occurrence.At(ast), Adm.RoleMapId(ast, rf),
          f_exp, f, Formula.Formula{sym, b},
          Translate.equal_formula(
            Compile.Symbols(ast), Compile.VocabVertices(ast, att), Compile.VocabEdges(ast, att),
            Occurrence.At(ast), Adm.RoleMapId(ast, rf),
            f_exp, f,
            Equal.sym(
              Formula.Code<Compile.Symbols(ast), Compile.VocabVertices(ast, att),
                Compile.VocabEdges(ast, att), Occurrence.At(ast), Adm.RoleMapId(ast, rf)>,
              f, f_exp, heq)),
          same),
        compiled_model_of_id(ast, rf, hnodup, att, domains, U, r, m, ep, rv, adm_o, mod_o, hl, hs, fid))

# Backward compiled bank equivalence: exhausting the generated sum of local and
# source occurrences proves completeness with no caller-supplied coverage premise.
# Mirrors Clafer.Compile.ConstraintMeaning.compiled_model_iff (mpr) (SoSyM §6.2.4, B.5).
# [proof->req~clafer-constraint-preservation~1]
def compiled_model_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +m: Adm.RoleModelCode(ast, rf, U),
    +ep: Adm.ModelEndpoints<ast, rf, U, m>,
    rv: R.Valid(U, r),
    adm_o: Adm.AdmissibleOracle(ast, rf, U, r, m),
    mod_o: Adm.ModelAdmittedOracle(ast, rf, U, m),
    rhs: Adm.LocalASTIsModel(ast, rf, U, m) &
         SourceHolds(ast, rf, hnodup, att, domains, U, r, m, ep)) ->
    CompiledIsModel(ast, rf, hnodup, att, domains, U, r, m):
  match rhs:
    case (hl, hs):
      sym => b => dec =>
        compiled_model_of_step(ast, rf, hnodup, att, domains, U, r, m, ep,
          rv, adm_o, mod_o, hl, hs, sym, b, dec)

# ============================================================================
# Section 5: Authored Configuration Bank Bridge (`authored_to`, `authored_of`)
# ============================================================================

# Shorthand for SourceHolds on StructBridge.interpret_ast_code(s).
# [impl->req~clafer-constraint-preservation~1]
def ConfigSourceHolds(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +s: Structural.Configuration<EffCore.entry_count(ast), U>) -> Type:
  SourceHolds(ast, rf, hnodup, att, domains, U, r,
    StructBridge.interpret_ast_code(ast, rf, U, s),
    Adm.interpret_ast_endpoints(ast, rf, U, s))

def authored_holds_retain(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +s: Structural.Configuration<EffCore.entry_count(ast), U>,
    +q: CompileInput.ConstraintId<ast>,
    ha: RealizationSemantics.AuthoredHolds(
          ast, rf, hnodup, att, U, authored(ast, att, domains, U, r), s)) ->
    Predicate.RetainedMeaning<U,
      CompileInput.constraint_at(ast, att, q),
      domains(q), r,
      Graph.compose(
        Support.Vertex(CompileBinding.support_at(ast, att, q)),
        Support.Edge(CompileBinding.support_at(ast, att, q)),
        Occurrence.At(ast), Adm.RoleMapId(ast, rf),
        Vertex.Code<U>, Arrow.Code<U>,
        CompileBinding.binding_code(ast, rf, hnodup, att, q),
        StructBridge.interpret_ast_code(ast, rf, U, s))>:
  constraint_retain(ast, rf, hnodup, att, domains, U, r,
    StructBridge.interpret_ast_code(ast, rf, U, s), q,
    Groups.original_satisfaction_to(ast, rf, att, U,
      authored(ast, att, domains, U, r),
      StructBridge.interpret_ast_code(ast, rf, U, s),
      Compile.formula_at(ast, rf, hnodup, att, Inr{q}),
      ha(q)))

# Forward configuration-level authored bridge: ConstraintCert family for
# `interpret_ast_code(s)` implies `SourceHolds` on `interpret_ast_code(s)`.
# Mirrors Clafer.Compile.ConstraintMeaning.authored_iff (mp) (SoSyM §6.2.2–§6.2.5, D.4).
# [proof->req~clafer-constraint-preservation~1]
def authored_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +s: Structural.Configuration<EffCore.entry_count(ast), U>,
    certs: @+q: CompileInput.ConstraintId<ast> ->
      ConstraintCert(ast, rf, hnodup, att, domains, U, r,
        StructBridge.interpret_ast_code(ast, rf, U, s), q)) ->
    ConfigSourceHolds(ast, rf, hnodup, att, domains, U, r, s):
  q =>
    constraint_to(ast, rf, hnodup, att, domains, U, r,
      StructBridge.interpret_ast_code(ast, rf, U, s),
      Adm.interpret_ast_endpoints(ast, rf, U, s),
      q, certs(q))

# Backward configuration-level authored bridge: `SourceHolds` on `interpret_ast_code(s)`
# under admissibility implies `RealizationSemantics.AuthoredHolds(..., authored, s)`.
# Mirrors Clafer.Compile.ConstraintMeaning.authored_iff (mpr) (SoSyM §6.2.2–§6.2.5, D.4).
# [proof->req~clafer-constraint-preservation~1]
def authored_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +s: Structural.Configuration<EffCore.entry_count(ast), U>,
    rv: R.Valid(U, r),
    adm_o: Adm.AdmissibleOracle(ast, rf, U, r, StructBridge.interpret_ast_code(ast, rf, U, s)),
    mod_o: Adm.ModelAdmittedOracle(ast, rf, U, StructBridge.interpret_ast_code(ast, rf, U, s)),
    hs: ConfigSourceHolds(ast, rf, hnodup, att, domains, U, r, s)) ->
    RealizationSemantics.AuthoredHolds(
      ast, rf, hnodup, att, U, authored(ast, att, domains, U, r), s):
  q =>
    Groups.original_satisfaction_of(ast, rf, att, U,
      authored(ast, att, domains, U, r),
      StructBridge.interpret_ast_code(ast, rf, U, s),
      Compile.formula_at(ast, rf, hnodup, att, Inr{q}),
      constraint_of(ast, rf, hnodup, att, domains, U, r,
        StructBridge.interpret_ast_code(ast, rf, U, s),
        Adm.interpret_ast_endpoints(ast, rf, U, s),
        q, rv, adm_o, mod_o, hs(q)))

# ============================================================================
# Section 6: Selected Whole-Model Correspondence (`whole_model_to`, `whole_model_of`)
# ============================================================================

# Shorthand for glued realized modelhood of `RealizationBank.descend(s)` under
# the derived `authored` interpretation.
# [impl->req~clafer-constraint-preservation~1]
def GluedModelFor(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, -r: R.Code<U>,
    +s: Structural.Configuration<EffCore.entry_count(ast), U>) -> Type:
  RealizationSemantics.GluedRealizedIsModel(
    ast, rf, hnodup, att, U,
    authored(ast, att, domains, U, r),
    RealizationBank.descend(ast, rf, U, s))

def whole_model_to_finish(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +s: Structural.Configuration<EffCore.entry_count(ast), U>,
    certs_auth: @+q: CompileInput.ConstraintId<ast> ->
      ConstraintCert(ast, rf, hnodup, att, domains, U, r,
        StructBridge.interpret_ast_code(ast, rf, U, s), q),
    res: InhCore.Satisfies<EffCore.entry_count(ast), U, InhCore.of_ast(ast, rf), s> &
         RealizationSemantics.AuthoredHolds(
           ast, rf, hnodup, att, U, authored(ast, att, domains, U, r), s)) ->
    (InhCore.Satisfies<EffCore.entry_count(ast), U, InhCore.of_ast(ast, rf), s> &
     ConfigSourceHolds(ast, rf, hnodup, att, domains, U, r, s)):
  match res:
    case (sat, ha):
      (sat, authored_to(ast, rf, hnodup, att, domains, U, r, s, certs_auth))

# Forward selected whole-model correspondence: Typed + Rooted + DeclarationDisjoint
# + GluedRealizedIsModel (with derived `authored` on `descend(s)`) implies
# `InhCore.Satisfies` and `SourceHolds`.
# Mirrors Clafer.Compile.ConstraintMeaning.whole_model (mp) / BendCompileConstraintMeaning.whole_model_bend
# (SoSyM §6.2.2–§6.2.5, B.4 Definition 10, B.5, Appendix 4 D.4, Appendices 5–6).
# [proof->req~clafer-constraint-preservation~1]
def whole_model_to(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +s: Structural.Configuration<EffCore.entry_count(ast), U>,
    selected: InhCore.Selected(EffCore.entry_count(ast), InhCore.of_ast(ast, rf)),
    typeds_main: Structural.Copies(5n, Structural.Typed(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s)),
    typeds_p: Structural.Copies(12n, Structural.Typed(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s)),
    typeds_r: Structural.Copies(12n, Structural.Typed(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s)),
    adms: Structural.Copies(8n, Structural.Admitted(EffCore.entry_count(ast), U, s)),
    bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast), U, s),
    bcts: @+d: Occurrence.At(ast) ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast), U, CompileFamily.family_code(ast, rf), s, d),
    certs_disj: @+p: RealizationBank.ExplicitId<ast, rf> ->
      Fan.DisjointCert<U, Fan.ast_member_count(ast, rf, RealizationBank.explicit_val(ast, rf, p)),
        Graph.compose(
          Arity.Fan<Index.At(Fan.ast_member_count(ast, rf, RealizationBank.explicit_val(ast, rf, p)))>,
          Index.At(Fan.ast_member_count(ast, rf, RealizationBank.explicit_val(ast, rf, p))),
          Occurrence.At(ast), Adm.RoleMapId(ast, rf),
          Vertex.Code<U>, Arrow.Code<U>,
          Fan.ast_fan_binding(ast, rf, RealizationBank.explicit_val(ast, rf, p)),
          StructBridge.interpret_ast_code(ast, rf, U, s))>,
    certs_fld: @+p: RealizationBank.FieldId<ast, rf> ->
      RealizationSemantics.FieldCert<ast, rf, U, p,
        GroupSemantics.ast_group_diagram(ast, rf, U, s, RealizationBank.field_val(ast, rf, p))>,
    certs_grp: @+gid: Groups.GroupId(ast, rf) ->
      GroupSemantics.Certificate<Occurrence.At(ast), U, CompileFamily.family_code(ast, rf), gid,
        GroupSemantics.ast_group_diagram(ast, rf, U, s,
          GroupSupport.id_val(Occurrence.At(ast), CompileFamily.family_code(ast, rf), gid))>,
    certs_auth: @+q: CompileInput.ConstraintId<ast> ->
      ConstraintCert(ast, rf, hnodup, att, domains, U, r,
        StructBridge.interpret_ast_code(ast, rf, U, s), q),
    hms_main: Structural.Copies(5n, GluedModelFor(ast, rf, hnodup, att, domains, U, r, s)),
    hms_p: Structural.Copies(6n, GluedModelFor(ast, rf, hnodup, att, domains, U, r, s)),
    hms_r: Structural.Copies(6n, GluedModelFor(ast, rf, hnodup, att, domains, U, r, s)),
    hm_inh: GluedModelFor(ast, rf, hnodup, att, domains, U, r, s),
    hm_auth: GluedModelFor(ast, rf, hnodup, att, domains, U, r, s),
    lhs: Structural.Typed(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s) &
      (Structural.Rooted(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s) &
       (Structural.DeclarationDisjoint(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s) &
        GluedModelFor(ast, rf, hnodup, att, domains, U, r, s)))) ->
    (InhCore.Satisfies<EffCore.entry_count(ast), U, InhCore.of_ast(ast, rf), s> &
     ConfigSourceHolds(ast, rf, hnodup, att, domains, U, r, s)):
  whole_model_to_finish(ast, rf, hnodup, att, domains, U, r, s, certs_auth,
    RealizationSemantics.whole_model_to(
      ast, rf, hnodup, att, U,
      authored(ast, att, domains, U, r), s, selected,
      typeds_main, typeds_p, typeds_r, adms, bch, bcts,
      certs_disj, certs_fld, certs_grp,
      hms_main, hms_p, hms_r, hm_inh, hm_auth, lhs))

# Backward selected whole-model correspondence: `InhCore.Satisfies` and
# `SourceHolds` under `Admissible` (plus `R.Valid` and `ModelAdmitted`) imply
# Typed + Rooted + DeclarationDisjoint + GluedRealizedIsModel on `descend(s)`.
# Mirrors Clafer.Compile.ConstraintMeaning.whole_model (mpr) / BendCompileConstraintMeaning.whole_model_bend
# (SoSyM §6.2.2–§6.2.5, B.4 Definition 10, B.5, Appendix 4 D.4, Appendices 5–6).
# [proof->req~clafer-constraint-preservation~1]
def whole_model_of(+ast: Traversal.AST, +rf: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +att: CompileInput.Attachments(ast), -domains: DomainsFor(ast, att),
    -U: Data, +r: R.Code<U>,
    +s: Structural.Configuration<EffCore.entry_count(ast), U>,
    selected: InhCore.Selected(EffCore.entry_count(ast), InhCore.of_ast(ast, rf)),
    rv: R.Valid(U, r),
    adm_o: Adm.AdmissibleOracle(ast, rf, U, r, StructBridge.interpret_ast_code(ast, rf, U, s)),
    mod_o: Adm.ModelAdmittedOracle(ast, rf, U, StructBridge.interpret_ast_code(ast, rf, U, s)),
    typeds: Structural.Copies(3n, Structural.Typed(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s)),
    adms: Structural.Copies(13n, Structural.Admitted(EffCore.entry_count(ast), U, s)),
    bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast), U, s),
    bdt1: Interpret.BatchDerefTargets(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s),
    bdt2: Interpret.BatchDerefTargets(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s),
    bcts: @+d: Occurrence.At(ast) ->
      GroupSemantics.BatchChildTyped(EffCore.entry_count(ast), U, CompileFamily.family_code(ast, rf), s, d),
    locs_extra: Structural.Copies(3n, StructBridge.LocalConditions(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s)),
    rhs: InhCore.Satisfies<EffCore.entry_count(ast), U, InhCore.of_ast(ast, rf), s> &
         ConfigSourceHolds(ast, rf, hnodup, att, domains, U, r, s)) ->
    (Structural.Typed(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s) &
     (Structural.Rooted(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s) &
      (Structural.DeclarationDisjoint(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s) &
       GluedModelFor(ast, rf, hnodup, att, domains, U, r, s)))):
  match rhs:
    case (sat, hs):
      RealizationSemantics.whole_model_of(
        ast, rf, hnodup, att, U,
        authored(ast, att, domains, U, r),
        authored_ext(ast, att, domains, U, r),
        s, selected, typeds, adms, bch, bdt1, bdt2, bcts, locs_extra,
        (sat, authored_of(ast, rf, hnodup, att, domains, U, r, s, rv, adm_o, mod_o, hs)))
