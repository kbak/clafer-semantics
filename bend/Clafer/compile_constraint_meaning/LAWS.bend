import Base
import ./Admissible.bend as Adm
import ./Bridge.bend as Bridge
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../compile_basic/Binding.bend as CompileBinding
import ../compile_basic/Compile.bend as Compile
import ../compile_groups/Groups.bend as Groups
import ../compile_groups/Semantics.bend as GroupSemantics
import ../compile_groups/Support.bend as GroupSupport
import ../compile_realization/Bank.bend as RealizationBank
import ../compile_realization/Fan.bend as Fan
import ../compile_realization/Semantics.bend as RealizationSemantics
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Lookup.bend as Lookup
import ../constraint_integer/Binding.bend as Binding
import ../constraint_predicates/Invariance.bend as Invariance
import ../constraint_predicates/Predicate.bend as Predicate
import ../constraint_support/Support.bend as Support
import ../inherited_realization/Core.bend as InhCore
import ../mcs_family/Occurrence.bend as FamOcc
import ../structural_semantics/Bridge.bend as StructBridge
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Structural.bend as Structural
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../../FormalCD/disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §6.2.2–§6.2.5, B.4 Definition 10, B.5, Appendix 4 (D.4) and Appendices 5–6
# (Clafer.Compile.ConstraintMeaning; Clafer.BendCompileConstraintMeaning):
# support identity resolution, admissibility & local-bank inclusion discharge,
# certified support models, arity/context binding, support coherence, formula-level
# and glued authored constraint equivalence, compiled bank decomposition, authored
# configuration bridge, selected whole-model correspondence, single-site candidate
# gate, and executable observation agreement.

# ============================================================================
# Section 1: Support Resolution, Coherence & Admissibility (Admissible.bend)
# ============================================================================

# [proof->req~clafer-constraint-preservation~1]
law vertex_same_id:
  for +ast: Traversal.AST
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for +q: CompileInput.ConstraintId<ast>
  for +v: Support.Vertex(CompileBinding.support_at(ast, att, q))
  for +w: Support.Vertex(CompileBinding.support_at(ast, att, q))
  for h: {Support.class_id(CompileBinding.support_at(ast, att, q), v) ==
          Support.class_id(CompileBinding.support_at(ast, att, q), w) : Context.DeclId}
  ({CompileBinding.vertex(ast, att, q, v) ==
    CompileBinding.vertex(ast, att, q, w) : Occurrence.At(ast)})

# [proof->req~clafer-constraint-preservation~1]
law map_owner_same_id:
  for +ast: Traversal.AST
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for +q: CompileInput.ConstraintId<ast>
  for +e: Support.Edge(CompileBinding.support_at(ast, att, q))
  for +f: Support.Edge(CompileBinding.support_at(ast, att, q))
  for h: {Support.map_owner(CompileBinding.support_at(ast, att, q), e) ==
          Support.map_owner(CompileBinding.support_at(ast, att, q), f) : Context.DeclId}
  ({CompileBinding.map_owner(ast, att, q, e) ==
    CompileBinding.map_owner(ast, att, q, f) : Occurrence.At(ast)})

# [proof->req~clafer-constraint-preservation~1]
law bound_arrow_same_id:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for +q: CompileInput.ConstraintId<ast>
  for +e: Support.Edge(CompileBinding.support_at(ast, att, q))
  for +f: Support.Edge(CompileBinding.support_at(ast, att, q))
  for ho: {Support.map_owner(CompileBinding.support_at(ast, att, q), e) ==
           Support.map_owner(CompileBinding.support_at(ast, att, q), f) : Context.DeclId}
  for hk: {Support.map_kind(CompileBinding.support_at(ast, att, q), e) ==
           Support.map_kind(CompileBinding.support_at(ast, att, q), f) : Support.MapKind}
  ({CompileBinding.bound_arrow(ast, rf, hnodup, att, q, e) ==
    CompileBinding.bound_arrow(ast, rf, hnodup, att, q, f) : Adm.RoleMapId(ast, rf)})

# [proof->req~clafer-constraint-preservation~1]
law vertex_integer:
  for +ast: Traversal.AST
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for +q: CompileInput.ConstraintId<ast>
  for +v: Support.Vertex(CompileBinding.support_at(ast, att, q))
  for +h: {Support.is_integer(CompileBinding.support_at(ast, att, q), v) == True{} : Bool}
  ({Syntax.origin(Occurrence.declaration(ast, CompileBinding.vertex(ast, att, q, v))) ==
    Syntax.Primitive{Syntax.IntDomain{}} : Syntax.Origin})

# [proof->req~clafer-constraint-preservation~1]
law inclusion_of_identity:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for -U: Data
  for +r: R.Code<U>
  for +m: Adm.RoleModelCode(ast, rf, U)
  for h: Adm.Admissible<ast, rf, U, r, m>
  for +a: Adm.RoleMapId(ast, rf)
  for +c: Occurrence.At(ast)
  for +sel: FamOcc.Selected(Occurrence.At(ast), u => CompileFamily.row_at(ast, u), c, Adm.super_at(ast, c))
  for hi: {a == FamOcc.Inclusion{c, FamOcc.SelectedBox{sel}} : Adm.RoleMapId(ast, rf)}
  (Adm.EdgeInclusionAt(ast, rf, U, m, a))

# [proof->req~clafer-constraint-preservation~1]
law links_of_identity:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for -U: Data
  for +m: Adm.RoleModelCode(ast, rf, U)
  for +ep: Adm.ModelEndpoints<ast, rf, U, m>
  for +a1: Adm.RoleMapId(ast, rf)
  for +a2: Adm.RoleMapId(ast, rf)
  for he: {a1 == a2 : Adm.RoleMapId(ast, rf)}
  (Invariance.LinkEquivalence<U,
     Adm.ep_arrow_code(ast, rf, U, m, ep, a1),
     Adm.ep_arrow_code(ast, rf, U, m, ep, a2)>)

# [proof->req~clafer-constraint-preservation~1]
law arity_binding:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for -U: Data
  for +m: Adm.RoleModelCode(ast, rf, U)
  for +ep: Adm.ModelEndpoints<ast, rf, U, m>
  for +q: CompileInput.ConstraintId<ast>
  (Predicate.GraphPointwiseEq(CompileBinding.support_at(ast, att, q), U,
     Binding.to_graph_code(CompileBinding.support_at(ast, att, q), U,
       Adm.support_model_code(ast, rf, hnodup, att, U, m, ep, q)),
     Graph.compose(
       Support.Vertex(CompileBinding.support_at(ast, att, q)),
       Support.Edge(CompileBinding.support_at(ast, att, q)),
       Occurrence.At(ast), Adm.RoleMapId(ast, rf), Vertex.Code<U>, Arrow.Code<U>,
       CompileBinding.binding_code(ast, rf, hnodup, att, q), m)))

# [proof->req~clafer-constraint-preservation~1]
law context_binding:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for -U: Data
  for +m: Adm.RoleModelCode(ast, rf, U)
  for +ep: Adm.ModelEndpoints<ast, rf, U, m>
  for +q: CompileInput.ConstraintId<ast>
  for ctx_resolved: {Context.constraint_context(CompileInput.boundary(ast, q)) ==
    Lookup.source_id(ast, CompileInput.constraint_owner(ast, q)) : Context.DeclId}
  (Adm.VertexEqAt(ast, rf, U, m, CompileInput.constraint_owner(ast, q),
     Binding.obj_at(CompileBinding.support_at(ast, att, q), U,
       Adm.support_model_code(ast, rf, hnodup, att, U, m, ep, q),
       Support.context(CompileBinding.support_at(ast, att, q)))))

# [proof->req~clafer-constraint-preservation~1]
law support_coherent:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for -U: Data
  for +m: Adm.RoleModelCode(ast, rf, U)
  for +ep: Adm.ModelEndpoints<ast, rf, U, m>
  for +q: CompileInput.ConstraintId<ast>
  (Invariance.Coherent(CompileBinding.support_at(ast, att, q), U,
     Adm.support_model_code(ast, rf, hnodup, att, U, m, ep, q)))

# [proof->req~clafer-constraint-preservation~1]
law admissible_of_local:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for -U: Data
  for +r: R.Code<U>
  for +m: Adm.RoleModelCode(ast, rf, U)
  for hm: Adm.LocalASTIsModel(ast, rf, U, m)
  for hi: Adm.IntegerClause(ast, rf, U, r, m)
  (Adm.Admissible<ast, rf, U, r, m>)

# ============================================================================
# Section 2: Constraint Meaning, Gluing & Whole-Model Bridge (Bridge.bend)
# ============================================================================

# [proof->req~clafer-constraint-preservation~1]
law constraint_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for domains: Bridge.DomainsFor(ast, att)
  for -U: Data
  for +r: R.Code<U>
  for +m: Adm.RoleModelCode(ast, rf, U)
  for +ep: Adm.ModelEndpoints<ast, rf, U, m>
  for +q: CompileInput.ConstraintId<ast>
  for cert: Bridge.ConstraintCert(ast, rf, hnodup, att, domains, U, r, m, q)
  (Predicate.ConstraintHolds(U,
     CompileInput.constraint_at(ast, att, q),
     domains(q), r,
     Adm.support_model_code(ast, rf, hnodup, att, U, m, ep, q)))

# [proof->req~clafer-constraint-preservation~1]
law constraint_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for -domains: Bridge.DomainsFor(ast, att)
  for -U: Data
  for +r: R.Code<U>
  for +m: Adm.RoleModelCode(ast, rf, U)
  for +ep: Adm.ModelEndpoints<ast, rf, U, m>
  for +q: CompileInput.ConstraintId<ast>
  for rv: R.Valid(U, r)
  for adm_o: Adm.AdmissibleOracle(ast, rf, U, r, m)
  for mod_o: Adm.ModelAdmittedOracle(ast, rf, U, m)
  for holds: Predicate.ConstraintHolds(U,
               CompileInput.constraint_at(ast, att, q),
               domains(q), r,
               Adm.support_model_code(ast, rf, hnodup, att, U, m, ep, q))
  (FormulaSatisfaction.At(
     Compile.Symbols(ast),
     Compile.VocabVertices(ast, att),
     Compile.VocabEdges(ast, att),
     Occurrence.At(ast), Adm.RoleMapId(ast, rf),
     Vertex.Code<U>, Arrow.Code<U>,
     Bridge.compile_meaning(ast, att, domains, U, r), m,
     Compile.formula_at(ast, rf, hnodup, att, Inr{q})))

# [proof->req~clafer-constraint-preservation~1]
law glued_constraint_declared:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for +q: CompileInput.ConstraintId<ast>
  (Bridge.GluedConstraintDeclared(ast, rf, hnodup, att, q))

# [proof->req~clafer-constraint-preservation~1]
law glued_constraint_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for domains: Bridge.DomainsFor(ast, att)
  for -U: Data
  for +r: R.Code<U>
  for +m: Adm.RoleModelCode(ast, rf, U)
  for +ep: Adm.ModelEndpoints<ast, rf, U, Bridge.reduct(ast, rf, U, m)>
  for +q: CompileInput.ConstraintId<ast>
  for cert: Bridge.GluedConstraintCert(ast, rf, hnodup, att, domains, U, r, m, q)
  (Predicate.ConstraintHolds(U,
     CompileInput.constraint_at(ast, att, q),
     domains(q), r,
     Adm.support_model_code(ast, rf, hnodup, att, U, Bridge.reduct(ast, rf, U, m), ep, q)))

# [proof->req~clafer-constraint-preservation~1]
law glued_constraint_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for -domains: Bridge.DomainsFor(ast, att)
  for -U: Data
  for +r: R.Code<U>
  for +m: Adm.RoleModelCode(ast, rf, U)
  for +ep: Adm.ModelEndpoints<ast, rf, U, Bridge.reduct(ast, rf, U, m)>
  for +q: CompileInput.ConstraintId<ast>
  for rv: R.Valid(U, r)
  for adm_o: Adm.AdmissibleOracle(ast, rf, U, r, Bridge.reduct(ast, rf, U, m))
  for mod_o: Adm.ModelAdmittedOracle(ast, rf, U, Bridge.reduct(ast, rf, U, m))
  for holds: Predicate.ConstraintHolds(U,
               CompileInput.constraint_at(ast, att, q),
               domains(q), r,
               Adm.support_model_code(ast, rf, hnodup, att, U, Bridge.reduct(ast, rf, U, m), ep, q))
  (FormulaSatisfaction.At(
     RealizationBank.RealizedSymbols(ast, rf),
     RealizationBank.RealizedVocabVertices(ast, rf, att),
     RealizationBank.RealizedVocabEdges(ast, rf, att),
     Occurrence.At(ast), Adm.RoleMapId(ast, rf),
     Vertex.Code<U>, Arrow.Code<U>,
     Bridge.realized_meaning(ast, rf, att, domains, U, r), m,
     Bridge.glued_constraint_formula(ast, rf, hnodup, att, q)))

# [proof->req~clafer-constraint-preservation~1]
law compiled_model_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for domains: Bridge.DomainsFor(ast, att)
  for -U: Data
  for +r: R.Code<U>
  for +m: Adm.RoleModelCode(ast, rf, U)
  for +ep: Adm.ModelEndpoints<ast, rf, U, m>
  for hm: Bridge.CompiledIsModel(ast, rf, hnodup, att, domains, U, r, m)
  for certs: @+q: CompileInput.ConstraintId<ast> ->
    Bridge.ConstraintCert(ast, rf, hnodup, att, domains, U, r, m, q)
  (Adm.LocalASTIsModel(ast, rf, U, m) &
   Bridge.SourceHolds(ast, rf, hnodup, att, domains, U, r, m, ep))

# [proof->req~clafer-constraint-preservation~1]
law compiled_model_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for -domains: Bridge.DomainsFor(ast, att)
  for -U: Data
  for +r: R.Code<U>
  for +m: Adm.RoleModelCode(ast, rf, U)
  for +ep: Adm.ModelEndpoints<ast, rf, U, m>
  for rv: R.Valid(U, r)
  for adm_o: Adm.AdmissibleOracle(ast, rf, U, r, m)
  for mod_o: Adm.ModelAdmittedOracle(ast, rf, U, m)
  for rhs: Adm.LocalASTIsModel(ast, rf, U, m) &
           Bridge.SourceHolds(ast, rf, hnodup, att, domains, U, r, m, ep)
  (Bridge.CompiledIsModel(ast, rf, hnodup, att, domains, U, r, m))

# [proof->req~clafer-constraint-preservation~1]
law authored_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for domains: Bridge.DomainsFor(ast, att)
  for -U: Data
  for +r: R.Code<U>
  for +s: Structural.Configuration<EffCore.entry_count(ast), U>
  for certs: @+q: CompileInput.ConstraintId<ast> ->
    Bridge.ConstraintCert(ast, rf, hnodup, att, domains, U, r,
      StructBridge.interpret_ast_code(ast, rf, U, s), q)
  (Bridge.ConfigSourceHolds(ast, rf, hnodup, att, domains, U, r, s))

# [proof->req~clafer-constraint-preservation~1]
law authored_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for -domains: Bridge.DomainsFor(ast, att)
  for -U: Data
  for +r: R.Code<U>
  for +s: Structural.Configuration<EffCore.entry_count(ast), U>
  for rv: R.Valid(U, r)
  for adm_o: Adm.AdmissibleOracle(ast, rf, U, r, StructBridge.interpret_ast_code(ast, rf, U, s))
  for mod_o: Adm.ModelAdmittedOracle(ast, rf, U, StructBridge.interpret_ast_code(ast, rf, U, s))
  for hs: Bridge.ConfigSourceHolds(ast, rf, hnodup, att, domains, U, r, s)
  (RealizationSemantics.AuthoredHolds(
     ast, rf, hnodup, att, U, Bridge.authored(ast, att, domains, U, r), s))

# [proof->req~clafer-constraint-preservation~1]
law whole_model_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for domains: Bridge.DomainsFor(ast, att)
  for -U: Data
  for +r: R.Code<U>
  for +s: Structural.Configuration<EffCore.entry_count(ast), U>
  for selected: InhCore.Selected(EffCore.entry_count(ast), InhCore.of_ast(ast, rf))
  for typeds_main: Structural.Copies(5n, Structural.Typed(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s))
  for typeds_p: Structural.Copies(12n, Structural.Typed(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s))
  for typeds_r: Structural.Copies(12n, Structural.Typed(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s))
  for adms: Structural.Copies(8n, Structural.Admitted(EffCore.entry_count(ast), U, s))
  for bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast), U, s)
  for bcts: @+d: Occurrence.At(ast) ->
    GroupSemantics.BatchChildTyped(EffCore.entry_count(ast), U, CompileFamily.family_code(ast, rf), s, d)
  for certs_disj: @+p: RealizationBank.ExplicitId<ast, rf> ->
    Fan.DisjointCert<U, Fan.ast_member_count(ast, rf, RealizationBank.explicit_val(ast, rf, p)),
      Graph.compose(
        Arity.Fan<Index.At(Fan.ast_member_count(ast, rf, RealizationBank.explicit_val(ast, rf, p)))>,
        Index.At(Fan.ast_member_count(ast, rf, RealizationBank.explicit_val(ast, rf, p))),
        Occurrence.At(ast), Adm.RoleMapId(ast, rf),
        Vertex.Code<U>, Arrow.Code<U>,
        Fan.ast_fan_binding(ast, rf, RealizationBank.explicit_val(ast, rf, p)),
        StructBridge.interpret_ast_code(ast, rf, U, s))>
  for certs_fld: @+p: RealizationBank.FieldId<ast, rf> ->
    RealizationSemantics.FieldCert<ast, rf, U, p,
      GroupSemantics.ast_group_diagram(ast, rf, U, s, RealizationBank.field_val(ast, rf, p))>
  for certs_grp: @+gid: Groups.GroupId(ast, rf) ->
    GroupSemantics.Certificate<Occurrence.At(ast), U, CompileFamily.family_code(ast, rf), gid,
      GroupSemantics.ast_group_diagram(ast, rf, U, s,
        GroupSupport.id_val(Occurrence.At(ast), CompileFamily.family_code(ast, rf), gid))>
  for certs_auth: @+q: CompileInput.ConstraintId<ast> ->
    Bridge.ConstraintCert(ast, rf, hnodup, att, domains, U, r,
      StructBridge.interpret_ast_code(ast, rf, U, s), q)
  for hms_main: Structural.Copies(5n, Bridge.GluedModelFor(ast, rf, hnodup, att, domains, U, r, s))
  for hms_p: Structural.Copies(6n, Bridge.GluedModelFor(ast, rf, hnodup, att, domains, U, r, s))
  for hms_r: Structural.Copies(6n, Bridge.GluedModelFor(ast, rf, hnodup, att, domains, U, r, s))
  for hm_inh: Bridge.GluedModelFor(ast, rf, hnodup, att, domains, U, r, s)
  for hm_auth: Bridge.GluedModelFor(ast, rf, hnodup, att, domains, U, r, s)
  for lhs: Structural.Typed(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s) &
    (Structural.Rooted(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s) &
     (Structural.DeclarationDisjoint(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s) &
      Bridge.GluedModelFor(ast, rf, hnodup, att, domains, U, r, s)))
  (InhCore.Satisfies<EffCore.entry_count(ast), U, InhCore.of_ast(ast, rf), s> &
   Bridge.ConfigSourceHolds(ast, rf, hnodup, att, domains, U, r, s))

# [proof->req~clafer-constraint-preservation~1]
law whole_model_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +att: CompileInput.Attachments(ast)
  for -domains: Bridge.DomainsFor(ast, att)
  for -U: Data
  for +r: R.Code<U>
  for +s: Structural.Configuration<EffCore.entry_count(ast), U>
  for selected: InhCore.Selected(EffCore.entry_count(ast), InhCore.of_ast(ast, rf))
  for rv: R.Valid(U, r)
  for adm_o: Adm.AdmissibleOracle(ast, rf, U, r, StructBridge.interpret_ast_code(ast, rf, U, s))
  for mod_o: Adm.ModelAdmittedOracle(ast, rf, U, StructBridge.interpret_ast_code(ast, rf, U, s))
  for typeds: Structural.Copies(3n, Structural.Typed(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s))
  for adms: Structural.Copies(13n, Structural.Admitted(EffCore.entry_count(ast), U, s))
  for bch: Interpret.BatchContainsHeads(EffCore.entry_count(ast), U, s)
  for bdt1: Interpret.BatchDerefTargets(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s)
  for bdt2: Interpret.BatchDerefTargets(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s)
  for bcts: @+d: Occurrence.At(ast) ->
    GroupSemantics.BatchChildTyped(EffCore.entry_count(ast), U, CompileFamily.family_code(ast, rf), s, d)
  for locs_extra: Structural.Copies(3n, StructBridge.LocalConditions(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s))
  for rhs: InhCore.Satisfies<EffCore.entry_count(ast), U, InhCore.of_ast(ast, rf), s> &
           Bridge.ConfigSourceHolds(ast, rf, hnodup, att, domains, U, r, s)
  (Structural.Typed(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s) &
   (Structural.Rooted(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s) &
    (Structural.DeclarationDisjoint(EffCore.entry_count(ast), U, EffCore.erase_code(ast, rf), s) &
     Bridge.GluedModelFor(ast, rf, hnodup, att, domains, U, r, s))))

# ============================================================================
# Section 3: Single-Site Candidate Gate & Executable Observations
# ============================================================================

# [proof->req~clafer-constraint-preservation~1]
law candidate_selected_structural_and_admissible:
  (Fixture.StructuralAndAdmissible(Candidate.include_item()))

# [proof->req~clafer-constraint-preservation~1]
law candidate_whole_model_exact:
  (Bridge.GluedModelFor(
     Source.ast(), Source.d_sing(), Source.hnodup(), Source.attachments(),
     Source.domains, Candidate.U(), Candidate.integers(),
     Candidate.selected_config()))

# [itest->req~clafer-compile-groups~1]
law observations:
  ({Comparison.main() == [1n,1n,1n,1n,1n,1n,1n,1n,0n,0n,0n,1n] : List<&2,Nat>})
