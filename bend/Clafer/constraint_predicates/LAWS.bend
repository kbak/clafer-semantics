import Base
import ./Invariance.bend as Invariance
import ./Renaming.bend as Renaming
import ./Support.bend as SupportCongr
import ./Predicate.bend as Predicate
import ./Repeated.bend as Repeated
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ../constraint_denotation/Collection.bend as Collection
import ../constraint_denotation/Denotation.bend as Denotation
import ../constraint_denotation/Environment.bend as Env
import ../constraint_integer/Binding.bend as Binding
import ../constraint_integer/Fixture.bend as IntFixture
import ../constraint_integer/Fragment.bend as Fragment
import ../constraint_support/Support.bend as Support
import ../constraint_support/Widen.bend as Widen
import ../constraint_typing/Constraint.bend as Constraint
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../syntax/Context.bend as Context
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §6.2.2, Appendix 4 D.2-D.4, and Appendix 2 B.1 & B.5:
# link equivalence and repeated-map denotation invariance, model/environment
# congruence, widening path irrelevance, lexical alpha-renaming, support-
# footprint congruence, derived extensional DPGraph predicate meanings,
# repeated-occurrence witnesses, single-site external-domain mutation gate,
# and executable observation agreement.

# ============================================================================
# Section 1: Link Equivalence, Congruence, and Widening Irrelevance (Invariance)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
law link_equiv_reduction_to:
  for -U: Data
  for +q: Arrow.Code<U>
  for +r: Arrow.Code<U>
  for vr: Invariance.SpanValid(U, r)
  for e: Invariance.LinkEquivalence<U, q, r>
  for -x: U
  for -y: U
  for path: Collection.AmbientRel(U, q, x, y)
  (Collection.AmbientRel(U, r, x, y))

# [proof->req~clafer-constraint-semantic-laws~1]
law link_equiv_reduction_of:
  for -U: Data
  for +q: Arrow.Code<U>
  for +r: Arrow.Code<U>
  for vq: Invariance.SpanValid(U, q)
  for e: Invariance.LinkEquivalence<U, q, r>
  for -x: U
  for -y: U
  for path: Collection.AmbientRel(U, r, x, y)
  (Collection.AmbientRel(U, q, x, y))

# [proof->req~clafer-constraint-semantic-laws~1]
law repeated_map_denotation_to:
  for +s: Support.Support
  for -U: Data
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for coh: Invariance.Coherent(s, U, m)
  for +e: Support.Edge(s)
  for +f: Support.Edge(s)
  for vf: Invariance.SpanValid(U, Binding.arrow_at(s, U, m, f))
  for ho: {Support.map_owner(s, e) == Support.map_owner(s, f) : Context.DeclId}
  for hk: {Support.map_kind(s, e) == Support.map_kind(s, f) : Support.MapKind}
  for -x: U
  for -y: U
  for h: Denotation.eval_rel(U, s, m, ctx, env,
           Support.map_source(s, e), Support.map_target(s, e), Expr.map_expr(s, ctx, e), x, y)
  (Denotation.eval_rel(U, s, m, ctx, env,
     Support.map_source(s, f), Support.map_target(s, f), Expr.map_expr(s, ctx, f), x, y))

# [proof->req~clafer-constraint-semantic-laws~1]
law repeated_map_denotation_of:
  for +s: Support.Support
  for -U: Data
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for coh: Invariance.Coherent(s, U, m)
  for +e: Support.Edge(s)
  for +f: Support.Edge(s)
  for ve: Invariance.SpanValid(U, Binding.arrow_at(s, U, m, e))
  for ho: {Support.map_owner(s, e) == Support.map_owner(s, f) : Context.DeclId}
  for hk: {Support.map_kind(s, e) == Support.map_kind(s, f) : Support.MapKind}
  for -x: U
  for -y: U
  for h: Denotation.eval_rel(U, s, m, ctx, env,
           Support.map_source(s, f), Support.map_target(s, f), Expr.map_expr(s, ctx, f), x, y)
  (Denotation.eval_rel(U, s, m, ctx, env,
     Support.map_source(s, e), Support.map_target(s, e), Expr.map_expr(s, ctx, e), x, y))

# [proof->req~clafer-constraint-denotation~1]
law denote_congr_to:
  for -U: Data
  for +s: Support.Support
  for +r1: R.Code<U>
  for +r2: R.Code<U>
  for +hr: {r1 == r2 : R.Code<U>}
  for +m1: Binding.ModelCode<s, U>
  for +m2: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +ty: Scope.Ty<s>
  for +e: Expr.Expr<s, ctx, ty>
  for +out: Denotation.Outcome(U, s, ty)
  for sup: Invariance.ModelsAgreeSupply(s, U, m1, m2, Invariance.denote_agree_oracles(s, ctx, ty, e))
  for h: Denotation.Denotes(U, s, r1, m1, ctx, env, ty, e, out)
  (Denotation.Denotes(U, s, r2, m2, ctx, env, ty, e, out))

# [proof->req~clafer-constraint-denotation~1]
law denote_congr_of:
  for -U: Data
  for +s: Support.Support
  for +r1: R.Code<U>
  for +r2: R.Code<U>
  for +hr: {r1 == r2 : R.Code<U>}
  for +m1: Binding.ModelCode<s, U>
  for +m2: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +ty: Scope.Ty<s>
  for +e: Expr.Expr<s, ctx, ty>
  for +out: Denotation.Outcome(U, s, ty)
  for sup: Invariance.ModelsAgreeSupply(s, U, m1, m2, Invariance.denote_agree_oracles(s, ctx, ty, e))
  for h: Denotation.Denotes(U, s, r2, m2, ctx, env, ty, e, out)
  (Denotation.Denotes(U, s, r1, m1, ctx, env, ty, e, out))

# [proof->req~clafer-constraint-environments~1]
law environment_congr_to:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env1: Env.Environment<U, s, ctx>
  for +env2: Env.Environment<U, s, ctx>
  for +ty: Scope.Ty<s>
  for +e: Expr.Expr<s, ctx, ty>
  for +out: Denotation.Outcome(U, s, ty)
  for agree: Invariance.EnvAgree(U, s, ctx, env1, env2)
  for h: Denotation.Denotes(U, s, r, m, ctx, env1, ty, e, out)
  (Denotation.Denotes(U, s, r, m, ctx, env2, ty, e, out))

# [proof->req~clafer-constraint-environments~1]
law environment_congr_of:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env1: Env.Environment<U, s, ctx>
  for +env2: Env.Environment<U, s, ctx>
  for +ty: Scope.Ty<s>
  for +e: Expr.Expr<s, ctx, ty>
  for +out: Denotation.Outcome(U, s, ty)
  for agree: Invariance.EnvAgree(U, s, ctx, env1, env2)
  for h: Denotation.Denotes(U, s, r, m, ctx, env2, ty, e, out)
  (Denotation.Denotes(U, s, r, m, ctx, env1, ty, e, out))

# [proof->req~clafer-constraint-semantic-laws~1]
law widening_path_irrelevant:
  for -U: Data
  for +s: Support.Support
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +x: Support.Vertex(s)
  for +y: Support.Vertex(s)
  for +w1: Widen.Widen<s, x, y>
  for +w2: Widen.Widen<s, x, y>
  for +a: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>
  (Denotation.CollSame(U, s, Scope.Objects{y},
     elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Objects{y},
       Expr.widen_objects_expr(s, ctx, x, y, w1, a), elem),
     elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Objects{y},
       Expr.widen_objects_expr(s, ctx, x, y, w2, a), elem)))

# ============================================================================
# Section 2: Lexical Alpha-Renaming Laws (Renaming.bend)
# ============================================================================

# [proof->req~clafer-constraint-environments~1]
law env_rename_lookup:
  for -U: Data
  for +s: Support.Support
  for +f: Renaming.Renamer
  for +ctx: List<&2, Scope.Local<s>>
  for -x: Support.Vertex(s)
  for +env: Env.Environment<U, s, ctx>
  for +v: Scope.Var<s, ctx, x>
  ({Env.lookup(U, s, Renaming.ctx_rename(s, f, ctx), x,
      Renaming.env_rename(U, s, f, ctx, env), Renaming.var_rename(s, f, ctx, x, v)) ==
    Env.lookup(U, s, ctx, x, env, v) : U})

# [proof->req~clafer-constraint-environments~1]
law env_rename_push:
  for -U: Data
  for +s: Support.Support
  for +f: Renaming.Renamer
  for +ctx: List<&2, Scope.Local<s>>
  for +b: Scope.Local<s>
  for +x: U
  for +env: Env.Environment<U, s, ctx>
  ({Renaming.env_rename(U, s, f, b <> ctx, Env.push(U, s, ctx, b, x, env)) ==
    Env.push(U, s, Renaming.ctx_rename(s, f, ctx), Renaming.local_rename(s, f, b), x,
      Renaming.env_rename(U, s, f, ctx, env))
    : Env.Environment<U, s, Renaming.local_rename(s, f, b) <> Renaming.ctx_rename(s, f, ctx)>})

# [proof->req~clafer-constraint-semantic-laws~1]
law denote_rename_to:
  for -U: Data
  for +s: Support.Support
  for +f: Renaming.Renamer
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +ty: Scope.Ty<s>
  for +e: Expr.Expr<s, ctx, ty>
  for +out: Denotation.Outcome(U, s, ty)
  for h: Denotation.Denotes(U, s, r, m, Renaming.ctx_rename(s, f, ctx),
           Renaming.env_rename(U, s, f, ctx, env), ty, Renaming.expr_rename(s, f, ctx, ty, e), out)
  (Denotation.Denotes(U, s, r, m, ctx, env, ty, e, out))

# [proof->req~clafer-constraint-semantic-laws~1]
law denote_rename_of:
  for -U: Data
  for +s: Support.Support
  for +f: Renaming.Renamer
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +ty: Scope.Ty<s>
  for +e: Expr.Expr<s, ctx, ty>
  for +out: Denotation.Outcome(U, s, ty)
  for h: Denotation.Denotes(U, s, r, m, ctx, env, ty, e, out)
  (Denotation.Denotes(U, s, r, m, Renaming.ctx_rename(s, f, ctx),
     Renaming.env_rename(U, s, f, ctx, env), ty, Renaming.expr_rename(s, f, ctx, ty, e), out))

# ============================================================================
# Section 3: Support-Footprint Congruence Laws (Support.bend)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
law denote_support_congr_to:
  for -U: Data
  for +s: Support.Support
  for +r1: R.Code<U>
  for +r2: R.Code<U>
  for hr: {r1 == r2 : R.Code<U>}
  for +m1: Binding.ModelCode<s, U>
  for +m2: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +ty: Scope.Ty<s>
  for +e: Expr.Expr<s, ctx, ty>
  for +out: Denotation.Outcome(U, s, ty)
  for sup: SupportCongr.SupportAgreeSupply(s, U, m1, m2, ctx, ty, e)
  for h: Denotation.Denotes(U, s, r1, m1, ctx, env, ty, e, out)
  (Denotation.Denotes(U, s, r2, m2, ctx, env, ty, e, out))

# [proof->req~clafer-constraint-semantic-laws~1]
law denote_support_congr_of:
  for -U: Data
  for +s: Support.Support
  for +r1: R.Code<U>
  for +r2: R.Code<U>
  for hr: {r1 == r2 : R.Code<U>}
  for +m1: Binding.ModelCode<s, U>
  for +m2: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +ty: Scope.Ty<s>
  for +e: Expr.Expr<s, ctx, ty>
  for +out: Denotation.Outcome(U, s, ty)
  for sup: SupportCongr.SupportAgreeSupply(s, U, m1, m2, ctx, ty, e)
  for h: Denotation.Denotes(U, s, r2, m2, ctx, env, ty, e, out)
  (Denotation.Denotes(U, s, r1, m1, ctx, env, ty, e, out))

# ============================================================================
# Section 4: Derived DPGraph Predicate Meaning Laws (Predicate.bend)
# ============================================================================

# [proof->req~clafer-constraint-predicates~1]
law predicate_respects:
  for -I: Data
  for -qs: @i: I -> Constraint.Constraint
  for -doms: @i: I -> Constraint.Domains<Constraint.constraint_support(qs(i)), Constraint.constraint_locals(qs(i))>
  for -U: Data
  for -r: R.Code<U>
  (Diagram.Extensional(I, Constraint.SigVertices(I, qs), Constraint.SigEdges(I, qs),
     Vertex.Code<U>, Arrow.Code<U>, Predicate.predicate_meaning(I, qs, doms, U, r)))

# [proof->req~clafer-constraint-predicates~1]
law predicate_meaning_to:
  for -I: Data
  for qs: @i: I -> Constraint.Constraint
  for doms: @i: I -> Constraint.Domains<Constraint.constraint_support(qs(i)), Constraint.constraint_locals(qs(i))>
  for -U: Data
  for +r: R.Code<U>
  for +i: I
  for +m: Binding.ModelCode<Constraint.constraint_support(qs(i)), U>
  for cert: Predicate.PredicateCert<U, qs(i), doms(i), r,
              Binding.to_graph_code(Constraint.constraint_support(qs(i)), U, m)>
  (Predicate.ConstraintHolds(U, qs(i), doms(i), r, m))

# [proof->req~clafer-constraint-predicates~1]
law predicate_meaning_of:
  for -I: Data
  for qs: @i: I -> Constraint.Constraint
  for -doms: @i: I -> Constraint.Domains<Constraint.constraint_support(qs(i)), Constraint.constraint_locals(qs(i))>
  for -U: Data
  for -r: R.Code<U>
  for +i: I
  for +m: Binding.ModelCode<Constraint.constraint_support(qs(i)), U>
  for binding: Binding.IntegerBinding<Constraint.constraint_support(qs(i)), U, r, m>
  for coherent: Invariance.Coherent(Constraint.constraint_support(qs(i)), U, m)
  for holds: Predicate.ConstraintHolds(U, qs(i), doms(i), r, m)
  (Predicate.predicate_meaning(I, qs, doms, U, r, i,
     Binding.to_graph_code(Constraint.constraint_support(qs(i)), U, m)))

# [proof->req~clafer-constraint-predicates~1]
law closed_constraint_to:
  for -U: Data
  for +s: Support.Support
  for +body: Expr.Expr<s, [], Scope.BooleanTy{}>
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for h: Predicate.ConstraintHolds(U, Constraint.Constraint{s, [], body}, Constraint.domains_nil(s), r, m)
  (@+x: U -> Vertex.Contains(U, Binding.obj_at(s, U, m, Support.context(s)), x) ->
     Denotation.Holds(U, s, r, m, [], Env.closed(U, s, x), body))

# [proof->req~clafer-constraint-predicates~1]
law closed_constraint_of:
  for -U: Data
  for +s: Support.Support
  for +body: Expr.Expr<s, [], Scope.BooleanTy{}>
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for h: @+x: U -> Vertex.Contains(U, Binding.obj_at(s, U, m, Support.context(s)), x) ->
           Denotation.Holds(U, s, r, m, [], Env.closed(U, s, x), body)
  (Predicate.ConstraintHolds(U, Constraint.Constraint{s, [], body}, Constraint.domains_nil(s), r, m))

# ============================================================================
# Section 5: Repeated Support-Occurrence Laws (Repeated.bend)
# ============================================================================

# [proof->req~clafer-constraint-environments~1]
law repeated_distinct_and_same_id:
  (({Repeated.edge0() == Repeated.edge1() : Support.Edge(Repeated.duplicated_support())} -> Empty) &
   {Support.map_ref(Repeated.duplicated_support(), Repeated.edge0()) ==
    Support.map_ref(Repeated.duplicated_support(), Repeated.edge1()) : Support.MapRef<6n>})

# [proof->req~clafer-appendix-f-expressions~1]
# [proof->req~clafer-constraint-semantic-laws~1]
law repeated_same_links_and_meaning:
  for +ctx: List<&2, Scope.Local<Repeated.duplicated_support()>>
  for +env: Env.Environment<IntFixture.U(), Repeated.duplicated_support(), ctx>
  (Invariance.LinkEquivalence<
     IntFixture.U(),
     Binding.arrow_at(Repeated.duplicated_support(), IntFixture.U(),
       Repeated.duplicated_model_code(), Repeated.edge0()),
     Binding.arrow_at(Repeated.duplicated_support(), IntFixture.U(),
       Repeated.duplicated_model_code(), Repeated.edge1())> &
   Denotation.CollSame(
     IntFixture.U(),
     Repeated.duplicated_support(),
     Scope.Relation{Fragment.v_display(), Fragment.v_server()},
     elem => Denotation.eval_coll(
       IntFixture.U(), Repeated.duplicated_support(), Repeated.duplicated_model_code(), ctx, env,
       Scope.Relation{Fragment.v_display(), Fragment.v_server()},
       Expr.map_expr(Repeated.duplicated_support(), ctx, Repeated.edge0()), elem),
     elem => Denotation.eval_coll(
       IntFixture.U(), Repeated.duplicated_support(), Repeated.duplicated_model_code(), ctx, env,
       Scope.Relation{Fragment.v_display(), Fragment.v_server()},
       Expr.map_expr(Repeated.duplicated_support(), ctx, Repeated.edge1()), elem)))

# [proof->req~clafer-constraint-semantic-laws~1]
law repeated_union_idempotent:
  for +ctx: List<&2, Scope.Local<Repeated.duplicated_support()>>
  for +env: Env.Environment<IntFixture.U(), Repeated.duplicated_support(), ctx>
  (Denotation.CollSame(
     IntFixture.U(),
     Repeated.duplicated_support(),
     Scope.Relation{Fragment.v_display(), Fragment.v_server()},
     elem => Denotation.eval_coll(
       IntFixture.U(), Repeated.duplicated_support(), Repeated.duplicated_model_code(), ctx, env,
       Scope.Relation{Fragment.v_display(), Fragment.v_server()},
       Expr.set_op_expr(
         Repeated.duplicated_support(), ctx, Expr.UnionOp{},
         Scope.Relation{Fragment.v_display(), Fragment.v_server()},
         Expr.map_expr(Repeated.duplicated_support(), ctx, Repeated.edge0()),
         Expr.map_expr(Repeated.duplicated_support(), ctx, Repeated.edge1())),
       elem),
     elem => Denotation.eval_coll(
       IntFixture.U(), Repeated.duplicated_support(), Repeated.duplicated_model_code(), ctx, env,
       Scope.Relation{Fragment.v_display(), Fragment.v_server()},
       Expr.map_expr(Repeated.duplicated_support(), ctx, Repeated.edge0()), elem)))

# ============================================================================
# Section 6: Single-Site External-Domain Mutation Gate & Observations
# ============================================================================

# [proof->req~clafer-constraint-predicates~1]
law candidate_domains_well_typed:
  (Constraint.Domains<Fragment.support(), Candidate.ext_ctx()>)

# [proof->req~clafer-constraint-predicates~1]
law candidate_predicate_holds:
  (Predicate.ConstraintHolds(
     IntFixture.U(),
     Candidate.ext_constraint(),
     Candidate.selected_domains(),
     IntFixture.integers(),
     IntFixture.model_code(Z.Nonnegative{2n}, Z.Nonnegative{3n})))

# [itest->req~clafer-integer-extraction~1]
law observations:
  ({Comparison.main() == [1n, 1n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 0n, 1n, 1n, 1n, 1n] : List<&2, Nat>})
