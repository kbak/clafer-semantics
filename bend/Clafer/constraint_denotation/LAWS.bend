import Base
import ./Arith.bend as Arith
import ./Environment.bend as Env
import ./Collection.bend as Collection
import ./Footprint.bend as Footprint
import ./Denotation.bend as Denotation
import ./CollectionMeaning.bend as CollectionMeaning
import ./Defined.bend as Defined
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../constraint_integer/Binding.bend as Binding
import ../constraint_integer/Compare.bend as Compare
import ../constraint_integer/Fragment.bend as Fragment
import ../constraint_integer/Fixture.bend as IntFixture
import ../constraint_integer/Navigation.bend as Navigation
import ../constraint_support/Support.bend as Support
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Order.bend as Order
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic/Function.bend as Fn

# SoSyM Appendix 4 D.1-D.4 / Figure 28, Appendix 6 (PDF p.34), accepted Q3
# ordinary intersection, accepted Q7 comparison direction, and adopted empty-
# collection extension (#134):
# arithmetic order bridge, lexical environments, finite cardinality, universal
# quantification, syntactic sugar laws, typed collection meaning and local
# definedness obligations, empty-collection laws, Appendix 6 version-comparison
# denotation bridge, single-site Q3 mutation gate, and executable observation
# agreement.

# ============================================================================
# Section 1: Arithmetic Order Bridge (Arith.bend)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
law arith_not_lt_eq_le:
  for +a: Z.Integer
  for +b: Z.Integer
  ({Bool.not(Arith.lt_bool(a, b)) == Order.compare(b, a) : Bool})

# ============================================================================
# Section 2: Lexical Evaluation Environments (Environment.bend)
# ============================================================================

# [proof->req~clafer-constraint-environments~1]
law env_push_this:
  for -U: Data
  for +s: Support.Support
  for +ctx: List<&2, Scope.Local<s>>
  for +b: Scope.Local<s>
  for +x: U
  for +env: Env.Environment<U, s, ctx>
  ({Env.this_of(U, s, b <> ctx, Env.push(U, s, ctx, b, x, env)) == Env.this_of(U, s, ctx, env) : U})

# [proof->req~clafer-constraint-environments~1]
law env_push_here:
  for -U: Data
  for +s: Support.Support
  for +ctx: List<&2, Scope.Local<s>>
  for +b: Scope.Local<s>
  for +x: U
  for +env: Env.Environment<U, s, ctx>
  ({Env.lookup(U, s, b <> ctx, Scope.local_element(s, b),
      Env.push(U, s, ctx, b, x, env), Scope.var_here(s, b, ctx)) == x : U})

# [proof->req~clafer-constraint-environments~1]
law env_push_there:
  for -U: Data
  for +s: Support.Support
  for +ctx: List<&2, Scope.Local<s>>
  for +b: Scope.Local<s>
  for +x: U
  for +env: Env.Environment<U, s, ctx>
  for -y: Support.Vertex(s)
  for +v: Scope.Var<s, ctx, y>
  ({Env.lookup(U, s, b <> ctx, y,
      Env.push(U, s, ctx, b, x, env), Scope.var_there(s, b, ctx, y, v)) ==
    Env.lookup(U, s, ctx, y, env, v) : U})

# [proof->req~clafer-constraint-environments~1]
law env_push_admissible:
  for -U: Data
  for +s: Support.Support
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for adm: Env.Admissible(U, s, m, ctx, env)
  for +b: Scope.Local<s>
  for +x: U
  for hx: Vertex.Contains(U, Binding.obj_at(s, U, m, Scope.local_element(s, b)), x)
  (Env.Admissible(U, s, m, b <> ctx, Env.push(U, s, ctx, b, x, env)))

# ============================================================================
# Section 3: Constructive Finite Cardinality (Collection.bend)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
law finite_card_unique:
  for -A: Data
  for -P: A -> Type
  for +m: Nat
  for +n: Nat
  for hm: Collection.HasCard(A, P, m)
  for hn: Collection.HasCard(A, P, n)
  ({m == n : Nat})

# [proof->req~clafer-constraint-semantic-laws~1]
law finite_card_finite:
  for -A: Data
  for -P: A -> Type
  for +n: Nat
  for hc: Collection.HasCard(A, P, n)
  (Collection.CardResult(A, P, Some{Z.Nonnegative{n}}))

# [proof->req~clafer-constraint-semantic-laws~1]
law finite_card_infinite:
  for -A: Data
  for -P: A -> Type
  for nf: Collection.NotFinite(A, P)
  (Collection.CardResult(A, P, None{}))

# ============================================================================
# Section 4: Universal Quantification & Strict Propagation (Denotation.bend)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
law universal_empty:
  for -U: Data
  for -S: U -> Type
  for -Body: U -> Maybe<&2, Bool> -> Type
  for emp: @+x: U -> S(x) -> Empty
  (Denotation.Universal(U, S, Body, Some{True{}}))

# [proof->req~clafer-constraint-semantic-laws~1]
law universal_defined:
  for -U: Data
  for -S: U -> Type
  for -Body: U -> Maybe<&2, Bool> -> Type
  for all_def: @+x: U -> S(x) -> (&b: Bool -> Body(x, Some{b}))
  for dec: Either<&1, &1,
    @+x: U -> S(x) -> Body(x, Some{True{}}),
    (@+x: U -> S(x) -> Body(x, Some{True{}})) -> Empty>
  (&b: Bool -> Denotation.Universal(U, S, Body, Some{b}))

# [proof->req~clafer-constraint-semantic-laws~1]
law universal_undefined:
  for -U: Data
  for -S: U -> Type
  for -Body: U -> Maybe<&2, Bool> -> Type
  for +x: U
  for sx: S(x)
  for hb: Body(x, None{})
  (Denotation.Universal(U, S, Body, None{}))

# ============================================================================
# Section 5: Syntactic Sugar Semantic Laws (Sugar.bend)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
law denotes_some:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +k: Scope.Collection<s>
  for +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>
  for +n: Nat
  for hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
            Denotation.eval_coll(U, s, m, ctx, env, k, a), n)
  (Denotation.DenotesBool(U, s, r, m, ctx, env,
     Expr.some_expr(s, ctx, k, a),
     Some{Arith.lt_bool(Z.Nonnegative{0n}, Z.Nonnegative{n})}))

# [proof->req~clafer-constraint-semantic-laws~1]
law denotes_no:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +k: Scope.Collection<s>
  for +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>
  for +n: Nat
  for hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
            Denotation.eval_coll(U, s, m, ctx, env, k, a), n)
  (Denotation.DenotesBool(U, s, r, m, ctx, env,
     Expr.no_expr(s, ctx, k, a),
     Some{Arith.eq_bool(Z.Nonnegative{n}, Z.Nonnegative{0n})}))

# [proof->req~clafer-constraint-semantic-laws~1]
law denotes_one:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +k: Scope.Collection<s>
  for +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>
  for +n: Nat
  for hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
            Denotation.eval_coll(U, s, m, ctx, env, k, a), n)
  (Denotation.DenotesBool(U, s, r, m, ctx, env,
     Expr.one_expr(s, ctx, k, a),
     Some{Arith.eq_bool(Z.Nonnegative{n}, Z.Nonnegative{1n})}))

# [proof->req~clafer-constraint-semantic-laws~1]
law denotes_lone:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +k: Scope.Collection<s>
  for +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>
  for +n: Nat
  for hc: Collection.HasCard(Denotation.CollCarrier(U, s, k),
            Denotation.eval_coll(U, s, m, ctx, env, k, a), n)
  (Denotation.DenotesBool(U, s, r, m, ctx, env,
     Expr.lone_expr(s, ctx, k, a),
     Some{Order.compare(Z.Nonnegative{n}, Z.Nonnegative{1n})}))

# [proof->req~clafer-constraint-semantic-laws~1]
law denotes_implies:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>
  for +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>
  for +out: Maybe<&2, Bool>
  (Denotation.Iff(
     Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.implies_expr(s, ctx, a, b), out),
     Denotation.Lift2(Bool, Bool, Bool, Arith.bimpl,
       oa => Denotation.DenotesBool(U, s, r, m, ctx, env, a, oa),
       ob => Denotation.DenotesBool(U, s, r, m, ctx, env, b, ob), out)))

# [proof->req~clafer-constraint-semantic-laws~1]
law denotes_iff:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>
  for +b: Expr.Expr<s, ctx, Scope.BooleanTy{}>
  for +ba: Bool
  for +bb: Bool
  for ha1: Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba})
  for ha2: Denotation.DenotesBool(U, s, r, m, ctx, env, a, Some{ba})
  for hb1: Denotation.DenotesBool(U, s, r, m, ctx, env, b, Some{bb})
  for hb2: Denotation.DenotesBool(U, s, r, m, ctx, env, b, Some{bb})
  (Denotation.DenotesBool(U, s, r, m, ctx, env,
     Expr.iff_expr(s, ctx, a, b), Some{Arith.biff(ba, bb)}))

# [proof->req~clafer-constraint-semantic-laws~1]
law denotes_ge:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +a: Expr.Expr<s, ctx, Scope.IntegerTy{}>
  for +b: Expr.Expr<s, ctx, Scope.IntegerTy{}>
  for +out: Maybe<&2, Bool>
  (Denotation.Iff(
     Denotation.DenotesBool(U, s, r, m, ctx, env, Expr.ge_expr(s, ctx, a, b), out),
     Denotation.Lift2(Z.Integer, Z.Integer, Bool, x => y => Order.compare(y, x),
       oa => Denotation.DenotesInt(U, s, r, m, ctx, env, a, oa),
       ob => Denotation.DenotesInt(U, s, r, m, ctx, env, b, ob), out)))

# [proof->req~clafer-constraint-semantic-laws~1]
law denotes_iff_true:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +a: Expr.Expr<s, ctx, Scope.BooleanTy{}>
  for +out: Maybe<&2, Bool>
  ((Denotation.DenotesBool(U, s, r, m, ctx, env, a, out) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, a, out) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.iff_expr(s, ctx, a, Expr.boolean_expr(s, ctx, True{})), out)) &
   (Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.iff_expr(s, ctx, a, Expr.boolean_expr(s, ctx, True{})), out) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env, a, out)))

# ============================================================================
# Section 6: Typed Collection Meaning & Local Obligations (CollectionMeaning)
# ============================================================================

# [proof->req~clafer-constraint-denotation~1]
law collection_meaning:
  for -U: Data
  for +s: Support.Support
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +k: Scope.Collection<s>
  for +e: Expr.Expr<s, ctx, Scope.CollectionTy{k}>
  for adm: Env.Admissible(U, s, m, ctx, env)
  for sup: Binding.WidenSupply(s, U, m,
             CollectionMeaning.expr_widen_steps(s, ctx, Scope.CollectionTy{k}, e))
  (CollectionMeaning.CollectionTyped(U, s, m, k,
     elem => Denotation.eval_coll(U, s, m, ctx, env, k, e, elem)))

# [proof->req~clafer-constraint-semantic-laws~1]
law cardinality_objects_defined:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +x: Support.Vertex(s)
  for +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>
  for adm: Env.Admissible(U, s, m, ctx, env)
  for bsup: CollectionMeaning.BatchWidenSupply(s, U, m,
              CollectionMeaning.expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Objects{x}}, e))
  for +n: Nat
  for fin_x: Collection.HasCard(U, a => Vertex.Contains(U, Binding.obj_at(s, U, m, x), a), n)
  for dec: Collection.DecidablePred(U, u => Denotation.eval_obj(U, s, m, ctx, env, x, e, u))
  (Denotation.DefinedInt(U, s, r, m, ctx, env, Expr.cardinality_expr(s, ctx, Scope.Objects{x}, e)))

# [proof->req~clafer-constraint-semantic-laws~1]
law cardinality_relation_defined:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +x: Support.Vertex(s)
  for +y: Support.Vertex(s)
  for +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>
  for adm: Env.Admissible(U, s, m, ctx, env)
  for bsup: CollectionMeaning.BatchWidenSupply(s, U, m,
              CollectionMeaning.expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}, e))
  for +m1: Nat
  for fin_x: Collection.HasCard(U, a => Vertex.Contains(U, Binding.obj_at(s, U, m, x), a), m1)
  for +m2: Nat
  for fin_y: Collection.HasCard(U, b => Vertex.Contains(U, Binding.obj_at(s, U, m, y), b), m2)
  for dec: Collection.DecidablePred(Collection.ObjPair(U),
             p => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, y}, e, p))
  (Denotation.DefinedInt(U, s, r, m, ctx, env, Expr.cardinality_expr(s, ctx, Scope.Relation{x, y}, e)))

# [proof->req~clafer-constraint-semantic-laws~1]
law integer_of_singleton_defined:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +v: Support.Vertex(s)
  for +primitive: {Support.is_integer(s, v) == True{} : Bool}
  for +e: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{v}}>
  for rv: R.Valid(U, r)
  for dom: Vertex.SameExtent(U, Binding.obj_at(s, U, m, v), R.domain(U, r))
  for adm: Env.Admissible(U, s, m, ctx, env)
  for sup: Binding.WidenSupply(s, U, m,
             CollectionMeaning.expr_widen_steps(s, ctx, Scope.CollectionTy{Scope.Objects{v}}, e))
  for h1a: Collection.HasCard(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), 1n)
  for h1b: Collection.HasCard(U, u => Denotation.eval_obj(U, s, m, ctx, env, v, e, u), 1n)
  (Denotation.DefinedInt(U, s, r, m, ctx, env, Expr.integer_of_expr(s, ctx, v, primitive, e)))

# [proof->req~clafer-constraint-semantic-laws~1]
law all_defined:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +b: Scope.Local<s>
  for +fresh: {Scope.fresh_in(s, Scope.local_id(s, b), ctx) == True{} : Bool}
  for +domain: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}>
  for +body: Expr.Expr<s, b <> ctx, Scope.BooleanTy{}>
  for adm: Env.Admissible(U, s, m, ctx, env)
  for sup: Binding.WidenSupply(s, U, m,
             CollectionMeaning.expr_widen_steps(s, ctx,
               Scope.CollectionTy{Scope.Objects{Scope.local_element(s, b)}}, domain))
  for body_def: @+x: U ->
    Vertex.Contains(U, Binding.obj_at(s, U, m, Scope.local_element(s, b)), x) ->
    Denotation.DefinedBool(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body)
  for dec: Either<&1, &1,
    @+x: U ->
      Denotation.eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, x) ->
      Denotation.Holds(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body),
    (@+x: U ->
      Denotation.eval_obj(U, s, m, ctx, env, Scope.local_element(s, b), domain, x) ->
      Denotation.Holds(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body)) -> Empty>
  (Denotation.DefinedBool(U, s, r, m, ctx, env, Expr.all_expr(s, ctx, b, fresh, domain, body)))

# ============================================================================
# Section 7: Adopted Empty-Collection Semantic Laws (Empty.bend)
# ============================================================================

# [proof->req~clafer-constraint-denotation~1]
law empty_defined:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +k: Scope.Collection<s>
  (Denotation.Defined(U, s, r, m, ctx, env, Scope.CollectionTy{k}, Expr.empty_expr(s, ctx, k)))

# [proof->req~clafer-constraint-denotation~1]
law empty_extents_and_maps:
  for +s: Support.Support
  for +ctx: List<&2, Scope.Local<s>>
  for +k: Scope.Collection<s>
  for +v: Support.Vertex(s)
  for +edge: Support.Edge(s)
  ({Footprint.observes_extent(s, ctx, Scope.CollectionTy{k}, Expr.empty_expr(s, ctx, k), v) == False{} : Bool} &
   {Footprint.observes_map(s, ctx, Scope.CollectionTy{k}, Expr.empty_expr(s, ctx, k), edge) == False{} : Bool})

# [proof->req~clafer-constraint-denotation~1]
law empty_cardinality_and_multiplicity:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +k: Scope.Collection<s>
  (Denotation.DenotesInt(U, s, r, m, ctx, env,
     Expr.cardinality_expr(s, ctx, k, Expr.empty_expr(s, ctx, k)),
     Some{Z.Nonnegative{0n}}) &
   (Denotation.Holds(U, s, r, m, ctx, env,
      Expr.no_expr(s, ctx, k, Expr.empty_expr(s, ctx, k))) &
    (Denotation.Holds(U, s, r, m, ctx, env,
       Expr.lone_expr(s, ctx, k, Expr.empty_expr(s, ctx, k))) &
     (Denotation.DenotesBool(U, s, r, m, ctx, env,
        Expr.some_expr(s, ctx, k, Expr.empty_expr(s, ctx, k)), Some{False{}}) &
      Denotation.DenotesBool(U, s, r, m, ctx, env,
        Expr.one_expr(s, ctx, k, Expr.empty_expr(s, ctx, k)), Some{False{}})))))

# [proof->req~clafer-constraint-semantic-laws~1]
law empty_set_identities:
  for -U: Data
  for +s: Support.Support
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +k: Scope.Collection<s>
  for +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>
  (Denotation.CollSame(U, s, k,
     elem => Denotation.eval_coll(U, s, m, ctx, env, k,
       Expr.set_op_expr(s, ctx, Expr.UnionOp{}, k, a, Expr.empty_expr(s, ctx, k)), elem),
     elem => Denotation.eval_coll(U, s, m, ctx, env, k, a, elem)) &
   (Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m, ctx, env, k,
        Expr.set_op_expr(s, ctx, Expr.UnionOp{}, k, Expr.empty_expr(s, ctx, k), a), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, a, elem)) &
    Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m, ctx, env, k,
        Expr.set_op_expr(s, ctx, Expr.DifferenceOp{}, k, a, Expr.empty_expr(s, ctx, k)), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, a, elem))))

# [proof->req~clafer-constraint-semantic-laws~1]
law empty_strict_laws:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +k: Scope.Collection<s>
  for +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>
  for +x: Support.Vertex(s)
  for +y: Support.Vertex(s)
  for +z: Support.Vertex(s)
  for +base: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>
  for +rel_xy: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>
  for +rel_yz: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}>
  (Denotation.CollSame(U, s, k,
     elem => Denotation.eval_coll(U, s, m, ctx, env, k,
       Expr.set_op_expr(s, ctx, Expr.IntersectionOp{}, k, a, Expr.empty_expr(s, ctx, k)), elem),
     elem => Denotation.eval_coll(U, s, m, ctx, env, k, Expr.empty_expr(s, ctx, k), elem)) &
   (Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m, ctx, env, k,
        Expr.set_op_expr(s, ctx, Expr.IntersectionOp{}, k, Expr.empty_expr(s, ctx, k), a), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, Expr.empty_expr(s, ctx, k), elem)) &
    (Denotation.CollSame(U, s, k,
       elem => Denotation.eval_coll(U, s, m, ctx, env, k,
         Expr.set_op_expr(s, ctx, Expr.DifferenceOp{}, k, Expr.empty_expr(s, ctx, k), a), elem),
       elem => Denotation.eval_coll(U, s, m, ctx, env, k, Expr.empty_expr(s, ctx, k), elem)) &
     (Denotation.Holds(U, s, r, m, ctx, env,
        Expr.subset_expr(s, ctx, k, Expr.empty_expr(s, ctx, k), a)) &
      (Denotation.CollSame(U, s, Scope.Objects{y},
         elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Objects{y},
           Expr.image_expr(s, ctx, x, y, base, Expr.empty_expr(s, ctx, Scope.Relation{x, y})), elem),
         elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Objects{y},
           Expr.empty_expr(s, ctx, Scope.Objects{y}), elem)) &
       (Denotation.CollSame(U, s, Scope.Objects{y},
          elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Objects{y},
            Expr.image_expr(s, ctx, x, y, Expr.empty_expr(s, ctx, Scope.Objects{x}), rel_xy), elem),
          elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Objects{y},
            Expr.empty_expr(s, ctx, Scope.Objects{y}), elem)) &
        (Denotation.CollSame(U, s, Scope.Relation{x, z},
           elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, z},
             Expr.join_expr(s, ctx, x, y, z, rel_xy, Expr.empty_expr(s, ctx, Scope.Relation{y, z})), elem),
           elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, z},
             Expr.empty_expr(s, ctx, Scope.Relation{x, z}), elem)) &
         Denotation.CollSame(U, s, Scope.Relation{x, z},
           elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, z},
             Expr.join_expr(s, ctx, x, y, z, Expr.empty_expr(s, ctx, Scope.Relation{x, y}), rel_yz), elem),
           elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, z},
             Expr.empty_expr(s, ctx, Scope.Relation{x, z}), elem)))))))))

# [proof->req~clafer-constraint-semantic-laws~1]
law all_empty:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +b: Scope.Local<s>
  for +fresh: {Scope.fresh_in(s, Scope.local_id(s, b), ctx) == True{} : Bool}
  for +body: Expr.Expr<s, b <> ctx, Scope.BooleanTy{}>
  (Denotation.Holds(U, s, r, m, ctx, env,
     Expr.all_expr(s, ctx, b, fresh,
       Expr.empty_expr(s, ctx, Scope.Objects{Scope.local_element(s, b)}), body)))

# [proof->req~clafer-constraint-semantic-laws~1]
law integer_of_empty:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  for +v: Support.Vertex(s)
  for +primitive: {Support.is_integer(s, v) == True{} : Bool}
  for enc_live: Fn.Realizes(Z.Integer, U, R.encoding(U, r))
  (Denotation.DenotesInt(U, s, r, m, ctx, env,
     Expr.integer_of_expr(s, ctx, v, primitive, Expr.empty_expr(s, ctx, Scope.Objects{v})),
     None{}))

# ============================================================================
# Section 8: Definedness Combinators & Appendix 6 Version Bridge (Defined.bend)
# ============================================================================

# [proof->req~clafer-constraint-denotation~1]
law defined_combinators:
  for -U: Data
  for +s: Support.Support
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s, U>
  for +ctx: List<&2, Scope.Local<s>>
  for +env: Env.Environment<U, s, ctx>
  (Defined.DefinedCombinators(U, s, r, m, ctx, env))

# [proof->req~clafer-constraint-denotation~1]
law version_denote:
  for -U: Data
  for +r: R.Code<U>
  for +m: Binding.ModelCode<Fragment.support(), U>
  for +ctx: List<&2, Scope.Local<Fragment.support()>>
  for +env: Env.Environment<U, Fragment.support(), ctx>
  for +c: Expr.Expr<Fragment.support(), ctx, Scope.CollectionTy{Scope.Objects{Fragment.v_comp()}}>
  for +out: Maybe<&2, Z.Integer>
  (Denotation.Iff(
     Denotation.DenotesInt(U, Fragment.support(), r, m, ctx, env, Fragment.version_expr(ctx, c), out),
     Navigation.PredResult(U, r,
       Navigation.version_objects(U, m,
         Denotation.eval_obj(U, Fragment.support(), m, ctx, env, Fragment.v_comp(), c)),
       out)))

# [proof->req~clafer-constraint-denotation~1]
law display_version_denote:
  for -U: Data
  for +r: R.Code<U>
  for +m: Binding.ModelCode<Fragment.support(), U>
  for +d: U
  for +out: Maybe<&2, Z.Integer>
  (Denotation.Iff(
     Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
       Fragment.display_version(), out),
     Navigation.PredResult(U, r, Navigation.display_version_objects(U, m, d), out)))

# [proof->req~clafer-constraint-denotation~1]
law server_version_denote:
  for -U: Data
  for +r: R.Code<U>
  for +m: Binding.ModelCode<Fragment.support(), U>
  for +d: U
  for +out: Maybe<&2, Z.Integer>
  (Denotation.Iff(
     Denotation.DenotesInt(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
       Fragment.server_version(), out),
     Navigation.PredResult(U, r, Navigation.server_version_objects(U, m, d), out)))

# [proof->req~clafer-constraint-environments~1]
law version_denotation_defined:
  for -U: Data
  for +r: R.Code<U>
  for +m: Binding.ModelCode<Fragment.support(), U>
  for m_display1: Navigation.Model<U, r, m>
  for m_display2: Navigation.Model<U, r, m>
  for m_server1: Navigation.Model<U, r, m>
  for m_server2: Navigation.Model<U, r, m>
  for +d: U
  for hd: Vertex.Contains(U, Binding.obj_at(Fragment.support(), U, m, Fragment.v_display()), d)
  (Denotation.DefinedBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
     Fragment.comparison()))

# [proof->req~clafer-constraint-semantic-laws~1]
law version_comparison_agrees:
  for -U: Data
  for +r: R.Code<U>
  for +m: Binding.ModelCode<Fragment.support(), U>
  for +d: U
  for +out: Maybe<&2, Bool>
  for dec_disp: Defined.DisplayDefinedDec(U, r, m, d, out)
  (Denotation.Iff(
     Denotation.DenotesBool(U, Fragment.support(), r, m, [], Env.closed(U, Fragment.support(), d),
       Fragment.comparison(), out),
     Compare.CompareVersionsValid(U, r,
       Navigation.display_version_objects(U, m, d),
       Navigation.server_version_objects(U, m, d), out)))

# ============================================================================
# Section 9: Single-Site Q3 Mutation Gate & Executable Observations
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
law candidate_typed_and_card_one:
  (Fixture.CandidateTypedAndCardOne())

# [proof->req~clafer-constraint-semantic-laws~1]
law candidate_q3_intersection_exact:
  ({Candidate.selected_member(IntFixture.display_obj()) == True{} : Bool})

# [itest->req~clafer-integer-extraction~1]
law observations:
  ({Comparison.main() == [1n,0n,1n,1n,1n,1n,1n,0n,1n,0n,1n,0n,0n,1n,1n,1n] : List<&2,Nat>})
