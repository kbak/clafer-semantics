import Base
import ./Collection.bend as Collection
import ./Denotation.bend as Denotation
import ./Environment.bend as Env
import ./Footprint.bend as Footprint
import ../constraint_integer/Binding.bend as Binding
import ../constraint_integer/Navigation.bend as Navigation
import ../constraint_support/Support.bend as Support
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Scope.bend as Scope
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# Adopted language extension #134 to SoSyM Appendix 4 / Figure 28:
# empty-collection definedness, zero syntactic footprint, cardinality and
# multiplicity laws, set-algebraic identities and strict-zero laws, relational
# image/join annihilation, vacuous universal quantification, and undefined
# scalar integer extraction from emptiness (mirroring Clafer/Constraints/Empty.lean).

# ============================================================================
# 1. Empty collection definedness and zero syntactic footprint
# ============================================================================

# [proof->req~clafer-constraint-denotation~1]
def empty_defined(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>) ->
    Denotation.Defined(U, s, r, m, ctx, env, Scope.CollectionTy{k}, Expr.empty_expr(s, ctx, k)):
  Denotation.defined_coll(U, s, r, m, ctx, env, k, Expr.empty_expr(s, ctx, k))

# [proof->req~clafer-constraint-denotation~1]
def empty_extents(+s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +k: Scope.Collection<s>, +v: Support.Vertex(s)) ->
    {Footprint.observes_extent(s, ctx, Scope.CollectionTy{k}, Expr.empty_expr(s, ctx, k), v) == False{} : Bool}:
  Footprint.empty_extents(s, ctx, k, v)

# [proof->req~clafer-constraint-denotation~1]
def empty_maps(+s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +k: Scope.Collection<s>, +edge: Support.Edge(s)) ->
    {Footprint.observes_map(s, ctx, Scope.CollectionTy{k}, Expr.empty_expr(s, ctx, k), edge) == False{} : Bool}:
  Footprint.empty_maps(s, ctx, k, edge)

# [proof->req~clafer-constraint-denotation~1]
def empty_extents_and_maps(+s: Support.Support, +ctx: List<&2, Scope.Local<s>>,
    +k: Scope.Collection<s>, +v: Support.Vertex(s), +edge: Support.Edge(s)) ->
    ({Footprint.observes_extent(s, ctx, Scope.CollectionTy{k}, Expr.empty_expr(s, ctx, k), v) == False{} : Bool} &
     {Footprint.observes_map(s, ctx, Scope.CollectionTy{k}, Expr.empty_expr(s, ctx, k), edge) == False{} : Bool}):
  (empty_extents(s, ctx, k, v), empty_maps(s, ctx, k, edge))

# ============================================================================
# 2. Empty cardinality and multiplicity quantifiers (no / lone / some / one)
# ============================================================================

# [proof->req~clafer-constraint-denotation~1]
def cardinality_empty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>) ->
    Denotation.DenotesInt(U, s, r, m, ctx, env,
      Expr.cardinality_expr(s, ctx, k, Expr.empty_expr(s, ctx, k)),
      Some{Z.Nonnegative{0n}}):
  Denotation.denote_cardinality_intro(U, s, r, m, ctx, env, k,
    Expr.empty_expr(s, ctx, k), Some{Z.Nonnegative{0n}},
    Collection.has_card_zero_of_empty(Denotation.CollCarrier(U, s, k),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, Expr.empty_expr(s, ctx, k), elem),
      elem => bad => bad))

# [proof->req~clafer-constraint-denotation~1]
def no_empty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>) ->
    Denotation.Holds(U, s, r, m, ctx, env,
      Expr.no_expr(s, ctx, k, Expr.empty_expr(s, ctx, k))):
  Denotation.denote_equal_int_some(U, s, r, m, ctx, env,
    Expr.cardinality_expr(s, ctx, k, Expr.empty_expr(s, ctx, k)),
    Expr.integer_expr(s, ctx, Z.Nonnegative{0n}),
    Z.Nonnegative{0n}, Z.Nonnegative{0n},
    cardinality_empty(U, s, r, m, ctx, env, k),
    Denotation.denote_integer_intro(U, s, r, m, ctx, env, Z.Nonnegative{0n}))

# [proof->req~clafer-constraint-denotation~1]
def lone_empty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>) ->
    Denotation.Holds(U, s, r, m, ctx, env,
      Expr.lone_expr(s, ctx, k, Expr.empty_expr(s, ctx, k))):
  Denotation.denote_less_some(U, s, r, m, ctx, env,
    Expr.cardinality_expr(s, ctx, k, Expr.empty_expr(s, ctx, k)),
    Expr.integer_expr(s, ctx, Z.Nonnegative{2n}),
    Z.Nonnegative{0n}, Z.Nonnegative{2n},
    cardinality_empty(U, s, r, m, ctx, env, k),
    Denotation.denote_integer_intro(U, s, r, m, ctx, env, Z.Nonnegative{2n}))

# [proof->req~clafer-constraint-denotation~1]
def some_empty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.some_expr(s, ctx, k, Expr.empty_expr(s, ctx, k)),
      Some{False{}}):
  Denotation.denote_less_some(U, s, r, m, ctx, env,
    Expr.integer_expr(s, ctx, Z.Nonnegative{0n}),
    Expr.cardinality_expr(s, ctx, k, Expr.empty_expr(s, ctx, k)),
    Z.Nonnegative{0n}, Z.Nonnegative{0n},
    Denotation.denote_integer_intro(U, s, r, m, ctx, env, Z.Nonnegative{0n}),
    cardinality_empty(U, s, r, m, ctx, env, k))

# [proof->req~clafer-constraint-denotation~1]
def one_empty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>) ->
    Denotation.DenotesBool(U, s, r, m, ctx, env,
      Expr.one_expr(s, ctx, k, Expr.empty_expr(s, ctx, k)),
      Some{False{}}):
  Denotation.denote_equal_int_some(U, s, r, m, ctx, env,
    Expr.cardinality_expr(s, ctx, k, Expr.empty_expr(s, ctx, k)),
    Expr.integer_expr(s, ctx, Z.Nonnegative{1n}),
    Z.Nonnegative{0n}, Z.Nonnegative{1n},
    cardinality_empty(U, s, r, m, ctx, env, k),
    Denotation.denote_integer_intro(U, s, r, m, ctx, env, Z.Nonnegative{1n}))

# [proof->req~clafer-constraint-denotation~1]
def empty_cardinality_and_multiplicity(-U: Data, +s: Support.Support, +r: R.Code<U>,
    +m: Binding.ModelCode<s, U>, +ctx: List<&2, Scope.Local<s>>,
    +env: Env.Environment<U, s, ctx>, +k: Scope.Collection<s>) ->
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
          Expr.one_expr(s, ctx, k, Expr.empty_expr(s, ctx, k)), Some{False{}}))))):
  (cardinality_empty(U, s, r, m, ctx, env, k),
   (no_empty(U, s, r, m, ctx, env, k),
    (lone_empty(U, s, r, m, ctx, env, k),
     (some_empty(U, s, r, m, ctx, env, k),
      one_empty(U, s, r, m, ctx, env, k)))))

# ============================================================================
# 3. Set-algebraic identity laws (union_empty, empty_union, difference_empty)
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
def union_empty(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
    Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m, ctx, env, k,
        Expr.set_op_expr(s, ctx, Expr.UnionOp{}, k, a, Expr.empty_expr(s, ctx, k)), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, a, elem)):
  Collection.op_obj_union_empty_right(Denotation.CollCarrier(U, s, k),
    elem => Denotation.eval_coll(U, s, m, ctx, env, k, a, elem))

# [proof->req~clafer-constraint-semantic-laws~1]
def empty_union(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
    Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m, ctx, env, k,
        Expr.set_op_expr(s, ctx, Expr.UnionOp{}, k, Expr.empty_expr(s, ctx, k), a), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, a, elem)):
  Collection.op_obj_union_empty_left(Denotation.CollCarrier(U, s, k),
    elem => Denotation.eval_coll(U, s, m, ctx, env, k, a, elem))

# [proof->req~clafer-constraint-semantic-laws~1]
def difference_empty(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
    Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m, ctx, env, k,
        Expr.set_op_expr(s, ctx, Expr.DifferenceOp{}, k, a, Expr.empty_expr(s, ctx, k)), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, a, elem)):
  Collection.op_obj_diff_empty_right(Denotation.CollCarrier(U, s, k),
    elem => Denotation.eval_coll(U, s, m, ctx, env, k, a, elem))

# [proof->req~clafer-constraint-semantic-laws~1]
def empty_set_identities(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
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
        elem => Denotation.eval_coll(U, s, m, ctx, env, k, a, elem)))):
  (union_empty(U, s, m, ctx, env, k, a),
   (empty_union(U, s, m, ctx, env, k, a),
    difference_empty(U, s, m, ctx, env, k, a)))

# ============================================================================
# 4. Strict annihilation, subset, image, and join laws on empty collections
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
def intersection_empty(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
    Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m, ctx, env, k,
        Expr.set_op_expr(s, ctx, Expr.IntersectionOp{}, k, a, Expr.empty_expr(s, ctx, k)), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, Expr.empty_expr(s, ctx, k), elem)):
  Collection.op_obj_inter_empty_right(Denotation.CollCarrier(U, s, k),
    elem => Denotation.eval_coll(U, s, m, ctx, env, k, a, elem))

# [proof->req~clafer-constraint-semantic-laws~1]
def empty_intersection(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
    Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m, ctx, env, k,
        Expr.set_op_expr(s, ctx, Expr.IntersectionOp{}, k, Expr.empty_expr(s, ctx, k), a), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, Expr.empty_expr(s, ctx, k), elem)):
  Collection.op_obj_inter_empty_left(Denotation.CollCarrier(U, s, k),
    elem => Denotation.eval_coll(U, s, m, ctx, env, k, a, elem))

# [proof->req~clafer-constraint-semantic-laws~1]
def empty_difference(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
    Denotation.CollSame(U, s, k,
      elem => Denotation.eval_coll(U, s, m, ctx, env, k,
        Expr.set_op_expr(s, ctx, Expr.DifferenceOp{}, k, Expr.empty_expr(s, ctx, k), a), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, k, Expr.empty_expr(s, ctx, k), elem)):
  Collection.op_obj_diff_empty_left(Denotation.CollCarrier(U, s, k),
    elem => Denotation.eval_coll(U, s, m, ctx, env, k, a, elem))

# [proof->req~clafer-constraint-semantic-laws~1]
def empty_subset(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>) ->
    Denotation.Holds(U, s, r, m, ctx, env,
      Expr.subset_expr(s, ctx, k, Expr.empty_expr(s, ctx, k), a)):
  Denotation.denote_subset_true(U, s, r, m, ctx, env, k,
    Expr.empty_expr(s, ctx, k), a,
    elem => bad => Index.absurd(Denotation.eval_coll(U, s, m, ctx, env, k, a, elem), bad))

# [proof->req~clafer-constraint-semantic-laws~1]
def image_empty(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>) ->
    Denotation.CollSame(U, s, Scope.Objects{y},
      elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Objects{y},
        Expr.image_expr(s, ctx, x, y, a, Expr.empty_expr(s, ctx, Scope.Relation{x, y})), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Objects{y},
        Expr.empty_expr(s, ctx, Scope.Objects{y}), elem)):
  Collection.rel_image_empty_right(U,
    w => Denotation.eval_obj(U, s, m, ctx, env, x, a, w))

# [proof->req~clafer-constraint-semantic-laws~1]
def empty_image(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s),
    +rel: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>) ->
    Denotation.CollSame(U, s, Scope.Objects{y},
      elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Objects{y},
        Expr.image_expr(s, ctx, x, y, Expr.empty_expr(s, ctx, Scope.Objects{x}), rel), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Objects{y},
        Expr.empty_expr(s, ctx, Scope.Objects{y}), elem)):
  Collection.rel_image_empty_left(U,
    p => q => Denotation.eval_rel(U, s, m, ctx, env, x, y, rel, p, q))

# [proof->req~clafer-constraint-semantic-laws~1]
def join_empty(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s), +z: Support.Vertex(s),
    +a: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>) ->
    Denotation.CollSame(U, s, Scope.Relation{x, z},
      elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, z},
        Expr.join_expr(s, ctx, x, y, z, a, Expr.empty_expr(s, ctx, Scope.Relation{y, z})), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, z},
        Expr.empty_expr(s, ctx, Scope.Relation{x, z}), elem)):
  Denotation.coll_same_rel_from(U, s, x, z,
    elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, z},
      Expr.join_expr(s, ctx, x, y, z, a, Expr.empty_expr(s, ctx, Scope.Relation{y, z})), elem),
    elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, z},
      Expr.empty_expr(s, ctx, Scope.Relation{x, z}), elem),
    Collection.rel_join_empty_right(U,
      u => v => Denotation.eval_rel(U, s, m, ctx, env, x, y, a, u, v)))

# [proof->req~clafer-constraint-semantic-laws~1]
def empty_join(-U: Data, +s: Support.Support, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +x: Support.Vertex(s), +y: Support.Vertex(s), +z: Support.Vertex(s),
    +b: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}>) ->
    Denotation.CollSame(U, s, Scope.Relation{x, z},
      elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, z},
        Expr.join_expr(s, ctx, x, y, z, Expr.empty_expr(s, ctx, Scope.Relation{x, y}), b), elem),
      elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, z},
        Expr.empty_expr(s, ctx, Scope.Relation{x, z}), elem)):
  Denotation.coll_same_rel_from(U, s, x, z,
    elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, z},
      Expr.join_expr(s, ctx, x, y, z, Expr.empty_expr(s, ctx, Scope.Relation{x, y}), b), elem),
    elem => Denotation.eval_coll(U, s, m, ctx, env, Scope.Relation{x, z},
      Expr.empty_expr(s, ctx, Scope.Relation{x, z}), elem),
    Collection.rel_join_empty_left(U,
      v => w => Denotation.eval_rel(U, s, m, ctx, env, y, z, b, v, w)))

# [proof->req~clafer-constraint-semantic-laws~1]
def empty_strict_laws(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +k: Scope.Collection<s>, +a: Expr.Expr<s, ctx, Scope.CollectionTy{k}>,
    +x: Support.Vertex(s), +y: Support.Vertex(s), +z: Support.Vertex(s),
    +base: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Objects{x}}>,
    +rel_xy: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{x, y}}>,
    +rel_yz: Expr.Expr<s, ctx, Scope.CollectionTy{Scope.Relation{y, z}}>) ->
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
               Expr.empty_expr(s, ctx, Scope.Relation{x, z}), elem))))))))):
  (intersection_empty(U, s, m, ctx, env, k, a),
   (empty_intersection(U, s, m, ctx, env, k, a),
    (empty_difference(U, s, m, ctx, env, k, a),
     (empty_subset(U, s, r, m, ctx, env, k, a),
      (image_empty(U, s, m, ctx, env, x, y, base),
       (empty_image(U, s, m, ctx, env, x, y, rel_xy),
        (join_empty(U, s, m, ctx, env, x, y, z, rel_xy),
         empty_join(U, s, m, ctx, env, x, y, z, rel_yz))))))))

# ============================================================================
# 5. Vacuous universal quantification and undefined integer extraction
# ============================================================================

# [proof->req~clafer-constraint-semantic-laws~1]
def all_empty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +b: Scope.Local<s>, +fresh: {Scope.fresh_in(s, Scope.local_id(s, b), ctx) == True{} : Bool},
    +body: Expr.Expr<s, b <> ctx, Scope.BooleanTy{}>) ->
    Denotation.Holds(U, s, r, m, ctx, env,
      Expr.all_expr(s, ctx, b, fresh,
        Expr.empty_expr(s, ctx, Scope.Objects{Scope.local_element(s, b)}), body)):
  Denotation.denote_all_intro(U, s, r, m, ctx, env, b, fresh,
    Expr.empty_expr(s, ctx, Scope.Objects{Scope.local_element(s, b)}), body,
    Some{True{}},
    Denotation.universal_empty(U,
      u => Denotation.eval_obj(U, s, m, ctx, env, Scope.local_element(s, b),
        Expr.empty_expr(s, ctx, Scope.Objects{Scope.local_element(s, b)}), u),
      x => ob => Denotation.DenotesBool(U, s, r, m, b <> ctx, Env.push(U, s, ctx, b, x, env), body, ob),
      x => bad => bad))

# [proof->req~clafer-constraint-semantic-laws~1]
def integer_of_empty(-U: Data, +s: Support.Support, +r: R.Code<U>, +m: Binding.ModelCode<s, U>,
    +ctx: List<&2, Scope.Local<s>>, +env: Env.Environment<U, s, ctx>,
    +v: Support.Vertex(s), +primitive: {Support.is_integer(s, v) == True{} : Bool},
    enc_live: Fn.Realizes(Z.Integer, U, R.encoding(U, r))) ->
    Denotation.DenotesInt(U, s, r, m, ctx, env,
      Expr.integer_of_expr(s, ctx, v, primitive, Expr.empty_expr(s, ctx, Scope.Objects{v})),
      None{}):
  Denotation.denote_integer_of_intro(U, s, r, m, ctx, env, v, primitive,
    Expr.empty_expr(s, ctx, Scope.Objects{v}), None{},
    Navigation.pred_none_of_empty(U, r,
      u => Denotation.eval_obj(U, s, m, ctx, env, v, Expr.empty_expr(s, ctx, Scope.Objects{v}), u),
      enc_live,
      u => bad => bad))
