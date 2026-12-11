import Base
import ../Common/Logic.bend as Logic
import ../Common/Nat.bend as NatLib
import ../Common/Fin.bend as FinLib
import ./Graph.bend as Graph
import ./Span.bend as Span
import ./Predicates.bend as Predicates

# Canonical finite witnesses mirroring:
#   DPGraph/Examples.lean
#   DPGraph/SemanticsExamples.lean
#   DPGraph/Span/Examples.lean
#   DPGraph/Predicates/Examples.lean
#   DPGraph/Predicates/Examples/FunctionalKey.lean
# Does NOT import Candidate.bend so mutant-bundle verification stays independent.

# ---------------------------------------------------------------------------
# Finite index and extent helpers
# ---------------------------------------------------------------------------

def f1_0() -> FinLib.At(1n):
  FinLib.ZeroIndex{}

def f2_0() -> FinLib.At(2n):
  FinLib.ZeroIndex{}

def f2_1() -> FinLib.At(2n):
  FinLib.NextIndex{FinLib.ZeroIndex{}}

def f3_0() -> FinLib.At(3n):
  FinLib.ZeroIndex{}

def f3_1() -> FinLib.At(3n):
  FinLib.NextIndex{FinLib.ZeroIndex{}}

def f3_2() -> FinLib.At(3n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}

def unit_ext() -> FinLib.Vec(Bool, 1n):
  FinLib.Cell{True{}, FinLib.VNil{}}

def bool_ext() -> FinLib.Vec(Bool, 2n):
  FinLib.Cell{True{}, FinLib.Cell{True{}, FinLib.VNil{}}}

def singleton0_ext() -> FinLib.Vec(Bool, 2n):
  FinLib.Cell{True{}, FinLib.Cell{False{}, FinLib.VNil{}}}

# ---------------------------------------------------------------------------
# DPGraph.Examples and DPGraph.SemanticsExamples witnesses (SoSyM B.4–B.5)
# ---------------------------------------------------------------------------

# [impl->req~dpgraph-examples~1]
type MarkSym is Data:
  Mark{}

# Three vertices (0 = source, 1 = target, 2 = isolated) and two parallel arrows 0 -> 1.
# [impl->req~dpgraph-examples~1]
def arity_graph() -> Graph.Graph<3n, 2n>:
  Graph.Graph{
    FinLib.Cell{f3_0(), FinLib.Cell{f3_0(), FinLib.VNil{}}},
    FinLib.Cell{f3_1(), FinLib.Cell{f3_1(), FinLib.VNil{}}}
  }

# Keeps vertices fixed and collapses both parallel arrows to arrow 0.
# [impl->req~dpgraph-examples~1]
def collapse_map() -> Graph.GraphMap<3n, 2n, 3n, 2n>:
  Graph.GraphMap{
    FinLib.indices(3n),
    FinLib.Cell{f2_0(), FinLib.Cell{f2_0(), FinLib.VNil{}}}
  }

# Keeps vertices fixed and swaps the two parallel arrows.
# [impl->req~dpgraph-examples~1]
def swap_map() -> Graph.GraphMap<3n, 2n, 3n, 2n>:
  Graph.GraphMap{
    FinLib.indices(3n),
    FinLib.Cell{f2_1(), FinLib.Cell{f2_0(), FinLib.VNil{}}}
  }

# [impl->req~dpgraph-examples~1]
def source_formula() -> Graph.Formula<MarkSym, 3n, 2n>:
  Graph.Formula{Mark{}, 3n, 2n, Graph.id_map(3n, 2n)}

# [impl->req~dpgraph-examples~1]
def target_formula() -> Graph.Formula<MarkSym, 3n, 2n>:
  Graph.Formula{Mark{}, 3n, 2n, collapse_map()}

# [impl->req~dpgraph-examples~1]
def source_graph() -> Graph.DPGraph<MarkSym, 3n, 2n>:
  Graph.DPGraph{arity_graph(), [source_formula()]}

# [impl->req~dpgraph-examples~1]
def target_graph() -> Graph.DPGraph<MarkSym, 3n, 2n>:
  Graph.DPGraph{arity_graph(), [target_formula()]}

# [impl->req~dpgraph-examples~1]
# [proof->req~dpgraph-examples~1]
def collapse_hom() -> Graph.Hom<MarkSym, 3n, 2n, 3n, 2n, source_graph(), target_graph()>:
  Graph.Hom{collapse_map(), {==}, (Inl{{==}}, Unit{})}

# Decidable formula equality for MarkSym formulas (purely executable).
def vec_fin_hetero_eq(+k: Nat, +n1: Nat, +n2: Nat,
    +xs: FinLib.Vec(FinLib.At(k), n1), +ys: FinLib.Vec(FinLib.At(k), n2)) -> Bool:
  match n1 n2:
    case 0n 0n: True{}
    case 0n 1n+_: False{}
    case 1n+_ 0n: False{}
    case 1n+p1 1n+p2:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          Bool.and(FinLib.fin_eq(k, hx, hy), vec_fin_hetero_eq(k, p1, p2, tx, ty))

def mark_formula_eq(+nv: Nat, +ne: Nat,
    +f1: Graph.Formula<MarkSym, nv, ne>,
    +f2: Graph.Formula<MarkSym, nv, ne>) -> Bool:
  match f1 f2:
    case Graph.Formula{Mark{}, av1, ae1, Graph.GraphMap{o1, m1}} Graph.Formula{Mark{}, av2, ae2, Graph.GraphMap{o2, m2}}:
      Bool.and(vec_fin_hetero_eq(nv, av1, av2, o1, o2), vec_fin_hetero_eq(ne, ae1, ae2, m1, m2))

# Abstract equalArrows interpretation: the two parallel arrows must have equal images.
# [impl->req~dpgraph-semantics-examples~1]
def equal_arrows_meaning(phi: Graph.Formula<MarkSym, 3n, 2n>) -> Bool:
  match phi:
    case Graph.Formula{_, _, ane, b}:
      match ane:
        case 0n: False{}
        case 1n+e1:
          match e1:
            case 0n: False{}
            case 1n+e2:
              match e2:
                case 0n:
                  match b:
                    case Graph.GraphMap{_, FinLib.Cell{a0, FinLib.Cell{a1, FinLib.VNil{}}}}:
                      FinLib.fin_eq(2n, a0, a1)
                case 1n+_: False{}

# [impl->req~dpgraph-semantics-examples~1]
def equal_arrows() -> Graph.Interpretation<MarkSym, 3n, 2n>:
  Graph.Interpretation{equal_arrows_meaning}

# [impl->req~dpgraph-semantics-examples~1]
# [proof->req~dpgraph-semantics-examples~1]
def target_model() -> Graph.Model<MarkSym, 3n, 2n, 3n, 2n, equal_arrows(), target_graph(), arity_graph()>:
  Graph.Model{Graph.id_map(3n, 2n), {==}, ({==}, Unit{})}

# [impl->req~dpgraph-semantics-examples~1]
# [proof->req~dpgraph-semantics-examples~1]
def restricted_model() -> Graph.Model<MarkSym, 3n, 2n, 3n, 2n, equal_arrows(), source_graph(), arity_graph()>:
  Graph.reduct(MarkSym, 3n, 2n, 3n, 2n, 3n, 2n, equal_arrows(),
    source_graph(), target_graph(), arity_graph(), collapse_hom(), target_model())

def equal_arrows_all_sat_bool(+nv: Nat, +ne: Nat,
    +decls: List<&2, Graph.Formula<MarkSym, nv, ne>>,
    +m: Graph.GraphMap<nv, ne, 3n, 2n>) -> Bool:
  match decls:
    case Nil{}: True{}
    case phi <> rest:
      Bool.and(
        Graph.interp_eval(MarkSym, 3n, 2n, equal_arrows(),
          Graph.translate(MarkSym, nv, ne, 3n, 2n, phi, m)),
        equal_arrows_all_sat_bool(nv, ne, rest, m))

def equal_arrows_is_model_bool(+nv: Nat, +ne: Nat,
    +g: Graph.DPGraph<MarkSym, nv, ne>,
    +m: Graph.GraphMap<nv, ne, 3n, 2n>) -> Bool:
  Bool.and(
    Graph.is_hom_bool(nv, ne, 3n, 2n, Graph.dp_carrier(MarkSym, nv, ne, g), arity_graph(), m),
    equal_arrows_all_sat_bool(nv, ne, Graph.dp_decls(MarkSym, nv, ne, g), m))

# ---------------------------------------------------------------------------
# DPGraph.Span.Examples witnesses (SoSyM B.1–B.2, accepted Q1)
# ---------------------------------------------------------------------------

# Two distinct links sharing both endpoints (0, 0).
# [impl->req~span-examples~1]
def parallel_span() -> Span.Span(1n, 1n):
  [Span.Link{f1_0(), f1_0()}, Span.Link{f1_0(), f1_0()}]

# Two-path composition witness over universe 2 (source {0}, mid {0, 1}, target {0}).
# [impl->req~span-examples~1]
def first_span() -> Span.Span(2n, 2n):
  [Span.Link{f2_0(), f2_0()}, Span.Link{f2_0(), f2_1()}]

# [impl->req~span-examples~1]
def second_span() -> Span.Span(2n, 2n):
  [Span.Link{f2_0(), f2_0()}, Span.Link{f2_1(), f2_0()}]

# Reduced relational composite has only a single link (0, 0).
# [impl->req~span-examples~1]
def reduced_comp_span() -> Span.Span(2n, 2n):
  [Span.Link{f2_0(), f2_0()}]

def red_comp_agrees_row(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span.Span(na, nb), +s2: Span.Span(nb, nc),
    +a: FinLib.At(na), +mc: Nat, +cs: FinLib.Vec(FinLib.At(nc), mc)) -> Bool:
  match mc:
    case 0n: True{}
    case 1n+p:
      match cs:
        case FinLib.Cell{c, tl}:
          Bool.and(
            Logic.bool_eq(
              Span.red_bool(na, nc, Span.comp(na, nb, nc, s1, s2), a, c),
              Span.relation_comp_bool(na, nb, nc, s1, s2, a, c)),
            red_comp_agrees_row(na, nb, nc, s1, s2, a, p, tl))

def red_comp_agrees_over(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span.Span(na, nb), +s2: Span.Span(nb, nc),
    +ma: Nat, +as: FinLib.Vec(FinLib.At(na), ma)) -> Bool:
  match ma:
    case 0n: True{}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tl}:
          Bool.and(
            red_comp_agrees_row(na, nb, nc, s1, s2, a, nc, FinLib.indices(nc)),
            red_comp_agrees_over(na, nb, nc, s1, s2, p, tl))

def red_comp_agrees_bool(+na: Nat, +nb: Nat, +nc: Nat,
    +s1: Span.Span(na, nb), +s2: Span.Span(nb, nc)) -> Bool:
  red_comp_agrees_over(na, nb, nc, s1, s2, na, FinLib.indices(na))

# [proof->req~span-examples~1]
def parallel_not_set_valued_proof() -> {Span.set_valued_bool(1n, 1n, parallel_span()) == False{} : Bool}:
  {==}

# [proof->req~span-examples~1]
def two_path_not_commutation_proof() ->
    {Predicates.commutation_bool(2n, first_span(), second_span(), reduced_comp_span()) == False{} : Bool}:
  {==}

# ---------------------------------------------------------------------------
# DPGraph.Predicates.Examples witnesses (SoSyM Table 3, A.1, Q1, Q8)
# ---------------------------------------------------------------------------

# [impl->req~predicate-examples~1]
def two_span() -> Span.Span(1n, 1n):
  [Span.Link{f1_0(), f1_0()}, Span.Link{f1_0(), f1_0()}]

# Relabeled copy of two_span (same endpoint multiplicities).
# [impl->req~predicate-examples~1]
def lifted_two_span() -> Span.Span(1n, 1n):
  [Span.Link{f1_0(), f1_0()}, Span.Link{f1_0(), f1_0()}]

# Outgoing count 2 from object 0, incoming count 1 to each target in {0, 1}.
# [impl->req~predicate-examples~1]
def split_span() -> Span.Span(2n, 2n):
  [Span.Link{f2_0(), f2_0()}, Span.Link{f2_0(), f2_1()}]

# Two singleton images partitioning {0, 1}.
# [impl->req~predicate-examples~1]
def singleton_image(+b: FinLib.At(2n)) -> Span.Span(2n, 2n):
  [Span.Link{f2_0(), b}]

# [impl->req~predicate-examples~1]
def partition_legs() -> FinLib.Vec(Span.Span(2n, 2n), 2n):
  FinLib.Cell{singleton_image(f2_0()), FinLib.Cell{singleton_image(f2_1()), FinLib.VNil{}}}

# Bag-valued partition: duplicate links within each leg, still disjoint across legs (Q8).
# [impl->req~predicate-examples~1]
def bag_partition_leg0() -> Span.Span(2n, 2n):
  [Span.Link{f2_0(), f2_0()}, Span.Link{f2_0(), f2_0()}]

# [impl->req~predicate-examples~1]
def bag_partition_leg1() -> Span.Span(2n, 2n):
  [Span.Link{f2_0(), f2_1()}, Span.Link{f2_0(), f2_1()}]

# [impl->req~predicate-examples~1]
def bag_partition_legs() -> FinLib.Vec(Span.Span(2n, 2n), 2n):
  FinLib.Cell{bag_partition_leg0(), FinLib.Cell{bag_partition_leg1(), FinLib.VNil{}}}

# Repeated singleton image 0 on both legs fails Q8 disjointness.
# [impl->req~predicate-examples~1]
def repeated_legs() -> FinLib.Vec(Span.Span(2n, 2n), 2n):
  FinLib.Cell{singleton_image(f2_0()), FinLib.Cell{singleton_image(f2_0()), FinLib.VNil{}}}

# Inclusion witnesses: proper inclusion {0} -> {0, 1}, non-identity permutation, duplicated identity.
# [impl->req~predicate-examples~1]
def proper_inclusion() -> Span.Span(2n, 2n):
  [Span.Link{f2_0(), f2_0()}]

# [impl->req~predicate-examples~1]
def permutation_span() -> Span.Span(2n, 2n):
  [Span.Link{f2_0(), f2_1()}, Span.Link{f2_1(), f2_0()}]

# [impl->req~predicate-examples~1]
def duplicated_identity() -> Span.Span(1n, 1n):
  [Span.Link{f1_0(), f1_0()}, Span.Link{f1_0(), f1_0()}]

# Bag-sensitive Key witness (DPGraph.Predicates.Examples.bagKey):
# Two source objects 0 and 1 have the SAME existential support {0},
# but object 0 has 1 link (0, 0) while object 1 has 2 parallel links (1, 0), (1, 0).
# Thus bag_key_bool returns True{} while support_key_bool returns False{}.
# [impl->req~predicate-examples~1]
def bag_key_span() -> Span.Span(2n, 2n):
  [Span.Link{f2_0(), f2_0()}, Span.Link{f2_1(), f2_0()}, Span.Link{f2_1(), f2_0()}]

# [impl->req~predicate-examples~1]
def bag_key_legs() -> FinLib.Vec(Span.Span(2n, 2n), 1n):
  FinLib.Cell{bag_key_span(), FinLib.VNil{}}

# Functional-key Remarriage witnesses (DPGraph/Predicates/Examples/FunctionalKey.lean):
# Two marriages 0, 1 of the same spouses (wife = 0, husband = 1) on distinct dates (0, 1).
# [impl->req~predicate-examples~1]
def remarriage_wife() -> Span.Span(2n, 2n):
  Span.of_function(2n, 2n, FinLib.Cell{f2_0(), FinLib.Cell{f2_0(), FinLib.VNil{}}})

# [impl->req~predicate-examples~1]
def remarriage_husband() -> Span.Span(2n, 2n):
  Span.of_function(2n, 2n, FinLib.Cell{f2_1(), FinLib.Cell{f2_1(), FinLib.VNil{}}})

# [impl->req~predicate-examples~1]
def remarriage_date() -> Span.Span(2n, 2n):
  Span.of_function(2n, 2n, FinLib.Cell{f2_0(), FinLib.Cell{f2_1(), FinLib.VNil{}}})

# [impl->req~predicate-examples~1]
def remarriage_spouses() -> FinLib.Vec(Span.Span(2n, 2n), 2n):
  FinLib.Cell{remarriage_wife(), FinLib.Cell{remarriage_husband(), FinLib.VNil{}}}

# [impl->req~predicate-examples~1]
def remarriage_spouse_date() -> FinLib.Vec(Span.Span(2n, 2n), 3n):
  FinLib.Cell{remarriage_wife(),
    FinLib.Cell{remarriage_husband(),
      FinLib.Cell{remarriage_date(), FinLib.VNil{}}}}

# [proof->req~predicate-examples~1]
def bag_key_separation_proof() ->
    Logic.And({Predicates.bag_key_bool(2n, 1n, bool_ext(), bag_key_legs()) == True{} : Bool},
              {Predicates.support_key_bool(2n, 1n, bool_ext(), bag_key_legs()) == False{} : Bool}):
  ({==}, {==})
