import Base
import ../constraint_typing/Expr.bend as Expr
import ../constraint_integer/Fixture.bend as IntFixture
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# Single-site Q3 ordinary-intersection mutation candidate for #385:
# On the Appendix 6 model (IntegerExamples.model 2 3), the extent of `comp` is
# {ecu_obj, display_obj} and `widen(this)` at `display` is {display_obj}.
# When True{}, `IntersectionOp{}` uses ordinary set intersection (a && b),
# yielding {display_obj}. When False{}, `IntersectionOp{}` is mutated to set
# difference (a && !b), yielding {ecu_obj}. Under BOTH values, the selected
# collection remains a cardinality-1 singleton subset of `comp` (`selected_in_comp`,
# `selected_witness_in`, `selected_witness_unique`), isolating the Q3 choice of
# ordinary intersection from subset-of-comp and singleton-cardinality checks.
def use_ordinary_intersection() -> Bool:
  True{}

def bnot(a: Bool) -> Bool:
  match a:
    case True{}: False{}
    case False{}: True{}

def band(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}: b
    case False{}: False{}

def bor(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}: True{}
    case False{}: b

def intersection_op(keep: Bool) -> Expr.SetOp:
  match keep:
    case True{}: Expr.IntersectionOp{}
    case False{}: Expr.DifferenceOp{}

# [impl->req~clafer-constraint-denotation~1]
def candidate_set_op(+keep: Bool, op: Expr.SetOp) -> Expr.SetOp:
  match op:
    case Expr.UnionOp{}: Expr.UnionOp{}
    case Expr.DifferenceOp{}: Expr.DifferenceOp{}
    case Expr.IntersectionOp{}: intersection_op(keep)

# Concrete membership predicates on IntegerExamples.model(2, 3):
# comp = {ecu_obj, display_obj}, widen(this) = {display_obj}.
def is_in_comp(x: IntFixture.U()) -> Bool:
  match x:
    case Inl{i}:
      match i:
        case Index.ZeroIndex{}: True{}
        case Index.NextIndex{j}:
          match j:
            case Index.ZeroIndex{}: True{}
            case Index.NextIndex{k}: False{}
    case Inr{n}: False{}

def is_in_this(x: IntFixture.U()) -> Bool:
  match x:
    case Inl{i}:
      match i:
        case Index.ZeroIndex{}: False{}
        case Index.NextIndex{j}:
          match j:
            case Index.ZeroIndex{}: True{}
            case Index.NextIndex{k}: False{}
    case Inr{n}: False{}

# [impl->req~clafer-constraint-denotation~1]
def eval_op_bool(op: Expr.SetOp, a: Bool, b: Bool) -> Bool:
  match op:
    case Expr.UnionOp{}: bor(a,b)
    case Expr.DifferenceOp{}: band(a,bnot(b))
    case Expr.IntersectionOp{}: band(a,b)

def selected_op() -> Expr.SetOp:
  candidate_set_op(use_ordinary_intersection(),Expr.IntersectionOp{})

def member_at(+keep: Bool, +x: IntFixture.U()) -> Bool:
  eval_op_bool(candidate_set_op(keep,Expr.IntersectionOp{}),is_in_comp(x),is_in_this(x))

# [impl->req~clafer-constraint-denotation~1]
def selected_member(+x: IntFixture.U()) -> Bool:
  eval_op_bool(selected_op(),is_in_comp(x),is_in_this(x))

def witness_elem_at(keep: Bool) -> IntFixture.U():
  match keep:
    case True{}: IntFixture.display_obj()
    case False{}: IntFixture.ecu_obj()

def selected_witness_elem() -> IntFixture.U():
  witness_elem_at(use_ordinary_intersection())

def band_left(+a: Bool, +b: Bool, h: {band(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: Logic.absurd({False{} == True{} : Bool},Logic.false_true(h))

def in_comp_at(+keep: Bool, +x: IntFixture.U(),
    h: {member_at(keep,x) == True{} : Bool}) -> {is_in_comp(x) == True{} : Bool}:
  match keep:
    case True{}: band_left(is_in_comp(x),is_in_this(x),h)
    case False{}: band_left(is_in_comp(x),bnot(is_in_this(x)),h)

# [proof->req~clafer-constraint-semantic-laws~1]
def selected_in_comp(+x: IntFixture.U(),
    h: {selected_member(x) == True{} : Bool}) -> {is_in_comp(x) == True{} : Bool}:
  in_comp_at(use_ordinary_intersection(),x,h)

def witness_in_at(+keep: Bool) -> {member_at(keep,witness_elem_at(keep)) == True{} : Bool}:
  match keep:
    case True{}: {==}
    case False{}: {==}

# [proof->req~clafer-constraint-semantic-laws~1]
def selected_witness_in() -> {selected_member(selected_witness_elem()) == True{} : Bool}:
  witness_in_at(use_ordinary_intersection())

def witness_unique_at(+keep: Bool, +x: IntFixture.U(),
    h: {member_at(keep,x) == True{} : Bool}) -> {x == witness_elem_at(keep) : IntFixture.U()}:
  match keep x:
    case True{} Inl{Index.ZeroIndex{}}:
      Logic.absurd({IntFixture.ecu_obj() == IntFixture.display_obj() : IntFixture.U()},Logic.false_true(h))
    case True{} Inl{Index.NextIndex{Index.ZeroIndex{}}}:
      {==}
    case True{} Inl{Index.NextIndex{Index.NextIndex{k}}}:
      Logic.absurd({Inl{Index.NextIndex{Index.NextIndex{k}}} == IntFixture.display_obj() : IntFixture.U()},Logic.false_true(h))
    case True{} Inr{n}:
      Logic.absurd({Inr{n} == IntFixture.display_obj() : IntFixture.U()},Logic.false_true(h))
    case False{} Inl{Index.ZeroIndex{}}:
      {==}
    case False{} Inl{Index.NextIndex{Index.ZeroIndex{}}}:
      Logic.absurd({IntFixture.display_obj() == IntFixture.ecu_obj() : IntFixture.U()},Logic.false_true(h))
    case False{} Inl{Index.NextIndex{Index.NextIndex{k}}}:
      Logic.absurd({Inl{Index.NextIndex{Index.NextIndex{k}}} == IntFixture.ecu_obj() : IntFixture.U()},Logic.false_true(h))
    case False{} Inr{n}:
      Logic.absurd({Inr{n} == IntFixture.ecu_obj() : IntFixture.U()},Logic.false_true(h))

# [proof->req~clafer-constraint-semantic-laws~1]
def selected_witness_unique(+x: IntFixture.U(),
    h: {selected_member(x) == True{} : Bool}) -> {x == selected_witness_elem() : IntFixture.U()}:
  witness_unique_at(use_ordinary_intersection(),x,h)

def bool_to_nat(b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

def selected_has_display_verdict() -> Nat:
  bool_to_nat(selected_member(IntFixture.display_obj()))
