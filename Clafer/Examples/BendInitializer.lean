module

public import Clafer.Behavioral.InitializerCandidate

/-!
# Scalar initializer observations

Behavioral §6.1, with the adopted #169/#170 declaration guard and D3 partial
arithmetic. This nonnegative literal/division fragment has one optional head.
Undefined, defined empty and defined singleton observations stay distinct.
The bridge proves the decision agrees with the existing guard, not with Bend.
-/

@[expose] public section
namespace Clafer.Examples.BendInitializer
open Behavioral

inductive Token where
  | empty
  | literal (value : Nat)
  | divide

/-- Postfix serialization of finite empty/literal/division expression trees. -/
abbrev Expr := List Token

def Expr.empty : Expr := [.empty]
def Expr.literal (n : Nat) : Expr := [.literal n]
def Expr.divide (left right : Expr) : Expr := left ++ right ++ [.divide]

/-- Outer none is undefined; inner none is a defined empty collection. -/
abbrev Observation := Option (Option Int)

-- [impl->req~behavioral-integer-coercion~1]
def step (stack : List Observation) (token : Token) : Except String (List Observation) :=
  match token, stack with
  | .empty, _ => .ok (some none :: stack)
  | .literal n, _ => .ok (some (some n) :: stack)
  | .divide, right :: left :: rest =>
    .ok ((Arithmetic.Binary.eval .divide (left.map (·.getD 0))
      (right.map (·.getD 0))).map some :: rest)
  | .divide, _ => .error "division requires two operands"

-- [impl->req~behavioral-integer-arithmetic~1]
/-- Reuse actual mathematical partial arithmetic, including its zero-divisor guard.
Defined empty collections contribute zero to the arithmetic sum coercion.
Malformed serialization is an error, distinct from an undefined RHS observation.
A standard fold avoids introducing a project-local unsafe recursion implementation. -/
def observe (expr : Expr) : Except String Observation := do
  let stack ← expr.foldlM step []
  match stack with
  | [rhs] => .ok rhs
  | _ => .error "expected exactly one expression"

def values : Option Int → Set Int
  | none => ∅
  | some n => {n}

def heads (present : Bool) : Set Int := if present then {0} else ∅

def targets (present : Bool) (target : Nat) : Set Int :=
  if present then {(target : Int)} else ∅

def checkObservation (present : Bool) (target : Nat) (rhs : Observation) : Bool :=
  if present then
    match rhs with
    | some (some n) => n == (target : Int)
    | _ => false
  else true

-- [proof->req~behavioral-structural-compatibility~1]
theorem observation_correct (present : Bool) (target : Nat) (rhs : Observation) :
    checkObservation present target rhs = true ↔
      Initializers.Candidate.Guarded (heads present) (targets present target) (rhs.map values) := by
  cases present <;> cases rhs with
  | none => simp [checkObservation, Initializers.Candidate.Guarded, heads, targets]
  | some value =>
    cases value <;> simp [checkObservation, Initializers.Candidate.Guarded, heads, targets, values]

def check (expr : Expr) (present : Bool) (target : Nat) : Except String Bool :=
  (observe expr).map (checkObservation present target)

theorem check_correct (expr : Expr) (present : Bool) (target : Nat) :
    check expr present target = .ok true ↔ ∃ rhs,
      observe expr = .ok rhs ∧
      Initializers.Candidate.Guarded (heads present) (targets present target)
        (rhs.map values) := by
  cases h : observe expr with
  | error message => simp [check, h, Except.map]
  | ok rhs => simp [check, h, Except.map, observation_correct]

-- [utest->req~behavioral-structural-compatibility~1]
-- [utest->req~behavioral-integer-arithmetic~1]
theorem absent_division_by_zero :
    observe (.divide (.literal 6) (.literal 0)) = .ok none ∧
    check (.divide (.literal 6) (.literal 0)) false 3 = .ok true ∧
    check (.divide (.literal 6) (.literal 0)) true 3 = .ok false := by
  simp [check, observe, Expr.divide, Expr.literal, step,
    List.foldlM, Arithmetic.Binary.eval, Arithmetic.Binary.apply, checkObservation,
    Except.map, bind, pure, Except.bind, Except.pure]

-- [utest->req~behavioral-integer-coercion~1]
theorem empty_and_scalar :
    observe .empty = .ok (some none) ∧ check .empty true 0 = .ok false ∧
    observe (.divide .empty (.literal 2)) = .ok (some (some 0)) ∧
    check (.divide (.literal 7) (.literal 2)) true 3 = .ok true ∧
    check (.divide (.literal 7) (.literal 2)) true 4 = .ok false := by
  simp [check, observe, Expr.divide, Expr.literal, Expr.empty, step,
    List.foldlM, Arithmetic.Binary.eval, Arithmetic.Binary.apply, checkObservation,
    Except.map, bind, pure, Except.bind, Except.pure]

theorem nested_undefined :
    observe (.divide (.divide (.literal 6) (.literal 0)) (.literal 2)) = .ok none ∧
    observe (.divide (.literal 2) (.divide (.literal 6) (.literal 0))) = .ok none ∧
    observe (.divide (.literal 0) (.literal 0)) = .ok none := by
  simp [observe, Expr.divide, Expr.literal, step, List.foldlM,
    Arithmetic.Binary.eval, Arithmetic.Binary.apply, bind, pure, Except.bind, Except.pure]

end Clafer.Examples.BendInitializer
