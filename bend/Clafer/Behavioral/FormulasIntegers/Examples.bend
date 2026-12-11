import Base
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../TracesLifetime/Lifetime.bend as Lifetime
import ../TracesLifetime/Examples.bend as TracesExamples
import ./Environment.bend as Environment
import ./Formula.bend as Formula
import ./Integers.bend as Integers

# Canonical finite behavioral formula, environment, and integer witnesses mirroring:
#   Clafer/Behavioral/FormulaExamples.lean
#   Clafer/Behavioral/IntegerObservationExamples.lean
#   Clafer/Behavioral/ArithmeticExamples.lean
#   Clafer/Behavioral/AggregateExamples.lean
# Does NOT import Candidate.bend so mutant-bundle verification stays independent.

# ---------------------------------------------------------------------------
# Small finite index and vector helpers (100% Data-first)
# ---------------------------------------------------------------------------

def f6_0() -> FinLib.At(6n):
  FinLib.ZeroIndex{}

def f6_1() -> FinLib.At(6n):
  FinLib.NextIndex{FinLib.ZeroIndex{}}

def f6_2() -> FinLib.At(6n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}

def f6_3() -> FinLib.At(6n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}

def f6_4() -> FinLib.At(6n):
  FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}

def vec2(-A: Data, +a: A, +b: A) -> FinLib.Vec(A, 2n):
  FinLib.Cell{a, FinLib.Cell{b, FinLib.VNil{}}}

def vec6(-A: Data, +a: A, +b: A, +c: A, +d: A, +e: A, +f: A) -> FinLib.Vec(A, 6n):
  FinLib.Cell{a, FinLib.Cell{b, TracesExamples.vec4(A, c, d, e, f)}}

# ---------------------------------------------------------------------------
# 1. Formula & Environment fixtures over TracesLifetime.Examples.cycling
# ---------------------------------------------------------------------------

# Slot signal matching FormulaExamples.beforeGap (t < 2 on 4-slot cycling trace):
# [True, True, False, False].
# [utest->req~behavioral-formula-denotation~1]
def sig4_before_gap() -> Lifetime.Sig(3n):
  TracesExamples.vec4(Bool, True{}, True{}, False{}, False{})

# Mask {5} over Fin 8 (matching FormulaExamples.noError.domain).
def mask_obj_5() -> FinLib.Vec(Bool, 8n):
  Environment.singleton_mask(8n, TracesExamples.f8_5())

# Mask {5, 6} over Fin 8 (matching FormulaExamples.twoChoices.domain).
def mask_obj_56() -> FinLib.Vec(Bool, 8n):
  TracesExamples.vec8(Bool,
    False{}, False{}, False{}, False{}, False{}, True{}, True{}, False{})

# Mask {3, 4} over Fin 8 (bag heads at equal target in FormulaExamples.captured_bag_heads).
def mask_obj_34() -> FinLib.Vec(Bool, 8n):
  TracesExamples.vec8(Bool,
    False{}, False{}, False{}, True{}, True{}, False{}, False{}, False{})

def dom4_const_5() -> FinLib.Vec(FinLib.Vec(Bool, 8n), 4n):
  TracesExamples.vec4(FinLib.Vec(Bool, 8n),
    mask_obj_5(), mask_obj_5(), mask_obj_5(), mask_obj_5())

def dom4_const_56() -> FinLib.Vec(FinLib.Vec(Bool, 8n), 4n):
  TracesExamples.vec4(FinLib.Vec(Bool, 8n),
    mask_obj_56(), mask_obj_56(), mask_obj_56(), mask_obj_56())

# Shared observation context over the 4-slot cycling trace:
#   atom_tbl[0] = beforeGap ([True, True, False, False])
#   dom_tbl[0]  = {5}       (noError / oneChoice)
#   dom_tbl[1]  = {5, 6}    (twoChoices)
# [impl->req~behavioral-environments~1]
def cycling_ctx() -> Formula.ObsCtx<4n, 8n, 3n>:
  Formula.ObsCtx{
    TracesExamples.cycling(),
    [sig4_before_gap()],
    [dom4_const_5(), dom4_const_56()]
  }

# Closed attachment contexts matching FormulaExamples.{source, machine} and root (.closed 0).
# [impl->req~behavioral-environments~1]
def source_env() -> Environment.ListEnv<8n>:
  Environment.closed_list_env(8n, TracesExamples.f8_3())

# [impl->req~behavioral-environments~1]
def machine_env() -> Environment.ListEnv<8n>:
  Environment.closed_list_env(8n, TracesExamples.f8_1())

# [impl->req~behavioral-environments~1]
def root_env() -> Environment.ListEnv<8n>:
  Environment.closed_list_env(8n, TracesExamples.f8_0())

# Nested depth-2 captured environment: ((source.push {3}).push {5}).
# [utest->req~behavioral-environments~1]
def nested_depth2_env() -> Environment.Env<8n, 2n>:
  Environment.push_env(8n, 1n,
    Environment.push_env(8n, 0n,
      Environment.closed_env(8n, TracesExamples.f8_3()),
      Environment.singleton_mask(8n, TracesExamples.f8_3())),
    Environment.singleton_mask(8n, TracesExamples.f8_5()))

# Canonical formula abbreviations matching FormulaExamples.
def f_error() -> Formula.SourceFormula:
  Formula.FAtom{Formula.AConstFalse{}}

def f_before_gap() -> Formula.SourceFormula:
  Formula.FAtom{Formula.AInTable{0n}}

def f_eventually_error() -> Formula.SourceFormula:
  Formula.FEventually{f_error()}

def dom_one_choice() -> Formula.DomRef:
  Formula.DInTable{0n}

def dom_two_choices() -> Formula.DomRef:
  Formula.DInTable{1n}

# ---------------------------------------------------------------------------
# 2. Small exact integer fixtures (IntegerObservation / Arithmetic / Aggregate)
# ---------------------------------------------------------------------------

def z_0() -> IntLib.Integer:
  IntLib.Nonnegative{0n}

def z_1() -> IntLib.Integer:
  IntLib.Nonnegative{1n}

def z_2() -> IntLib.Integer:
  IntLib.Nonnegative{2n}

def z_3() -> IntLib.Integer:
  IntLib.Nonnegative{3n}

def z_5() -> IntLib.Integer:
  IntLib.Nonnegative{5n}

def z_6() -> IntLib.Integer:
  IntLib.Nonnegative{6n}

def z_9() -> IntLib.Integer:
  IntLib.Nonnegative{9n}

def z_neg1() -> IntLib.Integer:
  IntLib.Negative{0n}

def z_neg2() -> IntLib.Integer:
  IntLib.Negative{1n}

def z_neg5() -> IntLib.Integer:
  IntLib.Negative{4n}

def z_neg7() -> IntLib.Integer:
  IntLib.Negative{6n}

def z_neg14() -> IntLib.Integer:
  IntLib.Negative{13n}

def z_neg4() -> IntLib.Integer:
  IntLib.Negative{3n}

# Finite 6-object integer realization:
#   0 -> 0, 1 -> 2, 2 -> 3, 3 -> -2, 4 -> 5, 5 -> 2 (distinct object carrying value 2).
# [impl->req~behavioral-integer-coercion~1]
def int_tags() -> FinLib.Vec(Integers.IntTag, 6n):
  vec6(Integers.IntTag,
    Integers.TInt{z_0()},
    Integers.TInt{z_2()},
    Integers.TInt{z_3()},
    Integers.TInt{z_neg2()},
    Integers.TInt{z_5()},
    Integers.TInt{z_2()})

def mask_empty() -> FinLib.Vec(Bool, 6n):
  Integers.vec_false(6n)

def mask_zero() -> FinLib.Vec(Bool, 6n):
  Integers.singleton_mask(6n, f6_0())

def mask_2() -> FinLib.Vec(Bool, 6n):
  Integers.singleton_mask(6n, f6_1())

def mask_3() -> FinLib.Vec(Bool, 6n):
  Integers.singleton_mask(6n, f6_2())

def mask_neg2() -> FinLib.Vec(Bool, 6n):
  Integers.singleton_mask(6n, f6_3())

def mask_5() -> FinLib.Vec(Bool, 6n):
  Integers.singleton_mask(6n, f6_4())

def mask_23() -> FinLib.Vec(Bool, 6n):
  vec6(Bool, False{}, True{}, True{}, False{}, False{}, False{})

def mask_dup_2() -> FinLib.Vec(Bool, 6n):
  vec6(Bool, False{}, True{}, False{}, False{}, False{}, True{})

def mask_neg2_5() -> FinLib.Vec(Bool, 6n):
  vec6(Bool, False{}, False{}, False{}, True{}, True{}, False{})

# Tagged realization with an off-domain non-integer object at index 0 (TNone{}).
# [utest->req~behavioral-integer-coercion~1]
def tagged_tags() -> FinLib.Vec(Integers.IntTag, 2n):
  vec2(Integers.IntTag, Integers.TNone{}, Integers.TInt{z_0()})

def mask_tagged_none() -> FinLib.Vec(Bool, 2n):
  vec2(Bool, True{}, False{})
