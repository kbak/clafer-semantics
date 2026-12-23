import Base
import ../../../Common/Int.bend as IntLib
import ../../../Common/Fin.bend as FinLib
import ../FormulasIntegers/Integers.bend as Integers
import ./Rewrite.bend as Rewrite

# Concrete finite-domain witnesses matching Clafer/Behavioral/LetCaptureExamples.lean (#434).
# Universe nu = 7 with integer tags [0, 1, 2, 3, 5, 6, 7]:
#   idx 0 -> 0, idx 1 -> 1, idx 2 -> 2, idx 3 -> 3, idx 4 -> 5, idx 5 -> 6, idx 6 -> 7.

def f7_0() -> FinLib.At(7n): FinLib.ZeroIndex{}
def f7_1() -> FinLib.At(7n): FinLib.NextIndex{FinLib.ZeroIndex{}}
def f7_2() -> FinLib.At(7n): FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}
def f7_3() -> FinLib.At(7n): FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}
def f7_4() -> FinLib.At(7n): FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}
def f7_5() -> FinLib.At(7n): FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}}
def f7_6() -> FinLib.At(7n): FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.NextIndex{FinLib.ZeroIndex{}}}}}}}

def int_domain() -> List<&2, FinLib.At(7n)>:
  [f7_0(), f7_1(), f7_2(), f7_3(), f7_4(), f7_5(), f7_6()]

def int_tags() -> FinLib.Vec(Integers.IntTag, 7n):
  FinLib.Cell{Integers.TInt{IntLib.of_nat(0n)},
  FinLib.Cell{Integers.TInt{IntLib.of_nat(1n)},
  FinLib.Cell{Integers.TInt{IntLib.of_nat(2n)},
  FinLib.Cell{Integers.TInt{IntLib.of_nat(3n)},
  FinLib.Cell{Integers.TInt{IntLib.of_nat(5n)},
  FinLib.Cell{Integers.TInt{IntLib.of_nat(6n)},
  FinLib.Cell{Integers.TInt{IntLib.of_nat(7n)},
    FinLib.VNil{}}}}}}}}

# Same universe with idx 4 untagged (`TNone{}`) to witness non-integer rejection.
def tags_with_nonint() -> FinLib.Vec(Integers.IntTag, 7n):
  FinLib.Cell{Integers.TInt{IntLib.of_nat(0n)},
  FinLib.Cell{Integers.TInt{IntLib.of_nat(1n)},
  FinLib.Cell{Integers.TInt{IntLib.of_nat(2n)},
  FinLib.Cell{Integers.TInt{IntLib.of_nat(3n)},
  FinLib.Cell{Integers.TNone{},
  FinLib.Cell{Integers.TInt{IntLib.of_nat(6n)},
  FinLib.Cell{Integers.TInt{IntLib.of_nat(7n)},
    FinLib.VNil{}}}}}}}}

def mask_empty() -> FinLib.Vec(Bool, 7n):
  Integers.vec_false(7n)

def mask_5() -> FinLib.Vec(Bool, 7n):
  Integers.singleton_mask(7n, f7_4())

def mask_6() -> FinLib.Vec(Bool, 7n):
  Integers.singleton_mask(7n, f7_5())

def mask_7() -> FinLib.Vec(Bool, 7n):
  Integers.singleton_mask(7n, f7_6())

# Multi-valued LHS {1, 2} (sum = 3).
def mask_12() -> FinLib.Vec(Bool, 7n):
  FinLib.Cell{False{},
  FinLib.Cell{True{},
  FinLib.Cell{True{},
  FinLib.Cell{False{},
  FinLib.Cell{False{},
  FinLib.Cell{False{},
  FinLib.Cell{False{},
    FinLib.VNil{}}}}}}}}

def body_inc() -> Rewrite.BodyForm<7n>:
  Rewrite.BNextInc{True{}, mask_6()}

def body_guarded_inc() -> Rewrite.BodyForm<7n>:
  Rewrite.BGuardedNextInc{True{}, mask_6()}

def body_eventual_keep() -> Rewrite.BodyForm<7n>:
  Rewrite.BEventualPlusTwo{True{}, mask_6(), mask_7()}

def body_eventual_drop() -> Rewrite.BodyForm<7n>:
  Rewrite.BEventualPlusTwo{False{}, mask_6(), mask_7()}

def body_div_ten() -> Rewrite.BodyForm<7n>:
  Rewrite.BDivPos{IntLib.of_nat(10n)}

def body_extract_self() -> Rewrite.BodyForm<7n>:
  Rewrite.BExtractSelf{}
