import Base
import ../../DPGraph/navigation/FiniteOrder.bend as Natural
import ../../DPGraph/semantic/Fixture.bend as Logic
import ./Integer.bend as Z
import ./Order.bend as Order
import ./OrderFixture.bend as Fixture
import ./OrderNat.bend as NatOrder

law ordernat_sound:
  for +m: Nat
  for +n: Nat
  for yes: {NatOrder.compare(m,n) == True{} : Bool}
  (Natural.LE(m,n))

law ordernat_complete:
  for +m: Nat
  for +n: Nat
  for le: Natural.LE(m,n)
  ({NatOrder.compare(m,n) == True{} : Bool})

law ordernat_trans:
  for +m: Nat
  for +n: Nat
  for +k: Nat
  for first: Natural.LE(m,n)
  for second: Natural.LE(n,k)
  (Natural.LE(m,k))

law ordernat_antisymm:
  for +m: Nat
  for +n: Nat
  for first: Natural.LE(m,n)
  for second: Natural.LE(n,m)
  ({m == n : Nat})

law ordernat_total:
  for +m: Nat
  for +n: Nat
  (NatOrder.Total<m,n>)

law order_sound:
  for +a: Z.Integer
  for +b: Z.Integer
  for yes: {Order.compare(a,b) == True{} : Bool}
  (Order.Leq(a,b))

law order_complete:
  for +a: Z.Integer
  for +b: Z.Integer
  for le: Order.Leq(a,b)
  ({Order.compare(a,b) == True{} : Bool})

law order_refl:
  for +a: Z.Integer
  (Order.Leq(a,a))

law order_antisymm:
  for +a: Z.Integer
  for +b: Z.Integer
  for first: Order.Leq(a,b)
  for second: Order.Leq(b,a)
  ({a == b : Z.Integer})

law order_trans:
  for +a: Z.Integer
  for +b: Z.Integer
  for +c: Z.Integer
  for first: Order.Leq(a,b)
  for second: Order.Leq(b,c)
  (Order.Leq(a,c))

law order_total:
  for +a: Z.Integer
  for +b: Z.Integer
  (Order.Total<a,b>)

law order_reject:
  for +a: Z.Integer
  for +b: Z.Integer
  for no: {Order.compare(a,b) == False{} : Bool}
  for le: Order.Leq(a,b)
  (Empty)

law orderfixture_greater:
  (Order.Leq(Z.Nonnegative{7n},Z.Nonnegative{9n}))

law orderfixture_equal:
  (Order.Leq(Z.Nonnegative{7n},Z.Nonnegative{7n}))

law orderfixture_negative:
  (Order.Leq(Z.Negative{4n},Z.Negative{1n}))

law orderfixture_crossing:
  for +a: Nat
  for +b: Nat
  (Order.Leq(Z.Negative{a},Z.Nonnegative{b}))

law orderfixture_lower_rejected:
  for less: Order.Leq(Z.Nonnegative{9n},Z.Nonnegative{7n})
  (Empty)

law orderfixture_negative_lower_rejected:
  for less: Order.Leq(Z.Negative{1n},Z.Negative{4n})
  (Empty)

law orderfixture_crossing_rejected:
  for +a: Nat
  for +b: Nat
  for less: Order.Leq(Z.Nonnegative{a},Z.Negative{b})
  (Empty)

law observations:
  ({Fixture.main() == [1n,1n,0n,1n,0n,1n,0n] : List<&2,Nat>})
