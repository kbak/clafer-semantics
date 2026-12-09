import Base
import ../../DPGraph/navigation/FiniteOrder.bend as Natural
import ../../DPGraph/semantic/Fixture.bend as Logic
import ./Integer.bend as Z
import ./Order.bend as Order
import ./OrderFixture.bend as Fixture
import ./OrderNat.bend as NatOrder
import ./OrderLAWS.bend as Laws

# [proof->req~formalcd-vc-semantics~1]
def Laws.ordernat_sound(m,n,yes):
  NatOrder.sound(m,n,yes)

# [proof->req~formalcd-vc-semantics~1]
def Laws.ordernat_complete(m,n,le):
  NatOrder.complete(m,n,le)

# [proof->req~formalcd-vc-semantics~1]
def Laws.ordernat_trans(m,n,k,first,second):
  NatOrder.trans(m,n,k,first,second)

# [proof->req~formalcd-vc-semantics~1]
def Laws.ordernat_antisymm(m,n,first,second):
  NatOrder.antisymm(m,n,first,second)

# [proof->req~formalcd-vc-semantics~1]
def Laws.ordernat_total(m,n):
  NatOrder.total(m,n)

# [proof->req~formalcd-vc-semantics~1]
def Laws.order_sound(a,b,yes):
  Order.sound(a,b,yes)

# [proof->req~formalcd-vc-semantics~1]
def Laws.order_complete(a,b,le):
  Order.complete(a,b,le)

# [proof->req~formalcd-vc-semantics~1]
def Laws.order_refl(a):
  Order.refl(a)

# [proof->req~formalcd-vc-semantics~1]
def Laws.order_antisymm(a,b,first,second):
  Order.antisymm(a,b,first,second)

# [proof->req~formalcd-vc-semantics~1]
def Laws.order_trans(a,b,c,first,second):
  Order.trans(a,b,c,first,second)

# [proof->req~formalcd-vc-semantics~1]
def Laws.order_total(a,b):
  Order.total(a,b)

# [proof->req~formalcd-vc-semantics~1]
def Laws.order_reject(a,b,no,le):
  Order.reject(a,b,no,le)

# [proof->req~formalcd-vc-semantics~1]
def Laws.orderfixture_greater():
  Fixture.greater()

# [proof->req~formalcd-vc-semantics~1]
def Laws.orderfixture_equal():
  Fixture.equal()

# [proof->req~formalcd-vc-semantics~1]
def Laws.orderfixture_negative():
  Fixture.negative()

# [proof->req~formalcd-vc-semantics~1]
def Laws.orderfixture_crossing(a,b):
  Fixture.crossing(a,b)

# [proof->req~formalcd-vc-semantics~1]
def Laws.orderfixture_lower_rejected(less):
  Fixture.lower_rejected(less)

# [proof->req~formalcd-vc-semantics~1]
def Laws.orderfixture_negative_lower_rejected(less):
  Fixture.negative_lower_rejected(less)

# [proof->req~formalcd-vc-semantics~1]
def Laws.orderfixture_crossing_rejected(a,b,less):
  Fixture.crossing_rejected(a,b,less)

# [proof->req~formalcd-vc-semantics~1]
def Laws.observations():
  {==}
