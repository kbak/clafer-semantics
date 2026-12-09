import Base
import ./Integer.bend as Z
import ./OrderNat.bend as NatOrder
import ../../DPGraph/navigation/FiniteOrder.bend as Natural
import ../../DPGraph/semantic/Fixture.bend as Logic

# Exact order on canonical signed naturals. Negative(n) denotes -(n+1).
# Figure 8 line 9 / accepted Q7 uses server <= display, including equality.
# [impl->req~formalcd-vc-semantics~1]
def Leq(a: Z.Integer, b: Z.Integer) -> Data:
  match a b:
    case Z.Nonnegative{m} Z.Nonnegative{n}: Natural.LE(m,n)
    case Z.Negative{m} Z.Negative{n}: Natural.LE(n,m)
    case Z.Negative{m} Z.Nonnegative{n}: Unit
    case Z.Nonnegative{m} Z.Negative{n}: Empty

# [impl->req~formalcd-vc-semantics~1]
def compare(a: Z.Integer, b: Z.Integer) -> Bool:
  match a b:
    case Z.Nonnegative{m} Z.Nonnegative{n}: NatOrder.compare(m,n)
    case Z.Negative{m} Z.Negative{n}: NatOrder.compare(n,m)
    case Z.Negative{m} Z.Nonnegative{n}: True{}
    case Z.Nonnegative{m} Z.Negative{n}: False{}

# [proof->req~formalcd-vc-semantics~1]
def sound(+a: Z.Integer, +b: Z.Integer, yes: {compare(a,b) == True{} : Bool}) -> Leq(a,b):
  match a b:
    case Z.Nonnegative{m} Z.Nonnegative{n}: NatOrder.sound(m,n,yes)
    case Z.Negative{m} Z.Negative{n}: NatOrder.sound(n,m,yes)
    case Z.Negative{m} Z.Nonnegative{n}: Unit{}
    case Z.Nonnegative{m} Z.Negative{n}: Logic.false_true(yes)

# [proof->req~formalcd-vc-semantics~1]
def complete(+a: Z.Integer, +b: Z.Integer, le: Leq(a,b)) -> {compare(a,b) == True{} : Bool}:
  match a b:
    case Z.Nonnegative{m} Z.Nonnegative{n}: NatOrder.complete(m,n,le)
    case Z.Negative{m} Z.Negative{n}: NatOrder.complete(n,m,le)
    case Z.Negative{m} Z.Nonnegative{n}: {==}
    case Z.Nonnegative{m} Z.Negative{n}: Logic.absurd({False{} == True{} : Bool},le)

# [proof->req~formalcd-vc-semantics~1]
def refl(+a: Z.Integer) -> Leq(a,a):
  match a:
    case Z.Nonnegative{m}: Natural.refl(m)
    case Z.Negative{m}: Natural.refl(m)

# [proof->req~formalcd-vc-semantics~1]
def antisymm(+a: Z.Integer, +b: Z.Integer, first: Leq(a,b), second: Leq(b,a)) -> {a == b : Z.Integer}:
  match a b:
    case Z.Nonnegative{m} Z.Nonnegative{n}: Equal.cong(Nat,Z.Integer,x => Z.Nonnegative{x},m,n,NatOrder.antisymm(m,n,first,second))
    case Z.Negative{m} Z.Negative{n}: Equal.cong(Nat,Z.Integer,x => Z.Negative{x},m,n,NatOrder.antisymm(m,n,second,first))
    case Z.Negative{m} Z.Nonnegative{n}: Logic.absurd({Z.Negative{m} == Z.Nonnegative{n} : Z.Integer},second)
    case Z.Nonnegative{m} Z.Negative{n}: Logic.absurd({Z.Nonnegative{m} == Z.Negative{n} : Z.Integer},first)

# [proof->req~formalcd-vc-semantics~1]
def trans(+a: Z.Integer, +b: Z.Integer, +c: Z.Integer, first: Leq(a,b), second: Leq(b,c)) -> Leq(a,c):
  match a b c:
    case Z.Nonnegative{m} Z.Nonnegative{n} Z.Nonnegative{k}: NatOrder.trans(m,n,k,first,second)
    case Z.Nonnegative{m} Z.Nonnegative{n} Z.Negative{k}: second
    case Z.Nonnegative{m} Z.Negative{n} Z.Nonnegative{k}: Logic.absurd(Natural.LE(m,k),first)
    case Z.Nonnegative{m} Z.Negative{n} Z.Negative{k}: first
    case Z.Negative{m} Z.Nonnegative{n} Z.Nonnegative{k}: Unit{}
    case Z.Negative{m} Z.Nonnegative{n} Z.Negative{k}: Logic.absurd(Natural.LE(k,m),second)
    case Z.Negative{m} Z.Negative{n} Z.Nonnegative{k}: Unit{}
    case Z.Negative{m} Z.Negative{n} Z.Negative{k}: NatOrder.trans(k,n,m,second,first)

type Total<-a: Z.Integer, -b: Z.Integer> is Data:
  Ascending{+proof: Leq(a,b)}
  Descending{+proof: Leq(b,a)}

def positive_total(-m: Nat, -n: Nat, order: NatOrder.Total<m,n>) -> Total<Z.Nonnegative{m},Z.Nonnegative{n}>:
  match order:
    case NatOrder.Ascending{proof}: Ascending{proof}
    case NatOrder.Descending{proof}: Descending{proof}

def negative_total(-m: Nat, -n: Nat, order: NatOrder.Total<n,m>) -> Total<Z.Negative{m},Z.Negative{n}>:
  match order:
    case NatOrder.Ascending{proof}: Ascending{proof}
    case NatOrder.Descending{proof}: Descending{proof}

# [proof->req~formalcd-vc-semantics~1]
def total(+a: Z.Integer, +b: Z.Integer) -> Total<a,b>:
  match a b:
    case Z.Nonnegative{m} Z.Nonnegative{n}: positive_total(m,n,NatOrder.total(m,n))
    case Z.Negative{m} Z.Negative{n}: negative_total(m,n,NatOrder.total(n,m))
    case Z.Negative{m} Z.Nonnegative{n}: Ascending{Unit{}}
    case Z.Nonnegative{m} Z.Negative{n}: Descending{Unit{}}

# False results refute the relation rather than merely omitting a witness.
# [proof->req~formalcd-vc-semantics~1]
def reject(+a: Z.Integer, +b: Z.Integer, no: {compare(a,b) == False{} : Bool}, le: Leq(a,b)) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},compare(a,b),True{},Equal.sym(Bool,compare(a,b),False{},no),complete(a,b,le)))
