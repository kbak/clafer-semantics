import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as GraphFixture
import ../span/Span.bend as Raw
import ./Span.bend as Span
import ./Bijection.bend as Bij
import ./Composition.bend as Comp
import ./Pair.bend as Pair
import ./Units.bend as Units
import ./Associator.bend as Assoc

def first() -> Raw.Code<Unit,Unit,Bool>:
  Raw.Code{Fn.Code{x => Unit{}},Fn.Code{x => Unit{}}}

def second() -> Raw.Code<Unit,Unit,Unit>:
  Raw.Code{Fn.identity(Unit),Fn.identity(Unit)}

def candidate(+x: Bool) -> Span.Element<Pair.LinkPair<Bool,Unit>,
    p => Comp.Member(Unit,Unit,Unit,Bool,Unit,l => Unit,k => Unit,first(),second(),p)>:
  Comp.join(Unit,Unit,Unit,Bool,Unit,l => Unit,k => Unit,first(),second(),x,Unit{},(Unit{},(Unit{},{==})))

def index(-L: Data, -P: L -> Type, e: Span.Element<L,P>) -> L:
  match e:
    case Span.Element{x,member}:
      x

def candidate_index(+x: Bool) -> Bool:
  Pair.left(Bool,Unit,index(Pair.LinkPair<Bool,Unit>,p => Comp.Member(Unit,Unit,Unit,Bool,Unit,l => Unit,k => Unit,first(),second(),p),candidate(x)))

def incoming() -> Raw.Code<Unit,Bool,Bool>:
  Raw.Code{Fn.Code{x => Unit{}},Fn.identity(Bool)}

def outgoing() -> Raw.Code<Bool,Unit,Bool>:
  Raw.Code{Fn.identity(Bool),Fn.Code{x => Unit{}}}

# Two different intermediate objects, identical outer endpoints.
# [proof->req~span-examples~1]
def two_paths(+x: Bool) -> Span.Red(Unit,Unit,Pair.LinkPair<Bool,Bool>,
    p => Comp.Member(Unit,Bool,Unit,Bool,Bool,l => Unit,k => Unit,incoming(),outgoing(),p),
    Comp.code(Unit,Bool,Unit,Bool,Bool,incoming(),outgoing()),Unit{},Unit{}):
  (Pair.LinkPair{x,x},((Unit{},(Unit{},{==})),({==},{==})))

def intermediate(result: Comp.RelComp(Unit,Bool,Unit,Bool,Bool,l => Unit,k => Unit,incoming(),outgoing(),Unit{},Unit{})) -> Bool:
  match result:
    case (b,evidence):
      b

def path_middle(+x: Bool) -> Bool:
  intermediate(Comp.red_forward(Unit,Bool,Unit,Bool,Bool,l => Unit,k => Unit,incoming(),outgoing(),Fn.realize_identity(Bool),Unit{},Unit{},two_paths(x)))

# [proof->req~span-examples~1]
def distinct(eq: {Pair.LinkPair{False{},False{}} == Pair.LinkPair{True{},True{}} : Pair.LinkPair<Bool,Bool>}) -> Empty:
  GraphFixture.false_true(Equal.cong(Pair.LinkPair<Bool,Bool>,Bool,p => Pair.left(Bool,Bool,p),Pair.LinkPair{False{},False{}},Pair.LinkPair{True{},True{}},eq))

# [proof->req~span-examples~1]
def parallel_distinct(eq: {Pair.LinkPair{False{},Unit{}} == Pair.LinkPair{True{},Unit{}} : Pair.LinkPair<Bool,Unit>}) -> Empty:
  GraphFixture.false_true(Equal.cong(Pair.LinkPair<Bool,Unit>,Bool,p => Pair.left(Bool,Unit,p),Pair.LinkPair{False{},Unit{}},Pair.LinkPair{True{},Unit{}},eq))

def empty_first() -> Raw.Code<Unit,Bool,Unit>:
  Raw.Code{Fn.identity(Unit),Fn.Code{x => False{}}}

def empty_second() -> Raw.Code<Bool,Unit,Unit>:
  Raw.Code{Fn.Code{x => True{}},Fn.identity(Unit)}

# [proof->req~span-examples~1]
def empty_composite(+p: Pair.LinkPair<Unit,Unit>, member: Comp.Member(Unit,Bool,Unit,Unit,Unit,l => Unit,k => Unit,empty_first(),empty_second(),p)) -> Empty:
  match p:
    case Pair.LinkPair{l,k}:
      match member:
        case (pl,(qk,eq)):
          GraphFixture.false_true(eq)

# No bound is placed on the original link carriers.
def infinite(+n: Nat) -> Span.Element<Pair.LinkPair<Nat,Nat>,
    p => Comp.Member(Nat,Nat,Nat,Nat,Nat,l => Unit,k => Unit,Comp.identity(Nat),Comp.identity(Nat),p)>:
  Comp.join(Nat,Nat,Nat,Nat,Nat,l => Unit,k => Unit,Comp.identity(Nat),Comp.identity(Nat),n,n,(Unit{},(Unit{},{==})))

def infinite_index(+n: Nat) -> Nat:
  Pair.right(Nat,Nat,index(Pair.LinkPair<Nat,Nat>,p => Comp.Member(Nat,Nat,Nat,Nat,Nat,l => Unit,k => Unit,Comp.identity(Nat),Comp.identity(Nat),p),infinite(n)))

def result_index(-L: Data, -K: Data, -q: Raw.Code<Unit,Unit,L>, -r: Raw.Code<Unit,Unit,K>, -Q: K -> Type,
                 -f: Bij.Code<L,K>, -x: L, result: &y: K -> (Q(y) & Bij.Rel(Unit,Unit,L,K,q,r,f,x,y))) -> K:
  match result:
    case (y,proof):
      y

def left_image(e: Bij.Bijection<Unit,Unit,Pair.LinkPair<Unit,Bool>,Bool,Comp.code(Unit,Unit,Unit,Unit,Bool,Comp.identity(Unit),first()),first(),
    p => Comp.Member(Unit,Unit,Unit,Unit,Bool,l => Unit,k => Unit,Comp.identity(Unit),first(),p),x => Unit>, +x: Bool) -> Bool:
  match e:
    case Bij.Bijection{code,forth,back,uo,ui}:
      result_index(Pair.LinkPair<Unit,Bool>,Bool,Comp.code(Unit,Unit,Unit,Unit,Bool,Comp.identity(Unit),first()),first(),x => Unit,code,Pair.LinkPair{Unit{},x},
        forth(Pair.LinkPair{Unit{},x},(Unit{},(Unit{},{==}))))

def right_image(e: Bij.Bijection<Unit,Unit,Pair.LinkPair<Bool,Unit>,Bool,Comp.code(Unit,Unit,Unit,Bool,Unit,first(),Comp.identity(Unit)),first(),
    p => Comp.Member(Unit,Unit,Unit,Bool,Unit,l => Unit,k => Unit,first(),Comp.identity(Unit),p),x => Unit>, +x: Bool) -> Bool:
  match e:
    case Bij.Bijection{code,forth,back,uo,ui}:
      result_index(Pair.LinkPair<Bool,Unit>,Bool,Comp.code(Unit,Unit,Unit,Bool,Unit,first(),Comp.identity(Unit)),first(),x => Unit,code,Pair.LinkPair{x,Unit{}},
        forth(Pair.LinkPair{x,Unit{}},(Unit{},(Unit{},{==}))))

def main() -> List<&2,Nat>:
  [GraphFixture.bool_tag(candidate_index(False{})),GraphFixture.bool_tag(candidate_index(True{})),
   GraphFixture.bool_tag(path_middle(False{})),GraphFixture.bool_tag(path_middle(True{})),infinite_index(5n),
   GraphFixture.bool_tag(left_image(Units.left_unit(Unit,Unit,Bool,x => Unit,first(),x => (Unit{},{==})),True{})),
   GraphFixture.bool_tag(right_image(Units.right_unit(Unit,Unit,Bool,x => Unit,first(),x => (Unit{},{==})),True{}))]
