import Base
import ./SourceFixture.bend as Source
import ./Family.bend as Family
import ./Reference.bend as Reference
import ./Rank.bend as Rank
import ./WellFormed.bend as WF
import ../../DPGraph/semantic/Function.bend as Fn
import ../syntax/Data.bend as Syntax
import ../syntax/Kinds.bend as Kinds
import ../syntax/Defaults.bend as Defaults
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Fixture.bend as Logic

# Proofs concern every Nat owner, never a finite prefix of the family.
def none_some(-C: Data,-x: C,same: {None{} == Some{x} : Maybe<&2,C>}) -> Empty:
  Logic.false_true(Equal.cong(Maybe<&2,C>,Bool,Reference.present(C),None{},Some{x},same))

def some_none(-C: Data,-x: C,same: {Some{x} == None{} : Maybe<&2,C>}) -> Empty:
  none_some(C,x,Equal.sym(Maybe<&2,C>,Some{x},None{},same))

def some_nat(-a: Nat,-b: Nat,same: {Some{a} == Some{b} : Maybe<&2,Nat>}) -> {a == b : Nat}:
  Equal.cong(Maybe<&2,Nat>,Nat,x => Reference.get(Nat,x,0n),Some{a},Some{b},same)

def is_root(origin: Syntax.Origin) -> Bool:
  match origin:
    case Syntax.SyntheticRoot{}: True{}
    case Syntax.Primitive{domain}: False{}
    case Syntax.User{}: False{}

def is_primitive(origin: Syntax.Origin) -> Bool:
  match origin:
    case Syntax.SyntheticRoot{}: False{}
    case Syntax.Primitive{domain}: True{}
    case Syntax.User{}: False{}

def root_forward(+c: Nat,same: Family.OriginAt(Nat,Source.family(),c,Syntax.SyntheticRoot{})) -> {c == 0n : Nat}:
  match c:
    case 0n: {==}
    case 1n+n:
      Index.absurd({1n+n == 0n : Nat},Logic.false_true(Equal.cong(Syntax.Origin,Bool,is_root,Syntax.User{},Syntax.SyntheticRoot{},same)))

def root_backward(+c: Nat,same: {c == 0n : Nat}) -> Family.OriginAt(Nat,Source.family(),c,Syntax.SyntheticRoot{}):
  %Equal.sym(Nat,c,0n,same) : Family.OriginAt(Nat,Source.family(),_,Syntax.SyntheticRoot{})
  {==}

def primitive_absent(+c: Nat,+domain: Syntax.PrimitiveDomain,same: Family.OriginAt(Nat,Source.family(),c,Syntax.Primitive{domain})) -> Empty:
  match c:
    case 0n: Logic.false_true(Equal.cong(Syntax.Origin,Bool,is_primitive,Syntax.SyntheticRoot{},Syntax.Primitive{domain},same))
    case 1n+n: Logic.false_true(Equal.cong(Syntax.Origin,Bool,is_primitive,Syntax.User{},Syntax.Primitive{domain},same))

def no_abstract(+c: Nat,same: Family.AbstractAt(Nat,Source.family(),c,True{})) -> Empty:
  match c:
    case 0n: Logic.false_true(same)
    case 1n+n: Logic.false_true(same)

def parentless_abstract(+c: Nat,parentless: Family.ParentAt(Nat,Source.family(),c,None{}),not_root: {c == 0n : Nat} -> Empty) -> Family.AbstractAt(Nat,Source.family(),c,True{}):
  match c:
    case 0n: Index.absurd(Family.AbstractAt(Nat,Source.family(),0n,True{}),not_root({==}))
    case 1n+n: Index.absurd(Family.AbstractAt(Nat,Source.family(),1n+n,True{}),some_none(Nat,0n,parentless))

def parent_rank(+c: Nat,+p: Nat,same: Family.ParentAt(Nat,Source.family(),c,Some{p})) -> Order.LE(1n+p,c):
  match c:
    case 0n: Index.absurd(Order.LE(1n+p,0n),none_some(Nat,p,same))
    case 1n+n:
      %some_nat(0n,p,same) : Order.LE(1n+_,1n+n)
      Unit{}

def super_rank(+c: Nat,+p: Nat,same: Family.SuperAt(Nat,Source.family(),c,Some{p})) -> Order.LE(1n+p,c):
  match c:
    case 0n: Index.absurd(Order.LE(1n+p,0n),none_some(Nat,p,same))
    case 1n+n:
      match n:
        case 0n: Index.absurd(Order.LE(1n+p,1n),none_some(Nat,p,same))
        case 1n+k:
          match k:
            case 0n:
              %some_nat(1n,p,same) : Order.LE(1n+_,2n)
              Unit{}
            case 1n+tail: Index.absurd(Order.LE(1n+p,3n+tail),none_some(Nat,p,same))

def inheritance_kind(+c: Nat,+p: Nat,same: Family.SuperAt(Nat,Source.family(),c,Some{p})) -> Kinds.CanExtend(Reference.kind(Nat,Family.reference(Nat,Source.row(c))),Reference.kind(Nat,Family.reference(Nat,Source.row(p)))):
  match c:
    case 0n: Index.absurd(Kinds.CanExtend(Reference.kind(Nat,Family.reference(Nat,Source.row(0n))),Reference.kind(Nat,Family.reference(Nat,Source.row(p)))),none_some(Nat,p,same))
    case 1n+n:
      match n:
        case 0n: Index.absurd(Kinds.CanExtend(Reference.kind(Nat,Family.reference(Nat,Source.row(1n))),Reference.kind(Nat,Family.reference(Nat,Source.row(p)))),none_some(Nat,p,same))
        case 1n+k:
          match k:
            case 0n:
              %some_nat(1n,p,same) : Kinds.CanExtend(Syntax.ReferenceSet{},Reference.kind(Nat,Family.reference(Nat,Source.row(_))))
              Kinds.sound(Syntax.ReferenceSet{},Syntax.ReferenceSet{},{==})
            case 1n+tail: Index.absurd(Kinds.CanExtend(Reference.kind(Nat,Family.reference(Nat,Source.row(3n+tail))),Reference.kind(Nat,Family.reference(Nat,Source.row(p)))),none_some(Nat,p,same))

def inheritance_parent(+c: Nat,+p: Nat,same: Family.SuperAt(Nat,Source.family(),c,Some{p})) -> {Family.parent(Nat,Source.row(c)) == Family.parent(Nat,Source.row(p)) : Maybe<&2,Nat>}:
  match c:
    case 0n: Index.absurd({Family.parent(Nat,Source.row(0n)) == Family.parent(Nat,Source.row(p)) : Maybe<&2,Nat>},none_some(Nat,p,same))
    case 1n+n:
      match n:
        case 0n: Index.absurd({Family.parent(Nat,Source.row(1n)) == Family.parent(Nat,Source.row(p)) : Maybe<&2,Nat>},none_some(Nat,p,same))
        case 1n+k:
          match k:
            case 0n:
              %some_nat(1n,p,same) : {Some{0n} == Family.parent(Nat,Source.row(_)) : Maybe<&2,Nat>}
              {==}
            case 1n+tail: Index.absurd({Family.parent(Nat,Source.row(3n+tail)) == Family.parent(Nat,Source.row(p)) : Maybe<&2,Nat>},none_some(Nat,p,same))

def valid_bounds(+c: Nat) -> Family.BoundsAt(Nat,Source.family(),c):
  match c:
    case 0n: Family.ValidBounds{Unit{}}
    case 1n+n: Family.ValidBounds{Unit{}}

# [proof->req~clafer-mcs-disciplines~1]
def valid() -> WF.WellFormed<Nat,Source.family()>:
  WF.WellFormed{
    c => (root_forward(c),root_backward(c)),
    WF.RootShape{{==},{==},{==},{==}},
    c => d => proof => Index.absurd(WF.PrimitiveShape<Nat,Source.family(),c>,primitive_absent(c,d,proof)),
    c => c2 => d => first => second => Index.absurd({c == c2 : Nat},primitive_absent(c,d,first)),
    parentless_abstract,
    c => p => parent => abstract => Index.absurd(Family.AbstractAt(Nat,Source.family(),p,True{}),no_abstract(c,abstract)),
    inheritance_kind,
    c => p => super => present => inheritance_parent(c,p,super),
    Rank.Ranked{Fn.identity(Nat),Fn.realize_identity(Nat),c => p => same => Rank.Strict{parent_rank(c,p,same)}},
    Rank.Ranked{Fn.identity(Nat),Fn.realize_identity(Nat),c => p => same => Rank.Strict{super_rank(c,p,same)}},
    valid_bounds}
