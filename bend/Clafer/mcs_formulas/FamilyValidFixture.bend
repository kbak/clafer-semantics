import Base
import ../mcs_labels/SourceFixture.bend as Host
import ../mcs_family/Family.bend as Family
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Rank.bend as Rank
import ../mcs_family/WellFormed.bend as WF
import ../mcs_family/PositiveFixture.bend as LogicFamily
import ../syntax/Data.bend as Syntax
import ../syntax/Kinds.bend as Kinds
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/signature/Index.bend as Index

# Complete family validity for the unchanged composed naming fixture.
def primitive_owner(domain: Syntax.PrimitiveDomain) -> Host.Owner:
  match domain:
    case Syntax.IntDomain{}: Host.IntOwner{}
    case Syntax.StringDomain{}: Host.StringOwner{}
    case Syntax.BoolDomain{}: Host.BoolOwner{}

def origin_owner(origin: Syntax.Origin) -> Host.Owner:
  match origin:
    case Syntax.SyntheticRoot{}: Host.Root{}
    case Syntax.Primitive{domain}: primitive_owner(domain)
    case Syntax.User{}: Host.Root{}

def primitive_identity(+c: Host.Owner,+domain: Syntax.PrimitiveDomain,same: Family.OriginAt(Host.Owner,Host.family(),c,Syntax.Primitive{domain})) -> {c == primitive_owner(domain) : Host.Owner}:
  match c:
    case Host.Root{}: Index.absurd({Host.Root{} == primitive_owner(domain) : Host.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_primitive,Syntax.SyntheticRoot{},Syntax.Primitive{domain},same)))
    case Host.IntOwner{}: Equal.cong(Syntax.Origin,Host.Owner,origin_owner,Syntax.Primitive{Syntax.IntDomain{}},Syntax.Primitive{domain},same)
    case Host.StringOwner{}: Equal.cong(Syntax.Origin,Host.Owner,origin_owner,Syntax.Primitive{Syntax.StringDomain{}},Syntax.Primitive{domain},same)
    case Host.BoolOwner{}: Equal.cong(Syntax.Origin,Host.Owner,origin_owner,Syntax.Primitive{Syntax.BoolDomain{}},Syntax.Primitive{domain},same)
    case Host.BasicOwner{}: Index.absurd({Host.BasicOwner{} == primitive_owner(domain) : Host.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_primitive,Syntax.User{},Syntax.Primitive{domain},same)))
    case Host.SetOwner{}: Index.absurd({Host.SetOwner{} == primitive_owner(domain) : Host.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_primitive,Syntax.User{},Syntax.Primitive{domain},same)))
    case Host.BagOwner{}: Index.absurd({Host.BagOwner{} == primitive_owner(domain) : Host.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_primitive,Syntax.User{},Syntax.Primitive{domain},same)))
    case Host.DerivedOwner{}: Index.absurd({Host.DerivedOwner{} == primitive_owner(domain) : Host.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_primitive,Syntax.User{},Syntax.Primitive{domain},same)))

def primitive_shape_for(+domain: Syntax.PrimitiveDomain) -> WF.PrimitiveShape<Host.Owner,Host.family(),primitive_owner(domain)>:
  match domain:
    case Syntax.IntDomain{}: WF.PrimitiveShape{{==},{==},{==}}
    case Syntax.StringDomain{}: WF.PrimitiveShape{{==},{==},{==}}
    case Syntax.BoolDomain{}: WF.PrimitiveShape{{==},{==},{==}}

def primitive_shape(+c: Host.Owner,+domain: Syntax.PrimitiveDomain,same: Family.OriginAt(Host.Owner,Host.family(),c,Syntax.Primitive{domain})) -> WF.PrimitiveShape<Host.Owner,Host.family(),c>:
  %Equal.sym(Host.Owner,c,primitive_owner(domain),primitive_identity(c,domain,same)) : WF.PrimitiveShape<Host.Owner,Host.family(),_>
  primitive_shape_for(domain)

def root_forward(+c: Host.Owner,same: Family.OriginAt(Host.Owner,Host.family(),c,Syntax.SyntheticRoot{})) -> {c == Host.Root{} : Host.Owner}:
  match c:
    case Host.Root{}: {==}
    case Host.IntOwner{}: Index.absurd({Host.IntOwner{} == Host.Root{} : Host.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_root,Syntax.Primitive{Syntax.IntDomain{}},Syntax.SyntheticRoot{},same)))
    case Host.StringOwner{}: Index.absurd({Host.StringOwner{} == Host.Root{} : Host.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_root,Syntax.Primitive{Syntax.StringDomain{}},Syntax.SyntheticRoot{},same)))
    case Host.BoolOwner{}: Index.absurd({Host.BoolOwner{} == Host.Root{} : Host.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_root,Syntax.Primitive{Syntax.BoolDomain{}},Syntax.SyntheticRoot{},same)))
    case Host.BasicOwner{}: Index.absurd({Host.BasicOwner{} == Host.Root{} : Host.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_root,Syntax.User{},Syntax.SyntheticRoot{},same)))
    case Host.SetOwner{}: Index.absurd({Host.SetOwner{} == Host.Root{} : Host.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_root,Syntax.User{},Syntax.SyntheticRoot{},same)))
    case Host.BagOwner{}: Index.absurd({Host.BagOwner{} == Host.Root{} : Host.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_root,Syntax.User{},Syntax.SyntheticRoot{},same)))
    case Host.DerivedOwner{}: Index.absurd({Host.DerivedOwner{} == Host.Root{} : Host.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_root,Syntax.User{},Syntax.SyntheticRoot{},same)))

def root_backward(+c: Host.Owner,same: {c == Host.Root{} : Host.Owner}) -> Family.OriginAt(Host.Owner,Host.family(),c,Syntax.SyntheticRoot{}):
  %Equal.sym(Host.Owner,c,Host.Root{},same) : Family.OriginAt(Host.Owner,Host.family(),_,Syntax.SyntheticRoot{})
  {==}

def parentless(+c: Host.Owner,same: Family.ParentAt(Host.Owner,Host.family(),c,None{}),not_root: {c == Host.Root{} : Host.Owner} -> Empty) -> Family.AbstractAt(Host.Owner,Host.family(),c,True{}):
  match c:
    case Host.Root{}: Index.absurd(Family.AbstractAt(Host.Owner,Host.family(),Host.Root{},True{}),not_root({==}))
    case Host.IntOwner{}: Index.absurd(Family.AbstractAt(Host.Owner,Host.family(),Host.IntOwner{},True{}),LogicFamily.some_none(Host.Owner,Host.Root{},same))
    case Host.StringOwner{}: Index.absurd(Family.AbstractAt(Host.Owner,Host.family(),Host.StringOwner{},True{}),LogicFamily.some_none(Host.Owner,Host.Root{},same))
    case Host.BoolOwner{}: Index.absurd(Family.AbstractAt(Host.Owner,Host.family(),Host.BoolOwner{},True{}),LogicFamily.some_none(Host.Owner,Host.Root{},same))
    case Host.BasicOwner{}: Index.absurd(Family.AbstractAt(Host.Owner,Host.family(),Host.BasicOwner{},True{}),LogicFamily.some_none(Host.Owner,Host.Root{},same))
    case Host.SetOwner{}: Index.absurd(Family.AbstractAt(Host.Owner,Host.family(),Host.SetOwner{},True{}),LogicFamily.some_none(Host.Owner,Host.Root{},same))
    case Host.BagOwner{}: Index.absurd(Family.AbstractAt(Host.Owner,Host.family(),Host.BagOwner{},True{}),LogicFamily.some_none(Host.Owner,Host.Root{},same))
    case Host.DerivedOwner{}: Index.absurd(Family.AbstractAt(Host.Owner,Host.family(),Host.DerivedOwner{},True{}),LogicFamily.some_none(Host.Owner,Host.Root{},same))

def some_owner(-a: Host.Owner,-b: Host.Owner,same: {Some{a} == Some{b} : Maybe<&2,Host.Owner>}) -> {a == b : Host.Owner}:
  Equal.cong(Maybe<&2,Host.Owner>,Host.Owner,x => Reference.get(Host.Owner,x,Host.Root{}),Some{a},Some{b},same)

def parent_height(c: Host.Owner) -> Nat:
  match c:
    case Host.Root{}: 0n
    case Host.IntOwner{}: 1n
    case Host.StringOwner{}: 1n
    case Host.BoolOwner{}: 1n
    case Host.BasicOwner{}: 1n
    case Host.SetOwner{}: 1n
    case Host.BagOwner{}: 1n
    case Host.DerivedOwner{}: 1n

def super_height(c: Host.Owner) -> Nat:
  match c:
    case Host.Root{}: 0n
    case Host.IntOwner{}: 0n
    case Host.StringOwner{}: 0n
    case Host.BoolOwner{}: 0n
    case Host.BasicOwner{}: 0n
    case Host.SetOwner{}: 0n
    case Host.BagOwner{}: 0n
    case Host.DerivedOwner{}: 1n

def parent_decreases(+c: Host.Owner,+p: Host.Owner,same: Family.ParentAt(Host.Owner,Host.family(),c,Some{p})) -> Rank.Strict<parent_height(p),parent_height(c)>:
  match c:
    case Host.Root{}:
      Index.absurd(Rank.Strict<parent_height(p),parent_height(Host.Root{})>,LogicFamily.none_some(Host.Owner,p,same))
    case Host.IntOwner{}:
      %some_owner(Host.Root{},p,same) : Rank.Strict<parent_height(_),parent_height(Host.IntOwner{})>
      Rank.Strict{Unit{}}
    case Host.StringOwner{}:
      %some_owner(Host.Root{},p,same) : Rank.Strict<parent_height(_),parent_height(Host.StringOwner{})>
      Rank.Strict{Unit{}}
    case Host.BoolOwner{}:
      %some_owner(Host.Root{},p,same) : Rank.Strict<parent_height(_),parent_height(Host.BoolOwner{})>
      Rank.Strict{Unit{}}
    case Host.BasicOwner{}:
      %some_owner(Host.Root{},p,same) : Rank.Strict<parent_height(_),parent_height(Host.BasicOwner{})>
      Rank.Strict{Unit{}}
    case Host.SetOwner{}:
      %some_owner(Host.Root{},p,same) : Rank.Strict<parent_height(_),parent_height(Host.SetOwner{})>
      Rank.Strict{Unit{}}
    case Host.BagOwner{}:
      %some_owner(Host.Root{},p,same) : Rank.Strict<parent_height(_),parent_height(Host.BagOwner{})>
      Rank.Strict{Unit{}}
    case Host.DerivedOwner{}:
      %some_owner(Host.Root{},p,same) : Rank.Strict<parent_height(_),parent_height(Host.DerivedOwner{})>
      Rank.Strict{Unit{}}

def super_decreases(+c: Host.Owner,+p: Host.Owner,same: Family.SuperAt(Host.Owner,Host.family(),c,Some{p})) -> Rank.Strict<super_height(p),super_height(c)>:
  match c:
    case Host.Root{}:
      Index.absurd(Rank.Strict<super_height(p),super_height(Host.Root{})>,LogicFamily.none_some(Host.Owner,p,same))
    case Host.IntOwner{}:
      Index.absurd(Rank.Strict<super_height(p),super_height(Host.IntOwner{})>,LogicFamily.none_some(Host.Owner,p,same))
    case Host.StringOwner{}:
      Index.absurd(Rank.Strict<super_height(p),super_height(Host.StringOwner{})>,LogicFamily.none_some(Host.Owner,p,same))
    case Host.BoolOwner{}:
      Index.absurd(Rank.Strict<super_height(p),super_height(Host.BoolOwner{})>,LogicFamily.none_some(Host.Owner,p,same))
    case Host.BasicOwner{}:
      Index.absurd(Rank.Strict<super_height(p),super_height(Host.BasicOwner{})>,LogicFamily.none_some(Host.Owner,p,same))
    case Host.SetOwner{}:
      Index.absurd(Rank.Strict<super_height(p),super_height(Host.SetOwner{})>,LogicFamily.none_some(Host.Owner,p,same))
    case Host.BagOwner{}:
      Index.absurd(Rank.Strict<super_height(p),super_height(Host.BagOwner{})>,LogicFamily.none_some(Host.Owner,p,same))
    case Host.DerivedOwner{}:
      %some_owner(Host.SetOwner{},p,same) : Rank.Strict<super_height(_),super_height(Host.DerivedOwner{})>
      Rank.Strict{Unit{}}

def inheritance_kind(+c: Host.Owner,+s: Host.Owner,same: Family.SuperAt(Host.Owner,Host.family(),c,Some{s})) -> WF.CanExtend(Host.Owner,Host.family(),c,s):
  match c:
    case Host.Root{}:
      Index.absurd(WF.CanExtend(Host.Owner,Host.family(),Host.Root{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.IntOwner{}:
      Index.absurd(WF.CanExtend(Host.Owner,Host.family(),Host.IntOwner{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.StringOwner{}:
      Index.absurd(WF.CanExtend(Host.Owner,Host.family(),Host.StringOwner{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.BoolOwner{}:
      Index.absurd(WF.CanExtend(Host.Owner,Host.family(),Host.BoolOwner{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.BasicOwner{}:
      Index.absurd(WF.CanExtend(Host.Owner,Host.family(),Host.BasicOwner{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.SetOwner{}:
      Index.absurd(WF.CanExtend(Host.Owner,Host.family(),Host.SetOwner{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.BagOwner{}:
      Index.absurd(WF.CanExtend(Host.Owner,Host.family(),Host.BagOwner{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.DerivedOwner{}:
      %some_owner(Host.SetOwner{},s,same) : WF.CanExtend(Host.Owner,Host.family(),Host.DerivedOwner{},_)
      Kinds.sound(Syntax.ReferenceSet{},Syntax.ReferenceSet{},{==})

def inheritance_parent(+c: Host.Owner,+s: Host.Owner,same: Family.SuperAt(Host.Owner,Host.family(),c,Some{s})) -> Family.ParentSame(Host.Owner,Host.family(),c,s):
  match c:
    case Host.Root{}:
      Index.absurd(Family.ParentSame(Host.Owner,Host.family(),Host.Root{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.IntOwner{}:
      Index.absurd(Family.ParentSame(Host.Owner,Host.family(),Host.IntOwner{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.StringOwner{}:
      Index.absurd(Family.ParentSame(Host.Owner,Host.family(),Host.StringOwner{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.BoolOwner{}:
      Index.absurd(Family.ParentSame(Host.Owner,Host.family(),Host.BoolOwner{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.BasicOwner{}:
      Index.absurd(Family.ParentSame(Host.Owner,Host.family(),Host.BasicOwner{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.SetOwner{}:
      Index.absurd(Family.ParentSame(Host.Owner,Host.family(),Host.SetOwner{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.BagOwner{}:
      Index.absurd(Family.ParentSame(Host.Owner,Host.family(),Host.BagOwner{},s),LogicFamily.none_some(Host.Owner,s,same))
    case Host.DerivedOwner{}:
      %some_owner(Host.SetOwner{},s,same) : Family.ParentSame(Host.Owner,Host.family(),Host.DerivedOwner{},_)
      {==}

# [proof->req~clafer-mcs-disciplines~1]
def valid() -> WF.WellFormed<Host.Owner,Host.family()>:
  WF.WellFormed{
    c => (root_forward(c),root_backward(c)),
    WF.RootShape{{==},{==},{==},{==}},
    primitive_shape,
    c => other => domain => first => second => Equal.trans(Host.Owner,c,primitive_owner(domain),other,primitive_identity(c,domain,first),Equal.sym(Host.Owner,other,primitive_owner(domain),primitive_identity(other,domain,second))),
    parentless,
    c => p => parent => abstract => Index.absurd(Family.AbstractAt(Host.Owner,Host.family(),p,True{}),Logic.false_true(abstract)),
    inheritance_kind,
    c => s => super => present => inheritance_parent(c,s,super),
    Rank.Ranked{Fn.Code{parent_height},c => (parent_height(c),{==}),parent_decreases},
    Rank.Ranked{Fn.Code{super_height},c => (super_height(c),{==}),super_decreases},
    c => Family.ValidBounds{Unit{}}}
