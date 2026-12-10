import Base
import ./SourceFixture.bend as Source
import ./LabelFixture.bend as Labels
import ../mcs_family/Family.bend as Family
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Rank.bend as Rank
import ../mcs_family/WellFormed.bend as WF
import ../mcs_family/PositiveFixture.bend as LogicFamily
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_labels/Naming.bend as Naming
import ../mcs_labels/Expected.bend as Expected
import ../shape/Slots.bend as Slots
import ../shape/Roles.bend as Local
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# Complete family and naming witnesses for the unchanged three-owner source.
def no_primitive(+c: Source.Owner,+d: Syntax.PrimitiveDomain,same: Family.OriginAt(Source.Owner,Source.family(),c,Syntax.Primitive{d})) -> Empty:
  match c:
    case Source.Root{}: Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_primitive,Syntax.SyntheticRoot{},Syntax.Primitive{d},same))
    case Source.Left{}: Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_primitive,Syntax.User{},Syntax.Primitive{d},same))
    case Source.Right{}: Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_primitive,Syntax.User{},Syntax.Primitive{d},same))

def root_forward(+c: Source.Owner,same: Family.OriginAt(Source.Owner,Source.family(),c,Syntax.SyntheticRoot{})) -> {c == Source.Root{} : Source.Owner}:
  match c:
    case Source.Root{}: {==}
    case Source.Left{}: Index.absurd({Source.Left{} == Source.Root{} : Source.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_root,Syntax.User{},Syntax.SyntheticRoot{},same)))
    case Source.Right{}: Index.absurd({Source.Right{} == Source.Root{} : Source.Owner},Logic.false_true(Equal.cong(Syntax.Origin,Bool,LogicFamily.is_root,Syntax.User{},Syntax.SyntheticRoot{},same)))

def root_backward(+c: Source.Owner,same: {c == Source.Root{} : Source.Owner}) -> Family.OriginAt(Source.Owner,Source.family(),c,Syntax.SyntheticRoot{}):
  %Equal.sym(Source.Owner,c,Source.Root{},same) : Family.OriginAt(Source.Owner,Source.family(),_,Syntax.SyntheticRoot{})
  {==}

def parentless(+c: Source.Owner,same: Family.ParentAt(Source.Owner,Source.family(),c,None{}),not_root: {c == Source.Root{} : Source.Owner} -> Empty) -> Family.AbstractAt(Source.Owner,Source.family(),c,True{}):
  match c:
    case Source.Root{}: Index.absurd(Family.AbstractAt(Source.Owner,Source.family(),Source.Root{},True{}),not_root({==}))
    case Source.Left{}: Index.absurd(Family.AbstractAt(Source.Owner,Source.family(),Source.Left{},True{}),LogicFamily.some_none(Source.Owner,Source.Root{},same))
    case Source.Right{}: Index.absurd(Family.AbstractAt(Source.Owner,Source.family(),Source.Right{},True{}),LogicFamily.some_none(Source.Owner,Source.Root{},same))

def parent_height(c: Source.Owner) -> Nat:
  match c:
    case Source.Root{}: 0n
    case Source.Left{}: 1n
    case Source.Right{}: 1n

def some_owner(-a: Source.Owner,-b: Source.Owner,same: {Some{a} == Some{b} : Maybe<&2,Source.Owner>}) -> {a == b : Source.Owner}:
  Equal.cong(Maybe<&2,Source.Owner>,Source.Owner,x => Reference.get(Source.Owner,x,Source.Root{}),Some{a},Some{b},same)

def parent_decreases(+c: Source.Owner,+p: Source.Owner,same: Family.ParentAt(Source.Owner,Source.family(),c,Some{p})) -> Rank.Strict<parent_height(p),parent_height(c)>:
  match c:
    case Source.Root{}: Index.absurd(Rank.Strict<parent_height(p),parent_height(Source.Root{})>,LogicFamily.none_some(Source.Owner,p,same))
    case Source.Left{}:
      %some_owner(Source.Root{},p,same) : Rank.Strict<parent_height(_),parent_height(Source.Left{})>
      Rank.Strict{Unit{}}
    case Source.Right{}:
      %some_owner(Source.Root{},p,same) : Rank.Strict<parent_height(_),parent_height(Source.Right{})>
      Rank.Strict{Unit{}}

# [proof->req~clafer-gluing-examples~1]
def family_valid() -> WF.WellFormed<Source.Owner,Source.family()>:
  WF.WellFormed{
    c => (root_forward(c),root_backward(c)),
    WF.RootShape{{==},{==},{==},{==}},
    c => d => h => Index.absurd(WF.PrimitiveShape<Source.Owner,Source.family(),c>,no_primitive(c,d,h)),
    c => other => d => first => second => Index.absurd({c == other : Source.Owner},no_primitive(c,d,first)),
    parentless,
    c => p => parent => abstract => Index.absurd(Family.AbstractAt(Source.Owner,Source.family(),p,True{}),Logic.false_true(abstract)),
    c => sup => h => Index.absurd(WF.CanExtend(Source.Owner,Source.family(),c,sup),LogicFamily.none_some(Source.Owner,sup,h)),
    c => sup => h => present => Index.absurd(Family.ParentSame(Source.Owner,Source.family(),c,sup),LogicFamily.none_some(Source.Owner,sup,h)),
    Rank.Ranked{Fn.Code{parent_height},c => (parent_height(c),{==}),parent_decreases},
    Rank.Ranked{Fn.Code{c => 0n},c => (0n,{==}),c => sup => h => Index.absurd(Rank.Strict<0n,0n>,LogicFamily.none_some(Source.Owner,sup,h))},
    c => Family.ValidBounds{Unit{}}}

def sing_forward(+c: Source.Owner,same: Family.OriginAt(Source.Owner,Source.family(),c,Syntax.SyntheticRoot{})) -> Name.Same(Source.name(c),Name.Name{"Sing",{==}}):
  %Equal.sym(Source.Owner,c,Source.Root{},root_forward(c,same)) : Name.Same(Source.name(_),Name.Name{"Sing",{==}})
  {==}

def sing_backward(+c: Source.Owner,same: Name.Same(Source.name(c),Name.Name{"Sing",{==}})) -> Family.OriginAt(Source.Owner,Source.family(),c,Syntax.SyntheticRoot{}):
  match c:
    case Source.Root{}: {==}
    case Source.Left{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Left{},Syntax.SyntheticRoot{}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"Sing"),"item","Sing",same)))
    case Source.Right{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Right{},Syntax.SyntheticRoot{}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"Sing"),"item","Sing",same)))

def primitive_forward(+c: Source.Owner,+d: Syntax.PrimitiveDomain,same: Family.OriginAt(Source.Owner,Source.family(),c,Syntax.Primitive{d})) -> Name.Same(Source.name(c),Syntax.primitive_name(d)):
  Index.absurd(Name.Same(Source.name(c),Syntax.primitive_name(d)),no_primitive(c,d,same))

def primitive_backward(+c: Source.Owner,+d: Syntax.PrimitiveDomain,same: Name.Same(Source.name(c),Syntax.primitive_name(d))) -> Family.OriginAt(Source.Owner,Source.family(),c,Syntax.Primitive{d}):
  match c:
    case Source.Root{}:
      match d:
        case Syntax.IntDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Root{},Syntax.Primitive{Syntax.IntDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"int"),"Sing","int",same)))
        case Syntax.StringDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Root{},Syntax.Primitive{Syntax.StringDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"string"),"Sing","string",same)))
        case Syntax.BoolDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Root{},Syntax.Primitive{Syntax.BoolDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"bool"),"Sing","bool",same)))
    case Source.Left{}:
      match d:
        case Syntax.IntDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Left{},Syntax.Primitive{Syntax.IntDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"int"),"item","int",same)))
        case Syntax.StringDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Left{},Syntax.Primitive{Syntax.StringDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"string"),"item","string",same)))
        case Syntax.BoolDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Left{},Syntax.Primitive{Syntax.BoolDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"bool"),"item","bool",same)))
    case Source.Right{}:
      match d:
        case Syntax.IntDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Right{},Syntax.Primitive{Syntax.IntDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"int"),"item","int",same)))
        case Syntax.StringDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Right{},Syntax.Primitive{Syntax.StringDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"string"),"item","string",same)))
        case Syntax.BoolDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Right{},Syntax.Primitive{Syntax.BoolDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"bool"),"item","bool",same)))

def ordinary_equation(+c: Source.Owner,+map: Family.Maps(Source.Owner,Source.family(),c)) -> Expected.OrdinaryAt(Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),c,map,Expected.role(Source.Owner,Source.family(),c,map)):
  match c:
    case Source.Root{}:
      match map:
        case Family.MapBox{Slots.HeadMap{present}}: Index.absurd(Expected.OrdinaryAt(Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),Source.Root{},Family.MapBox{Slots.HeadMap{present}},Expected.role(Source.Owner,Source.family(),Source.Root{},Family.MapBox{Slots.HeadMap{present}})),present)
        case Family.MapBox{Slots.ParentMap{present}}: Index.absurd(Expected.OrdinaryAt(Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),Source.Root{},Family.MapBox{Slots.ParentMap{present}},Expected.role(Source.Owner,Source.family(),Source.Root{},Family.MapBox{Slots.ParentMap{present}})),present)
        case Family.MapBox{Slots.DereferenceMap{present}}: Index.absurd(Expected.OrdinaryAt(Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),Source.Root{},Family.MapBox{Slots.DereferenceMap{present}},Expected.role(Source.Owner,Source.family(),Source.Root{},Family.MapBox{Slots.DereferenceMap{present}})),present)
        case Family.MapBox{Slots.TargetMap{present,reference}}: Index.absurd(Expected.OrdinaryAt(Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),Source.Root{},Family.MapBox{Slots.TargetMap{present,reference}},Expected.role(Source.Owner,Source.family(),Source.Root{},Family.MapBox{Slots.TargetMap{present,reference}})),reference)
    case Source.Left{}:
      match map:
        case Family.MapBox{Slots.HeadMap{Unit{}}}: {==}
        case Family.MapBox{Slots.ParentMap{Unit{}}}: {==}
        case Family.MapBox{Slots.DereferenceMap{present}}: Index.absurd(Expected.OrdinaryAt(Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),Source.Left{},Family.MapBox{Slots.DereferenceMap{present}},Expected.role(Source.Owner,Source.family(),Source.Left{},Family.MapBox{Slots.DereferenceMap{present}})),present)
        case Family.MapBox{Slots.TargetMap{present,reference}}: Index.absurd(Expected.OrdinaryAt(Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),Source.Left{},Family.MapBox{Slots.TargetMap{present,reference}},Expected.role(Source.Owner,Source.family(),Source.Left{},Family.MapBox{Slots.TargetMap{present,reference}})),reference)
    case Source.Right{}:
      match map:
        case Family.MapBox{Slots.HeadMap{Unit{}}}: {==}
        case Family.MapBox{Slots.ParentMap{Unit{}}}: {==}
        case Family.MapBox{Slots.DereferenceMap{present}}: Index.absurd(Expected.OrdinaryAt(Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),Source.Right{},Family.MapBox{Slots.DereferenceMap{present}},Expected.role(Source.Owner,Source.family(),Source.Right{},Family.MapBox{Slots.DereferenceMap{present}})),present)
        case Family.MapBox{Slots.TargetMap{present,reference}}: Index.absurd(Expected.OrdinaryAt(Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),Source.Right{},Family.MapBox{Slots.TargetMap{present,reference}},Expected.role(Source.Owner,Source.family(),Source.Right{},Family.MapBox{Slots.TargetMap{present,reference}})),reference)

def ordinary_at(+c: Source.Owner,+map: Family.Maps(Source.Owner,Source.family(),c),+tag: Local.MapRole,same: Expected.RoleAt(Source.Owner,Source.family(),c,map,tag)) -> Expected.OrdinaryAt(Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),c,map,tag):
  %same : Expected.OrdinaryAt(Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),c,map,_)
  ordinary_equation(c,map)

def inclusion(+c: Source.Owner,+slot: Occurrence.At(Source.Owner,Source.family(),c)) -> Expected.InclusionAt(Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Labels.labels(),c,slot):
  match slot:
    case Occurrence.SelectedBox{absent}: Index.absurd(Expected.InclusionAt(Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Labels.labels(),c,Occurrence.SelectedBox{absent}),absent)

# [proof->req~clafer-gluing-examples~1]
def naming_valid() -> Naming.Naming<Source.Owner,Source.Owner,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels()>:
  Naming.Naming{c => {==},
    c => Naming.Ordinary{
      m => h => ordinary_at(c,m,Local.HeadArrow{},h),
      m => h => ordinary_at(c,m,Local.ParentArrow{},h),
      m => h => ordinary_at(c,m,Local.DereferenceArrow{},h),
      m => h => ordinary_at(c,m,Local.TargetArrow{},h)},
    inclusion,
    c => (sing_forward(c),sing_backward(c)),
    c => d => (primitive_forward(c,d),primitive_backward(c,d))}
