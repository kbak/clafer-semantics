import Base
import ./SourceFixture.bend as Source
import ./NameFixture.bend as Names
import ./Expected.bend as Expected
import ./Naming.bend as Naming
import ../shape/Slots.bend as Slots
import ../shape/Roles.bend as Local
import ../shape_diagram/Names.bend as Text
import ../mcs_family/Family.bend as Family
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

def is_root(origin: Syntax.Origin) -> Bool:
  match origin:
    case Syntax.SyntheticRoot{}: True{}
    case Syntax.Primitive{domain}: False{}
    case Syntax.User{}: False{}

def is_domain(domain: Syntax.PrimitiveDomain,origin: Syntax.Origin) -> Bool:
  match domain origin:
    case Syntax.IntDomain{} Syntax.SyntheticRoot{}: False{}
    case Syntax.IntDomain{} Syntax.User{}: False{}
    case Syntax.IntDomain{} Syntax.Primitive{Syntax.IntDomain{}}: True{}
    case Syntax.IntDomain{} Syntax.Primitive{Syntax.StringDomain{}}: False{}
    case Syntax.IntDomain{} Syntax.Primitive{Syntax.BoolDomain{}}: False{}
    case Syntax.StringDomain{} Syntax.SyntheticRoot{}: False{}
    case Syntax.StringDomain{} Syntax.User{}: False{}
    case Syntax.StringDomain{} Syntax.Primitive{Syntax.IntDomain{}}: False{}
    case Syntax.StringDomain{} Syntax.Primitive{Syntax.StringDomain{}}: True{}
    case Syntax.StringDomain{} Syntax.Primitive{Syntax.BoolDomain{}}: False{}
    case Syntax.BoolDomain{} Syntax.SyntheticRoot{}: False{}
    case Syntax.BoolDomain{} Syntax.User{}: False{}
    case Syntax.BoolDomain{} Syntax.Primitive{Syntax.IntDomain{}}: False{}
    case Syntax.BoolDomain{} Syntax.Primitive{Syntax.StringDomain{}}: False{}
    case Syntax.BoolDomain{} Syntax.Primitive{Syntax.BoolDomain{}}: True{}

# Both directions inspect the original family origin and actual full head name.
# [proof->req~clafer-mcs-disciplines~1]
def sing_forward(+owner: Source.Owner,same: Family.OriginAt(Source.Owner,Source.family(),owner,Syntax.SyntheticRoot{})) -> Name.Same(Source.name(owner),Name.Name{"Sing",{==}}):
  match owner:
    case Source.Root{}: {==}
    case Source.IntOwner{}: Index.absurd(Name.Same(Source.name(Source.IntOwner{}),Name.Name{"Sing",{==}}),Logic.false_true(Equal.cong(Syntax.Origin,Bool,is_root,Syntax.Primitive{Syntax.IntDomain{}},Syntax.SyntheticRoot{},same)))
    case Source.StringOwner{}: Index.absurd(Name.Same(Source.name(Source.StringOwner{}),Name.Name{"Sing",{==}}),Logic.false_true(Equal.cong(Syntax.Origin,Bool,is_root,Syntax.Primitive{Syntax.StringDomain{}},Syntax.SyntheticRoot{},same)))
    case Source.BoolOwner{}: Index.absurd(Name.Same(Source.name(Source.BoolOwner{}),Name.Name{"Sing",{==}}),Logic.false_true(Equal.cong(Syntax.Origin,Bool,is_root,Syntax.Primitive{Syntax.BoolDomain{}},Syntax.SyntheticRoot{},same)))
    case Source.BasicOwner{}: Index.absurd(Name.Same(Source.name(Source.BasicOwner{}),Name.Name{"Sing",{==}}),Logic.false_true(Equal.cong(Syntax.Origin,Bool,is_root,Syntax.User{},Syntax.SyntheticRoot{},same)))
    case Source.SetOwner{}: Index.absurd(Name.Same(Source.name(Source.SetOwner{}),Name.Name{"Sing",{==}}),Logic.false_true(Equal.cong(Syntax.Origin,Bool,is_root,Syntax.User{},Syntax.SyntheticRoot{},same)))
    case Source.BagOwner{}: Index.absurd(Name.Same(Source.name(Source.BagOwner{}),Name.Name{"Sing",{==}}),Logic.false_true(Equal.cong(Syntax.Origin,Bool,is_root,Syntax.User{},Syntax.SyntheticRoot{},same)))
    case Source.DerivedOwner{}: Index.absurd(Name.Same(Source.name(Source.DerivedOwner{}),Name.Name{"Sing",{==}}),Logic.false_true(Equal.cong(Syntax.Origin,Bool,is_root,Syntax.User{},Syntax.SyntheticRoot{},same)))

# [proof->req~clafer-mcs-disciplines~1]
def sing_backward(+owner: Source.Owner,same: Name.Same(Source.name(owner),Name.Name{"Sing",{==}})) -> Family.OriginAt(Source.Owner,Source.family(),owner,Syntax.SyntheticRoot{}):
  match owner:
    case Source.Root{}: {==}
    case Source.IntOwner{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.IntOwner{},Syntax.SyntheticRoot{}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"Sing"),"int","Sing",same)))
    case Source.StringOwner{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.StringOwner{},Syntax.SyntheticRoot{}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"Sing"),"string","Sing",same)))
    case Source.BoolOwner{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.BoolOwner{},Syntax.SyntheticRoot{}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"Sing"),"bool","Sing",same)))
    case Source.BasicOwner{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.BasicOwner{},Syntax.SyntheticRoot{}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"Sing"),"相机📷","Sing",same)))
    case Source.SetOwner{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.SetOwner{},Syntax.SyntheticRoot{}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"Sing"),"相机📷","Sing",same)))
    case Source.BagOwner{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.BagOwner{},Syntax.SyntheticRoot{}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"Sing"),"相机📷","Sing",same)))
    case Source.DerivedOwner{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.DerivedOwner{},Syntax.SyntheticRoot{}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"Sing"),"相机📷","Sing",same)))

# [proof->req~clafer-mcs-disciplines~1]
def primitive_forward(+owner: Source.Owner,+domain: Syntax.PrimitiveDomain,same: Family.OriginAt(Source.Owner,Source.family(),owner,Syntax.Primitive{domain})) -> Name.Same(Source.name(owner),Syntax.primitive_name(domain)):
  match owner:
    case Source.Root{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Name.Same(Source.name(Source.Root{}),Syntax.primitive_name(Syntax.IntDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.IntDomain{},x),Syntax.SyntheticRoot{},Syntax.Primitive{Syntax.IntDomain{}},same)))
        case Syntax.StringDomain{}: Index.absurd(Name.Same(Source.name(Source.Root{}),Syntax.primitive_name(Syntax.StringDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.StringDomain{},x),Syntax.SyntheticRoot{},Syntax.Primitive{Syntax.StringDomain{}},same)))
        case Syntax.BoolDomain{}: Index.absurd(Name.Same(Source.name(Source.Root{}),Syntax.primitive_name(Syntax.BoolDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.BoolDomain{},x),Syntax.SyntheticRoot{},Syntax.Primitive{Syntax.BoolDomain{}},same)))
    case Source.IntOwner{}:
      match domain:
        case Syntax.IntDomain{}: {==}
        case Syntax.StringDomain{}: Index.absurd(Name.Same(Source.name(Source.IntOwner{}),Syntax.primitive_name(Syntax.StringDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.StringDomain{},x),Syntax.Primitive{Syntax.IntDomain{}},Syntax.Primitive{Syntax.StringDomain{}},same)))
        case Syntax.BoolDomain{}: Index.absurd(Name.Same(Source.name(Source.IntOwner{}),Syntax.primitive_name(Syntax.BoolDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.BoolDomain{},x),Syntax.Primitive{Syntax.IntDomain{}},Syntax.Primitive{Syntax.BoolDomain{}},same)))
    case Source.StringOwner{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Name.Same(Source.name(Source.StringOwner{}),Syntax.primitive_name(Syntax.IntDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.IntDomain{},x),Syntax.Primitive{Syntax.StringDomain{}},Syntax.Primitive{Syntax.IntDomain{}},same)))
        case Syntax.StringDomain{}: {==}
        case Syntax.BoolDomain{}: Index.absurd(Name.Same(Source.name(Source.StringOwner{}),Syntax.primitive_name(Syntax.BoolDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.BoolDomain{},x),Syntax.Primitive{Syntax.StringDomain{}},Syntax.Primitive{Syntax.BoolDomain{}},same)))
    case Source.BoolOwner{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Name.Same(Source.name(Source.BoolOwner{}),Syntax.primitive_name(Syntax.IntDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.IntDomain{},x),Syntax.Primitive{Syntax.BoolDomain{}},Syntax.Primitive{Syntax.IntDomain{}},same)))
        case Syntax.StringDomain{}: Index.absurd(Name.Same(Source.name(Source.BoolOwner{}),Syntax.primitive_name(Syntax.StringDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.StringDomain{},x),Syntax.Primitive{Syntax.BoolDomain{}},Syntax.Primitive{Syntax.StringDomain{}},same)))
        case Syntax.BoolDomain{}: {==}
    case Source.BasicOwner{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Name.Same(Source.name(Source.BasicOwner{}),Syntax.primitive_name(Syntax.IntDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.IntDomain{},x),Syntax.User{},Syntax.Primitive{Syntax.IntDomain{}},same)))
        case Syntax.StringDomain{}: Index.absurd(Name.Same(Source.name(Source.BasicOwner{}),Syntax.primitive_name(Syntax.StringDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.StringDomain{},x),Syntax.User{},Syntax.Primitive{Syntax.StringDomain{}},same)))
        case Syntax.BoolDomain{}: Index.absurd(Name.Same(Source.name(Source.BasicOwner{}),Syntax.primitive_name(Syntax.BoolDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.BoolDomain{},x),Syntax.User{},Syntax.Primitive{Syntax.BoolDomain{}},same)))
    case Source.SetOwner{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Name.Same(Source.name(Source.SetOwner{}),Syntax.primitive_name(Syntax.IntDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.IntDomain{},x),Syntax.User{},Syntax.Primitive{Syntax.IntDomain{}},same)))
        case Syntax.StringDomain{}: Index.absurd(Name.Same(Source.name(Source.SetOwner{}),Syntax.primitive_name(Syntax.StringDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.StringDomain{},x),Syntax.User{},Syntax.Primitive{Syntax.StringDomain{}},same)))
        case Syntax.BoolDomain{}: Index.absurd(Name.Same(Source.name(Source.SetOwner{}),Syntax.primitive_name(Syntax.BoolDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.BoolDomain{},x),Syntax.User{},Syntax.Primitive{Syntax.BoolDomain{}},same)))
    case Source.BagOwner{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Name.Same(Source.name(Source.BagOwner{}),Syntax.primitive_name(Syntax.IntDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.IntDomain{},x),Syntax.User{},Syntax.Primitive{Syntax.IntDomain{}},same)))
        case Syntax.StringDomain{}: Index.absurd(Name.Same(Source.name(Source.BagOwner{}),Syntax.primitive_name(Syntax.StringDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.StringDomain{},x),Syntax.User{},Syntax.Primitive{Syntax.StringDomain{}},same)))
        case Syntax.BoolDomain{}: Index.absurd(Name.Same(Source.name(Source.BagOwner{}),Syntax.primitive_name(Syntax.BoolDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.BoolDomain{},x),Syntax.User{},Syntax.Primitive{Syntax.BoolDomain{}},same)))
    case Source.DerivedOwner{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Name.Same(Source.name(Source.DerivedOwner{}),Syntax.primitive_name(Syntax.IntDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.IntDomain{},x),Syntax.User{},Syntax.Primitive{Syntax.IntDomain{}},same)))
        case Syntax.StringDomain{}: Index.absurd(Name.Same(Source.name(Source.DerivedOwner{}),Syntax.primitive_name(Syntax.StringDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.StringDomain{},x),Syntax.User{},Syntax.Primitive{Syntax.StringDomain{}},same)))
        case Syntax.BoolDomain{}: Index.absurd(Name.Same(Source.name(Source.DerivedOwner{}),Syntax.primitive_name(Syntax.BoolDomain{})),Logic.false_true(Equal.cong(Syntax.Origin,Bool,x => is_domain(Syntax.BoolDomain{},x),Syntax.User{},Syntax.Primitive{Syntax.BoolDomain{}},same)))

# [proof->req~clafer-mcs-disciplines~1]
def primitive_backward(+owner: Source.Owner,+domain: Syntax.PrimitiveDomain,same: Name.Same(Source.name(owner),Syntax.primitive_name(domain))) -> Family.OriginAt(Source.Owner,Source.family(),owner,Syntax.Primitive{domain}):
  match owner:
    case Source.Root{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Root{},Syntax.Primitive{Syntax.IntDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"int"),"Sing","int",same)))
        case Syntax.StringDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Root{},Syntax.Primitive{Syntax.StringDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"string"),"Sing","string",same)))
        case Syntax.BoolDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.Root{},Syntax.Primitive{Syntax.BoolDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"bool"),"Sing","bool",same)))
    case Source.IntOwner{}:
      match domain:
        case Syntax.IntDomain{}: {==}
        case Syntax.StringDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.IntOwner{},Syntax.Primitive{Syntax.StringDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"string"),"int","string",same)))
        case Syntax.BoolDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.IntOwner{},Syntax.Primitive{Syntax.BoolDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"bool"),"int","bool",same)))
    case Source.StringOwner{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.StringOwner{},Syntax.Primitive{Syntax.IntDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"int"),"string","int",same)))
        case Syntax.StringDomain{}: {==}
        case Syntax.BoolDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.StringOwner{},Syntax.Primitive{Syntax.BoolDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"bool"),"string","bool",same)))
    case Source.BoolOwner{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.BoolOwner{},Syntax.Primitive{Syntax.IntDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"int"),"bool","int",same)))
        case Syntax.StringDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.BoolOwner{},Syntax.Primitive{Syntax.StringDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"string"),"bool","string",same)))
        case Syntax.BoolDomain{}: {==}
    case Source.BasicOwner{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.BasicOwner{},Syntax.Primitive{Syntax.IntDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"int"),"相机📷","int",same)))
        case Syntax.StringDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.BasicOwner{},Syntax.Primitive{Syntax.StringDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"string"),"相机📷","string",same)))
        case Syntax.BoolDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.BasicOwner{},Syntax.Primitive{Syntax.BoolDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"bool"),"相机📷","bool",same)))
    case Source.SetOwner{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.SetOwner{},Syntax.Primitive{Syntax.IntDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"int"),"相机📷","int",same)))
        case Syntax.StringDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.SetOwner{},Syntax.Primitive{Syntax.StringDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"string"),"相机📷","string",same)))
        case Syntax.BoolDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.SetOwner{},Syntax.Primitive{Syntax.BoolDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"bool"),"相机📷","bool",same)))
    case Source.BagOwner{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.BagOwner{},Syntax.Primitive{Syntax.IntDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"int"),"相机📷","int",same)))
        case Syntax.StringDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.BagOwner{},Syntax.Primitive{Syntax.StringDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"string"),"相机📷","string",same)))
        case Syntax.BoolDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.BagOwner{},Syntax.Primitive{Syntax.BoolDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"bool"),"相机📷","bool",same)))
    case Source.DerivedOwner{}:
      match domain:
        case Syntax.IntDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.DerivedOwner{},Syntax.Primitive{Syntax.IntDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"int"),"相机📷","int",same)))
        case Syntax.StringDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.DerivedOwner{},Syntax.Primitive{Syntax.StringDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"string"),"相机📷","string",same)))
        case Syntax.BoolDomain{}: Index.absurd(Family.OriginAt(Source.Owner,Source.family(),Source.DerivedOwner{},Syntax.Primitive{Syntax.BoolDomain{}}),Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"bool"),"相机📷","bool",same)))

def ordinary_equation(+owner: Source.Owner,+map: Family.Maps(Source.Owner,Source.family(),owner)) -> Expected.OrdinaryAt(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Names.code(),owner,map,Expected.role(Source.Owner,Source.family(),owner,map)):
  match map:
    case Family.MapBox{Slots.HeadMap{present}}: {==}
    case Family.MapBox{Slots.ParentMap{present}}: {==}
    case Family.MapBox{Slots.DereferenceMap{present}}: {==}
    case Family.MapBox{Slots.TargetMap{parent,reference}}: Text.target_text(Source.name(owner))

def ordinary_at(+owner: Source.Owner,+map: Family.Maps(Source.Owner,Source.family(),owner),+tag: Local.MapRole,same: Expected.RoleAt(Source.Owner,Source.family(),owner,map,tag)) -> Expected.OrdinaryAt(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Names.code(),owner,map,tag):
  %same : Expected.OrdinaryAt(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Names.code(),owner,map,_)
  ordinary_equation(owner,map)

# [proof->req~clafer-mcs-disciplines~1]
def valid() -> Naming.Naming<Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Names.code()>:
  Naming.Naming{c => {==},
    c => Naming.Ordinary{
      m => h => ordinary_at(c,m,Local.HeadArrow{},h),
      m => h => ordinary_at(c,m,Local.ParentArrow{},h),
      m => h => ordinary_at(c,m,Local.DereferenceArrow{},h),
      m => h => ordinary_at(c,m,Local.TargetArrow{},h)},
    c => slot => {==},
    c => (sing_forward(c),sing_backward(c)),
    c => d => (primitive_forward(c,d),primitive_backward(c,d))}
