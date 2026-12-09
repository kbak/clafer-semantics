import Base
import ../mcs_family/Family.bend as Family
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Occurrence.bend as Occurrence
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index

type Owner is Data:
  Root{}
  Left{}
  Right{}

def parent(owner: Owner) -> Maybe<&2,Owner>:
  match owner:
    case Root{}: None{}
    case Left{}: Some{Root{}}
    case Right{}: Some{Root{}}

def name(owner: Owner) -> Name.Name:
  match owner:
    case Root{}: Name.Name{"Sing",{==}}
    case Left{}: Name.Name{"item",{==}}
    case Right{}: Name.Name{"item",{==}}

def origin(owner: Owner) -> Syntax.Origin:
  match owner:
    case Root{}: Syntax.SyntheticRoot{}
    case Left{}: Syntax.User{}
    case Right{}: Syntax.User{}

# [impl->req~clafer-gluing-examples~1]
def row(+owner: Owner) -> Family.Row<Owner>:
  Family.Row{parent(owner),Reference.Basic{},None{},origin(owner),False{},name(owner),Defaults.one(),Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}}}

def family() -> Family.Code<Owner>:
  Family.Code{Root{},Fn.Code{c => row(c)}}

def live() -> Family.Live(Owner,family()):
  c => (row(c),{==})

def roles() -> Roles.Code<Owner,Owner,family()>:
  Canonical.code(Owner,family())

def Maps() -> Data:
  Occurrence.MapId<Owner,family()>

def graph() -> Graph.Shape<Owner,Maps()>:
  Roles.graph(Owner,Owner,family(),roles())

def endpoints() -> Graph.ShapeValid(Owner,Maps(),graph()):
  Canonical.endpoints(Owner,family(),live(),live(),live(),live())

def source(e: Maps()) -> Owner:
  Roles.source_function(Owner,Owner,Root{},c => row(c),c => slot => Canonical.vertex(Owner,Root{},x => row(x),c,slot),e)

def target(e: Maps()) -> Owner:
  Roles.target_function(Owner,Owner,Root{},c => row(c),c => slot => Canonical.vertex(Owner,Root{},x => row(x),c,slot),e)

def left_head() -> Maps():
  Occurrence.Ordinary{Left{},Family.MapBox{Slots.HeadMap{Unit{}}}}

def right_head() -> Maps():
  Occurrence.Ordinary{Right{},Family.MapBox{Slots.HeadMap{Unit{}}}}

def left_parent() -> Maps():
  Occurrence.Ordinary{Left{},Family.MapBox{Slots.ParentMap{Unit{}}}}

def right_parent() -> Maps():
  Occurrence.Ordinary{Right{},Family.MapBox{Slots.ParentMap{Unit{}}}}

type Tag is Data:
  LeftHead{}
  RightHead{}
  LeftParent{}
  RightParent{}

def actual(tag: Tag) -> Maps():
  match tag:
    case LeftHead{}: left_head()
    case RightHead{}: right_head()
    case LeftParent{}: left_parent()
    case RightParent{}: right_parent()

def ordinary_tag(+owner: Owner,map: Family.Maps(Owner,family(),owner)) -> Tag:
  match owner:
    case Root{}:
      match map:
        case Family.MapBox{Slots.HeadMap{present}}: Index.absurd(Tag,present)
        case Family.MapBox{Slots.ParentMap{present}}: Index.absurd(Tag,present)
        case Family.MapBox{Slots.DereferenceMap{present}}: Index.absurd(Tag,present)
        case Family.MapBox{Slots.TargetMap{present,reference}}: Index.absurd(Tag,reference)
    case Left{}:
      match map:
        case Family.MapBox{Slots.HeadMap{present}}: LeftHead{}
        case Family.MapBox{Slots.ParentMap{present}}: LeftParent{}
        case Family.MapBox{Slots.DereferenceMap{present}}: Index.absurd(Tag,present)
        case Family.MapBox{Slots.TargetMap{present,reference}}: Index.absurd(Tag,reference)
    case Right{}:
      match map:
        case Family.MapBox{Slots.HeadMap{present}}: RightHead{}
        case Family.MapBox{Slots.ParentMap{present}}: RightParent{}
        case Family.MapBox{Slots.DereferenceMap{present}}: Index.absurd(Tag,present)
        case Family.MapBox{Slots.TargetMap{present,reference}}: Index.absurd(Tag,reference)

def tag(e: Maps()) -> Tag:
  match e:
    case Occurrence.Ordinary{owner,map}: ordinary_tag(owner,map)
    case Occurrence.Inclusion{owner,Occurrence.SelectedBox{slot}}: Index.absurd(Tag,slot)

def normalize_ordinary(+owner: Owner,+map: Family.Maps(Owner,family(),owner)) -> {actual(ordinary_tag(owner,map)) == Occurrence.Ordinary{owner,map} : Maps()}:
  match owner:
    case Root{}:
      match map:
        case Family.MapBox{Slots.HeadMap{present}}: Index.absurd({actual(ordinary_tag(Root{},Family.MapBox{Slots.HeadMap{present}})) == Occurrence.Ordinary{Root{},Family.MapBox{Slots.HeadMap{present}}} : Maps()},present)
        case Family.MapBox{Slots.ParentMap{present}}: Index.absurd({actual(ordinary_tag(Root{},Family.MapBox{Slots.ParentMap{present}})) == Occurrence.Ordinary{Root{},Family.MapBox{Slots.ParentMap{present}}} : Maps()},present)
        case Family.MapBox{Slots.DereferenceMap{present}}: Index.absurd({actual(ordinary_tag(Root{},Family.MapBox{Slots.DereferenceMap{present}})) == Occurrence.Ordinary{Root{},Family.MapBox{Slots.DereferenceMap{present}}} : Maps()},present)
        case Family.MapBox{Slots.TargetMap{present,reference}}: Index.absurd({actual(ordinary_tag(Root{},Family.MapBox{Slots.TargetMap{present,reference}})) == Occurrence.Ordinary{Root{},Family.MapBox{Slots.TargetMap{present,reference}}} : Maps()},reference)
    case Left{}:
      match map:
        case Family.MapBox{Slots.HeadMap{Unit{}}}: {==}
        case Family.MapBox{Slots.ParentMap{Unit{}}}: {==}
        case Family.MapBox{Slots.DereferenceMap{present}}: Index.absurd({actual(ordinary_tag(Left{},Family.MapBox{Slots.DereferenceMap{present}})) == Occurrence.Ordinary{Left{},Family.MapBox{Slots.DereferenceMap{present}}} : Maps()},present)
        case Family.MapBox{Slots.TargetMap{present,reference}}: Index.absurd({actual(ordinary_tag(Left{},Family.MapBox{Slots.TargetMap{present,reference}})) == Occurrence.Ordinary{Left{},Family.MapBox{Slots.TargetMap{present,reference}}} : Maps()},reference)
    case Right{}:
      match map:
        case Family.MapBox{Slots.HeadMap{Unit{}}}: {==}
        case Family.MapBox{Slots.ParentMap{Unit{}}}: {==}
        case Family.MapBox{Slots.DereferenceMap{present}}: Index.absurd({actual(ordinary_tag(Right{},Family.MapBox{Slots.DereferenceMap{present}})) == Occurrence.Ordinary{Right{},Family.MapBox{Slots.DereferenceMap{present}}} : Maps()},present)
        case Family.MapBox{Slots.TargetMap{present,reference}}: Index.absurd({actual(ordinary_tag(Right{},Family.MapBox{Slots.TargetMap{present,reference}})) == Occurrence.Ordinary{Right{},Family.MapBox{Slots.TargetMap{present,reference}}} : Maps()},reference)

# The finite description is exhaustive for actual role identities, not an
# alternate carrier replacing the source graph.
# [proof->req~clafer-gluing-examples~1]
def normalize(+e: Maps()) -> {actual(tag(e)) == e : Maps()}:
  match e:
    case Occurrence.Ordinary{owner,map}: normalize_ordinary(owner,map)
    case Occurrence.Inclusion{owner,Occurrence.SelectedBox{slot}}: Index.absurd({actual(tag(Occurrence.Inclusion{owner,Occurrence.SelectedBox{slot}})) == Occurrence.Inclusion{owner,Occurrence.SelectedBox{slot}} : Maps()},slot)
