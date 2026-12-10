import Base
import ./SourceFixture.bend as Source
import ./NameFixture.bend as Names
import ./PositiveFixture.bend as Positive
import ./Code.bend as Labels
import ./Naming.bend as Naming
import ./Expected.bend as Expected
import ./Facts.bend as Facts
import ./Reserved.bend as Reserved
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Roles.bend as Roles
import ../../DPGraph/semantic/Graph.bend as Graph
import ../syntax/Data.bend as Syntax
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Shared.bend as Shared
import ../shape/Slots.bend as Slots
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

def basic_parent() -> Source.Maps():
  Occurrence.Ordinary{Source.BasicOwner{},Family.MapBox{Slots.ParentMap{Unit{}}}}

def set_parent() -> Source.Maps():
  Occurrence.Ordinary{Source.SetOwner{},Family.MapBox{Slots.ParentMap{Unit{}}}}

def set_dref() -> Source.Maps():
  Occurrence.Ordinary{Source.SetOwner{},Family.MapBox{Slots.DereferenceMap{Unit{}}}}

def bag_dref() -> Source.Maps():
  Occurrence.Ordinary{Source.BagOwner{},Family.MapBox{Slots.DereferenceMap{Unit{}}}}

def set_head() -> Source.Maps():
  Occurrence.Ordinary{Source.SetOwner{},Family.MapBox{Slots.HeadMap{Unit{}}}}

def set_target() -> Source.Maps():
  Occurrence.Ordinary{Source.SetOwner{},Family.MapBox{Slots.TargetMap{Unit{},Unit{}}}}

def head_inclusion() -> Source.Maps():
  Occurrence.Inclusion{Source.DerivedOwner{},Occurrence.SelectedBox{Shared.Head{}}}

def target_inclusion() -> Source.Maps():
  Occurrence.Inclusion{Source.DerivedOwner{},Occurrence.SelectedBox{Shared.Target{Unit{},Unit{}}}}

# [proof->req~clafer-mcs-disciplines~1]
def parent_names() -> Name.Same(Names.read_map(basic_parent()),Names.read_map(set_parent())):
  {==}

# [proof->req~clafer-mcs-disciplines~1]
def dref_names() -> Name.Same(Names.read_map(set_dref()),Names.read_map(bag_dref())):
  {==}

# [proof->req~clafer-mcs-disciplines~1]
def inclusion_names() -> Name.Same(Names.read_map(head_inclusion()),Names.read_map(target_inclusion())):
  {==}

# [proof->req~clafer-mcs-disciplines~1]
def class_names() -> Name.Same(Names.read_class(Source.BasicOwner{}),Names.read_class(Source.SetOwner{})):
  {==}

# [proof->req~clafer-mcs-disciplines~1]
def unicode_target() -> Name.Same(Names.read_map(set_target()),Name.Name{"相机📷*",{==}}):
  {==}

# [proof->req~clafer-mcs-disciplines~1]
def target_via_head() -> {Name.text(Names.read_map(set_target())) == String.append(Name.text(Names.read_map(set_head())),"*") : String}:
  Facts.target_name_via_head(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Names.code(),Positive.valid(),Source.SetOwner{},Family.MapBox{Slots.TargetMap{Unit{},Unit{}}},Family.MapBox{Slots.HeadMap{Unit{}}},{==},{==})

def is_basic(owner: Source.Owner) -> Bool:
  match owner:
    case Source.Root{}: False{}
    case Source.IntOwner{}: False{}
    case Source.StringOwner{}: False{}
    case Source.BoolOwner{}: False{}
    case Source.BasicOwner{}: True{}
    case Source.SetOwner{}: False{}
    case Source.BagOwner{}: False{}
    case Source.DerivedOwner{}: False{}

def is_set(owner: Source.Owner) -> Bool:
  match owner:
    case Source.Root{}: False{}
    case Source.IntOwner{}: False{}
    case Source.StringOwner{}: False{}
    case Source.BoolOwner{}: False{}
    case Source.BasicOwner{}: False{}
    case Source.SetOwner{}: True{}
    case Source.BagOwner{}: False{}
    case Source.DerivedOwner{}: False{}

def inclusion_head(owner: Source.Owner,slot: Occurrence.At(Source.Owner,Source.family(),owner)) -> Bool:
  match owner:
    case Source.Root{}:
      match slot:
        case Occurrence.SelectedBox{absent}: Index.absurd(Bool,absent)
    case Source.IntOwner{}:
      match slot:
        case Occurrence.SelectedBox{absent}: Index.absurd(Bool,absent)
    case Source.StringOwner{}:
      match slot:
        case Occurrence.SelectedBox{absent}: Index.absurd(Bool,absent)
    case Source.BoolOwner{}:
      match slot:
        case Occurrence.SelectedBox{absent}: Index.absurd(Bool,absent)
    case Source.BasicOwner{}:
      match slot:
        case Occurrence.SelectedBox{absent}: Index.absurd(Bool,absent)
    case Source.SetOwner{}:
      match slot:
        case Occurrence.SelectedBox{absent}: Index.absurd(Bool,absent)
    case Source.BagOwner{}:
      match slot:
        case Occurrence.SelectedBox{absent}: Index.absurd(Bool,absent)
    case Source.DerivedOwner{}:
      match slot:
        case Occurrence.SelectedBox{Shared.Head{}}: True{}
        case Occurrence.SelectedBox{Shared.Source{left,right}}: False{}
        case Occurrence.SelectedBox{Shared.Target{left,right}}: False{}

def is_head_inclusion(edge: Source.Maps()) -> Bool:
  match edge:
    case Occurrence.Ordinary{owner,slot}: False{}
    case Occurrence.Inclusion{owner,slot}: inclusion_head(owner,slot)

# [proof->req~clafer-mcs-disciplines~1]
def parents_distinct(same: {basic_parent() == set_parent() : Source.Maps()}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Source.Owner,Bool,is_basic,Source.BasicOwner{},Source.SetOwner{},Occurrence.owner_unique(Source.Owner,Source.family(),basic_parent(),set_parent(),same))))

# [proof->req~clafer-mcs-disciplines~1]
def drefs_distinct(same: {set_dref() == bag_dref() : Source.Maps()}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Source.Owner,Bool,is_set,Source.SetOwner{},Source.BagOwner{},Occurrence.owner_unique(Source.Owner,Source.family(),set_dref(),bag_dref(),same))))

# [proof->req~clafer-mcs-disciplines~1]
def inclusions_distinct(same: {head_inclusion() == target_inclusion() : Source.Maps()}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Source.Maps(),Bool,is_head_inclusion,head_inclusion(),target_inclusion(),same)))

# [proof->req~clafer-mcs-disciplines~1]
def class_refs_distinct(same: {Names.read_class_ref(Source.BasicOwner{}) == Names.read_class_ref(Source.SetOwner{}) : Source.ClassRef}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Source.ClassRef,Bool,r => is_basic(Source.class_id(r)),Names.read_class_ref(Source.BasicOwner{}),Names.read_class_ref(Source.SetOwner{}),same)))

# [proof->req~clafer-mcs-disciplines~1]
def parent_refs_distinct(same: {Names.read_map_ref(basic_parent()) == Names.read_map_ref(set_parent()) : Source.MapRef}) -> Empty:
  parents_distinct(Equal.cong(Source.MapRef,Source.Maps(),Source.map_id,Names.read_map_ref(basic_parent()),Names.read_map_ref(set_parent()),same))

# [proof->req~clafer-mcs-disciplines~1]
def dref_refs_distinct(same: {Names.read_map_ref(set_dref()) == Names.read_map_ref(bag_dref()) : Source.MapRef}) -> Empty:
  drefs_distinct(Equal.cong(Source.MapRef,Source.Maps(),Source.map_id,Names.read_map_ref(set_dref()),Names.read_map_ref(bag_dref()),same))

# [proof->req~clafer-mcs-disciplines~1]
def inclusion_refs_distinct(same: {Names.read_map_ref(head_inclusion()) == Names.read_map_ref(target_inclusion()) : Source.MapRef}) -> Empty:
  inclusions_distinct(Equal.cong(Source.MapRef,Source.Maps(),Source.map_id,Names.read_map_ref(head_inclusion()),Names.read_map_ref(target_inclusion()),same))

# Role partition is independent of names and of both referent carriers.
# [proof->req~clafer-mcs-disciplines~1]
def role_cover(+role: Labels.Role(Source.Owner,Source.Maps())) -> Labels.Covered<Source.Owner,Source.Maps(),role>:
  Labels.role_cover(Source.Owner,Source.Maps(),role)

# [proof->req~clafer-mcs-disciplines~1]
def role_disjoint(same: {Inl{Source.BasicOwner{}} == Inr{basic_parent()} : Labels.Role(Source.Owner,Source.Maps())}) -> Empty:
  Labels.role_disjoint(Source.Owner,Source.Maps(),Source.BasicOwner{},basic_parent(),same)

# [proof->req~clafer-mcs-disciplines~1]
def user_reserved_rejected(+owner: Source.Owner,+user: Family.OriginAt(Source.Owner,Source.family(),owner,Syntax.User{}),reserved: Reserved.At(Source.Owner,Expected.heads(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Names.code()),owner)) -> Empty:
  Reserved.reserved_names_exclude_users(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Source.family(),Source.roles(),Names.code(),Positive.valid(),owner,user,reserved)

# The role graph is fixed before selecting a name implementation. Both naming
# candidates keep these exact endpoints and every original occurrence.
# [proof->req~clafer-mcs-disciplines~1]
def graph_valid() -> Graph.ShapeValid(Source.Owner,Source.Maps(),Roles.graph(Source.Owner,Source.Owner,Source.family(),Source.roles())):
  Canonical.endpoints(Source.Owner,Source.family(),Source.live(),Source.live(),Source.live(),Source.live())
