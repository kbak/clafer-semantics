import Base
import ./Bank.bend as LocalBank
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Roles.bend as Roles
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# Shared 4-owner witness family covering all 6 local declaration forms, set vs
# bag references, effective 2..3 vs unit 1..1 bounds, absent guards, and
# parallel maps (SetFeature ParentMap & DereferenceMap both SetFeature -> Root).
# [impl->req~clafer-compile-formulas~1]
type Owner is Data:
  Root{}
  SuperItem{}
  SetFeature{}
  BagFeature{}

def default_group() -> Syntax.GroupMultiplicity:
  Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}}

def two_to_three() -> Builtin.Range:
  Builtin.Range{2n,Builtin.Finite{3n}}

def zero_to_two() -> Builtin.Range:
  Builtin.Range{0n,Builtin.Finite{2n}}

def row(c: Owner) -> Family.Row<Owner>:
  match c:
    case Root{}:
      Family.Row{None{},Reference.Basic{},None{},Syntax.SyntheticRoot{},False{},Name.Name{"root",{==}},Defaults.one(),default_group()}
    case SuperItem{}:
      Family.Row{Some{Root{}},Reference.Set{Root{}},None{},Syntax.User{},True{},Name.Name{"c0_Super",{==}},Defaults.unrestricted(),default_group()}
    case SetFeature{}:
      Family.Row{Some{Root{}},Reference.Set{Root{}},Some{SuperItem{}},Syntax.User{},False{},Name.Name{"c0_Set",{==}},two_to_three(),default_group()}
    case BagFeature{}:
      Family.Row{Some{Root{}},Reference.Bag{Root{}},None{},Syntax.User{},False{},Name.Name{"c0_Bag",{==}},zero_to_two(),default_group()}

def family() -> Family.Code<Owner>:
  Family.Code{Root{},Fn.Code{row}}

def live() -> Family.Live(Owner,family()):
  c => (row(c),{==})

def endpoints() -> Roles.Endpoints(Owner,Owner,family(),LocalBank.roles(Owner,family())):
  Canonical.endpoints(Owner,family(),live(),live(),live(),live())

def set_parent_map() -> Occurrence.MapId<Owner,family()>:
  Occurrence.Ordinary{SetFeature{},Family.MapBox{Slots.ParentMap{Unit{}}}}

def set_deref_map() -> Occurrence.MapId<Owner,family()>:
  Occurrence.Ordinary{SetFeature{},Family.MapBox{Slots.DereferenceMap{Unit{}}}}

def map_role_index(m: Occurrence.MapId<Owner,family()>) -> Nat:
  match m:
    case Occurrence.Ordinary{c,Family.MapBox{Slots.HeadMap{p}}}: 0n
    case Occurrence.Ordinary{c,Family.MapBox{Slots.ParentMap{p}}}: 1n
    case Occurrence.Ordinary{c,Family.MapBox{Slots.TargetMap{p,r}}}: 2n
    case Occurrence.Ordinary{c,Family.MapBox{Slots.DereferenceMap{r}}}: 3n
    case Occurrence.Inclusion{c,slot}: 4n
