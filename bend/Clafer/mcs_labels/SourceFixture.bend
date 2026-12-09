import Base
import ../mcs_family/Family.bend as Family
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Occurrence.bend as Occurrence
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn

# The names are repeated deliberately, while owners and referents stay distinct.
type Owner is Data:
  Root{}
  IntOwner{}
  StringOwner{}
  BoolOwner{}
  BasicOwner{}
  SetOwner{}
  BagOwner{}
  DerivedOwner{}

def name(owner: Owner) -> Name.Name:
  match owner:
    case Root{}: Name.Name{"Sing",{==}}
    case IntOwner{}: Name.Name{"int",{==}}
    case StringOwner{}: Name.Name{"string",{==}}
    case BoolOwner{}: Name.Name{"bool",{==}}
    case BasicOwner{}: Name.Name{"相机📷",{==}}
    case SetOwner{}: Name.Name{"相机📷",{==}}
    case BagOwner{}: Name.Name{"相机📷",{==}}
    case DerivedOwner{}: Name.Name{"相机📷",{==}}

def origin(owner: Owner) -> Syntax.Origin:
  match owner:
    case Root{}: Syntax.SyntheticRoot{}
    case IntOwner{}: Syntax.Primitive{Syntax.IntDomain{}}
    case StringOwner{}: Syntax.Primitive{Syntax.StringDomain{}}
    case BoolOwner{}: Syntax.Primitive{Syntax.BoolDomain{}}
    case BasicOwner{}: Syntax.User{}
    case SetOwner{}: Syntax.User{}
    case BagOwner{}: Syntax.User{}
    case DerivedOwner{}: Syntax.User{}

def parent(owner: Owner) -> Maybe<&2,Owner>:
  match owner:
    case Root{}: None{}
    case IntOwner{}: Some{Root{}}
    case StringOwner{}: Some{Root{}}
    case BoolOwner{}: Some{Root{}}
    case BasicOwner{}: Some{Root{}}
    case SetOwner{}: Some{Root{}}
    case BagOwner{}: Some{Root{}}
    case DerivedOwner{}: Some{Root{}}

def reference(owner: Owner) -> Reference.Reference<Owner>:
  match owner:
    case Root{}: Reference.Basic{}
    case IntOwner{}: Reference.Basic{}
    case StringOwner{}: Reference.Basic{}
    case BoolOwner{}: Reference.Basic{}
    case BasicOwner{}: Reference.Basic{}
    case SetOwner{}: Reference.Set{BasicOwner{}}
    case BagOwner{}: Reference.Bag{SetOwner{}}
    case DerivedOwner{}: Reference.Set{BasicOwner{}}

def super(owner: Owner) -> Maybe<&2,Owner>:
  match owner:
    case Root{}: None{}
    case IntOwner{}: None{}
    case StringOwner{}: None{}
    case BoolOwner{}: None{}
    case BasicOwner{}: None{}
    case SetOwner{}: None{}
    case BagOwner{}: None{}
    case DerivedOwner{}: Some{SetOwner{}}

# [impl->req~clafer-mcs-disciplines~1]
def row(+owner: Owner) -> Family.Row<Owner>:
  Family.Row{parent(owner),reference(owner),super(owner),origin(owner),False{},name(owner),Defaults.one(),Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}}}

def family() -> Family.Code<Owner>:
  Family.Code{Root{},Fn.Code{c => row(c)}}

def live() -> Family.Live(Owner,family()):
  c => (row(c),{==})

def roles() -> Roles.Code<Owner,Owner,family()>:
  Canonical.code(Owner,family())

def Maps() -> Data:
  Occurrence.MapId<Owner,family()>

type ClassRef is Data:
  ClassRef{+id: Owner}

type MapRef is Data:
  MapRef{+id: Maps()}

def class_referent(owner: Owner) -> ClassRef:
  ClassRef{owner}

def map_referent(edge: Maps()) -> MapRef:
  MapRef{edge}

def class_id(reference: ClassRef) -> Owner:
  match reference:
    case ClassRef{id}: id

def map_id(reference: MapRef) -> Maps():
  match reference:
    case MapRef{id}: id
