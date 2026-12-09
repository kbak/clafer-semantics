import Base
import ./SourceFixture.bend as Source
import ./Code.bend as Labels
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../shape/Slots.bend as Slots
import ../shape_diagram/Names.bend as Names
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn

def ordinary(owner: Source.Owner,map: Family.Maps(Source.Owner,Source.family(),owner)) -> Name.Name:
  match map:
    case Family.MapBox{Slots.HeadMap{present}}: Source.name(owner)
    case Family.MapBox{Slots.ParentMap{present}}: Name.Name{"dref",{==}}
    case Family.MapBox{Slots.DereferenceMap{present}}: Name.Name{"dref",{==}}
    case Family.MapBox{Slots.TargetMap{parent,reference}}: Names.target(Source.name(owner))

def map_name(map: Source.Maps()) -> Name.Name:
  match map:
    case Occurrence.Ordinary{owner,slot}: ordinary(owner,slot)
    case Occurrence.Inclusion{owner,slot}: Name.inclusion()

# Only the name function changes; referents and all role data are retained.
def code() -> Labels.Code<Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef>:
  Labels.Code{Fn.Code{Source.class_referent},Fn.Code{Source.map_referent},Fn.Code{Source.name},Fn.Code{map_name}}

def map_live() -> Fn.Realizes(Source.Maps(),Name.Name,Labels.map_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code())):
  e => (map_name(e),{==})
