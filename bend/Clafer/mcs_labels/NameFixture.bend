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
    case Family.MapBox{Slots.ParentMap{present}}: Name.Name{"parent",{==}}
    case Family.MapBox{Slots.DereferenceMap{present}}: Name.Name{"dref",{==}}
    case Family.MapBox{Slots.TargetMap{parent,reference}}: Names.target(Source.name(owner))

def map_name(map: Source.Maps()) -> Name.Name:
  match map:
    case Occurrence.Ordinary{owner,slot}: ordinary(owner,slot)
    case Occurrence.Inclusion{owner,slot}: Name.inclusion()

# [impl->req~clafer-mcs-disciplines~1]
def code() -> Labels.Code<Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef>:
  Labels.Code{Fn.Code{Source.class_referent},Fn.Code{Source.map_referent},Fn.Code{Source.name},Fn.Code{map_name}}

def class_live() -> Fn.Realizes(Source.Owner,Name.Name,Labels.class_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code())):
  c => (Source.name(c),{==})

def map_live() -> Fn.Realizes(Source.Maps(),Name.Name,Labels.map_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code())):
  e => (map_name(e),{==})

def class_ref_live() -> Fn.Realizes(Source.Owner,Source.ClassRef,Labels.class_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code())):
  c => (Source.class_referent(c),{==})

def map_ref_live() -> Fn.Realizes(Source.Maps(),Source.MapRef,Labels.map_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code())):
  e => (Source.map_referent(e),{==})

def read_class(+owner: Source.Owner) -> Name.Name:
  Fn.observe(Source.Owner,Name.Name,Labels.class_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code()),owner,class_live())

def read_map(+edge: Source.Maps()) -> Name.Name:
  Fn.observe(Source.Maps(),Name.Name,Labels.map_names(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code()),edge,map_live())

def read_class_ref(+owner: Source.Owner) -> Source.ClassRef:
  Fn.observe(Source.Owner,Source.ClassRef,Labels.class_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code()),owner,class_ref_live())

def read_map_ref(+edge: Source.Maps()) -> Source.MapRef:
  Fn.observe(Source.Maps(),Source.MapRef,Labels.map_referents(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code()),edge,map_ref_live())

# [proof->req~clafer-mcs-disciplines~1]
def role_live() -> Fn.Realizes(Labels.Role(Source.Owner,Source.Maps()),Name.Name,Labels.labels(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code())):
  Labels.live(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code(),class_live(),map_live())

def read_role(+role: Labels.Role(Source.Owner,Source.Maps())) -> Name.Name:
  Fn.observe(Labels.Role(Source.Owner,Source.Maps()),Name.Name,Labels.labels(Source.Owner,Source.Maps(),Source.ClassRef,Source.MapRef,code()),role,role_live())

# [proof->req~clafer-mcs-disciplines~1]
def role_class(+owner: Source.Owner) -> Name.Same(read_role(Inl{owner}),read_class(owner)):
  {==}

# [proof->req~clafer-mcs-disciplines~1]
def role_map(+edge: Source.Maps()) -> Name.Same(read_role(Inr{edge}),read_map(edge)):
  {==}
