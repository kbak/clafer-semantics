import Base
import ./Code.bend as Labels
import ../mcs_family/Family.bend as Family
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../shape/Slots.bend as Slots
import ../shape/Roles.bend as Local
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn

# SoSyM Table 8. Only Unicode text is compared, never Name proof certificates.
def TextAt(-A: Data,code: Fn.Code<A,Name.Name>,-x: A,-text: String) -> Data:
  match code:
    case Fn.Code{names}: {Name.text(names(x)) == text : String}

def SameAt(-A: Data,first: Fn.Code<A,Name.Name>,second: Fn.Code<A,Name.Name>,-x: A) -> Data:
  match first second:
    case Fn.Code{a} Fn.Code{b}: Name.Same(a(x),b(x))

def heads(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>) -> Fn.Code<C,Name.Name>:
  Fn.compose(C,V,Name.Name,Roles.heads(C,V,family,roles),Labels.class_names(V,Occurrence.MapId<C,family>,CR,MR,labels))

def family_names(-C: Data,family: Family.Code<C>) -> Fn.Code<C,Name.Name>:
  Fn.compose(C,Family.Row<C>,Name.Name,Family.rows(C,family),Fn.Code{Family.name(C)})

def role(-C: Data,+family: Family.Code<C>,-c: C,map: Family.Maps(C,family,c)) -> Local.MapRole:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match map:
        case Family.MapBox{slot}: Local.map_role(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot)

def RoleAt(-C: Data,+family: Family.Code<C>,-c: C,-map: Family.Maps(C,family,c),-tag: Local.MapRole) -> Data:
  {role(C,family,c,map) == tag : Local.MapRole}

# Expected names use the actual head-class name, not a separately chosen name.
# [impl->req~clafer-mcs-disciplines~1]
def value(tag: Local.MapRole,name: String) -> String:
  match tag:
    case Local.HeadArrow{}: name
    case Local.ParentArrow{}: "parent"
    case Local.DereferenceArrow{}: "dref"
    case Local.TargetArrow{}: String.append(name,"*")

def OrdinaryNames(-C: Data,-family: Family.Code<C>,heads: Fn.Code<C,Name.Name>,maps: Fn.Code<Occurrence.MapId<C,family>,Name.Name>,-c: C,-map: Family.Maps(C,family,c),-tag: Local.MapRole) -> Data:
  match heads maps:
    case Fn.Code{names} Fn.Code{maps}: {Name.text(maps(Occurrence.Ordinary{c,map})) == value(tag,Name.text(names(c))) : String}

def OrdinaryAt(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,-c: C,-map: Family.Maps(C,family,c),-tag: Local.MapRole) -> Data:
  OrdinaryNames(C,family,heads(C,V,CR,MR,family,roles,labels),Labels.map_names(V,Occurrence.MapId<C,family>,CR,MR,labels),c,map,tag)

def InclusionAt(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,-c: C,-slot: Occurrence.At(C,family,c)) -> Data:
  TextAt(Occurrence.MapId<C,family>,Labels.map_names(V,Occurrence.MapId<C,family>,CR,MR,labels),Occurrence.Inclusion{c,slot},"isA")
