import Base
import ./Code.bend as Labels
import ./Expected.bend as Expected
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../shape/Roles.bend as Local
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn

# Table 8 has four finite ordinary-role cases. Each guarded field refers to
# the same fixed family/assignment/label descriptions. This product permits
# the head and target equations to be consumed together without callback copying.
# [impl->req~clafer-mcs-disciplines~1]
type Ordinary<-C: Data,-V: Data,-CR: Data,-MR: Data,-family: Family.Code<C>,-roles: Roles.Code<C,V,family>,-labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,-c: C> is Type:
  Ordinary{
    head: @+map: Family.Maps(C,family,c) -> Expected.RoleAt(C,family,c,map,Local.HeadArrow{}) -> Expected.OrdinaryAt(C,V,CR,MR,family,roles,labels,c,map,Local.HeadArrow{}),
    parent: @+map: Family.Maps(C,family,c) -> Expected.RoleAt(C,family,c,map,Local.ParentArrow{}) -> Expected.OrdinaryAt(C,V,CR,MR,family,roles,labels,c,map,Local.ParentArrow{}),
    dereference: @+map: Family.Maps(C,family,c) -> Expected.RoleAt(C,family,c,map,Local.DereferenceArrow{}) -> Expected.OrdinaryAt(C,V,CR,MR,family,roles,labels,c,map,Local.DereferenceArrow{}),
    target: @+map: Family.Maps(C,family,c) -> Expected.RoleAt(C,family,c,map,Local.TargetArrow{}) -> Expected.OrdinaryAt(C,V,CR,MR,family,roles,labels,c,map,Local.TargetArrow{})}

# Complete naming discipline, with both directions of every reserved name.
# Referents are deliberately absent from the conditions and remain untouched.
# [impl->req~clafer-mcs-disciplines~1]
type Naming<-C: Data,-V: Data,-CR: Data,-MR: Data,-family: Family.Code<C>,-roles: Roles.Code<C,V,family>,-labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>> is Type:
  Naming{
    head_name: @+c: C -> Expected.SameAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),Expected.family_names(C,family),c),
    ordinary_name: @+c: C -> Ordinary<C,V,CR,MR,family,roles,labels,c>,
    inclusion_name: @+c: C -> @+slot: Occurrence.At(C,family,c) -> Expected.InclusionAt(C,V,CR,MR,family,labels,c,slot),
    sing_iff: @+c: C -> ((Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}) -> Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,"Sing")) & (Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,"Sing") -> Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}))),
    primitive_iff: @+c: C -> @+domain: Syntax.PrimitiveDomain -> ((Family.OriginAt(C,family,c,Syntax.Primitive{domain}) -> Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Syntax.primitive_name(domain)))) & (Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Syntax.primitive_name(domain))) -> Family.OriginAt(C,family,c,Syntax.Primitive{domain})))}

# [proof->req~clafer-mcs-disciplines~1]
def ordinary(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+c: C,+map: Family.Maps(C,family,c),proof: Ordinary<C,V,CR,MR,family,roles,labels,c>) -> Expected.OrdinaryAt(C,V,CR,MR,family,roles,labels,c,map,Expected.role(C,family,c,map)):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match map proof:
        case Family.MapBox{Slots.HeadMap{parent}} Ordinary{head,parent_name,dereference,target}: head(Family.MapBox{Slots.HeadMap{parent}},{==})
        case Family.MapBox{Slots.ParentMap{parent}} Ordinary{head,parent_name,dereference,target}: parent_name(Family.MapBox{Slots.ParentMap{parent}},{==})
        case Family.MapBox{Slots.DereferenceMap{reference}} Ordinary{head,parent_name,dereference,target}: dereference(Family.MapBox{Slots.DereferenceMap{reference}},{==})
        case Family.MapBox{Slots.TargetMap{parent,reference}} Ordinary{head,parent_name,dereference,target}: target(Family.MapBox{Slots.TargetMap{parent,reference}},{==})

# [proof->req~clafer-mcs-disciplines~1]
def ordinary_name(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,naming: Naming<C,V,CR,MR,family,roles,labels>,+c: C,+map: Family.Maps(C,family,c)) -> Expected.OrdinaryAt(C,V,CR,MR,family,roles,labels,c,map,Expected.role(C,family,c,map)):
  match naming:
    case Naming{head,ordinary_names,inclusion,sing,primitive}: ordinary(C,V,CR,MR,family,roles,labels,c,map,ordinary_names(c))
