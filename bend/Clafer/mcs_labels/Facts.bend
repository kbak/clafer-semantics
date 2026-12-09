import Base
import ./Naming.bend as Naming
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

import ../../DPGraph/semantic/Fixture.bend as Logic

# [proof->req~clafer-mcs-disciplines~1]
def head_name(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,+c: C) -> Expected.SameAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),Expected.family_names(C,family),c):
  match naming:
    case Naming.Naming{head,ordinary,inclusion,sing,primitive}: head(c)

# [proof->req~clafer-mcs-disciplines~1]
def inclusion_name(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,+c: C,+slot: Occurrence.At(C,family,c)) -> Expected.InclusionAt(C,V,CR,MR,family,labels,c,slot):
  match naming:
    case Naming.Naming{head,ordinary,inclusion,sing,primitive}: inclusion(c,slot)

def sing_forward_pair(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+c: C,proofs: (Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}) -> Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,"Sing")) & (Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,"Sing") -> Family.OriginAt(C,family,c,Syntax.SyntheticRoot{})),given: Family.OriginAt(C,family,c,Syntax.SyntheticRoot{})) -> Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,"Sing"):
  match proofs:
    case (forward,backward): forward(given)

def sing_backward_pair(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+c: C,proofs: (Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}) -> Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,"Sing")) & (Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,"Sing") -> Family.OriginAt(C,family,c,Syntax.SyntheticRoot{})),given: Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,"Sing")) -> Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}):
  match proofs:
    case (forward,backward): backward(given)

# [proof->req~clafer-mcs-disciplines~1]
def sing_forward(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,+c: C,given: Family.OriginAt(C,family,c,Syntax.SyntheticRoot{})) -> Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,"Sing"):
  match naming:
    case Naming.Naming{head,ordinary,inclusion,sing,primitive}: sing_forward_pair(C,V,CR,MR,family,roles,labels,c,sing(c),given)

# [proof->req~clafer-mcs-disciplines~1]
def sing_backward(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,+c: C,given: Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,"Sing")) -> Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}):
  match naming:
    case Naming.Naming{head,ordinary,inclusion,sing,primitive}: sing_backward_pair(C,V,CR,MR,family,roles,labels,c,sing(c),given)

def primitive_forward_pair(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+c: C,+domain: Syntax.PrimitiveDomain,proofs: (Family.OriginAt(C,family,c,Syntax.Primitive{domain}) -> Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Syntax.primitive_name(domain)))) & (Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Syntax.primitive_name(domain))) -> Family.OriginAt(C,family,c,Syntax.Primitive{domain})),given: Family.OriginAt(C,family,c,Syntax.Primitive{domain})) -> Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Syntax.primitive_name(domain))):
  match proofs:
    case (forward,backward): forward(given)

def primitive_backward_pair(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+c: C,+domain: Syntax.PrimitiveDomain,proofs: (Family.OriginAt(C,family,c,Syntax.Primitive{domain}) -> Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Syntax.primitive_name(domain)))) & (Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Syntax.primitive_name(domain))) -> Family.OriginAt(C,family,c,Syntax.Primitive{domain})),given: Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Syntax.primitive_name(domain)))) -> Family.OriginAt(C,family,c,Syntax.Primitive{domain}):
  match proofs:
    case (forward,backward): backward(given)

# [proof->req~clafer-mcs-disciplines~1]
def primitive_forward(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,+c: C,+domain: Syntax.PrimitiveDomain,given: Family.OriginAt(C,family,c,Syntax.Primitive{domain})) -> Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Syntax.primitive_name(domain))):
  match naming:
    case Naming.Naming{head,ordinary,inclusion,sing,primitive}: primitive_forward_pair(C,V,CR,MR,family,roles,labels,c,domain,primitive(c,domain),given)

# [proof->req~clafer-mcs-disciplines~1]
def primitive_backward(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,+c: C,+domain: Syntax.PrimitiveDomain,given: Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Syntax.primitive_name(domain)))) -> Family.OriginAt(C,family,c,Syntax.Primitive{domain}):
  match naming:
    case Naming.Naming{head,ordinary,inclusion,sing,primitive}: primitive_backward_pair(C,V,CR,MR,family,roles,labels,c,domain,primitive(c,domain),given)

def TargetViaHead(-C: Data,-family: Family.Code<C>,maps: Fn.Code<Occurrence.MapId<C,family>,Name.Name>,-c: C,-target: Family.Maps(C,family,c),-head: Family.Maps(C,family,c)) -> Data:
  match maps:
    case Fn.Code{names}: {Name.text(names(Occurrence.Ordinary{c,target})) == String.append(Name.text(names(Occurrence.Ordinary{c,head})),"*") : String}

def via_head_names(-C: Data,-family: Family.Code<C>,heads: Fn.Code<C,Name.Name>,maps: Fn.Code<Occurrence.MapId<C,family>,Name.Name>,-c: C,-target: Family.Maps(C,family,c),-head: Family.Maps(C,family,c),
    target_eq: Expected.OrdinaryNames(C,family,heads,maps,c,target,Local.TargetArrow{}),head_eq: Expected.OrdinaryNames(C,family,heads,maps,c,head,Local.HeadArrow{})) -> TargetViaHead(C,family,maps,c,target,head):
  match heads maps:
    case Fn.Code{heads} Fn.Code{maps}:
      Equal.trans(String,Name.text(maps(Occurrence.Ordinary{c,target})),String.append(Name.text(heads(c)),"*"),String.append(Name.text(maps(Occurrence.Ordinary{c,head})),"*"),target_eq,
        Equal.cong(String,String,s => String.append(s,"*"),Name.text(heads(c)),Name.text(maps(Occurrence.Ordinary{c,head})),Equal.sym(String,Name.text(maps(Occurrence.Ordinary{c,head})),Name.text(heads(c)),head_eq)))

def via_head_ordinary(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+c: C,+target: Family.Maps(C,family,c),+head: Family.Maps(C,family,c),
    target_role: Expected.RoleAt(C,family,c,target,Local.TargetArrow{}),head_role: Expected.RoleAt(C,family,c,head,Local.HeadArrow{}),proof: Naming.Ordinary<C,V,CR,MR,family,roles,labels,c>) ->
    TargetViaHead(C,family,Labels.map_names(V,Occurrence.MapId<C,family>,CR,MR,labels),c,target,head):
  match proof:
    case Naming.Ordinary{head_name,parent,deref,target_name}:
      via_head_names(C,family,Expected.heads(C,V,CR,MR,family,roles,labels),Labels.map_names(V,Occurrence.MapId<C,family>,CR,MR,labels),c,target,head,target_name(target,target_role),head_name(head,head_role))

# This is the actual original head-map name, not the owner name or a referent.
# [proof->req~clafer-mcs-disciplines~1]
def target_name_via_head(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,+c: C,+target: Family.Maps(C,family,c),+head: Family.Maps(C,family,c),
    target_role: Expected.RoleAt(C,family,c,target,Local.TargetArrow{}),head_role: Expected.RoleAt(C,family,c,head,Local.HeadArrow{})) ->
    TargetViaHead(C,family,Labels.map_names(V,Occurrence.MapId<C,family>,CR,MR,labels),c,target,head):
  match naming:
    case Naming.Naming{head_name,ordinary,inclusion,sing,primitive}:
      via_head_ordinary(C,V,CR,MR,family,roles,labels,c,target,head,target_role,head_role,ordinary(c))
