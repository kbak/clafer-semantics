import Base
import ./Family.bend as Family
import ./Reference.bend as Reference
import ./Roles.bend as Roles
import ../shape/Slots.bend as Slots
import ../shape/Roles.bend as Local
import ../../DPGraph/semantic/Function.bend as Fn

# Slot role tags ignore no data beyond the exact Unit/Empty presence slots.
def RoleAt(-C: Data,family: Family.Code<C>,-c: C,slot: Family.Classes(C,family,c),-role: Local.ClassRole) -> Data:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match slot:
        case Family.ClassBox{slot}: {Local.class_role(Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),Slots.Enabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot) == role : Local.ClassRole}

def SameVertices(-C: Data,-V: Data,-family: Family.Code<C>,roles: Roles.Code<C,V,family>,-c: C,-slot: Family.Classes(C,family,c),-d: C,-other: Family.Classes(C,family,d)) -> Data:
  match roles:
    case Roles.Code{vertex}: {vertex(c,slot) == vertex(d,other) : V}

def HeadInjective(-C: Data,-V: Data,-family: Family.Code<C>,roles: Roles.Code<C,V,family>) -> Type:
  match roles:
    case Roles.Code{vertex}: @+c: C -> @+d: C -> {vertex(c,Roles.head(C,family,c)) == vertex(d,Roles.head(C,family,d)) : V} -> {c == d : C}

# Table 6: equalities concern role-graph vertices before referents or names.
# All source/target slots quantify the existing exact role, not new choices.
# [impl->req~clafer-mcs-disciplines~1]
type Cojoining<-C: Data,-V: Data,-family: Family.Code<C>,-roles: Roles.Code<C,V,family>> is Type:
  Cojoining{
    head_injective: HeadInjective(C,V,family,roles),
    head_surjective: @+v: V -> &c: C -> Fn.At(C,V,Roles.heads(C,V,family,roles),c,v),
    parent: @+c: C -> @+p: C -> Family.ParentAt(C,family,c,Some{p}) -> @+slot: Family.Classes(C,family,c) -> RoleAt(C,family,c,slot,Local.SourceRole{}) -> SameVertices(C,V,family,roles,c,slot,p,Roles.head(C,family,p)),
    target: @+c: C -> @+t: C -> Family.TargetAt(C,family,c,Some{t}) -> @+slot: Family.Classes(C,family,c) -> RoleAt(C,family,c,slot,Local.TargetRole{}) -> SameVertices(C,V,family,roles,c,slot,t,Roles.head(C,family,t))}
