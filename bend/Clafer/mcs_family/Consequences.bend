import Base
import ./Family.bend as Family
import ./Reference.bend as Reference
import ./WellFormed.bend as WellFormed
import ./Roles.bend as Roles
import ./Cojoining.bend as Cojoining
import ./Canonical.bend as Canonical
import ./Guards.bend as Guards
import ../syntax/Data.bend as Syntax
import ../shape/Slots.bend as Slots
import ../shape/Roles.bend as Local
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic

# [proof->req~clafer-mcs-disciplines~1]
def root_shape(-C: Data,-family: Family.Code<C>,valid: WellFormed.WellFormed<C,family>) -> WellFormed.RootShape<C,family>:
  match valid:
    case WellFormed.WellFormed{origin,root,primitive,unique,parentless,nested,kind,parent,parent_rank,super_rank,bounds}: root

def primitive_shape(-C: Data,-family: Family.Code<C>,valid: WellFormed.WellFormed<C,family>,+c: C,+d: Syntax.PrimitiveDomain,
    selected: Family.OriginAt(C,family,c,Syntax.Primitive{d})) -> WellFormed.PrimitiveShape<C,family,c>:
  match valid:
    case WellFormed.WellFormed{origin,root,primitive,unique,parentless,nested,kind,parent,parent_rank,super_rank,bounds}: primitive(c,d,selected)

def no_maps(-C: Data,+family: Family.Code<C>,+c: C,+parent: Family.ParentAt(C,family,c,None{}),+reference: Family.ReferenceAt(C,family,c,Reference.Basic{}),map: Family.Maps(C,family,c)) -> Empty:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match map:
        case Family.MapBox{Slots.HeadMap{enabled}}:
          Guards.disabled(Reference.present(C,Family.parent(C,lookup(c))),Equal.cong(Maybe<&2,C>,Bool,Reference.present(C),Family.parent(C,lookup(c)),None{},parent),enabled)
        case Family.MapBox{Slots.ParentMap{enabled}}:
          Guards.disabled(Reference.present(C,Family.parent(C,lookup(c))),Equal.cong(Maybe<&2,C>,Bool,Reference.present(C),Family.parent(C,lookup(c)),None{},parent),enabled)
        case Family.MapBox{Slots.DereferenceMap{enabled}}:
          Guards.disabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c)))),Equal.cong(Reference.Reference<C>,Bool,r => Local.reference(Reference.kind(C,r)),Family.reference(C,lookup(c)),Reference.Basic{},reference),enabled)
        case Family.MapBox{Slots.TargetMap{parent,enabled}}:
          Guards.disabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c)))),Equal.cong(Reference.Reference<C>,Bool,r => Local.reference(Reference.kind(C,r)),Family.reference(C,lookup(c)),Reference.Basic{},reference),enabled)

def root_no_maps_from(-C: Data,+family: Family.Code<C>,shape: WellFormed.RootShape<C,family>,map: Family.Maps(C,family,Family.root(C,family))) -> Empty:
  match shape:
    case WellFormed.RootShape{parent,reference,super,abstract}: no_maps(C,family,Family.root(C,family),parent,reference,map)

# [proof->req~clafer-mcs-disciplines~1]
def root_no_maps(-C: Data,+family: Family.Code<C>,valid: WellFormed.WellFormed<C,family>,map: Family.Maps(C,family,Family.root(C,family))) -> Empty:
  root_no_maps_from(C,family,root_shape(C,family,valid),map)

# The root's head exists even for a raw, non-well-formed family.
# [proof->req~clafer-mcs-disciplines~1]
def root_has_head(-C: Data,+family: Family.Code<C>) -> Family.Classes(C,family,Family.root(C,family)):
  Roles.head(C,family,Family.root(C,family))

def no_target(-C: Data,+family: Family.Code<C>,+c: C,reference: Family.ReferenceAt(C,family,c,Reference.Basic{}),+slot: Family.Classes(C,family,c),
    target: Cojoining.RoleAt(C,family,c,slot,Local.TargetRole{})) -> Empty:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      match slot:
        case Family.ClassBox{Slots.HeadClass{}}: Logic.false_true(Equal.cong(Local.ClassRole,Bool,Canonical.is_target,Local.HeadRole{},Local.TargetRole{},target))
        case Family.ClassBox{Slots.SourceClass{parent}}: Logic.false_true(Equal.cong(Local.ClassRole,Bool,Canonical.is_target,Local.SourceRole{},Local.TargetRole{},target))
        case Family.ClassBox{Slots.TargetClass{enabled}}:
          Guards.disabled(Local.reference(Reference.kind(C,Family.reference(C,lookup(c)))),Equal.cong(Reference.Reference<C>,Bool,r => Local.reference(Reference.kind(C,r)),Family.reference(C,lookup(c)),Reference.Basic{},reference),enabled)

def primitive_no_target_from(-C: Data,+family: Family.Code<C>,+c: C,shape: WellFormed.PrimitiveShape<C,family,c>,+slot: Family.Classes(C,family,c),
    target: Cojoining.RoleAt(C,family,c,slot,Local.TargetRole{})) -> Empty:
  match shape:
    case WellFormed.PrimitiveShape{parent,reference,super}: no_target(C,family,c,reference,slot,target)

# [proof->req~clafer-mcs-disciplines~1]
def primitive_no_target(-C: Data,+family: Family.Code<C>,valid: WellFormed.WellFormed<C,family>,+c: C,+d: Syntax.PrimitiveDomain,
    selected: Family.OriginAt(C,family,c,Syntax.Primitive{d}),+slot: Family.Classes(C,family,c),target: Cojoining.RoleAt(C,family,c,slot,Local.TargetRole{})) -> Empty:
  primitive_no_target_from(C,family,c,primitive_shape(C,family,valid,c,d,selected),slot,target)

def enabled(-flag: Bool,equal: {flag == True{} : Bool}) -> Slots.Enabled(flag):
  %Equal.sym(Bool,flag,True{},equal) : Slots.Enabled(_)
  Unit{}

def source_class(-C: Data,+family: Family.Code<C>,+c: C,+p: C,parent: Family.ParentAt(C,family,c,Some{p})) -> Family.Classes(C,family,c):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      Family.ClassBox{Slots.SourceClass{enabled(Reference.present(C,Family.parent(C,lookup(c))),Equal.cong(Maybe<&2,C>,Bool,Reference.present(C),Family.parent(C,lookup(c)),Some{p},parent))}}

def source_class_role(-C: Data,+family: Family.Code<C>,+c: C,+p: C,+parent: Family.ParentAt(C,family,c,Some{p})) ->
    Cojoining.RoleAt(C,family,c,source_class(C,family,c,p,parent),Local.SourceRole{}):
  match family:
    case Family.Code{root,Fn.Code{lookup}}: {==}

def primitive_cojoins_from(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,cojoining: Cojoining.Cojoining<C,V,family,roles>,+c: C,
    shape: WellFormed.PrimitiveShape<C,family,c>) ->
    &slot: Family.Classes(C,family,c) -> (Cojoining.RoleAt(C,family,c,slot,Local.SourceRole{}) & Cojoining.SameVertices(C,V,family,roles,c,slot,Family.root(C,family),Roles.head(C,family,Family.root(C,family)))):
  match cojoining shape:
    case Cojoining.Cojoining{injective,surjective,parent,target} WellFormed.PrimitiveShape{hp,reference,super}:
      +hp: Family.ParentAt(C,family,c,Some{Family.root(C,family)}) = hp
      +slot: Family.Classes(C,family,c) = source_class(C,family,c,Family.root(C,family),hp)
      (slot,(source_class_role(C,family,c,Family.root(C,family),hp),parent(c,Family.root(C,family),hp,slot,source_class_role(C,family,c,Family.root(C,family),hp))))

# [proof->req~clafer-mcs-disciplines~1]
def primitive_cojoins_root(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,valid: WellFormed.WellFormed<C,family>,cojoining: Cojoining.Cojoining<C,V,family,roles>,
    +c: C,+d: Syntax.PrimitiveDomain,selected: Family.OriginAt(C,family,c,Syntax.Primitive{d})) ->
    &slot: Family.Classes(C,family,c) -> (Cojoining.RoleAt(C,family,c,slot,Local.SourceRole{}) & Cojoining.SameVertices(C,V,family,roles,c,slot,Family.root(C,family),Roles.head(C,family,Family.root(C,family)))):
  primitive_cojoins_from(C,V,family,roles,cojoining,c,primitive_shape(C,family,valid,c,d,selected))
