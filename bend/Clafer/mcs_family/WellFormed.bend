import Base
import ./Family.bend as Family
import ./Reference.bend as Reference
import ./Rank.bend as Rank
import ../syntax/Data.bend as Syntax
import ../syntax/Kinds.bend as Kinds
import ../../DPGraph/semantic/Function.bend as Fn

# Exactly the four original root clauses, with no group/name restriction.
type RootShape<-C: Data,-family: Family.Code<C>> is Data:
  RootShape{+parent: Family.ParentAt(C,family,Family.root(C,family),None{}),
    +reference: Family.ReferenceAt(C,family,Family.root(C,family),Reference.Basic{}),
    +super: Family.SuperAt(C,family,Family.root(C,family),None{}),
    +abstract: Family.AbstractAt(C,family,Family.root(C,family),False{})}

type PrimitiveShape<-C: Data,-family: Family.Code<C>,-c: C> is Data:
  PrimitiveShape{+parent: Family.ParentAt(C,family,c,Some{Family.root(C,family)}),
    +reference: Family.ReferenceAt(C,family,c,Reference.Basic{}),+super: Family.SuperAt(C,family,c,None{})}

def CanExtend(-C: Data,family: Family.Code<C>,-c: C,-s: C) -> Type:
  match family:
    case Family.Code{root,Fn.Code{row}}:
      Kinds.CanExtend(Reference.kind(C,Family.reference(C,row(c))),Reference.kind(C,Family.reference(C,row(s))))

# SoSyM Table 7 and accepted inherited resolved-AST restrictions.
# This is precisely Family.WellFormed: reference cycles are not forbidden;
# primitive existence, name injectivity and group validity are not added.
# [impl->req~clafer-mcs-disciplines~1]
type WellFormed<-C: Data,-family: Family.Code<C>> is Type:
  WellFormed{
    root_origin: @+c: C -> ((Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}) -> {c == Family.root(C,family) : C}) &
      ({c == Family.root(C,family) : C} -> Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}))),
    root_shape: RootShape<C,family>,
    primitive_shape: @+c: C -> @+d: Syntax.PrimitiveDomain -> Family.OriginAt(C,family,c,Syntax.Primitive{d}) -> PrimitiveShape<C,family,c>,
    unique_primitive: @+c: C -> @+c2: C -> @+d: Syntax.PrimitiveDomain -> Family.OriginAt(C,family,c,Syntax.Primitive{d}) -> Family.OriginAt(C,family,c2,Syntax.Primitive{d}) -> {c == c2 : C},
    parentless_abstract: @+c: C -> Family.ParentAt(C,family,c,None{}) -> ({c == Family.root(C,family) : C} -> Empty) -> Family.AbstractAt(C,family,c,True{}),
    nested_abstract: @+c: C -> @+p: C -> Family.ParentAt(C,family,c,Some{p}) -> Family.AbstractAt(C,family,c,True{}) -> Family.AbstractAt(C,family,p,True{}),
    inheritance_kind: @+c: C -> @+s: C -> Family.SuperAt(C,family,c,Some{s}) -> CanExtend(C,family,c,s),
    inheritance_parent: @+c: C -> @+s: C -> Family.SuperAt(C,family,c,Some{s}) -> (Family.ParentAt(C,family,s,None{}) -> Empty) -> Family.ParentSame(C,family,c,s),
    parent_rank: Rank.Ranked<C,Family.parents(C,family)>,
    super_rank: Rank.Ranked<C,Family.supers(C,family)>,
    valid_bounds: @+c: C -> Family.BoundsAt(C,family,c)}

# [proof->req~clafer-mcs-disciplines~1]
def no_self_parent(-C: Data,+family: Family.Code<C>,valid: WellFormed<C,family>,+c: C,self: Family.ParentAt(C,family,c,Some{c})) -> Empty:
  match valid:
    case WellFormed{origin,root,primitive,unique,parentless,nested,kind,parent,parent_rank,super_rank,bounds}:
      Rank.no_self(C,Family.parents(C,family),parent_rank,c,Family.parent_observation(C,family,c,Some{c},self))

# [proof->req~clafer-mcs-disciplines~1]
def no_self_super(-C: Data,+family: Family.Code<C>,valid: WellFormed<C,family>,+c: C,self: Family.SuperAt(C,family,c,Some{c})) -> Empty:
  match valid:
    case WellFormed{origin,root,primitive,unique,parentless,nested,kind,parent,parent_rank,super_rank,bounds}:
      Rank.no_self(C,Family.supers(C,family),super_rank,c,Family.super_observation(C,family,c,Some{c},self))
