import Base
import ./Registry.bend as Registry
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/WellFormed.bend as WF
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Naming.bend as Naming
import ../mcs_labels/Facts.bend as Facts
import ../mcs_labels/Expected.bend as Expected
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name

# These are consequences of the original MCS naming clauses, not assumed
# FormalCD source naming. The inclusion clause remains a separate resource.
def Canonical(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>) -> Type:
  @+c: C -> @+i: Registry.Id -> Family.OriginAt(C,family,c,Registry.origin(Metadata.Predefined{i})) ->
    Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Registry.name(i)))

def Inclusion(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>) -> Type:
  @+c: C -> @+slot: Occurrence.At(C,family,c) -> Expected.InclusionAt(C,V,CR,MR,family,labels,c,slot)

def choose(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+c: C,+i: Registry.Id,
    sing: @+c: C -> ((Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}) -> Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,"Sing")) & (Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,"Sing") -> Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}))),
    primitive: @+c: C -> @+domain: Syntax.PrimitiveDomain -> ((Family.OriginAt(C,family,c,Syntax.Primitive{domain}) -> Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Syntax.primitive_name(domain)))) & (Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Syntax.primitive_name(domain))) -> Family.OriginAt(C,family,c,Syntax.Primitive{domain}))),
    given: Family.OriginAt(C,family,c,Registry.origin(Metadata.Predefined{i}))) ->
    Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Registry.name(i))):
  match i:
    case Registry.Sing{}: Facts.sing_forward_pair(C,V,CR,MR,family,roles,labels,c,sing(c),given)
    case Registry.Primitive{domain}: Facts.primitive_forward_pair(C,V,CR,MR,family,roles,labels,c,domain,primitive(c,domain),given)

# [proof->req~clafer-gluing-formalcd~1]
def names(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    naming: Naming.Naming<C,V,CR,MR,family,roles,labels>) -> (Canonical(C,V,CR,MR,family,roles,labels) & Inclusion(C,V,CR,MR,family,labels)):
  match naming:
    case Naming.Naming{head,ordinary,inclusion,sing,primitive}:
      (c => i => given => choose(C,V,CR,MR,family,roles,labels,c,i,sing,primitive,given),inclusion)

def Unique(-C: Data,+family: Family.Code<C>) -> Type:
  @+c: C -> @+d: C -> @+i: Registry.Id ->
    Family.OriginAt(C,family,c,Registry.origin(Metadata.Predefined{i})) ->
    Family.OriginAt(C,family,d,Registry.origin(Metadata.Predefined{i})) -> {c == d : C}

def root_of(-C: Data,-family: Family.Code<C>,-c: C,
    rule: (Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}) -> {c == Family.root(C,family) : C}) & ({c == Family.root(C,family) : C} -> Family.OriginAt(C,family,c,Syntax.SyntheticRoot{})),
    given: Family.OriginAt(C,family,c,Syntax.SyntheticRoot{})) -> {c == Family.root(C,family) : C}:
  match rule:
    case (forward,backward): forward(given)

def unique_at(-C: Data,+family: Family.Code<C>,+c: C,+d: C,+i: Registry.Id,
    first: @+c: C -> ((Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}) -> {c == Family.root(C,family) : C}) & ({c == Family.root(C,family) : C} -> Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}))),
    second: @+c: C -> ((Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}) -> {c == Family.root(C,family) : C}) & ({c == Family.root(C,family) : C} -> Family.OriginAt(C,family,c,Syntax.SyntheticRoot{}))),
    primitive: @+c: C -> @+d: C -> @+dom: Syntax.PrimitiveDomain -> Family.OriginAt(C,family,c,Syntax.Primitive{dom}) -> Family.OriginAt(C,family,d,Syntax.Primitive{dom}) -> {c == d : C},
    a: Family.OriginAt(C,family,c,Registry.origin(Metadata.Predefined{i})),b: Family.OriginAt(C,family,d,Registry.origin(Metadata.Predefined{i}))) -> {c == d : C}:
  match i:
    case Registry.Sing{}:
      Equal.trans(C,c,Family.root(C,family),d,root_of(C,family,c,first(c),a),Equal.sym(C,d,Family.root(C,family),root_of(C,family,d,second(d),b)))
    case Registry.Primitive{domain}: primitive(c,d,domain,a,b)

# Two independent root callbacks concern the same original family; no result
# or additional uniqueness condition is supplied by this packet.
# [proof->req~clafer-gluing-formalcd~1]
def unique(-C: Data,+family: Family.Code<C>,first: WF.WellFormed<C,family>,second: WF.WellFormed<C,family>) -> Unique(C,family):
  match first second:
    case WF.WellFormed{root1,shape1,primitive1,unique1,parentless1,nested1,kind1,parent1,parent_rank1,super_rank1,bounds1} WF.WellFormed{root2,shape2,primitive2,unique2,parentless2,nested2,kind2,parent2,parent_rank2,super_rank2,bounds2}:
      c => d => i => a => b => unique_at(C,family,c,d,i,root1,root2,unique1,a,b)
