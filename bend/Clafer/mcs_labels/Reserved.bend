import Base
import ./Code.bend as Labels
import ./Expected.bend as Expected
import ./Naming.bend as Naming
import ./Facts.bend as Facts
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic

# The exact original reserved-name set; no additional naming policy.
# [impl->req~clafer-mcs-disciplines~1]
type Predefined<-name: Name.Name> is Data:
  SingName{+same: Name.Same(name,Name.Name{"Sing",{==}})}
  PrimitiveName{+domain: Syntax.PrimitiveDomain,+same: Name.Same(name,Syntax.primitive_name(domain))}

def At(-C: Data,names: Fn.Code<C,Name.Name>,-c: C) -> Data:
  match names:
    case Fn.Code{names}: Predefined<names(c)>

def is_user(origin: Syntax.Origin) -> Bool:
  match origin:
    case Syntax.SyntheticRoot{}: False{}
    case Syntax.Primitive{domain}: False{}
    case Syntax.User{}: True{}

def reject(-C: Data,+family: Family.Code<C>,-c: C,-origin: Syntax.Origin,
    user: Family.OriginAt(C,family,c,Syntax.User{}),other: Family.OriginAt(C,family,c,origin),not_user: {is_user(origin) == False{} : Bool}) -> Empty:
  match family:
    case Family.Code{root,Fn.Code{rows}}:
      Logic.false_true(Equal.trans(Bool,False{},is_user(origin),True{},Equal.sym(Bool,is_user(origin),False{},not_user),
        Equal.cong(Syntax.Origin,Bool,is_user,origin,Syntax.User{},Equal.trans(Syntax.Origin,origin,Family.origin(C,rows(c)),Syntax.User{},Equal.sym(Syntax.Origin,Family.origin(C,rows(c)),origin,other),user))))

# The single naming certificate has independent Sing and primitive components;
# no opaque callback or proof is copied to obtain the two exclusion laws.
# [proof->req~clafer-mcs-disciplines~1]
def users(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,+c: C,+user: Family.OriginAt(C,family,c,Syntax.User{})) ->
    ((Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,"Sing") -> Empty) &
     (@+domain: Syntax.PrimitiveDomain -> Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,Name.text(Syntax.primitive_name(domain))) -> Empty)):
  match naming:
    case Naming.Naming{head,ordinary,inclusion,sing,primitive}:
      (same => reject(C,family,c,Syntax.SyntheticRoot{},user,Facts.sing_backward_pair(C,V,CR,MR,family,roles,labels,c,sing(c),same),{==}),
       domain => same => reject(C,family,c,Syntax.Primitive{domain},user,Facts.primitive_backward_pair(C,V,CR,MR,family,roles,labels,c,domain,primitive(c,domain),same),{==}))

def exclude_names(-C: Data,+names: Fn.Code<C,Name.Name>,+c: C,
    exclude: ((Expected.TextAt(C,names,c,"Sing") -> Empty) & (@+domain: Syntax.PrimitiveDomain -> Expected.TextAt(C,names,c,Name.text(Syntax.primitive_name(domain))) -> Empty)),
    reserved: At(C,names,c)) -> Empty:
  match names:
    case Fn.Code{names}:
      match exclude:
        case (sing,primitive):
          match reserved:
            case SingName{same}: sing(same)
            case PrimitiveName{domain,same}: primitive(domain,same)

# [proof->req~clafer-mcs-disciplines~1]
def reserved_names_exclude_users(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,+c: C,+user: Family.OriginAt(C,family,c,Syntax.User{}),
    reserved: At(C,Expected.heads(C,V,CR,MR,family,roles,labels),c)) -> Empty:
  exclude_names(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,users(C,V,CR,MR,family,roles,labels,naming,c,user),reserved)
