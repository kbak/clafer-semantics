import Base
import ./Registry.bend as Registry
import ./Annotations.bend as Annotations
import ./Observation.bend as Observation
import ./Rules.bend as Rules
import ../mcs_family/Family.bend as Family
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Expected.bend as Expected
import ../mcs_labels/Naming.bend as Naming
import ../mcs_labels/Reserved.bend as Reserved
import ../mcs_descent/Metadata.bend as Source
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/referent/Image.bend as Image

# These equalities are all about the actual fixed source metadata.
def predefined_given(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,-v: V,-i: Registry.Id,
    given: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i)) ->
    Fn.At(V,Metadata.Annotation<Registry.Id>,Annotations.code(C,V,family,owners),v,Metadata.Predefined{i}):
  match family labels owners:
    case Family.Code{root,Fn.Code{rows}} Labels.Code{cr,mr,cn,mn} Fn.Code{owner}:
      Equal.sym(Metadata.Annotation<Registry.Id>,Registry.annotation(Family.origin(C,rows(owner(v)))),Metadata.Predefined{i},given)

def user_given(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,-v: V,
    given: Metadata.UserAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v)) ->
    Fn.At(V,Metadata.Annotation<Registry.Id>,Annotations.code(C,V,family,owners),v,Metadata.NoPredefined{}):
  match family labels owners:
    case Family.Code{root,Fn.Code{rows}} Labels.Code{cr,mr,cn,mn} Fn.Code{owner}:
      Equal.sym(Metadata.Annotation<Registry.Id>,Registry.annotation(Family.origin(C,rows(owner(v)))),Metadata.NoPredefined{},given)

def predefined_origin(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,+v: V,+c: C,+i: Registry.Id,
    owner: Fn.At(V,C,owners,v,c),head: Fn.At(C,V,Roles.heads(C,V,family,roles),c,v),
    observed: Fn.RealizationAt(C,Syntax.Origin,Annotations.origins(C,family),c),rule: Rules.Canonical(C,V,CR,MR,family,roles,labels),
    given: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i)) ->
    Metadata.CanonicalAt(V,Occurrence.MapId<C,family>,Registry.Id,Registry.registry(),Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i):
  match family labels:
    case Family.Code{root,Fn.Code{rows}} Labels.Code{cr,mr,Fn.Code{names},mn}:
      match observed:
        case (origin,equal):
          Observation.name_forward(C,V,CR,MR,family,roles,labels,c,v,Name.text(Registry.name(i)),head,
            rule(c,i,Observation.origin_at(C,V,family,owners,v,c,origin,Metadata.Predefined{i},owner,equal,predefined_given(C,V,CR,MR,family,labels,owners,v,i,given))))

def predefined_selected(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,+v: V,+c: C,+i: Registry.Id,
    owner: Fn.At(V,C,owners,v,c),head: Fn.At(C,V,Roles.heads(C,V,family,roles),c,v),
    origins: Fn.Realizes(C,Syntax.Origin,Annotations.origins(C,family)),rule: Rules.Canonical(C,V,CR,MR,family,roles,labels),
    given: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i)) ->
    Metadata.CanonicalAt(V,Occurrence.MapId<C,family>,Registry.Id,Registry.registry(),Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i):
  predefined_origin(C,V,CR,MR,family,roles,labels,owners,v,c,i,owner,head,origins(c),rule,given)

# [proof->req~clafer-gluing-formalcd~1]
def predefined(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,+v: V,+i: Registry.Id,
    observed: Annotations.At(C,V,Roles.heads(C,V,family,roles),owners,v),origins: Fn.Realizes(C,Syntax.Origin,Annotations.origins(C,family)),rule: Rules.Canonical(C,V,CR,MR,family,roles,labels),
    given: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i)) ->
    Metadata.CanonicalAt(V,Occurrence.MapId<C,family>,Registry.Id,Registry.registry(),Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i):
  match observed:
    case (c,(owner,head)): predefined_selected(C,V,CR,MR,family,roles,labels,owners,v,c,i,owner,head,origins,rule,given)

def reserved(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,-v: V,-c: C,+i: Registry.Id,
    head: Fn.At(C,V,Roles.heads(C,V,family,roles),c,v),
    same: Metadata.UnreservedAt(V,Occurrence.MapId<C,family>,Registry.Id,Registry.registry(),Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i)) ->
    Reserved.At(C,Expected.heads(C,V,CR,MR,family,roles,labels),c):
  match roles labels i:
    case Roles.Code{vertex} Labels.Code{cr,mr,Fn.Code{names},mn} Registry.Sing{}:
      Reserved.SingName{Observation.name_backward(C,V,CR,MR,family,roles,labels,c,v,"Sing",head,Equal.sym(String,"Sing",Name.text(names(v)),same))}
    case Roles.Code{vertex} Labels.Code{cr,mr,Fn.Code{names},mn} Registry.Primitive{domain}:
      Reserved.PrimitiveName{domain,Observation.name_backward(C,V,CR,MR,family,roles,labels,c,v,Name.text(Syntax.primitive_name(domain)),head,Equal.sym(String,Name.text(Syntax.primitive_name(domain)),Name.text(names(v)),same))}

def user_origin(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,+v: V,+c: C,+i: Registry.Id,
    owner: Fn.At(V,C,owners,v,c),head: Fn.At(C,V,Roles.heads(C,V,family,roles),c,v),
    observed: Fn.RealizationAt(C,Syntax.Origin,Annotations.origins(C,family),c),naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,
    given: Metadata.UserAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v),
    same: Metadata.UnreservedAt(V,Occurrence.MapId<C,family>,Registry.Id,Registry.registry(),Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i)) -> Empty:
  match family:
    case Family.Code{root,Fn.Code{rows}}:
      match observed:
        case (origin,equal):
          Reserved.reserved_names_exclude_users(C,V,CR,MR,family,roles,labels,naming,c,
            Observation.origin_at(C,V,family,owners,v,c,origin,Metadata.NoPredefined{},owner,equal,user_given(C,V,CR,MR,family,labels,owners,v,given)),reserved(C,V,CR,MR,family,roles,labels,owners,v,c,i,head,same))

def user_selected(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,+v: V,+c: C,+i: Registry.Id,
    owner: Fn.At(V,C,owners,v,c),head: Fn.At(C,V,Roles.heads(C,V,family,roles),c,v),
    origins: Fn.Realizes(C,Syntax.Origin,Annotations.origins(C,family)),naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,
    given: Metadata.UserAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v),
    same: Metadata.UnreservedAt(V,Occurrence.MapId<C,family>,Registry.Id,Registry.registry(),Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i)) -> Empty:
  user_origin(C,V,CR,MR,family,roles,labels,owners,v,c,i,owner,head,origins(c),naming,given,same)

# [proof->req~clafer-gluing-formalcd~1]
def user(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,+v: V,+i: Registry.Id,
    observed: Annotations.At(C,V,Roles.heads(C,V,family,roles),owners,v),origins: Fn.Realizes(C,Syntax.Origin,Annotations.origins(C,family)),naming: Naming.Naming<C,V,CR,MR,family,roles,labels>,
    given: Metadata.UserAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v),
    same: Metadata.UnreservedAt(V,Occurrence.MapId<C,family>,Registry.Id,Registry.registry(),Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i)) -> Empty:
  match observed:
    case (c,(owner,head)): user_selected(C,V,CR,MR,family,roles,labels,owners,v,c,i,owner,head,origins,naming,given,same)

def unique_values(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,+v: V,+w: V,+c: C,+d: C,+i: Registry.Id,
    owner_c: Fn.At(V,C,owners,v,c),head_c: Fn.At(C,V,Roles.heads(C,V,family,roles),c,v),owner_d: Fn.At(V,C,owners,w,d),head_d: Fn.At(C,V,Roles.heads(C,V,family,roles),d,w),
    first: Fn.RealizationAt(C,Syntax.Origin,Annotations.origins(C,family),c),second: Fn.RealizationAt(C,Syntax.Origin,Annotations.origins(C,family),d),rule: Rules.Unique(C,family),
    a: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i),
    b: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),w,i)) ->
    Image.Same(V,CR,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),v,w):
  match family:
    case Family.Code{root,Fn.Code{rows}}:
      match first:
        case (origin_c,eq_c):
          match second:
            case (origin_d,eq_d):
              Observation.referents(C,V,CR,MR,family,roles,labels,c,d,v,w,head_c,head_d,
                rule(c,d,i,
                  Observation.origin_at(C,V,family,owners,v,c,origin_c,Metadata.Predefined{i},owner_c,eq_c,predefined_given(C,V,CR,MR,family,labels,owners,v,i,a)),
                  Observation.origin_at(C,V,family,owners,w,d,origin_d,Metadata.Predefined{i},owner_d,eq_d,predefined_given(C,V,CR,MR,family,labels,owners,w,i,b))))

def unique_second(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,+v: V,+w: V,+c: C,+d: C,+i: Registry.Id,
    owner_c: Fn.At(V,C,owners,v,c),head_c: Fn.At(C,V,Roles.heads(C,V,family,roles),c,v),owner_d: Fn.At(V,C,owners,w,d),head_d: Fn.At(C,V,Roles.heads(C,V,family,roles),d,w),
    first_origins: Fn.Realizes(C,Syntax.Origin,Annotations.origins(C,family)),second_origins: Fn.Realizes(C,Syntax.Origin,Annotations.origins(C,family)),rule: Rules.Unique(C,family),
    a: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i),
    b: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),w,i)) ->
    Image.Same(V,CR,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),v,w):
  unique_values(C,V,CR,MR,family,roles,labels,owners,v,w,c,d,i,owner_c,head_c,owner_d,head_d,first_origins(c),second_origins(d),rule,a,b)

def unique_first(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,+v: V,+w: V,+c: C,+i: Registry.Id,
    owner_c: Fn.At(V,C,owners,v,c),head_c: Fn.At(C,V,Roles.heads(C,V,family,roles),c,v),second: Annotations.At(C,V,Roles.heads(C,V,family,roles),owners,w),
    first_origins: Fn.Realizes(C,Syntax.Origin,Annotations.origins(C,family)),second_origins: Fn.Realizes(C,Syntax.Origin,Annotations.origins(C,family)),rule: Rules.Unique(C,family),
    a: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i),
    b: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),w,i)) ->
    Image.Same(V,CR,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),v,w):
  match second:
    case (d,(owner_d,head_d)): unique_second(C,V,CR,MR,family,roles,labels,owners,v,w,c,d,i,owner_c,head_c,owner_d,head_d,first_origins,second_origins,rule,a,b)

# [proof->req~clafer-gluing-formalcd~1]
def unique(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,+owners: Fn.Code<V,C>,+v: V,+w: V,+i: Registry.Id,
    first: Annotations.At(C,V,Roles.heads(C,V,family,roles),owners,v),second: Annotations.At(C,V,Roles.heads(C,V,family,roles),owners,w),
    first_origins: Fn.Realizes(C,Syntax.Origin,Annotations.origins(C,family)),second_origins: Fn.Realizes(C,Syntax.Origin,Annotations.origins(C,family)),rule: Rules.Unique(C,family),
    a: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),v,i),
    b: Metadata.PredefinedAt(V,Occurrence.MapId<C,family>,Registry.Id,Source.code(C,V,CR,MR,Registry.Id,family,labels,Annotations.code(C,V,family,owners)),w,i)) ->
    Image.Same(V,CR,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),v,w):
  match first:
    case (c,(owner_c,head_c)): unique_first(C,V,CR,MR,family,roles,labels,owners,v,w,c,i,owner_c,head_c,second,first_origins,second_origins,rule,a,b)
