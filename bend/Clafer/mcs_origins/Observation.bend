import Base
import ../../DPGraph/referent/Image.bend as Image
import ./Annotations.bend as Annotations
import ./Registry.bend as Registry
import ../mcs_family/Family.bend as Family
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Expected.bend as Expected
import ../mcs_descent/Metadata.bend as Source
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn

# Both observations refer to the same fixed owner and family descriptions.
# The actual origin makes elimination constructive without evaluating erased data.
def origin_proof(-C: Data,-V: Data,-get: C -> Syntax.Origin,-owner: V -> C,-v: V,-c: C,+origin: Syntax.Origin,+annotation: Metadata.Annotation<Registry.Id>,
    owner_eq: {c == owner(v) : C},+origin_eq: {origin == get(c) : Syntax.Origin},given: {annotation == Registry.annotation(get(owner(v))) : Metadata.Annotation<Registry.Id>}) ->
    {get(c) == Registry.origin(annotation) : Syntax.Origin}:
  Equal.trans(Syntax.Origin,get(c),origin,Registry.origin(annotation),
    Equal.sym(Syntax.Origin,origin,get(c),origin_eq),
    Registry.injective(origin,Registry.origin(annotation),
      Equal.trans(Metadata.Annotation<Registry.Id>,Registry.annotation(origin),annotation,Registry.annotation(Registry.origin(annotation)),
        Equal.trans(Metadata.Annotation<Registry.Id>,Registry.annotation(origin),Registry.annotation(get(owner(v))),annotation,
          Equal.trans(Metadata.Annotation<Registry.Id>,Registry.annotation(origin),Registry.annotation(get(c)),Registry.annotation(get(owner(v))),
            Equal.cong(Syntax.Origin,Metadata.Annotation<Registry.Id>,Registry.annotation,origin,get(c),origin_eq),
            Equal.cong(C,Metadata.Annotation<Registry.Id>,x => Registry.annotation(get(x)),c,owner(v),owner_eq)),
          Equal.sym(Metadata.Annotation<Registry.Id>,annotation,Registry.annotation(get(owner(v))),given)),
        Equal.sym(Metadata.Annotation<Registry.Id>,Registry.annotation(Registry.origin(annotation)),annotation,Registry.annotation_roundtrip(annotation)))))

def origin_at(-C: Data,-V: Data,+family: Family.Code<C>,+owners: Fn.Code<V,C>,-v: V,-c: C,+origin: Syntax.Origin,+annotation: Metadata.Annotation<Registry.Id>,
    owner_eq: Fn.At(V,C,owners,v,c),origin_eq: Fn.At(C,Syntax.Origin,Annotations.origins(C,family),c,origin),
    given: Fn.At(V,Metadata.Annotation<Registry.Id>,Annotations.code(C,V,family,owners),v,annotation)) ->
    Family.OriginAt(C,family,c,Registry.origin(annotation)):
  match family owners:
    case Family.Code{root,Fn.Code{row}} Fn.Code{owner}:
      origin_proof(C,V,x => Family.origin(C,row(x)),owner,v,c,origin,annotation,owner_eq,origin_eq,given)

# Text observations transport along the actual head equation, not name identity.
def name_forward(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    -c: C,-v: V,-text: String,head: Fn.At(C,V,Roles.heads(C,V,family,roles),c,v),
    same: Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,text)) ->
    Expected.TextAt(V,Labels.class_names(V,Occurrence.MapId<C,family>,CR,MR,labels),v,text):
  match roles labels:
    case Roles.Code{vertex} Labels.Code{cr,mr,Fn.Code{names},mn}:
      Equal.trans(String,Name.text(names(v)),Name.text(names(vertex(c,Roles.head(C,family,c)))),text,
        Equal.cong(V,String,x => Name.text(names(x)),v,vertex(c,Roles.head(C,family,c)),head),same)

def name_backward(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    -c: C,-v: V,-text: String,head: Fn.At(C,V,Roles.heads(C,V,family,roles),c,v),
    same: Expected.TextAt(V,Labels.class_names(V,Occurrence.MapId<C,family>,CR,MR,labels),v,text)) ->
    Expected.TextAt(C,Expected.heads(C,V,CR,MR,family,roles,labels),c,text):
  match roles labels:
    case Roles.Code{vertex} Labels.Code{cr,mr,Fn.Code{names},mn}:
      Equal.trans(String,Name.text(names(vertex(c,Roles.head(C,family,c)))),Name.text(names(v)),text,
        Equal.cong(V,String,x => Name.text(names(x)),vertex(c,Roles.head(C,family,c)),v,Equal.sym(V,v,vertex(c,Roles.head(C,family,c)),head)),same)

# Equal owners imply identical actual vertices, hence identical class referents.
def referents(-C: Data,-V: Data,-CR: Data,-MR: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,+labels: Labels.Code<V,Occurrence.MapId<C,family>,CR,MR>,
    -c: C,-d: C,-v: V,-w: V,first: Fn.At(C,V,Roles.heads(C,V,family,roles),c,v),second: Fn.At(C,V,Roles.heads(C,V,family,roles),d,w),same: {c == d : C}) ->
    Image.Same(V,CR,Labels.class_referents(V,Occurrence.MapId<C,family>,CR,MR,labels),v,w):
  match roles labels:
    case Roles.Code{vertex} Labels.Code{Fn.Code{refs},mr,cn,mn}:
      Equal.cong(V,CR,refs,v,w,Equal.trans(V,v,vertex(c,Roles.head(C,family,c)),w,first,
        Equal.trans(V,vertex(c,Roles.head(C,family,c)),vertex(d,Roles.head(C,family,d)),w,
          Equal.cong(C,V,x => vertex(x,Roles.head(C,family,x)),c,d,same),Equal.sym(V,w,vertex(d,Roles.head(C,family,d)),second))))
