import Base
import ./Registry.bend as Registry
import ./HeadInverse.bend as Inverse
import ../mcs_family/Family.bend as Family
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Cojoining.bend as Cojoining
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn

# SoSyM §6.1 / Table 8. The annotation reads the owner's semantic origin;
# neither the class name nor its referent participates in classification.
def origins(-C: Data,family: Family.Code<C>) -> Fn.Code<C,Syntax.Origin>:
  Fn.compose(C,Family.Row<C>,Syntax.Origin,Family.rows(C,family),Fn.Code{Family.origin(C)})

# [impl->req~clafer-gluing-formalcd~1]
def code(-C: Data,-V: Data,+family: Family.Code<C>,owners: Fn.Code<V,C>) -> Fn.Code<V,Metadata.Annotation<Registry.Id>>:
  Fn.compose(V,C,Metadata.Annotation<Registry.Id>,owners,
    Fn.compose(C,Syntax.Origin,Metadata.Annotation<Registry.Id>,origins(C,family),Fn.Code{Registry.annotation}))

# This constructor derives the fixed owner description from cojoining itself.
# No externally chosen inverse or decision of equality is supplied.
# [impl->req~clafer-gluing-formalcd~1]
def canonical(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    selected: @+v: V -> Inverse.Choice(C,V,Roles.heads(C,V,family,roles),v)) -> Fn.Code<V,Metadata.Annotation<Registry.Id>>:
  code(C,V,family,Inverse.inverse(C,V,Roles.heads(C,V,family,roles),selected))

def selection(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    valid: Cojoining.Cojoining<C,V,family,roles>) -> @+v: V -> Inverse.Choice(C,V,Roles.heads(C,V,family,roles),v):
  match valid:
    case Cojoining.Cojoining{injective,selected,parent,target}: selected

# A live owner observation retains both equations about the same fixed inverse.
def At(-C: Data,-V: Data,+heads: Fn.Code<C,V>,+owners: Fn.Code<V,C>,-v: V) -> Type:
  &c: C -> (Fn.At(V,C,owners,v,c) & Fn.At(C,V,heads,c,v))

def selected_at(-C: Data,-V: Data,+heads: Fn.Code<C,V>,-v: V,given: Inverse.Choice(C,V,heads,v)) ->
    &c: C -> ({c == Inverse.select(C,V,heads,v,given) : C} & Fn.At(C,V,heads,c,v)):
  match given:
    case (c,same): (c,({==},same))

# [proof->req~clafer-gluing-formalcd~1]
def observe(-C: Data,-V: Data,+heads: Fn.Code<C,V>,selected: @+v: V -> Inverse.Choice(C,V,heads,v),+v: V) ->
    At(C,V,heads,Inverse.inverse(C,V,heads,selected),v):
  selected_at(C,V,heads,v,selected(v))

def head_from_left(-C: Data,-V: Data,+family: Family.Code<C>,+heads: Fn.Code<C,V>,
    -selected: @+v: V -> Inverse.Choice(C,V,heads,v),
    left: Fn.Same(C,C,Fn.compose(C,V,C,heads,Inverse.inverse(C,V,heads,selected)),Fn.identity(C))) ->
    Fn.Same(C,Metadata.Annotation<Registry.Id>,Fn.compose(C,V,Metadata.Annotation<Registry.Id>,heads,code(C,V,family,Inverse.inverse(C,V,heads,selected))),
      Fn.compose(C,Syntax.Origin,Metadata.Annotation<Registry.Id>,origins(C,family),Fn.Code{Registry.annotation})):
  match family heads:
    case Family.Code{root,Fn.Code{row}} Fn.Code{head}:
      c => Equal.cong(C,Metadata.Annotation<Registry.Id>,x => Registry.annotation(Family.origin(C,row(x))),
        Inverse.select(C,V,heads,head(c),selected(head(c))),c,left(c))

# [proof->req~clafer-gluing-formalcd~1]
def head(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    injective: Cojoining.HeadInjective(C,V,family,roles),selected: @+v: V -> Inverse.Choice(C,V,Roles.heads(C,V,family,roles),v),
    live: Fn.Realizes(C,V,Roles.heads(C,V,family,roles))) ->
    Fn.Same(C,Metadata.Annotation<Registry.Id>,Fn.compose(C,V,Metadata.Annotation<Registry.Id>,Roles.heads(C,V,family,roles),canonical(C,V,family,roles,selected)),
      Fn.compose(C,Syntax.Origin,Metadata.Annotation<Registry.Id>,origins(C,family),Fn.Code{Registry.annotation})):
  match roles:
    case Roles.Code{vertex}:
      head_from_left(C,V,family,Roles.heads(C,V,family,roles),selected,Inverse.left(C,V,Roles.heads(C,V,family,roles),injective,selected,live))

def independent_from_owners(-C: Data,-V: Data,+family: Family.Code<C>,+heads: Fn.Code<C,V>,
    -first: @+v: V -> Inverse.Choice(C,V,heads,v),-second: @+v: V -> Inverse.Choice(C,V,heads,v),
    same: Fn.Same(V,C,Inverse.inverse(C,V,heads,first),Inverse.inverse(C,V,heads,second))) ->
    Fn.Same(V,Metadata.Annotation<Registry.Id>,code(C,V,family,Inverse.inverse(C,V,heads,first)),code(C,V,family,Inverse.inverse(C,V,heads,second))):
  match family:
    case Family.Code{root,Fn.Code{row}}:
      v => Equal.cong(C,Metadata.Annotation<Registry.Id>,x => Registry.annotation(Family.origin(C,row(x))),
        Inverse.select(C,V,heads,v,first(v)),Inverse.select(C,V,heads,v,second(v)),same(v))

# [proof->req~clafer-gluing-formalcd~1]
def independent(-C: Data,-V: Data,+family: Family.Code<C>,+roles: Roles.Code<C,V,family>,
    injective: Cojoining.HeadInjective(C,V,family,roles),first: @+v: V -> Inverse.Choice(C,V,Roles.heads(C,V,family,roles),v),second: @+v: V -> Inverse.Choice(C,V,Roles.heads(C,V,family,roles),v)) ->
    Fn.Same(V,Metadata.Annotation<Registry.Id>,canonical(C,V,family,roles,first),canonical(C,V,family,roles,second)):
  match roles:
    case Roles.Code{vertex}:
      independent_from_owners(C,V,family,Roles.heads(C,V,family,roles),first,second,Inverse.independent(C,V,Roles.heads(C,V,family,roles),injective,first,second))

# Source execution observes exactly the fixed family rows.
# [proof->req~clafer-gluing-formalcd~1]
def origins_live(-C: Data,+family: Family.Code<C>,live: Family.Live(C,family)) -> Fn.Realizes(C,Syntax.Origin,origins(C,family)):
  Fn.realize_compose(C,Family.Row<C>,Syntax.Origin,Family.rows(C,family),Fn.Code{Family.origin(C)},live,row => (Family.origin(C,row),{==}))
