import Base
import ./Names.bend as Names
import ../shape/Recipe.bend as Recipe
import ../shape/Roles.bend as Roles
import ../shape/Slots.bend as Slots
import ../shape/Realization.bend as Realization
import ../syntax/Data.bend as Syntax
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Figure 16/Table 4: local role names are not resolved referents.
# Empty registry means no primitive-domain assumption is introduced.
# [impl->req~clafer-individual-shapes~1]
def registry() -> Metadata.Registry<Empty>:
  Metadata.Registry{Fn.Code{i => Index.absurd(Name.Name,i)},Fn.Code{i => Index.absurd(Metadata.PredefinedKind,i)}}

def class_name(+recipe: Recipe.Code,role: Recipe.Classes(recipe)) -> Name.Name:
  match role:
    case Slots.HeadClass{}: Recipe.name(recipe)
    case Slots.SourceClass{parent}: Name.Name{"source",{==}}
    case Slots.TargetClass{reference}: Name.Name{"target",{==}}

def map_name(+recipe: Recipe.Code,role: Recipe.Maps(recipe)) -> Name.Name:
  match role:
    case Slots.HeadMap{parent}: Recipe.name(recipe)
    case Slots.ParentMap{parent}: Name.Name{"parent",{==}}
    case Slots.DereferenceMap{reference}: Name.Name{"dref",{==}}
    case Slots.TargetMap{parent,reference}: Names.target(Recipe.name(recipe))

# [impl->req~clafer-individual-shapes~1]
def code(+recipe: Recipe.Code) -> Metadata.Code<Recipe.Classes(recipe),Recipe.Maps(recipe),Empty>:
  Metadata.Code{Fn.Code{class_name(recipe)},Fn.Code{map_name(recipe)},Fn.Code{v => Metadata.NoPredefined{}},Fn.Code{Realization.expected(recipe)}}

def is_inclusion(mode: Metadata.Mode) -> Bool:
  match mode:
    case Metadata.Ordinary{}: False{}
    case Metadata.Bag{}: False{}
    case Metadata.Inclusion{}: True{}

def not_inclusion(+kind: Syntax.DeclKind,+role: Roles.MapRole) -> {is_inclusion(Roles.mode(kind,role)) == False{} : Bool}:
  match kind:
    case Syntax.Basic{}: {==}
    case Syntax.ReferenceSet{}: {==}
    case Syntax.ReferenceBag{}:
      match role:
        case Roles.HeadArrow{}: {==}
        case Roles.ParentArrow{}: {==}
        case Roles.DereferenceArrow{}: {==}
        case Roles.TargetArrow{}: {==}

# [proof->req~clafer-individual-shapes~1]
def no_inclusion(+recipe: Recipe.Code,+edge: Recipe.Maps(recipe),equal: Metadata.ModeAt(Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,code(recipe),edge,Metadata.Inclusion{})) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},is_inclusion(Realization.expected(recipe,edge)),True{},
    Equal.sym(Bool,is_inclusion(Realization.expected(recipe,edge)),False{},not_inclusion(Recipe.kind(recipe),Roles.map_role(Slots.Enabled(Recipe.parent(recipe)),Slots.Enabled(Roles.reference(Recipe.kind(recipe))),edge))),
    Equal.cong(Metadata.Mode,Bool,is_inclusion,Realization.expected(recipe,edge),Metadata.Inclusion{},equal)))

# [proof->req~formalcd-naming~1]
# [proof->req~clafer-individual-shapes~1]
def naming(+recipe: Recipe.Code) -> Metadata.Naming<Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,registry(),code(recipe)>:
  Metadata.Naming{
    v => i => proof => Index.absurd(Metadata.CanonicalAt(Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,registry(),code(recipe),v,i),i),
    v => user => i => proof => i,
    v => w => i => first => second => Index.absurd({v == w : Recipe.Classes(recipe)},i),
    e => proof => Index.absurd(Metadata.InclusionNameAt(Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,code(recipe),e),no_inclusion(recipe,e,proof))}

# Live metadata observations are generated from the same fixed functions.
def live(+recipe: Recipe.Code) -> Metadata.Live(Recipe.Classes(recipe),Recipe.Maps(recipe),Empty,code(recipe)):
  ((v => (class_name(recipe,v),{==}),e => (map_name(recipe,e),{==})),
    (v => (Metadata.NoPredefined{},{==}),e => (Realization.expected(recipe,e),{==})))

# [proof->req~clafer-individual-shapes~1]
def target_name(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))) ->
    {Name.text(map_name(recipe,Slots.TargetMap{parent,reference})) == String.append(Name.text(Recipe.name(recipe)),"*") : String}:
  Names.target_text(Recipe.name(recipe))
