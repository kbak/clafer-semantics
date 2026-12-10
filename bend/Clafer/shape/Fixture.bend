import Base
import ./Recipe.bend as Recipe
import ./Slots.bend as Slots
import ./Roles.bend as Roles
import ./Shared.bend as Shared
import ./Presence.bend as Presence
import ../syntax/Data.bend as Syntax
import ../syntax/Context.bend as Context
import ../syntax/Traversal.bend as Traversal
import ../../DPGraph/signature/Vocabulary.bend as Bounds
import ../../FormalCD/structure/Name.bend as Name

# SoSyM section 6.2.2/Figure 22: all six local kind/parent combinations.
# [impl->req~clafer-individual-shapes~1]
def recipe(kind: Syntax.DeclKind,parent: Bool) -> Recipe.Code:
  Recipe.Code{kind,parent,Name.Name{"shape",{==}},Bounds.Range{2n,Bounds.Finite{5n}}}

def basic(parent: Bool) -> Recipe.Code:
  recipe(Syntax.Basic{},parent)

def set(parent: Bool) -> Recipe.Code:
  recipe(Syntax.ReferenceSet{},parent)

def bag(parent: Bool) -> Recipe.Code:
  recipe(Syntax.ReferenceBag{},parent)

def reference(kind: Syntax.DeclKind) -> Syntax.Reference:
  match kind:
    case Syntax.Basic{}: Syntax.BasicReference{}
    case Syntax.ReferenceSet{}: Syntax.SetReference{Context.DeclId{99n}}
    case Syntax.ReferenceBag{}: Syntax.BagReference{Context.DeclId{99n}}

def parent_option(parent: Bool) -> Maybe<&2,Context.DeclId>:
  match parent:
    case False{}: None{}
    case True{}: Some{Context.DeclId{12n}}

# Abstractness, a self-referential super ID and an unresolved reference ID are
# retained raw syntax. Local role decoding follows neither reference relation.
def located(kind: Syntax.DeclKind,parent: Bool) -> Traversal.Located:
  Traversal.Located{Syntax.Declaration{Context.DeclId{42n},Name.Name{"κλάση",{==}},Syntax.User{},reference(kind),Some{Context.DeclId{42n}},False{},True{},
    Syntax.Multiplicity{None{},Bounds.Range{2n,Bounds.Finite{5n}}},Syntax.GroupMultiplicity{None{},Syntax.Opt{}},[]},parent_option(parent),7n}

# [proof->req~clafer-individual-shapes~1]
def local_name(+kind: Syntax.DeclKind,+parent: Bool) -> Name.Same(Recipe.name(Recipe.decode(located(kind,parent))),Name.Name{"κλάση",{==}}):
  {==}

# [proof->req~clafer-individual-shapes~1]
def local_bounds(+kind: Syntax.DeclKind,+parent: Bool) -> {Recipe.multiplicity(Recipe.decode(located(kind,parent))) == Bounds.Range{2n,Bounds.Finite{5n}} : Bounds.Range}:
  {==}

# [proof->req~clafer-individual-shapes~1]
def abstract_head(+kind: Syntax.DeclKind,+parent: Bool) -> Recipe.Classes(Recipe.decode(located(kind,parent))):
  Recipe.head(Recipe.decode(located(kind,parent)))

# [proof->req~clafer-individual-shapes~1]
def root_only_head(+role: Recipe.Classes(basic(False{}))) -> {role == Slots.HeadClass{} : Recipe.Classes(basic(False{}))}:
  Presence.root_only_head(role)

# [proof->req~clafer-individual-shapes~1]
def root_no_maps(edge: Recipe.Maps(basic(False{}))) -> Empty:
  Presence.root_no_maps(edge)

# [proof->req~clafer-individual-shapes~1]
def reference_root_only_deref(+edge: Recipe.Maps(bag(False{}))) -> {Roles.map_role(Empty,Unit,edge) == Roles.DereferenceArrow{} : Roles.MapRole}:
  Presence.no_parent_maps(Syntax.ReferenceBag{},edge)

# [proof->req~clafer-individual-shapes~1]
def head_source() -> {Roles.source(Syntax.ReferenceBag{},True{},Slots.HeadMap{Unit{}}) == Slots.SourceClass{Unit{}} : Recipe.Classes(bag(True{}))}:
  {==}

# [proof->req~clafer-individual-shapes~1]
def head_target() -> {Roles.target(Syntax.ReferenceBag{},True{},Slots.HeadMap{Unit{}}) == Slots.HeadClass{} : Recipe.Classes(bag(True{}))}:
  {==}

# [proof->req~clafer-individual-shapes~1]
def shared_head() -> {Shared.subclass(set(True{}),set(False{}),Shared.head(set(True{}),set(False{}))) == Recipe.head(set(True{})) : Recipe.Classes(set(True{}))}:
  Shared.head_sub(set(True{}),set(False{}))

# [proof->req~clafer-individual-shapes~1]
def shared_no_source(+role: Shared.Class(set(True{}),set(False{})),same: {Roles.class_role(Empty,Unit,role) == Roles.SourceRole{} : Roles.ClassRole}) -> Empty:
  Presence.no_parent_source(Syntax.ReferenceSet{},role,same)
