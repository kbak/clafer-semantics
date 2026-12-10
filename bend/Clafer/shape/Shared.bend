import Base
import ./Recipe.bend as Recipe
import ./Roles.bend as Roles
import ./Presence.bend as Presence
import ./Slots.bend as Slots
import ./Indexing.bend as Indexing
import ../../DPGraph/signature/Index.bend as Index

# Shared roles depend on both endpoints of inheritance, not on names or IDs.
def parent(+sub: Recipe.Code,+sup: Recipe.Code) -> Bool:
  Bool.and(Recipe.parent(sub),Recipe.parent(sup))

def reference(+sub: Recipe.Code,+sup: Recipe.Code) -> Bool:
  Bool.and(Roles.reference(Recipe.kind(sub)),Roles.reference(Recipe.kind(sup)))

# [impl->req~clafer-individual-shapes~1]
def Class(+sub: Recipe.Code,+sup: Recipe.Code) -> Data:
  Slots.Class(parent(sub,sup),reference(sub,sup))

def left(+a: Bool,+b: Bool,present: Slots.Enabled(Bool.and(a,b))) -> Slots.Enabled(a):
  match a b:
    case False{} False{}: present
    case False{} True{}: present
    case True{} False{}: Index.absurd(Unit,present)
    case True{} True{}: Unit{}

def right(+a: Bool,+b: Bool,present: Slots.Enabled(Bool.and(a,b))) -> Slots.Enabled(b):
  match a b:
    case False{} False{}: present
    case False{} True{}: Index.absurd(Unit,present)
    case True{} False{}: present
    case True{} True{}: Unit{}

def subclass(+sub: Recipe.Code,+sup: Recipe.Code,role: Class(sub,sup)) -> Recipe.Classes(sub):
  match role:
    case Slots.HeadClass{}: Slots.HeadClass{}
    case Slots.SourceClass{slot}: Slots.SourceClass{left(Recipe.parent(sub),Recipe.parent(sup),slot)}
    case Slots.TargetClass{slot}: Slots.TargetClass{left(Roles.reference(Recipe.kind(sub)),Roles.reference(Recipe.kind(sup)),slot)}

def superclass(+sub: Recipe.Code,+sup: Recipe.Code,role: Class(sub,sup)) -> Recipe.Classes(sup):
  match role:
    case Slots.HeadClass{}: Slots.HeadClass{}
    case Slots.SourceClass{slot}: Slots.SourceClass{right(Recipe.parent(sub),Recipe.parent(sup),slot)}
    case Slots.TargetClass{slot}: Slots.TargetClass{right(Roles.reference(Recipe.kind(sub)),Roles.reference(Recipe.kind(sup)),slot)}

# [proof->req~clafer-individual-shapes~1]
def head(-sub: Recipe.Code,-sup: Recipe.Code) -> Class(sub,sup):
  Slots.HeadClass{}

# Both inclusions retain exactly the shared original class-role identity.
# [proof->req~clafer-individual-shapes~1]
def sub_role(+sub: Recipe.Code,+sup: Recipe.Code,+role: Class(sub,sup)) ->
    {Roles.class_role(Slots.Enabled(Recipe.parent(sub)),Slots.Enabled(Roles.reference(Recipe.kind(sub))),subclass(sub,sup,role)) ==
     Roles.class_role(Slots.Enabled(parent(sub,sup)),Slots.Enabled(reference(sub,sup)),role) : Roles.ClassRole}:
  match role:
    case Slots.HeadClass{}: {==}
    case Slots.SourceClass{slot}: {==}
    case Slots.TargetClass{slot}: {==}

# [proof->req~clafer-individual-shapes~1]
def super_role(+sub: Recipe.Code,+sup: Recipe.Code,+role: Class(sub,sup)) ->
    {Roles.class_role(Slots.Enabled(Recipe.parent(sup)),Slots.Enabled(Roles.reference(Recipe.kind(sup))),superclass(sub,sup,role)) ==
     Roles.class_role(Slots.Enabled(parent(sub,sup)),Slots.Enabled(reference(sub,sup)),role) : Roles.ClassRole}:
  match role:
    case Slots.HeadClass{}: {==}
    case Slots.SourceClass{slot}: {==}
    case Slots.TargetClass{slot}: {==}

def count(+sub: Recipe.Code,+sup: Recipe.Code) -> Nat:
  Slots.classes(parent(sub,sup),reference(sub,sup))

def at(+sub: Recipe.Code,+sup: Recipe.Code,i: Index.At(count(sub,sup))) -> Class(sub,sup):
  Indexing.class_at(parent(sub,sup),reference(sub,sup),i)

def index(+sub: Recipe.Code,+sup: Recipe.Code,role: Class(sub,sup)) -> Index.At(count(sub,sup)):
  Indexing.class_index(parent(sub,sup),reference(sub,sup),role)

# [proof->req~clafer-finite-traversal~1]
def roundtrip(+sub: Recipe.Code,+sup: Recipe.Code,+role: Class(sub,sup)) -> {at(sub,sup,index(sub,sup,role)) == role : Class(sub,sup)}:
  Indexing.class_roundtrip(parent(sub,sup),reference(sub,sup),role)

# [proof->req~clafer-finite-traversal~1]
def position(+sub: Recipe.Code,+sup: Recipe.Code,+i: Index.At(count(sub,sup))) -> {index(sub,sup,at(sub,sup,i)) == i : Index.At(count(sub,sup))}:
  Indexing.class_position(parent(sub,sup),reference(sub,sup),i)

# [proof->req~clafer-individual-shapes~1]
def no_source(+sub: Recipe.Code,+sup: Recipe.Code,+role: Class(sub,sup),absent: {Recipe.parent(sub) == False{} : Bool}) ->
    {Roles.class_role(Slots.Enabled(parent(sub,sup)),Slots.Enabled(reference(sub,sup)),role) == Roles.SourceRole{} : Roles.ClassRole} -> Empty:
  equal => Presence.no_source_when(Recipe.kind(sub),Recipe.parent(sub),subclass(sub,sup,role),absent,
    Equal.trans(Roles.ClassRole,Roles.class_role(Slots.Enabled(Recipe.parent(sub)),Slots.Enabled(Roles.reference(Recipe.kind(sub))),subclass(sub,sup,role)),
      Roles.class_role(Slots.Enabled(parent(sub,sup)),Slots.Enabled(reference(sub,sup)),role),Roles.SourceRole{},sub_role(sub,sup,role),equal))

# [proof->req~clafer-individual-shapes~1]
def head_sub(+sub: Recipe.Code,+sup: Recipe.Code) -> {subclass(sub,sup,head(sub,sup)) == Recipe.head(sub) : Recipe.Classes(sub)}:
  {==}

# [proof->req~clafer-individual-shapes~1]
def head_super(+sub: Recipe.Code,+sup: Recipe.Code) -> {superclass(sub,sup,head(sub,sup)) == Recipe.head(sup) : Recipe.Classes(sup)}:
  {==}
