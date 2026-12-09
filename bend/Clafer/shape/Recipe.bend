import Base
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ./Roles.bend as Roles
import ./Slots.bend as Slots
import ./Presence.bend as Presence
import ./Indexing.bend as Indexing
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/signature/Vocabulary.bend as Vocabulary
import ../../DPGraph/semantic/Graph.bend as Graph

# The local shape recipe retains name and effective multiplicity. Abstractness
# does not remove the head; only actual parent presence changes the topology.
# [impl->req~clafer-individual-shapes~1]
type Code is Data:
  Code{+kind: Syntax.DeclKind,+parent: Bool,+name: Name.Name,+multiplicity: Vocabulary.Range}

def kind(code: Code) -> Syntax.DeclKind:
  match code:
    case Code{k,p,n,m}: k

def parent(code: Code) -> Bool:
  match code:
    case Code{k,p,n,m}: p

def name(code: Code) -> Name.Name:
  match code:
    case Code{k,p,n,m}: n

def multiplicity(code: Code) -> Vocabulary.Range:
  match code:
    case Code{k,p,n,m}: m

def Classes(+code: Code) -> Data:
  Roles.Class(kind(code),parent(code))

def Maps(+code: Code) -> Data:
  Roles.Maps(kind(code),parent(code))

def graph(-code: Code) -> Graph.Shape<Classes(code),Maps(code)>:
  Roles.graph(kind(code),parent(code))

def has_parent(value: Maybe<&2,Context.DeclId>) -> Bool:
  match value:
    case None{}: False{}
    case Some{id}: True{}

# Local decoding neither traverses reference IDs nor follows super IDs.
# [impl->req~clafer-individual-shapes~1]
def decode(+located: Traversal.Located) -> Code:
  Code{Syntax.kind(Syntax.reference(Traversal.declaration(located))),has_parent(Traversal.parent(located)),
    Syntax.name(Traversal.declaration(located)),Syntax.effective_multiplicity(Syntax.multiplicity(Traversal.declaration(located)))}

# [proof->req~clafer-individual-shapes~1]
def head(-code: Code) -> Classes(code):
  Roles.head(kind(code),parent(code))

# [proof->req~clafer-individual-shapes~1]
def name_exact(+located: Traversal.Located) -> Name.Same(name(decode(located)),Syntax.name(Traversal.declaration(located))):
  {==}

# [proof->req~clafer-individual-shapes~1]
def bounds_exact(+located: Traversal.Located) ->
    {multiplicity(decode(located)) == Syntax.effective_multiplicity(Syntax.multiplicity(Traversal.declaration(located))) : Vocabulary.Range}:
  {==}

def parent_none(-value: Maybe<&2,Context.DeclId>,equal: {value == None{} : Maybe<&2,Context.DeclId>}) -> {has_parent(value) == False{} : Bool}:
  Equal.cong(Maybe<&2,Context.DeclId>,Bool,has_parent,value,None{},equal)

# [proof->req~clafer-individual-shapes~1]
def parentless_no_source(+located: Traversal.Located,+role: Classes(decode(located)),
    no_parent: {Traversal.parent(located) == None{} : Maybe<&2,Context.DeclId>},
    is_source: {Roles.class_role(Slots.Enabled(parent(decode(located))),Slots.Enabled(Roles.reference(kind(decode(located)))),role) == Roles.SourceRole{} : Roles.ClassRole}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},parent(decode(located)),True{},
    Equal.sym(Bool,parent(decode(located)),False{},parent_none(Traversal.parent(located),no_parent)),
    Equal.trans(Bool,parent(decode(located)),Roles.class_present(kind(decode(located)),parent(decode(located)),Roles.class_role(Slots.Enabled(parent(decode(located))),Slots.Enabled(Roles.reference(kind(decode(located)))),role)),True{},
      Equal.sym(Bool,Roles.class_present(kind(decode(located)),parent(decode(located)),Roles.class_role(Slots.Enabled(parent(decode(located))),Slots.Enabled(Roles.reference(kind(decode(located)))),role)),parent(decode(located)),
        Equal.cong(Roles.ClassRole,Bool,r => Roles.class_present(kind(decode(located)),parent(decode(located)),r),Roles.class_role(Slots.Enabled(parent(decode(located))),Slots.Enabled(Roles.reference(kind(decode(located)))),role),Roles.SourceRole{},is_source)),
      Presence.class_present(kind(decode(located)),parent(decode(located)),role))))

# Full finite inventories, not a count proxy for the role carriers.
def class_count(+recipe: Code) -> Nat:
  Slots.classes(parent(recipe),Roles.reference(kind(recipe)))

def map_count(+recipe: Code) -> Nat:
  Slots.maps(parent(recipe),Roles.reference(kind(recipe)))

def class_at(+recipe: Code,i: Index.At(class_count(recipe))) -> Classes(recipe):
  Indexing.class_at(parent(recipe),Roles.reference(kind(recipe)),i)

def map_at(+recipe: Code,i: Index.At(map_count(recipe))) -> Maps(recipe):
  Indexing.map_at(parent(recipe),Roles.reference(kind(recipe)),i)

def class_index(+recipe: Code,role: Classes(recipe)) -> Index.At(class_count(recipe)):
  Indexing.class_index(parent(recipe),Roles.reference(kind(recipe)),role)

def map_index(+recipe: Code,role: Maps(recipe)) -> Index.At(map_count(recipe)):
  Indexing.map_index(parent(recipe),Roles.reference(kind(recipe)),role)

# [proof->req~clafer-finite-traversal~1]
def class_roundtrip(+recipe: Code,+role: Classes(recipe)) -> {class_at(recipe,class_index(recipe,role)) == role : Classes(recipe)}:
  Indexing.class_roundtrip(parent(recipe),Roles.reference(kind(recipe)),role)

# [proof->req~clafer-finite-traversal~1]
def map_roundtrip(+recipe: Code,+role: Maps(recipe)) -> {map_at(recipe,map_index(recipe,role)) == role : Maps(recipe)}:
  Indexing.map_roundtrip(parent(recipe),Roles.reference(kind(recipe)),role)
