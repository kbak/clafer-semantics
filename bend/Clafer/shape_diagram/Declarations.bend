import Base
import ./Bindings.bend as Bindings
import ../shape/Recipe.bend as Recipe
import ../shape/Roles.bend as Roles
import ../shape/Slots.bend as Slots
import ../shape/Presence.bend as Presence
import ../shape/Realization.bend as Realization
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/FormulaEquality.bend as FormulaEquality
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Graph.bend as Graph

def is_set(kind: Syntax.DeclKind) -> Bool:
  match kind:
    case Syntax.Basic{}: False{}
    case Syntax.ReferenceSet{}: True{}
    case Syntax.ReferenceBag{}: False{}

def set_reference(+kind: Syntax.DeclKind, proof: Slots.Enabled(is_set(kind))) -> Slots.Enabled(Roles.reference(kind)):
  match kind:
    case Syntax.Basic{}: Index.absurd(Slots.Enabled(Roles.reference(Syntax.Basic{})),proof)
    case Syntax.ReferenceSet{}: proof
    case Syntax.ReferenceBag{}: Index.absurd(Slots.Enabled(Roles.reference(Syntax.ReferenceBag{})),proof)

def set_kind(+kind: Syntax.DeclKind, proof: Slots.Enabled(is_set(kind))) -> {kind == Syntax.ReferenceSet{} : Syntax.DeclKind}:
  match kind:
    case Syntax.Basic{}: Index.absurd({Syntax.Basic{} == Syntax.ReferenceSet{} : Syntax.DeclKind},proof)
    case Syntax.ReferenceSet{}: {==}
    case Syntax.ReferenceBag{}: Index.absurd({Syntax.ReferenceBag{} == Syntax.ReferenceSet{} : Syntax.DeclKind},proof)

# SoSyM §5.2/Figure 16/Table 4; Clafer.Shape.declarations.
# Each index supplies one original full formula. Certificates are membership
# evidence; formula identity is always complete Formula.Same below.
# [impl->req~clafer-individual-shapes~1]
type Declaration<-recipe: Recipe.Code> is Data:
  OrdinaryDefault{+edge: Recipe.Maps(recipe),+ordinary: {Realization.expected(recipe,edge) == Metadata.Ordinary{} : Metadata.Mode}}
  HeadMultiplicity{+parent: Slots.Enabled(Recipe.parent(recipe))}
  TargetMultiplicity{+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))}
  ParentMultiplicity{+parent: Slots.Enabled(Recipe.parent(recipe))}
  DereferenceMultiplicity{+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))}
  Inverse{+parent: Slots.Enabled(Recipe.parent(recipe))}
  Triangle{+parent: Slots.Enabled(Recipe.parent(recipe)),+reference: Slots.Enabled(Roles.reference(Recipe.kind(recipe)))}
  LiteralKey{+set: Slots.Enabled(is_set(Recipe.kind(recipe))),+parent: Slots.Enabled(Recipe.parent(recipe))}

def declaration(+recipe: Recipe.Code, d: Declaration<recipe>) -> Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>:
  match d:
    case OrdinaryDefault{edge,ordinary}: Formula.Formula{Builtin.SetValued{},Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,Recipe.Classes(recipe),Recipe.Maps(recipe),Builtins.code(),Recipe.graph(recipe),edge)}
    case HeadMultiplicity{parent}: Formula.Formula{Builtin.TargetMultiplicity{Recipe.multiplicity(recipe)},Arrow.binding(Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Slots.HeadMap{parent})}
    case TargetMultiplicity{parent,reference}: Formula.Formula{Builtin.TargetMultiplicity{Recipe.multiplicity(recipe)},Arrow.binding(Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Slots.TargetMap{parent,reference})}
    case ParentMultiplicity{parent}: Formula.Formula{Builtin.TargetMultiplicity{Defaults.one()},Arrow.binding(Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Slots.ParentMap{parent})}
    case DereferenceMultiplicity{reference}: Formula.Formula{Builtin.TargetMultiplicity{Defaults.one()},Arrow.binding(Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Slots.DereferenceMap{reference})}
    case Inverse{parent}: Formula.Formula{Builtin.Inverse{},Bindings.inverse(recipe,parent)}
    case Triangle{parent,reference}: Formula.Formula{Builtin.Commutation{},Bindings.triangle(recipe,parent,reference)}
    case LiteralKey{set,parent}: Formula.Formula{Builtin.KeyFamily{2n},Bindings.key(recipe,parent,set_reference(Recipe.kind(recipe),set))}

# [proof->req~clafer-individual-shapes~1]
def valid(+recipe: Recipe.Code,+d: Declaration<recipe>) -> Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),declaration(recipe,d)):
  match d:
    case OrdinaryDefault{edge,ordinary}: Arrow.set_valued_valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Recipe.Classes(recipe),Recipe.Maps(recipe),Builtins.code(),Recipe.graph(recipe),edge,Builtins.at(Builtin.SetValued{}),Roles.graph_valid(Recipe.kind(recipe),Recipe.parent(recipe)))
    case HeadMultiplicity{parent}: Arrow.valid(Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Slots.HeadMap{parent},Roles.graph_valid(Recipe.kind(recipe),Recipe.parent(recipe)))
    case TargetMultiplicity{parent,reference}: Arrow.valid(Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Slots.TargetMap{parent,reference},Roles.graph_valid(Recipe.kind(recipe),Recipe.parent(recipe)))
    case ParentMultiplicity{parent}: Arrow.valid(Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Slots.ParentMap{parent},Roles.graph_valid(Recipe.kind(recipe),Recipe.parent(recipe)))
    case DereferenceMultiplicity{reference}: Arrow.valid(Recipe.Classes(recipe),Recipe.Maps(recipe),Recipe.graph(recipe),Slots.DereferenceMap{reference},Roles.graph_valid(Recipe.kind(recipe),Recipe.parent(recipe)))
    case Inverse{parent}: Bindings.inverse_valid(recipe,parent)
    case Triangle{parent,reference}: Bindings.triangle_valid(recipe,parent,reference)
    case LiteralKey{set,parent}: Bindings.key_valid(recipe,parent,set_reference(Recipe.kind(recipe),set))

# Exact full formula membership; repeated witness certificates do not add links.
# [impl->req~clafer-individual-shapes~1]
type Entry<-recipe: Recipe.Code,-formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>> is Type:
  Member{+item: Declaration<recipe>,same: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),declaration(recipe,item),formula)}

def declarations(+recipe: Recipe.Code,p: Builtin.Symbol,b: Graph.Code<Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe)>) -> Type:
  Entry<recipe,Formula.Formula{p,b}>

# [proof->req~clafer-individual-shapes~1]
def indexed(+recipe: Recipe.Code,+d: Declaration<recipe>) -> Entry<recipe,declaration(recipe,d)>:
  Member{d,Formula.refl(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),declaration(recipe,d))}

def respects(+recipe: Recipe.Code,+p: Builtin.Symbol,+b: Graph.Code<Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe)>,+c: Graph.Code<Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe)>,
    same: Graph.Same(Arity.vertices(p),Arity.edges(p),Recipe.Classes(recipe),Recipe.Maps(recipe),b,c),mem: declarations(recipe,p,b)) -> declarations(recipe,p,c):
  match mem:
    case Member{d,original}:
      Member{d,FormulaEquality.trans(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),declaration(recipe,d),Formula.Formula{p,b},Formula.Formula{p,c},original,({==},same))}
