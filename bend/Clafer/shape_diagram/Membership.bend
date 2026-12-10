import Base
import ./Declarations.bend as Declarations
import ./Bindings.bend as Bindings
import ../shape/Recipe.bend as Recipe
import ../shape/Roles.bend as Roles
import ../shape/Slots.bend as Slots
import ../shape/Presence.bend as Presence
import ../syntax/Data.bend as Syntax
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic

def is_key(p: Builtin.Symbol) -> Bool:
  match p:
    case Builtin.Inverse{}: False{}
    case Builtin.Commutation{}: False{}
    case Builtin.KeyFamily{n}: True{}
    case Builtin.Cover{n}: False{}
    case Builtin.Disjoint{n}: False{}
    case Builtin.SetValued{}: False{}
    case Builtin.Total{}: False{}
    case Builtin.SingleValued{}: False{}
    case Builtin.Inclusion{}: False{}
    case Builtin.TargetMultiplicity{range}: False{}
    case Builtin.SourceMultiplicity{range}: False{}
def is_inverse(p: Builtin.Symbol) -> Bool:
  match p:
    case Builtin.Inverse{}: True{}
    case Builtin.Commutation{}: False{}
    case Builtin.KeyFamily{n}: False{}
    case Builtin.Cover{n}: False{}
    case Builtin.Disjoint{n}: False{}
    case Builtin.SetValued{}: False{}
    case Builtin.Total{}: False{}
    case Builtin.SingleValued{}: False{}
    case Builtin.Inclusion{}: False{}
    case Builtin.TargetMultiplicity{range}: False{}
    case Builtin.SourceMultiplicity{range}: False{}

def symbol_same(+recipe: Recipe.Code,+f: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,+g: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,same: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),f,g)) ->
    {Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),f) == Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),g) : Builtin.Symbol}:
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (symbols,bindings): symbols

def KeyWitness(+recipe: Recipe.Code,formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>) -> Type:
  &set: Slots.Enabled(Declarations.is_set(Recipe.kind(recipe))) -> &parent: Slots.Enabled(Recipe.parent(recipe)) -> Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.LiteralKey{set,parent}),formula)

def key_at(+recipe: Recipe.Code,+item: Declarations.Declaration<recipe>,+formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,
    same: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,item),formula),
    selected: {Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula) == Builtin.KeyFamily{2n} : Builtin.Symbol}) -> KeyWitness(recipe,formula):
  match item:
    case Declarations.OrdinaryDefault{edge,ordinary}: Logic.absurd(KeyWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_key,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.OrdinaryDefault{edge,ordinary})),Builtin.KeyFamily{2n},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.OrdinaryDefault{edge,ordinary})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.KeyFamily{2n},symbol_same(recipe,Declarations.declaration(recipe,Declarations.OrdinaryDefault{edge,ordinary}),formula,same),selected))))
    case Declarations.HeadMultiplicity{parent}: Logic.absurd(KeyWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_key,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.HeadMultiplicity{parent})),Builtin.KeyFamily{2n},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.HeadMultiplicity{parent})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.KeyFamily{2n},symbol_same(recipe,Declarations.declaration(recipe,Declarations.HeadMultiplicity{parent}),formula,same),selected))))
    case Declarations.TargetMultiplicity{parent,reference}: Logic.absurd(KeyWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_key,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.TargetMultiplicity{parent,reference})),Builtin.KeyFamily{2n},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.TargetMultiplicity{parent,reference})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.KeyFamily{2n},symbol_same(recipe,Declarations.declaration(recipe,Declarations.TargetMultiplicity{parent,reference}),formula,same),selected))))
    case Declarations.ParentMultiplicity{parent}: Logic.absurd(KeyWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_key,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.ParentMultiplicity{parent})),Builtin.KeyFamily{2n},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.ParentMultiplicity{parent})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.KeyFamily{2n},symbol_same(recipe,Declarations.declaration(recipe,Declarations.ParentMultiplicity{parent}),formula,same),selected))))
    case Declarations.DereferenceMultiplicity{reference}: Logic.absurd(KeyWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_key,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.DereferenceMultiplicity{reference})),Builtin.KeyFamily{2n},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.DereferenceMultiplicity{reference})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.KeyFamily{2n},symbol_same(recipe,Declarations.declaration(recipe,Declarations.DereferenceMultiplicity{reference}),formula,same),selected))))
    case Declarations.Inverse{parent}: Logic.absurd(KeyWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_key,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.Inverse{parent})),Builtin.KeyFamily{2n},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.Inverse{parent})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.KeyFamily{2n},symbol_same(recipe,Declarations.declaration(recipe,Declarations.Inverse{parent}),formula,same),selected))))
    case Declarations.Triangle{parent,reference}: Logic.absurd(KeyWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_key,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.Triangle{parent,reference})),Builtin.KeyFamily{2n},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.Triangle{parent,reference})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.KeyFamily{2n},symbol_same(recipe,Declarations.declaration(recipe,Declarations.Triangle{parent,reference}),formula,same),selected))))
    case Declarations.LiteralKey{set,parent}: (set,(parent,same))

# Full binding equality survives extraction; no symbol-only membership.
# [proof->req~clafer-individual-shapes~1]
def key_binding(+recipe: Recipe.Code,+formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,member: Declarations.Entry<recipe,formula>,
    selected: {Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula) == Builtin.KeyFamily{2n} : Builtin.Symbol}) -> KeyWitness(recipe,formula):
  match member:
    case Declarations.Member{item,same}: key_at(recipe,item,formula,same,selected)

def InverseWitness(+recipe: Recipe.Code,formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>) -> Type:
  &parent: Slots.Enabled(Recipe.parent(recipe)) -> Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.Inverse{parent}),formula)

def inverse_at(+recipe: Recipe.Code,+item: Declarations.Declaration<recipe>,+formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,
    same: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,item),formula),
    selected: {Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula) == Builtin.Inverse{} : Builtin.Symbol}) -> InverseWitness(recipe,formula):
  match item:
    case Declarations.OrdinaryDefault{edge,ordinary}: Logic.absurd(InverseWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_inverse,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.OrdinaryDefault{edge,ordinary})),Builtin.Inverse{},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.OrdinaryDefault{edge,ordinary})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.Inverse{},symbol_same(recipe,Declarations.declaration(recipe,Declarations.OrdinaryDefault{edge,ordinary}),formula,same),selected))))
    case Declarations.HeadMultiplicity{parent}: Logic.absurd(InverseWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_inverse,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.HeadMultiplicity{parent})),Builtin.Inverse{},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.HeadMultiplicity{parent})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.Inverse{},symbol_same(recipe,Declarations.declaration(recipe,Declarations.HeadMultiplicity{parent}),formula,same),selected))))
    case Declarations.TargetMultiplicity{parent,reference}: Logic.absurd(InverseWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_inverse,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.TargetMultiplicity{parent,reference})),Builtin.Inverse{},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.TargetMultiplicity{parent,reference})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.Inverse{},symbol_same(recipe,Declarations.declaration(recipe,Declarations.TargetMultiplicity{parent,reference}),formula,same),selected))))
    case Declarations.ParentMultiplicity{parent}: Logic.absurd(InverseWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_inverse,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.ParentMultiplicity{parent})),Builtin.Inverse{},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.ParentMultiplicity{parent})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.Inverse{},symbol_same(recipe,Declarations.declaration(recipe,Declarations.ParentMultiplicity{parent}),formula,same),selected))))
    case Declarations.DereferenceMultiplicity{reference}: Logic.absurd(InverseWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_inverse,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.DereferenceMultiplicity{reference})),Builtin.Inverse{},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.DereferenceMultiplicity{reference})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.Inverse{},symbol_same(recipe,Declarations.declaration(recipe,Declarations.DereferenceMultiplicity{reference}),formula,same),selected))))
    case Declarations.Inverse{parent}: (parent,same)
    case Declarations.Triangle{parent,reference}: Logic.absurd(InverseWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_inverse,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.Triangle{parent,reference})),Builtin.Inverse{},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.Triangle{parent,reference})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.Inverse{},symbol_same(recipe,Declarations.declaration(recipe,Declarations.Triangle{parent,reference}),formula,same),selected))))
    case Declarations.LiteralKey{set,parent}: Logic.absurd(InverseWitness(recipe,formula),Logic.false_true(Equal.cong(Builtin.Symbol,Bool,is_inverse,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.LiteralKey{set,parent})),Builtin.Inverse{},Equal.trans(Builtin.Symbol,Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),Declarations.declaration(recipe,Declarations.LiteralKey{set,parent})),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula),Builtin.Inverse{},symbol_same(recipe,Declarations.declaration(recipe,Declarations.LiteralKey{set,parent}),formula,same),selected))))

# Full binding equality survives extraction; no symbol-only membership.
# [proof->req~clafer-individual-shapes~1]
def inverse_binding(+recipe: Recipe.Code,+formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,member: Declarations.Entry<recipe,formula>,
    selected: {Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula) == Builtin.Inverse{} : Builtin.Symbol}) -> InverseWitness(recipe,formula):
  match member:
    case Declarations.Member{item,same}: inverse_at(recipe,item,formula,same,selected)

def key_result(+recipe: Recipe.Code,+formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,witness: KeyWitness(recipe,formula)) ->
    ({Recipe.kind(recipe) == Syntax.ReferenceSet{} : Syntax.DeclKind} & {Recipe.parent(recipe) == True{} : Bool}):
  match witness:
    case (set,(parent,same)): (Declarations.set_kind(Recipe.kind(recipe),set),Presence.enabled(Recipe.parent(recipe),parent))

# [proof->req~clafer-individual-shapes~1]
def key_conditions(+recipe: Recipe.Code,+formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,member: Declarations.Entry<recipe,formula>,
    selected: {Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula) == Builtin.KeyFamily{2n} : Builtin.Symbol}) ->
    ({Recipe.kind(recipe) == Syntax.ReferenceSet{} : Syntax.DeclKind} & {Recipe.parent(recipe) == True{} : Bool}):
  key_result(recipe,formula,key_binding(recipe,formula,member,selected))

def inverse_result(+recipe: Recipe.Code,+formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,witness: InverseWitness(recipe,formula)) -> {Recipe.parent(recipe) == True{} : Bool}:
  match witness:
    case (parent,same): Presence.enabled(Recipe.parent(recipe),parent)

# [proof->req~clafer-individual-shapes~1]
def inverse_conditions(+recipe: Recipe.Code,+formula: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe)>,member: Declarations.Entry<recipe,formula>,
    selected: {Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(recipe),Recipe.Maps(recipe),formula) == Builtin.Inverse{} : Builtin.Symbol}) -> {Recipe.parent(recipe) == True{} : Bool}:
  inverse_result(recipe,formula,inverse_binding(recipe,formula,member,selected))

# [proof->req~clafer-individual-shapes~1]
def inverse_declared(+recipe: Recipe.Code,+parent: Slots.Enabled(Recipe.parent(recipe))) ->
    Declarations.Entry<recipe,Formula.Formula{Builtin.Inverse{},Bindings.inverse(recipe,parent)}>:
  Declarations.indexed(recipe,Declarations.Inverse{parent})

# [proof->req~clafer-individual-shapes~1]
def key_declared(+recipe: Recipe.Code,+set: Slots.Enabled(Declarations.is_set(Recipe.kind(recipe))),+parent: Slots.Enabled(Recipe.parent(recipe))) ->
    Declarations.Entry<recipe,Formula.Formula{Builtin.KeyFamily{2n},Bindings.key(recipe,parent,Declarations.set_reference(Recipe.kind(recipe),set))}>:
  Declarations.indexed(recipe,Declarations.LiteralKey{set,parent})
