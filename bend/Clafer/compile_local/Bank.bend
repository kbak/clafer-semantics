import Base
import ./Id.bend as Id
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Roles.bend as Roles
import ../mcs_formulas/Bank.bend as Bank
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/LocalBinding.bend as LocalBinding
import ../shape/Recipe.bend as Recipe
import ../shape/Roles.bend as ShapeRoles
import ../shape/Slots.bend as Slots
import ../shape_diagram/Bindings.bend as Bindings
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# Canonical role graph and generated local formula bank over an arbitrary C.
def roles(-C: Data, +family: Family.Code<C>) -> Roles.Code<C,C,family>:
  Canonical.code(C,family)

def graph(-C: Data, +family: Family.Code<C>) -> Graph.Shape<C,Occurrence.MapId<C,family>>:
  Roles.graph(C,C,family,roles(C,family))

def slot_range(-C: Data, +row: Family.Row<C>, -P: Data, -R: Data, slot: Slots.MapSlots<P,R>) -> Builtin.Range:
  match slot:
    case Slots.HeadMap{p}: Family.multiplicity(C,row)
    case Slots.TargetMap{p,r}: Family.multiplicity(C,row)
    case Slots.ParentMap{p}: Defaults.one()
    case Slots.DereferenceMap{r}: Defaults.one()

def map_range(-C: Data, lookup: C -> Family.Row<C>, +c: C, map: Family.MapBox<C,lookup,c>) -> Builtin.Range:
  match map:
    case Family.MapBox{slot}:
      slot_range(C,lookup(c),Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),
        Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot)

def observed_range(-C: Data, -lookup: C -> Family.Row<C>, +c: C, +map: Family.MapBox<C,lookup,c>,
    row: Fn.RealizationAt(C,Family.Row<C>,Fn.Code{lookup},c)) ->
    &range: Builtin.Range -> {range == map_range(C,lookup,c,map) : Builtin.Range}:
  match map:
    case Family.MapBox{slot}:
      match row:
        case (actual,equal):
          +actual: Family.Row<C> = actual
          (slot_range(C,actual,Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),
             Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot),
           Equal.cong(Family.Row<C>,Builtin.Range,
             r => slot_range(C,r,Slots.Enabled(Reference.present(C,Family.parent(C,lookup(c)))),
               Slots.Enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c))))),slot),
             actual,lookup(c),equal))

def inverse_local(-C: Data, -lookup: C -> Family.Row<C>, -c: C,
    parent: {Reference.present(C,Family.parent(C,lookup(c))) == True{} : Bool}) ->
    Graph.Code<Arity.Opposite,Bool,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>>:
  Graph.compose(Arity.Opposite,Bool,Recipe.Classes(Family.shape(C,lookup(c))),Recipe.Maps(Family.shape(C,lookup(c))),
    Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,
    Bindings.inverse(Family.shape(C,lookup(c)),Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),parent)),
    LocalBinding.wrap(C,lookup,c))

def triangle_local(-C: Data, -lookup: C -> Family.Row<C>, -c: C,
    parent: {Reference.present(C,Family.parent(C,lookup(c))) == True{} : Bool},
    reference: {ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))) == True{} : Bool}) ->
    Graph.Code<Arity.Triangle,Arity.TriangleEdge,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>>:
  Graph.compose(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(Family.shape(C,lookup(c))),Recipe.Maps(Family.shape(C,lookup(c))),
    Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,
    Bindings.triangle(Family.shape(C,lookup(c)),
      Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),parent),
      Id.to_enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),reference)),
    LocalBinding.wrap(C,lookup,c))

def key_local(-C: Data, -lookup: C -> Family.Row<C>, -c: C,
    set: {Reference.kind(C,Family.reference(C,lookup(c))) == Syntax.ReferenceSet{} : Syntax.DeclKind},
    parent: {Reference.present(C,Family.parent(C,lookup(c))) == True{} : Bool}) ->
    Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>>:
  Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(Family.shape(C,lookup(c))),Recipe.Maps(Family.shape(C,lookup(c))),
    Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,
    Bindings.key(Family.shape(C,lookup(c)),
      Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),parent),
      Id.set_reference(Reference.kind(C,Family.reference(C,lookup(c))),set)),
    LocalBinding.wrap(C,lookup,c))

def role_graph(-C: Data, -root: C, -lookup: C -> Family.Row<C>) ->
    Graph.Shape<C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>:
  Graph.Shape{
    Fn.Code{Roles.source_function(C,C,root,lookup,c => slot => Canonical.vertex(C,root,lookup,c,slot))},
    Fn.Code{Roles.target_function(C,C,root,lookup,c => slot => Canonical.vertex(C,root,lookup,c,slot))}}

def role_binding(-C: Data, -root: C, -lookup: C -> Family.Row<C>, -c: C) ->
    Graph.Code<Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>:
  Graph.Code{Fn.Code{slot => Canonical.vertex(C,root,lookup,c,slot)},Fn.Code{slot => Occurrence.Ordinary{c,slot}}}

# [impl->req~clafer-compile-formulas~1]
def formula_at(-C: Data, -root: C, lookup: C -> Family.Row<C>,
    id: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>) ->
    Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>:
  match id:
    case Id.SetValued{c,map,ordinary}:
      Formula.Formula{Builtin.SetValued{},Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),role_graph(C,root,lookup),Occurrence.Ordinary{c,map})}
    case Id.Multiplicity{c,map}:
      Formula.Formula{Builtin.TargetMultiplicity{map_range(C,lookup,c,map)},Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,role_graph(C,root,lookup),Occurrence.Ordinary{c,map})}
    case Id.Inclusion{c,slot}:
      Formula.Formula{Builtin.Inclusion{},Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),role_graph(C,root,lookup),Occurrence.Inclusion{c,slot})}
    case Id.Inverse{c,parent}:
      Formula.Formula{Builtin.Inverse{},Graph.compose(Arity.Opposite,Bool,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        inverse_local(C,lookup,c,parent),role_binding(C,root,lookup,c))}
    case Id.Commutation{c,parent,reference}:
      Formula.Formula{Builtin.Commutation{},Graph.compose(Arity.Triangle,Arity.TriangleEdge,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        triangle_local(C,lookup,c,parent,reference),role_binding(C,root,lookup,c))}
    case Id.LiteralKey{c,set,parent}:
      Formula.Formula{Builtin.KeyFamily{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
        key_local(C,lookup,c,set,parent),role_binding(C,root,lookup,c))}

# [impl->req~clafer-compile-formulas~1]
def code(-C: Data, +family: Family.Code<C>) ->
    BankCode.Code<C,C,Occurrence.MapId<C,family>,Id.LocalId<C,family>,Builtin.Symbol,Arity.vertices,Arity.edges>:
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      BankCode.Code{Fn.Code{Id.owner(C,Family.Code{root,Fn.Code{lookup}})},formula_at(C,root,lookup)}

def formulas(-C: Data, +family: Family.Code<C>) ->
    Fn.Code<Id.LocalId<C,family>,Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,family>>>:
  BankCode.formulas(C,C,Occurrence.MapId<C,family>,Id.LocalId<C,family>,Builtin.Symbol,Arity.vertices,Arity.edges,code(C,family))

def admit_mult(-C: Data, -root: C, -lookup: C -> Family.Row<C>, +c: C, +map: Family.MapBox<C,lookup,c>,
    range_obs: &range: Builtin.Range -> {range == map_range(C,lookup,c,map) : Builtin.Range},
    endpoints: Roles.Endpoints(C,C,Family.Code{root,Fn.Code{lookup}},Roles.Code{x => slot => Canonical.vertex(C,root,lookup,x,slot)})) ->
    Bank.At(C,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
      Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,role_graph(C,root,lookup),
      BankCode.Code{Fn.Code{Id.owner(C,Family.Code{root,Fn.Code{lookup}})},formula_at(C,root,lookup)},
      Id.Multiplicity{c,map}):
  match range_obs:
    case (range,same):
      +range: Builtin.Range = range
      (Formula.Formula{Builtin.TargetMultiplicity{range},Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,role_graph(C,root,lookup),Occurrence.Ordinary{c,map})},
       (Equal.cong(Builtin.Range,Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>>,
          r => Formula.Formula{Builtin.TargetMultiplicity{r},Arrow.binding(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,role_graph(C,root,lookup),Occurrence.Ordinary{c,map})},
          range,map_range(C,lookup,c,map),same),
        Arrow.valid(C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,role_graph(C,root,lookup),Occurrence.Ordinary{c,map},endpoints)))

def admit_at(-C: Data, +root: C, -lookup: C -> Family.Row<C>,
    +id: Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
    rows: Fn.Realizes(C,Family.Row<C>,Fn.Code{lookup}),
    endpoints: Roles.Endpoints(C,C,Family.Code{root,Fn.Code{lookup}},Roles.Code{x => slot => Canonical.vertex(C,root,lookup,x,slot)})) ->
    Bank.At(C,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Id.LocalId<C,Family.Code{root,Fn.Code{lookup}}>,
      Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,role_graph(C,root,lookup),
      BankCode.Code{Fn.Code{Id.owner(C,Family.Code{root,Fn.Code{lookup}})},formula_at(C,root,lookup)},id):
  match id:
    case Id.SetValued{c,map,ordinary}:
      (Formula.Formula{Builtin.SetValued{},Arrow.set_valued(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),role_graph(C,root,lookup),Occurrence.Ordinary{c,map})},
       ({==},Arrow.set_valued_valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),role_graph(C,root,lookup),Occurrence.Ordinary{c,map},Builtins.at(Builtin.SetValued{}),endpoints)))
    case Id.Multiplicity{c,map}:
      admit_mult(C,root,lookup,c,map,observed_range(C,lookup,c,map,rows(c)),endpoints)
    case Id.Inclusion{c,slot}:
      (Formula.Formula{Builtin.Inclusion{},Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),role_graph(C,root,lookup),Occurrence.Inclusion{c,slot})},
       ({==},Arrow.inclusion_valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,Builtins.code(),role_graph(C,root,lookup),Occurrence.Inclusion{c,slot},Builtins.at(Builtin.Inclusion{}),endpoints)))
    case Id.Inverse{c,parent}:
      (Formula.Formula{Builtin.Inverse{},Graph.compose(Arity.Opposite,Bool,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,inverse_local(C,lookup,c,parent),role_binding(C,root,lookup,c))},
       ({==},Graph.valid_compose(Arity.Opposite,Bool,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
         Arity.opposite(),Roles.local_graph(C,Family.Code{root,Fn.Code{lookup}},c),role_graph(C,root,lookup),
         inverse_local(C,lookup,c,parent),role_binding(C,root,lookup,c),
         Graph.valid_compose(Arity.Opposite,Bool,Recipe.Classes(Family.shape(C,lookup(c))),Recipe.Maps(Family.shape(C,lookup(c))),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,
           Arity.opposite(),Recipe.graph(Family.shape(C,lookup(c))),Roles.local_graph(C,Family.Code{root,Fn.Code{lookup}},c),
           Bindings.inverse(Family.shape(C,lookup(c)),Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),parent)),LocalBinding.wrap(C,lookup,c),
           Bindings.inverse_valid(Family.shape(C,lookup(c)),Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),parent)),LocalBinding.wrap_valid(C,root,lookup,c)),
         Roles.binding_valid(C,C,Family.Code{root,Fn.Code{lookup}},Roles.Code{x => slot => Canonical.vertex(C,root,lookup,x,slot)},c,
           Canonical.live(C,Family.Code{root,Fn.Code{lookup}},rows)))))
    case Id.Commutation{c,parent,reference}:
      (Formula.Formula{Builtin.Commutation{},Graph.compose(Arity.Triangle,Arity.TriangleEdge,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,triangle_local(C,lookup,c,parent,reference),role_binding(C,root,lookup,c))},
       ({==},Graph.valid_compose(Arity.Triangle,Arity.TriangleEdge,Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
         Arity.triangle(),Roles.local_graph(C,Family.Code{root,Fn.Code{lookup}},c),role_graph(C,root,lookup),
         triangle_local(C,lookup,c,parent,reference),role_binding(C,root,lookup,c),
         Graph.valid_compose(Arity.Triangle,Arity.TriangleEdge,Recipe.Classes(Family.shape(C,lookup(c))),Recipe.Maps(Family.shape(C,lookup(c))),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,
           Arity.triangle(),Recipe.graph(Family.shape(C,lookup(c))),Roles.local_graph(C,Family.Code{root,Fn.Code{lookup}},c),
           Bindings.triangle(Family.shape(C,lookup(c)),Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),parent),Id.to_enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),reference)),LocalBinding.wrap(C,lookup,c),
           Bindings.triangle_valid(Family.shape(C,lookup(c)),Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),parent),Id.to_enabled(ShapeRoles.reference(Reference.kind(C,Family.reference(C,lookup(c)))),reference)),LocalBinding.wrap_valid(C,root,lookup,c)),
         Roles.binding_valid(C,C,Family.Code{root,Fn.Code{lookup}},Roles.Code{x => slot => Canonical.vertex(C,root,lookup,x,slot)},c,
           Canonical.live(C,Family.Code{root,Fn.Code{lookup}},rows)))))
    case Id.LiteralKey{c,set,parent}:
      (Formula.Formula{Builtin.KeyFamily{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,key_local(C,lookup,c,set,parent),role_binding(C,root,lookup,c))},
       ({==},Graph.valid_compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,C,Occurrence.MapId<C,Family.Code{root,Fn.Code{lookup}}>,
         Arity.fan_out(2n),Roles.local_graph(C,Family.Code{root,Fn.Code{lookup}},c),role_graph(C,root,lookup),
         key_local(C,lookup,c,set,parent),role_binding(C,root,lookup,c),
         Graph.valid_compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Recipe.Classes(Family.shape(C,lookup(c))),Recipe.Maps(Family.shape(C,lookup(c))),Family.ClassBox<C,lookup,c>,Family.MapBox<C,lookup,c>,
           Arity.fan_out(2n),Recipe.graph(Family.shape(C,lookup(c))),Roles.local_graph(C,Family.Code{root,Fn.Code{lookup}},c),
           Bindings.key(Family.shape(C,lookup(c)),Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),parent),Id.set_reference(Reference.kind(C,Family.reference(C,lookup(c))),set)),LocalBinding.wrap(C,lookup,c),
           Bindings.key_valid(Family.shape(C,lookup(c)),Id.to_enabled(Reference.present(C,Family.parent(C,lookup(c))),parent),Id.set_reference(Reference.kind(C,Family.reference(C,lookup(c))),set)),LocalBinding.wrap_valid(C,root,lookup,c)),
         Roles.binding_valid(C,C,Family.Code{root,Fn.Code{lookup}},Roles.Code{x => slot => Canonical.vertex(C,root,lookup,x,slot)},c,
           Canonical.live(C,Family.Code{root,Fn.Code{lookup}},rows)))))

# [proof->req~clafer-compile-formulas~1]
def admission(-C: Data, +family: Family.Code<C>, rows: Family.Live(C,family),
    endpoints: Roles.Endpoints(C,C,family,roles(C,family))) ->
    Bank.Admission(C,C,Occurrence.MapId<C,family>,Id.LocalId<C,family>,
      Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,graph(C,family),code(C,family)):
  match family:
    case Family.Code{root,Fn.Code{lookup}}:
      id => admit_at(C,root,lookup,id,rows,endpoints)
