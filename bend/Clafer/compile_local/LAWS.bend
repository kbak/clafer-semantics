import Base
import ./Id.bend as Id
import ./Bank.bend as LocalBank
import ./Key.bend as Key
import ./Inventory.bend as Inventory
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bank.bend as Bank
import ../mcs_formulas/LocalBinding.bend as LocalBinding
import ../mcs_formulas/WellFormed.bend as WellFormed
import ../shape/Recipe.bend as Recipe
import ../shape/Slots.bend as Slots
import ../shape_diagram/Declarations.bend as ShapeDeclarations
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# Generated local declaration bank and permutation-invariant keys.
# [proof->req~clafer-compile-formulas~1]
law id_same_set_valued:
  for -C: Data
  for +family: Family.Code<C>
  for +c: C
  for +m: Family.Maps(C,family,c)
  for +p: Id.OrdinaryAt(C,family,c,m)
  for +q: Id.OrdinaryAt(C,family,c,m)
  ({Id.SetValued{c,m,p} == Id.SetValued{c,m,q} : Id.LocalId<C,family>})

# [proof->req~clafer-compile-formulas~1]
law id_same_inverse:
  for -C: Data
  for +family: Family.Code<C>
  for +c: C
  for +p: Id.ParentAt(C,family,c)
  for +q: Id.ParentAt(C,family,c)
  ({Id.Inverse{c,p} == Id.Inverse{c,q} : Id.LocalId<C,family>})

# [proof->req~clafer-compile-formulas~1]
law id_same_commutation:
  for -C: Data
  for +family: Family.Code<C>
  for +c: C
  for +p1: Id.ParentAt(C,family,c)
  for +p2: Id.ParentAt(C,family,c)
  for +r1: Id.ReferenceAt(C,family,c)
  for +r2: Id.ReferenceAt(C,family,c)
  ({Id.Commutation{c,p1,r1} == Id.Commutation{c,p2,r2} : Id.LocalId<C,family>})

# [proof->req~clafer-compile-formulas~1]
law id_same_key:
  for -C: Data
  for +family: Family.Code<C>
  for +c: C
  for +s1: Id.SetAt(C,family,c)
  for +s2: Id.SetAt(C,family,c)
  for +p1: Id.ParentAt(C,family,c)
  for +p2: Id.ParentAt(C,family,c)
  ({Id.LiteralKey{c,s1,p1} == Id.LiteralKey{c,s2,p2} : Id.LocalId<C,family>})

# [proof->req~clafer-compile-formulas~1]
law id_empty_owner_no_local:
  for -C: Data
  for +family: Family.Code<C>
  for -r: C
  for guards: Id.NoLocalGuards(C,family,r)
  for +id: Id.LocalId<C,family>
  for +at_r: {Id.owner(C,family,id) == r : C}
  (Empty)

# [proof->req~clafer-compile-formulas~1]
law bank_admission:
  for -C: Data
  for +family: Family.Code<C>
  for rows: Family.Live(C,family)
  for endpoints: Roles.Endpoints(C,C,family,LocalBank.roles(C,family))
  (Bank.Admission(C,C,Occurrence.MapId<C,family>,Id.LocalId<C,family>,
    Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,LocalBank.graph(C,family),LocalBank.code(C,family)))

# [proof->req~clafer-compile-formulas~1]
law key_arg:
  for -C: Data
  for +family: Family.Code<C>
  (WellFormed.TotalArgs(C,C,Occurrence.MapId<C,family>,Id.LocalId<C,family>,
    Builtin.Symbol,Arity.vertices,Arity.edges,LocalBank.code(C,family)))

# [proof->req~clafer-compile-formulas~1]
law key_argument_owner:
  for -C: Data
  for +family: Family.Code<C>
  (Key.ArgumentOwner(C,family))

# [proof->req~clafer-compile-formulas~1]
law key_same_bag_owner:
  for -C: Data
  for +family: Family.Code<C>
  (Key.SameBagOwner(C,family))

# [proof->req~clafer-compile-formulas~1]
law key_unique:
  for -C: Data
  for +family: Family.Code<C>
  (WellFormed.LiteralKey(C,C,Occurrence.MapId<C,family>,Id.LocalId<C,family>,
    Builtin.Symbol,Arity.vertices,Arity.edges,LocalBank.code(C,family)))

# [proof->req~clafer-compile-formulas~1]
law key_well_formed:
  for -C: Data
  for +family: Family.Code<C>
  (WellFormed.WellFormed<C,C,Occurrence.MapId<C,family>,Id.LocalId<C,family>,
    Builtin.Symbol,Arity.vertices,Arity.edges,LocalBank.code(C,family)>)

# [proof->req~clafer-compile-formulas~1]
law inventory_inclusion_complete:
  for -C: Data
  for +family: Family.Code<C>
  for +c: C
  for +slot: Occurrence.At(C,family,c)
  (Inventory.CompleteAt(C,family,c,Formula.Formula{Builtin.Inclusion{},
    Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,C,Occurrence.MapId<C,family>,
      Builtins.code(),LocalBank.graph(C,family),Occurrence.Inclusion{c,slot})}))

# [proof->req~clafer-compile-formulas~1]
law inventory_local_complete:
  for -C: Data
  for +family: Family.Code<C>
  for +c: C
  for +row: Family.Row<C>
  for +same: LocalBinding.RowAt(C,family,c,row)
  for +original: Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row))>
  for member: ShapeDeclarations.Entry<Family.shape(C,row),original>
  (Inventory.CompleteAt(C,family,c,Formula.translate(Builtin.Symbol,Arity.vertices,Arity.edges,
    Recipe.Classes(Family.shape(C,row)),Recipe.Maps(Family.shape(C,row)),C,Occurrence.MapId<C,family>,
    original,LocalBinding.binding(C,C,family,LocalBank.roles(C,family),c,row,same))))

# [proof->req~clafer-compile-formulas~1]
law inventory_classify:
  for -C: Data
  for +family: Family.Code<C>
  for +id: Id.LocalId<C,family>
  for +row: Family.Row<C>
  for +same: LocalBinding.RowAt(C,family,Id.owner(C,family,id),row)
  (Inventory.Origin<C,family,id,row,same>)

# [proof->req~clafer-compile-formulas~1]
law candidate_bank_exact:
  (Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Candidate.key_formula(),Fixture.canonical_key_formula()))

# [proof->req~clafer-compile-formulas~1]
law candidate_key_valid:
  for +keep: Bool
  (Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
    Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,LocalBank.graph(Source.Owner,Source.family()),Candidate.key_formula_at(keep)))

# [proof->req~clafer-compile-formulas~1]
law fixture_admitted:
  (Bank.Admission(Source.Owner,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,Id.LocalId<Source.Owner,Source.family()>,
    Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,LocalBank.graph(Source.Owner,Source.family()),LocalBank.code(Source.Owner,Source.family())))

# [proof->req~clafer-compile-formulas~1]
law fixture_well_formed:
  (WellFormed.WellFormed<Source.Owner,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,Id.LocalId<Source.Owner,Source.family()>,
    Builtin.Symbol,Arity.vertices,Arity.edges,LocalBank.code(Source.Owner,Source.family())>)

# [proof->req~clafer-compile-formulas~1]
law fixture_all_six_classified:
  (Fixture.AllSixClassified)

# [proof->req~clafer-compile-formulas~1]
law fixture_bag_target_not_ordinary:
  for bad: Id.OrdinaryAt(Source.Owner,Source.family(),Source.BagFeature{},Family.MapBox{Slots.TargetMap{Unit{},Unit{}}})
  (Empty)

# [proof->req~clafer-compile-formulas~1]
law fixture_bag_no_key:
  for bad: Id.SetAt(Source.Owner,Source.family(),Source.BagFeature{})
  (Empty)

# [proof->req~clafer-compile-formulas~1]
law fixture_root_no_local:
  for +id: Id.LocalId<Source.Owner,Source.family()>
  for +at_root: {Id.owner(Source.Owner,Source.family(),id) == Source.Root{} : Source.Owner}
  (Empty)

# [proof->req~clafer-compile-formulas~1]
law fixture_parallel_same_endpoints:
  (Roles.SameEndpoints(Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,LocalBank.graph(Source.Owner,Source.family()),Source.set_parent_map(),Source.set_deref_map()))

# [proof->req~clafer-compile-formulas~1]
law fixture_parallel_maps_distinct:
  for same: {Source.set_parent_map() == Source.set_deref_map() : Occurrence.MapId<Source.Owner,Source.family()>}
  (Empty)

# [proof->req~clafer-compile-formulas~1]
law fixture_permuted_ordered_rejected:
  for same: Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,Fixture.canonical_key_formula()),
    Fixture.permuted_key_binding())
  (Empty)

# [proof->req~clafer-compile-formulas~1]
law fixture_permuted_same_bag:
  (Arguments.SameBag(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Fixture.canonical_key_formula(),Fixture.permuted_key_formula()))

# [proof->req~clafer-compile-formulas~1]
law fixture_changed_bag_rejected:
  for bag: Arguments.SameBag(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Candidate.key_formula_at(False{}),Fixture.canonical_key_formula())
  (Empty)

# [proof->req~clafer-compile-formulas~1]
law fixture_changed_formula_rejected:
  for same: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Candidate.key_formula_at(False{}),Fixture.canonical_key_formula())
  (Empty)

# [proof->req~clafer-compile-formulas~1]
law observations:
  ({Comparison.main() == [1n,1n,1n,2n,3n,1n,1n,0n,0n,0n,0n,0n,1n,0n,3n] : List<&2,Nat>})
