import Base
import ./Id.bend as Id
import ./Bank.bend as LocalBank
import ./Key.bend as Key
import ./Inventory.bend as Inventory
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Shared.bend as Shared
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bag.bend as Bag
import ../mcs_formulas/BagFixture.bend as BoxBag
import ../mcs_formulas/Bank.bend as Bank
import ../mcs_formulas/WellFormed.bend as WellFormed
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# [proof->req~clafer-compile-formulas~1]
def admitted() -> Bank.Admission(Source.Owner,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,Id.LocalId<Source.Owner,Source.family()>,
    Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,LocalBank.graph(Source.Owner,Source.family()),LocalBank.code(Source.Owner,Source.family())):
  LocalBank.admission(Source.Owner,Source.family(),Source.live(),Source.endpoints())

# [proof->req~clafer-compile-formulas~1]
def well_formed() -> WellFormed.WellFormed<Source.Owner,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,Id.LocalId<Source.Owner,Source.family()>,
    Builtin.Symbol,Arity.vertices,Arity.edges,LocalBank.code(Source.Owner,Source.family())>:
  Key.well_formed(Source.Owner,Source.family())

# All 6 declaration forms on SetFeature{}.
def set_valued_head() -> Id.LocalId<Source.Owner,Source.family()>:
  Id.SetValued{Source.SetFeature{},Family.MapBox{Slots.HeadMap{Unit{}}},{==}}

def set_valued_target() -> Id.LocalId<Source.Owner,Source.family()>:
  Id.SetValued{Source.SetFeature{},Family.MapBox{Slots.TargetMap{Unit{},Unit{}}},{==}}

def mult_head() -> Id.LocalId<Source.Owner,Source.family()>:
  Id.Multiplicity{Source.SetFeature{},Family.MapBox{Slots.HeadMap{Unit{}}}}

def mult_target() -> Id.LocalId<Source.Owner,Source.family()>:
  Id.Multiplicity{Source.SetFeature{},Family.MapBox{Slots.TargetMap{Unit{},Unit{}}}}

def mult_parent() -> Id.LocalId<Source.Owner,Source.family()>:
  Id.Multiplicity{Source.SetFeature{},Family.MapBox{Slots.ParentMap{Unit{}}}}

def mult_deref() -> Id.LocalId<Source.Owner,Source.family()>:
  Id.Multiplicity{Source.SetFeature{},Family.MapBox{Slots.DereferenceMap{Unit{}}}}

def inclusion_head() -> Id.LocalId<Source.Owner,Source.family()>:
  Id.Inclusion{Source.SetFeature{},Occurrence.SelectedBox{Shared.Head{}}}

def inverse_set() -> Id.LocalId<Source.Owner,Source.family()>:
  Id.Inverse{Source.SetFeature{},{==}}

def commutation_set() -> Id.LocalId<Source.Owner,Source.family()>:
  Id.Commutation{Source.SetFeature{},{==},{==}}

def key_set() -> Id.LocalId<Source.Owner,Source.family()>:
  Id.LiteralKey{Source.SetFeature{},{==},{==}}

type AllSixClassified is Type:
  AllSixClassified{
    sv: Inventory.Origin<Source.Owner,Source.family(),set_valued_head(),Source.row(Source.SetFeature{}),{==}>,
    mu: Inventory.Origin<Source.Owner,Source.family(),mult_head(),Source.row(Source.SetFeature{}),{==}>,
    inc: Inventory.Origin<Source.Owner,Source.family(),inclusion_head(),Source.row(Source.SetFeature{}),{==}>,
    inv: Inventory.Origin<Source.Owner,Source.family(),inverse_set(),Source.row(Source.SetFeature{}),{==}>,
    com: Inventory.Origin<Source.Owner,Source.family(),commutation_set(),Source.row(Source.SetFeature{}),{==}>,
    ky: Inventory.Origin<Source.Owner,Source.family(),key_set(),Source.row(Source.SetFeature{}),{==}>}

# [proof->req~clafer-compile-formulas~1]
def all_six_classified() -> AllSixClassified:
  AllSixClassified{
    Inventory.classify(Source.Owner,Source.family(),set_valued_head(),Source.row(Source.SetFeature{}),{==}),
    Inventory.classify(Source.Owner,Source.family(),mult_head(),Source.row(Source.SetFeature{}),{==}),
    Inventory.classify(Source.Owner,Source.family(),inclusion_head(),Source.row(Source.SetFeature{}),{==}),
    Inventory.classify(Source.Owner,Source.family(),inverse_set(),Source.row(Source.SetFeature{}),{==}),
    Inventory.classify(Source.Owner,Source.family(),commutation_set(),Source.row(Source.SetFeature{}),{==}),
    Inventory.classify(Source.Owner,Source.family(),key_set(),Source.row(Source.SetFeature{}),{==})}

def range_lower(s: Builtin.Symbol) -> Nat:
  match s:
    case Builtin.TargetMultiplicity{Builtin.Range{lo,hi}}: lo
    case _: 0n

def range_upper(s: Builtin.Symbol) -> Nat:
  match s:
    case Builtin.TargetMultiplicity{Builtin.Range{lo,Builtin.Finite{hi}}}: hi
    case _: 0n

def observed_symbol(+id: Id.LocalId<Source.Owner,Source.family()>) -> Builtin.Symbol:
  Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Inventory.formula_with_row(Source.Owner,Source.family(),id,Source.row(Id.owner(Source.Owner,Source.family(),id))))

# Absent guards and bag vs set boundaries.
# [proof->req~clafer-compile-formulas~1]
def bag_target_not_ordinary(bad: Id.OrdinaryAt(Source.Owner,Source.family(),Source.BagFeature{},Family.MapBox{Slots.TargetMap{Unit{},Unit{}}})) -> Empty:
  Logic.false_true(bad)

def is_ref_set(k: Syntax.DeclKind) -> Bool:
  match k:
    case Syntax.ReferenceSet{}: True{}
    case _: False{}

# [proof->req~clafer-compile-formulas~1]
def bag_no_key(bad: Id.SetAt(Source.Owner,Source.family(),Source.BagFeature{})) -> Empty:
  Logic.false_true(Equal.cong(Syntax.DeclKind,Bool,is_ref_set,Syntax.ReferenceBag{},Syntax.ReferenceSet{},bad))

# [proof->req~clafer-compile-formulas~1]
def root_no_local(+id: Id.LocalId<Source.Owner,Source.family()>, +at_root: {Id.owner(Source.Owner,Source.family(),id) == Source.Root{} : Source.Owner}) -> Empty:
  Id.empty_owner_no_local(Source.Owner,Source.family(),Source.Root{},({==},({==},{==})),id,at_root)

# Retained parallel maps: SetFeature's ParentMap and DereferenceMap share
# endpoints (SetFeature -> Root) yet remain distinct map roles and formula IDs.
# [proof->req~clafer-compile-formulas~1]
def parallel_same_endpoints() -> Roles.SameEndpoints(Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,LocalBank.graph(Source.Owner,Source.family()),Source.set_parent_map(),Source.set_deref_map()):
  ({==},{==})

def is_parent_arrow(m: Occurrence.MapId<Source.Owner,Source.family()>) -> Bool:
  match m:
    case Occurrence.Ordinary{c,Family.MapBox{Slots.ParentMap{p}}}: True{}
    case _: False{}

# [proof->req~clafer-compile-formulas~1]
def parallel_maps_distinct(same: {Source.set_parent_map() == Source.set_deref_map() : Occurrence.MapId<Source.Owner,Source.family()>}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Occurrence.MapId<Source.Owner,Source.family()>,Bool,is_parent_arrow,Source.set_parent_map(),Source.set_deref_map(),same)))

# Non-identity argument permutation on key(2): swapping leg 0 and leg 1 breaks
# ordered binding equality while preserving Arguments.SameBag via 0 <-> 1.
def canonical_key_formula() -> Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>>:
  Inventory.formula_with_row(Source.Owner,Source.family(),key_set(),Source.row(Source.SetFeature{}))

def permuted_key_edge(i: Index.At(2n)) -> Occurrence.MapId<Source.Owner,Source.family()>:
  match i:
    case Index.ZeroIndex{}: Source.set_deref_map()
    case Index.NextIndex{Index.ZeroIndex{}}: Source.set_parent_map()
    case Index.NextIndex{Index.NextIndex{empty}}: Index.absurd(Occurrence.MapId<Source.Owner,Source.family()>,empty)

def permuted_key_binding() -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>>:
  Graph.Code{Fn.Code{Candidate.key_vertex},Fn.Code{permuted_key_edge}}

def permuted_key_formula() -> Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>>:
  Formula.Formula{Builtin.KeyFamily{2n},permuted_key_binding()}

# [proof->req~clafer-compile-formulas~1]
def permuted_ordered_rejected(same: Graph.Same(Arity.Fan<Index.At(2n)>,Index.At(2n),Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,canonical_key_formula()),
    permuted_key_binding())) -> Empty:
  match same:
    case (verts,edges):
      parallel_maps_distinct(edges(Index.ZeroIndex{}))

def swap_arg(a: Box.Box<Index.At(2n)>) -> Box.Box<Index.At(2n)>:
  match a:
    case Box.Box{Index.ZeroIndex{}}: Box.Box{Index.NextIndex{Index.ZeroIndex{}}}
    case Box.Box{Index.NextIndex{Index.ZeroIndex{}}}: Box.Box{Index.ZeroIndex{}}
    case Box.Box{Index.NextIndex{Index.NextIndex{empty}}}: Index.absurd(Box.Box<Index.At(2n)>,empty)

def swap_involutive(+a: Box.Box<Index.At(2n)>) -> {swap_arg(swap_arg(a)) == a : Box.Box<Index.At(2n)>}:
  match a:
    case Box.Box{Index.ZeroIndex{}}: {==}
    case Box.Box{Index.NextIndex{Index.ZeroIndex{}}}: {==}
    case Box.Box{Index.NextIndex{Index.NextIndex{empty}}}: Index.absurd({swap_arg(swap_arg(Box.Box{Index.NextIndex{Index.NextIndex{empty}}})) == Box.Box{Index.NextIndex{Index.NextIndex{empty}}} : Box.Box<Index.At(2n)>},empty)

def swap_rel() -> Relation.Code<Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>>:
  Relation.Code{x => y => {y == swap_arg(x) : Box.Box<Index.At(2n)>}}

def swap_out(-x: Box.Box<Index.At(2n)>, -y: Box.Box<Index.At(2n)>, -z: Box.Box<Index.At(2n)>,
    first: Relation.Core(Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,swap_rel(),x,y),
    second: Relation.Core(Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,swap_rel(),x,z)) ->
    {y == z : Box.Box<Index.At(2n)>}:
  match first second:
    case Relation.Witness{ey} Relation.Witness{ez}:
      Equal.trans(Box.Box<Index.At(2n)>,y,swap_arg(x),z,ey,Equal.sym(Box.Box<Index.At(2n)>,z,swap_arg(x),ez))

def swap_into(+x: Box.Box<Index.At(2n)>, +y: Box.Box<Index.At(2n)>, -z: Box.Box<Index.At(2n)>,
    first: Relation.Core(Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,swap_rel(),x,z),
    second: Relation.Core(Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,swap_rel(),y,z)) ->
    {x == y : Box.Box<Index.At(2n)>}:
  match first second:
    case Relation.Witness{ex} Relation.Witness{ey}:
      %swap_involutive(x) : {_ == y : Box.Box<Index.At(2n)>}
      %swap_involutive(y) : {swap_arg(swap_arg(x)) == _ : Box.Box<Index.At(2n)>}
      Equal.cong(Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,swap_arg,swap_arg(x),swap_arg(y),
        Equal.trans(Box.Box<Index.At(2n)>,swap_arg(x),z,swap_arg(y),Equal.sym(Box.Box<Index.At(2n)>,z,swap_arg(x),ex),ey))

def canonical_eval() -> Fn.Code<Box.Box<Index.At(2n)>,Occurrence.MapId<Source.Owner,Source.family()>>:
  Arguments.lift(Index.At(2n),Occurrence.MapId<Source.Owner,Source.family()>,
    Graph.edge_code(Arity.Fan<Index.At(2n)>,Index.At(2n),Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
      Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Family.ClassBox<Source.Owner,Source.row,Source.SetFeature{}>,Family.MapBox<Source.Owner,Source.row,Source.SetFeature{}>,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
        LocalBank.key_local(Source.Owner,Source.row,Source.SetFeature{},{==},{==}),LocalBank.role_binding(Source.Owner,Source.Root{},Source.row,Source.SetFeature{}))))

def permuted_eval() -> Fn.Code<Box.Box<Index.At(2n)>,Occurrence.MapId<Source.Owner,Source.family()>>:
  Arguments.lift(Index.At(2n),Occurrence.MapId<Source.Owner,Source.family()>,Fn.Code{permuted_key_edge})

def swap_eval_eq(+x: Box.Box<Index.At(2n)>) ->
    Bag.PreservesAt(Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,Occurrence.MapId<Source.Owner,Source.family()>,
      canonical_eval(),permuted_eval(),x,swap_arg(x)):
  match x:
    case Box.Box{Index.ZeroIndex{}}: {==}
    case Box.Box{Index.NextIndex{Index.ZeroIndex{}}}: {==}
    case Box.Box{Index.NextIndex{Index.NextIndex{empty}}}:
      Index.absurd(Bag.PreservesAt(Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,Occurrence.MapId<Source.Owner,Source.family()>,
        canonical_eval(),permuted_eval(),x,swap_arg(x)),empty)

def swap_preserves_at(+x: Box.Box<Index.At(2n)>, -y: Box.Box<Index.At(2n)>,
    core: Relation.Core(Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,swap_rel(),x,y)) ->
    Bag.PreservesAt(Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,Occurrence.MapId<Source.Owner,Source.family()>,
      canonical_eval(),permuted_eval(),x,y):
  match core:
    case Relation.Witness{ey}:
      %Equal.sym(Box.Box<Index.At(2n)>,y,swap_arg(x),ey) :
        Bag.PreservesAt(Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,Occurrence.MapId<Source.Owner,Source.family()>,
          canonical_eval(),permuted_eval(),x,_)
      swap_eval_eq(x)

def permuted_bag() -> Bag.Bijection<Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,Occurrence.MapId<Source.Owner,Source.family()>,
    canonical_eval(),permuted_eval()>:
  Bag.Bijection{swap_rel(),
    x => (swap_arg(x),Relation.Witness{{==}}),
    y => (swap_arg(y),Relation.Witness{Equal.sym(Box.Box<Index.At(2n)>,swap_arg(swap_arg(y)),y,swap_involutive(y))}),
    x => y => z => first => second => swap_out(x,y,z,first,second),
    x => y => z => first => second => swap_into(x,y,z,first,second),
    x => y => core => swap_preserves_at(x,y,core)}

# [proof->req~clafer-compile-formulas~1]
def permuted_same_bag() -> Arguments.SameBag(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    canonical_key_formula(),permuted_key_formula()):
  permuted_bag()

# Candidate agreement when preserve_deref_role() = True{}, and semantic
# rejection of the mutated role/binding even up to arbitrary bag permutations.
# [proof->req~clafer-compile-formulas~1]
def original_exact() -> Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Candidate.key_formula_at(True{}),canonical_key_formula()):
  ({==},Inventory.key_same(Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,Candidate.key_formula_at(True{})),
    Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,canonical_key_formula()),
    ({==},({==},({==},({==},{==}))))))

def mutated_arg_parent(+x: Box.Box<Index.At(2n)>) ->
    {Candidate.key_edge_at(False{},Box.unbox(Index.At(2n),x)) == Source.set_parent_map() : Occurrence.MapId<Source.Owner,Source.family()>}:
  match x:
    case Box.Box{Index.ZeroIndex{}}: {==}
    case Box.Box{Index.NextIndex{Index.ZeroIndex{}}}: {==}
    case Box.Box{Index.NextIndex{Index.NextIndex{empty}}}:
      Index.absurd({Candidate.key_edge_at(False{},Box.unbox(Index.At(2n),x)) == Source.set_parent_map() : Occurrence.MapId<Source.Owner,Source.family()>},empty)

def finish_changed_bag(-rel: Relation.Code<Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>>,
    preserves_leg1: @+x: Box.Box<Index.At(2n)> ->
      Relation.Core(Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,rel,x,Box.Box{Index.NextIndex{Index.ZeroIndex{}}}) ->
      {Source.set_deref_map() == Candidate.key_edge_at(False{},Box.unbox(Index.At(2n),x)) : Occurrence.MapId<Source.Owner,Source.family()>},
    pre: &x: Box.Box<Index.At(2n)> -> Relation.Core(Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,rel,x,Box.Box{Index.NextIndex{Index.ZeroIndex{}}})) -> Empty:
  match pre:
    case (x,core):
      +x: Box.Box<Index.At(2n)> = x
      parallel_maps_distinct(Equal.sym(Occurrence.MapId<Source.Owner,Source.family()>,Source.set_deref_map(),Source.set_parent_map(),
        Equal.trans(Occurrence.MapId<Source.Owner,Source.family()>,Source.set_deref_map(),Candidate.key_edge_at(False{},Box.unbox(Index.At(2n),x)),Source.set_parent_map(),
          preserves_leg1(x,core),mutated_arg_parent(x))))

def mutated_eval() -> Fn.Code<Box.Box<Index.At(2n)>,Occurrence.MapId<Source.Owner,Source.family()>>:
  Arguments.lift(Index.At(2n),Occurrence.MapId<Source.Owner,Source.family()>,Fn.Code{Candidate.key_edge_at(False{})})

def reject_mutated_bijection(bag: Bag.Bijection<Box.Box<Index.At(2n)>,Box.Box<Index.At(2n)>,Occurrence.MapId<Source.Owner,Source.family()>,
    mutated_eval(),canonical_eval()>) -> Empty:
  match bag:
    case Bag.Bijection{rel,forth,back,out,into,preserves}:
      finish_changed_bag(rel,x => core => preserves(x,Box.Box{Index.NextIndex{Index.ZeroIndex{}}},core),back(Box.Box{Index.NextIndex{Index.ZeroIndex{}}}))

# [proof->req~clafer-compile-formulas~1]
def changed_bag_rejected(bag: Arguments.SameBag(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Candidate.key_formula_at(False{}),canonical_key_formula())) -> Empty:
  reject_mutated_bijection(bag)

def drop_sym_eq(pair: ({Builtin.KeyFamily{2n} == Builtin.KeyFamily{2n} : Builtin.Symbol} &
    Arguments.SameBag(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
      Candidate.key_formula_at(False{}),canonical_key_formula()))) -> Empty:
  match pair:
    case (sym_eq,bag): changed_bag_rejected(bag)

# [proof->req~clafer-compile-formulas~1]
def changed_formula_rejected(same: Formula.Same(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Candidate.key_formula_at(False{}),canonical_key_formula())) -> Empty:
  drop_sym_eq(Arguments.of_formula_same(Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
    Candidate.key_formula_at(False{}),canonical_key_formula(),same))
