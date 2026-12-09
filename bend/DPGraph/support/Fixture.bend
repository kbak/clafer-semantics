import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as GraphFixture
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../admitted/Pair.bend as Pair
import ../admitted/Composition.bend as Comp
import ../admitted/Fixture.bend as Paths
import ./Core.bend as Core
import ./Relational.bend as Rel

# Bool supplies two supports. This presentation deliberately gives them one key.
def duplicate_key() -> Fn.Code<Bool,Unit>:
  Fn.Code{x => Unit{}}

# [proof->req~span-examples~1]
def same_link() -> Core.Same(Bool,Unit,duplicate_key(),False{},True{}):
  {==}

def duplicate_valid() -> Core.Valid(Unit,Unit,Bool,Unit,Paths.first(),duplicate_key()):
  ((x => (Unit{},{==}),x => (Unit{},{==})),
    (x => (Unit{},{==}),x => y => eq => Ends.Ends{{==},{==}}))

def parallel_valid() -> Core.Valid(Unit,Unit,Bool,Bool,Paths.first(),Fn.identity(Bool)):
  ((x => (Unit{},{==}),x => (Unit{},{==})),
    (Fn.realize_identity(Bool),x => y => eq => Ends.Ends{{==},{==}}))

def duplicate_injective() -> Core.Injective(Unit,Unit,Bool,Unit,Paths.first(),duplicate_key()):
  x => y => ends => {==}

# Keeping the two original Bool keys instead gives genuinely parallel links.
# [proof->req~span-examples~1]
def parallel_not_injective(h: Core.Injective(Unit,Unit,Bool,Bool,Paths.first(),Fn.identity(Bool))) -> Empty:
  GraphFixture.false_true(h(False{},True{},Ends.Ends{{==},{==}}))

def unit_respects(+x: Unit, +y: Unit, +eq: {x == y : Unit}) ->
    Ends.Ends<Unit,Unit,Unit,Unit,Comp.identity(Unit),Comp.identity(Unit),x,y>:
  Ends.Ends{eq,eq}

def unit_valid() -> Core.Valid(Unit,Unit,Unit,Unit,Comp.identity(Unit),Fn.identity(Unit)):
  ((Fn.realize_identity(Unit),Fn.realize_identity(Unit)),(Fn.realize_identity(Unit),x => y => eq => unit_respects(x,y,eq)))

def incoming_valid() -> Core.Valid(Unit,Bool,Bool,Bool,Paths.incoming(),Fn.identity(Bool)):
  ((x => (Unit{},{==}),Fn.realize_identity(Bool)),(Fn.realize_identity(Bool),x => y => eq => Ends.Ends{{==},eq}))

def outgoing_valid() -> Core.Valid(Bool,Unit,Bool,Bool,Paths.outgoing(),Fn.identity(Bool)):
  ((Fn.realize_identity(Bool),x => (Unit{},{==})),(Fn.realize_identity(Bool),x => y => eq => Ends.Ends{eq,{==}}))

# Keys cannot identify supports with different endpoints.
# [proof->req~span-examples~1]
def inconsistent_key_rejected(valid: Core.Valid(Unit,Bool,Bool,Unit,Paths.incoming(),duplicate_key())) -> Empty:
  match valid:
    case (ends,(live,respect)):
      GraphFixture.false_true(Core.target_ends(Unit,Bool,Bool,Paths.incoming(),False{},True{},respect(False{},True{},{==})))

def incoming_injective(+x: Bool, +y: Bool, ends: Ends.Ends<Unit,Bool,Bool,Bool,Paths.incoming(),Paths.incoming(),x,y>) -> {x == y : Bool}:
  match ends:
    case Ends.Ends{es,et}:
      et

def outgoing_injective(+x: Bool, +y: Bool, ends: Ends.Ends<Bool,Unit,Bool,Bool,Paths.outgoing(),Paths.outgoing(),x,y>) -> {x == y : Bool}:
  match ends:
    case Ends.Ends{es,et}:
      es

# [proof->req~span-examples~1]
def two_paths_not_unique(h: Core.UniquePaths(Unit,Bool,Unit,Bool,Bool,Paths.incoming(),Paths.outgoing())) -> Empty:
  GraphFixture.false_true(h(False{},False{},True{},True{},{==},{==},{==},{==}))

def unit_equal(+x: Unit, +y: Unit) -> {x == y : Unit}:
  match x y:
    case Unit{} Unit{}:
      {==}

# The second relation is single-valued although two intermediate objects survive.
def second_single() -> Rel.SingleValued(Bool,Unit,Bool,Paths.outgoing()):
  a => b => b2 => first => second => unit_equal(b,b2)

def one_intermediate() -> Core.UniquePaths(Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)):
  h => k => h2 => k2 => m => m2 => es => et => {==}

# [proof->req~span-examples~1]
def parallel_composite_not_injective(h: Core.Injective(Unit,Unit,
    Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Pair.LinkPair<Bool,Unit>,
    Core.composition(Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)),
    Core.pullback_key(Unit,Unit,Unit,Bool,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit),Fn.identity(Bool),Fn.identity(Unit)))) -> Empty:
  GraphFixture.false_true(Equal.cong(Pair.LinkPair<Bool,Unit>,Bool,Pair.left(Bool,Unit),Pair.LinkPair{False{},Unit{}},Pair.LinkPair{True{},Unit{}},
    h(Core.Pullback{False{},Unit{},{==}},Core.Pullback{True{},Unit{},{==}},Ends.Ends{{==},{==}})))

# [proof->req~span-examples~1]
def two_paths_composite_not_injective(h: Core.Injective(Unit,Unit,
    Core.Pullback<Unit,Bool,Unit,Bool,Bool,Paths.incoming(),Paths.outgoing()>,Pair.LinkPair<Bool,Bool>,
    Core.composition(Unit,Bool,Unit,Bool,Bool,Paths.incoming(),Paths.outgoing()),
    Core.pullback_key(Unit,Bool,Unit,Bool,Bool,Bool,Bool,Paths.incoming(),Paths.outgoing(),Fn.identity(Bool),Fn.identity(Bool)))) -> Empty:
  GraphFixture.false_true(Equal.cong(Pair.LinkPair<Bool,Bool>,Bool,Pair.left(Bool,Bool),Pair.LinkPair{False{},False{}},Pair.LinkPair{True{},True{}},
    h(Core.Pullback{False{},False{},{==}},Core.Pullback{True{},True{},{==}},Ends.Ends{{==},{==}})))

def duplicate_composition() -> Raw.Code<Unit,Unit,Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>>:
  Core.composition(Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit))

def duplicate_composite_key() -> Fn.Code<Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Pair.LinkPair<Unit,Unit>>:
  Core.pullback_key(Unit,Unit,Unit,Bool,Unit,Unit,Unit,Paths.first(),Comp.identity(Unit),duplicate_key(),Fn.identity(Unit))

def duplicate_composite_valid() -> Core.Valid(Unit,Unit,
    Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Pair.LinkPair<Unit,Unit>,
    duplicate_composition(),duplicate_composite_key()):
  Core.pullback_valid(Unit,Unit,Unit,Bool,Unit,Unit,Unit,Paths.first(),Comp.identity(Unit),duplicate_key(),Fn.identity(Unit),duplicate_valid(),unit_valid())

# Composing again still identifies duplicate supports by their original keys.
# [proof->req~span-examples~1]
def nested_same(+x: Bool, +y: Bool) -> Core.Same(
    Core.Pullback<Unit,Unit,Unit,Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Unit,duplicate_composition(),Comp.identity(Unit)>,
    Pair.LinkPair<Pair.LinkPair<Unit,Unit>,Unit>,
    Core.pullback_key(Unit,Unit,Unit,Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Unit,Pair.LinkPair<Unit,Unit>,Unit,
      duplicate_composition(),Comp.identity(Unit),duplicate_composite_key(),Fn.identity(Unit)),
    Core.Pullback{Core.Pullback{x,Unit{},{==}},Unit{},{==}},Core.Pullback{Core.Pullback{y,Unit{},{==}},Unit{},{==}}):
  {==}

def nested_valid() -> Core.Valid(Unit,Unit,
    Core.Pullback<Unit,Unit,Unit,Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Unit,duplicate_composition(),Comp.identity(Unit)>,
    Pair.LinkPair<Pair.LinkPair<Unit,Unit>,Unit>,
    Core.composition(Unit,Unit,Unit,Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Unit,duplicate_composition(),Comp.identity(Unit)),
    Core.pullback_key(Unit,Unit,Unit,Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Unit,Pair.LinkPair<Unit,Unit>,Unit,
      duplicate_composition(),Comp.identity(Unit),duplicate_composite_key(),Fn.identity(Unit))):
  Core.pullback_valid(Unit,Unit,Unit,Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Unit,Pair.LinkPair<Unit,Unit>,Unit,
    duplicate_composition(),Comp.identity(Unit),duplicate_composite_key(),Fn.identity(Unit),duplicate_composite_valid(),unit_valid())

# A key map with live realization, including the otherwise-valid collapse mutant.
type Mapping is Type:
  Mapping{+code: Fn.Code<Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Pair.LinkPair<Bool,Unit>>,
    live: Fn.Realizes(Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Pair.LinkPair<Bool,Unit>,code)}

def make_candidate(+f: Fn.Code<Bool,Bool>, live: Fn.Realizes(Bool,Bool,f)) -> Mapping:
  Mapping{Core.pullback_key(Unit,Unit,Unit,Bool,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit),f,Fn.identity(Unit)),
    p => Core.realize_key(Unit,Unit,Unit,Bool,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit),f,Fn.identity(Unit),live,Fn.realize_identity(Unit),p)}

def candidate() -> Mapping:
  make_candidate(Fn.identity(Bool),Fn.realize_identity(Bool))

def image_first(+f: Fn.Code<Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Pair.LinkPair<Bool,Unit>>,
                -x: Bool, image: Fn.RealizationAt(Core.Pullback<Unit,Unit,Unit,Bool,Unit,Paths.first(),Comp.identity(Unit)>,Pair.LinkPair<Bool,Unit>,f,Core.Pullback{x,Unit{},{==}})) -> Bool:
  match f:
    case Fn.Code{action}:
      match image:
        case (p,eq):
          Pair.left(Bool,Unit,p)

def observe(mapping: Mapping, +x: Bool) -> Bool:
  match mapping:
    case Mapping{f,live}:
      image_first(f,x,live(Core.Pullback{x,Unit{},{==}}))

def candidate_value(+x: Bool) -> Bool:
  observe(candidate(),x)

# Infinite partial relations: every first support goes False -> True.
def partial_first() -> Raw.Code<Bool,Bool,Unit>:
  Raw.Code{Fn.Code{x => False{}},Fn.Code{x => True{}}}

def infinite_second() -> Raw.Code<Bool,Nat,Nat>:
  Raw.Code{Fn.Code{x => True{}},Fn.identity(Nat)}

def partial_single(+a: Bool, +b: Bool, +b2: Bool,
                   first: Raw.Red(Bool,Bool,Unit,partial_first(),a,b), second: Raw.Red(Bool,Bool,Unit,partial_first(),a,b2)) -> {b == b2 : Bool}:
  match first:
    case (x,(es,et)):
      match second:
        case (y,(es2,et2)):
          Equal.trans(Bool,b,True{},b2,Equal.sym(Bool,True{},b,et),et2)

def partial_valid_rel() -> Core.Valid(Bool,Bool,Unit,Pair.LinkPair<Bool,Bool>,partial_first(),Rel.key(Bool,Bool,Unit,partial_first())):
  ((x => (False{},{==}),x => (True{},{==})),
    (x => (Pair.LinkPair{False{},True{}},{==}),x => y => eq => Rel.respects(Bool,Bool,Unit,partial_first(),x,y,eq)))

def infinite_valid_rel() -> Core.Valid(Bool,Nat,Nat,Pair.LinkPair<Bool,Nat>,infinite_second(),Rel.key(Bool,Nat,Nat,infinite_second())):
  ((x => (True{},{==}),Fn.realize_identity(Nat)),
    (x => (Pair.LinkPair{True{},x},{==}),x => y => eq => Rel.respects(Bool,Nat,Nat,infinite_second(),x,y,eq)))

def infinite_converse_single(+n: Nat, +a: Bool, +a2: Bool,
    first: Raw.Red(Bool,Nat,Nat,infinite_second(),a,n), second: Raw.Red(Bool,Nat,Nat,infinite_second(),a2,n)) -> {a == a2 : Bool}:
  match first:
    case (x,(es,et)):
      match second:
        case (y,(es2,et2)):
          Equal.trans(Bool,a,True{},a2,Equal.sym(Bool,True{},a,es),es2)

# Each sufficient theorem applies to the same infinite, partial example.
def first_sufficient() -> Rel.CompositeInjective(Bool,Bool,Nat,Unit,Nat,partial_first(),infinite_second()):
  Rel.of_first_single(Bool,Bool,Nat,Unit,Nat,partial_first(),infinite_second(),partial_valid_rel(),infinite_valid_rel(),partial_single)

def converse_sufficient() -> Rel.CompositeInjective(Bool,Bool,Nat,Unit,Nat,partial_first(),infinite_second()):
  Rel.of_converse_second_single(Bool,Bool,Nat,Unit,Nat,partial_first(),infinite_second(),partial_valid_rel(),infinite_valid_rel(),infinite_converse_single)

def recovered_unique() -> Core.UniqueIntermediate(Bool,Bool,Nat,Unit,Nat,partial_first(),infinite_second()):
  Rel.unique_of_injective(Bool,Bool,Nat,Unit,Nat,partial_first(),infinite_second(),partial_valid_rel(),infinite_valid_rel(),first_sufficient())

# [proof->req~span-examples~1]
def no_true_source(+b: Bool, red: Raw.Red(Bool,Bool,Unit,partial_first(),True{},b)) -> Empty:
  match red:
    case (x,(es,et)):
      GraphFixture.false_true(es)

def infinite_path(+n: Nat) -> Core.Pullback<Bool,Bool,Nat,Unit,Nat,partial_first(),infinite_second()>:
  Core.Pullback{Unit{},n,{==}}

def infinite_index(+n: Nat) -> Nat:
  Core.second(Bool,Bool,Nat,Unit,Nat,partial_first(),infinite_second(),infinite_path(n))

# [proof->req~span-examples~1]
def empty_composite(p: Core.Pullback<Unit,Bool,Unit,Unit,Unit,Paths.empty_first(),Paths.empty_second()>) -> Empty:
  match p:
    case Core.Pullback{x,y,eq}:
      GraphFixture.false_true(eq)

def main() -> List<&2,Nat>:
  [GraphFixture.bool_tag(candidate_value(False{})),GraphFixture.bool_tag(candidate_value(True{})),infinite_index(5n)]
