import Base
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../admitted/Pair.bend as Pair
import ../admitted/Span.bend as Ends
import ../admitted/Composition.bend as Comp
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ../inclusion/Inclusion.bend as Inclusion
import ../inclusion/Fixture.bend as Included
import ../predicates/TwoSupport.bend as Two
import ./Family.bend as Family
import ./Meaning.bend as Meaning
import ./Transport.bend as Transport

# Bool presents the two member indices; source and link carriers stay separate.
def Units(i: Bool) -> Data:
  Unit

def Bools(i: Bool) -> Data:
  Bool

def Empties(i: Bool) -> Data:
  Empty

def partition() -> Family.Code<Bool,Bool,Units,Bools,Bools>:
  Family.Code{i => h => Unit{},i => h => i,i => h => h}

def partition_valid() -> Family.Valid(Bool,Bool,Units,Bools,Bools,partition()):
  i => ((h => (Unit{},{==}),h => (i,{==})),
    (Fn.realize_identity(Bool),h => k => same => Ends.Ends{{==},{==}}))

# [proof->req~predicate-cover~1]
def partition_cover() -> Meaning.Cover(Bool,Bool,Units,Bools,Bools,partition()):
  b => (b,(False{},{==}))

# [proof->req~predicate-disjointness~1]
def partition_disjoint() -> Meaning.Disjoint(Bool,Bool,Units,Bools,Bools,partition()):
  i => j => h => k => same => same

# Parallel links are genuinely distinct keys, not duplicate supports of one key.
# [proof->req~predicate-examples~1]
def partition_bag(+i: Bool, injective: Key.Injective(Unit,Bool,Bool,Bool,
                    Family.member(Bool,Bool,Units,Bools,Bools,partition(),i),Family.key(Bool,Bool,Units,Bools,Bools,partition(),i))) -> Empty:
  Logic.false_true(injective(False{},True{},Ends.Ends{{==},{==}}))

def Target() -> Data:
  Pair.LinkPair<Bool,Nat>

def Bag() -> Data:
  Pair.LinkPair<Nat,Bool>

def Bags(i: Bool) -> Data:
  Bag()

def bag_target(+i: Bool, h: Bag()) -> Target():
  match h:
    case Pair.LinkPair{n,copy}:
      Pair.LinkPair{i,n}

def bag_partition() -> Family.Code<Bool,Target(),Units,Bags,Bags>:
  Family.Code{i => h => Unit{},i => h => bag_target(i,h),i => h => h}

def bag_valid() -> Family.Valid(Bool,Target(),Units,Bags,Bags,bag_partition()):
  i => ((h => (Unit{},{==}),h => (bag_target(i,h),{==})),
    (Fn.realize_identity(Bag()),h => k => same => Ends.Ends{{==},Equal.cong(Bag(),Target(),bag_target(i),h,k,same)}))

# [proof->req~predicate-cover~1]
def bag_cover_at(+b: Target()) -> Meaning.At(Bool,Target(),Units,Bags,Bags,bag_partition(),b):
  match b:
    case Pair.LinkPair{i,n}:
      (i,(Pair.LinkPair{n,False{}},{==}))

def bag_cover() -> Meaning.Cover(Bool,Target(),Units,Bags,Bags,bag_partition()):
  bag_cover_at

def bag_indices(+i: Bool, +j: Bool, +h: Bag(), +k: Bag(),
                 same: Family.TargetSame(Bool,Target(),Units,Bags,Bags,bag_partition(),i,j,h,k)) -> {i == j : Bool}:
  match h k:
    case Pair.LinkPair{n,copy} Pair.LinkPair{m,copy2}:
      Equal.cong(Target(),Bool,Pair.left(Bool,Nat),Pair.LinkPair{i,n},Pair.LinkPair{j,m},same)

# [proof->req~predicate-disjointness~1]
def bag_disjoint() -> Meaning.Disjoint(Bool,Target(),Units,Bags,Bags,bag_partition()):
  bag_indices

def transported_bag_cover() -> Meaning.Cover(Bool,Target(),Units,Bags,Bags,bag_partition()):
  Transport.cover_forward(Bool,Target(),Units,Bags,Bags,Bags,Bags,bag_partition(),bag_partition(),
    Transport.refl(Bool,Target(),Units,Bags,Bags,bag_partition()),bag_cover())

def transported_bag_disjoint() -> Meaning.Disjoint(Bool,Target(),Units,Bags,Bags,bag_partition()):
  Transport.disjoint_forward(Bool,Target(),Units,Bags,Bags,Bags,Bags,bag_partition(),bag_partition(),
    Transport.refl(Bool,Target(),Units,Bags,Bags,bag_partition()),bag_disjoint())

# [proof->req~predicate-examples~1]
def bag_not_set(+i: Bool, +n: Nat, injective: Key.Injective(Unit,Target(),Bag(),Bag(),
                  Family.member(Bool,Target(),Units,Bags,Bags,bag_partition(),i),Family.key(Bool,Target(),Units,Bags,Bags,bag_partition(),i))) -> Empty:
  Logic.false_true(Equal.cong(Bag(),Bool,Pair.right(Nat,Bool),Pair.LinkPair{n,False{}},Pair.LinkPair{n,True{}},
    injective(Pair.LinkPair{n,False{}},Pair.LinkPair{n,True{}},Ends.Ends{{==},{==}})))

def repeated() -> Family.Code<Bool,Unit,Units,Units,Units>:
  Family.Code{i => h => h,i => h => h,i => h => h}

def repeated_valid() -> Family.Valid(Bool,Unit,Units,Units,Units,repeated()):
  i => Support.unit_valid()

# [proof->req~predicate-examples~1]
def repeated_inclusion(+i: Bool) -> Inclusion.Inclusion(Unit,Unit,Unit,Unit,Unit,
    Family.member(Bool,Unit,Units,Units,Units,repeated(),i),Family.key(Bool,Unit,Units,Units,Units,repeated(),i),Fn.identity(Unit),Fn.identity(Unit)):
  Included.identity(Unit)

def repeated_cover() -> Meaning.Cover(Bool,Unit,Units,Units,Units,repeated()):
  b => (False{},(b,{==}))

# Equal source objects do not excuse a shared target between distinct members.
# [proof->req~predicate-disjointness~1]
def repeated_rejected(disjoint: Meaning.Disjoint(Bool,Unit,Units,Units,Units,repeated())) -> Empty:
  Logic.false_true(disjoint(False{},True{},Unit{},Unit{},{==}))

def void_unit(e: Empty) -> Unit:
  match e:

def empty_family() -> Family.Code<Bool,Unit,Units,Empties,Empties>:
  Family.Code{i => h => void_unit(h),i => h => void_unit(h),i => h => h}

# [proof->req~predicate-examples~1]
def empty_disjoint() -> Meaning.Disjoint(Bool,Unit,Units,Empties,Empties,empty_family()):
  i => j => h => k => same => Logic.absurd({i == j : Bool},h)

def empty_result(result: Meaning.At(Bool,Unit,Units,Empties,Empties,empty_family(),Unit{})) -> Empty:
  match result:
    case (i,(h,target)):
      h

def empty_not_cover(cover: Meaning.Cover(Bool,Unit,Units,Empties,Empties,empty_family())) -> Empty:
  empty_result(cover(Unit{}))

def ZeroUnits(i: Empty) -> Data:
  Unit

def ZeroLinks(i: Empty) -> Data:
  Empty

def zero_family() -> Family.Code<Empty,Unit,ZeroUnits,ZeroLinks,ZeroLinks>:
  Family.Code{i => h => void_unit(h),i => h => void_unit(h),i => h => h}

def zero_empty_family() -> Family.Code<Empty,Empty,ZeroUnits,ZeroLinks,ZeroLinks>:
  Family.Code{i => h => void_unit(h),i => h => h,i => h => h}

# [proof->req~predicate-examples~1]
def zero_disjoint() -> Meaning.Disjoint(Empty,Unit,ZeroUnits,ZeroLinks,ZeroLinks,zero_family()):
  Meaning.zero_disjoint(Unit,ZeroUnits,ZeroLinks,ZeroLinks,zero_family())

def zero_not_cover(cover: Meaning.Cover(Empty,Unit,ZeroUnits,ZeroLinks,ZeroLinks,zero_family())) -> Empty:
  Meaning.zero_to_empty(Unit,ZeroUnits,ZeroLinks,ZeroLinks,zero_family(),cover)(Unit{})

def zero_empty_cover() -> Meaning.Cover(Empty,Empty,ZeroUnits,ZeroLinks,ZeroLinks,zero_empty_family()):
  Meaning.zero_of_empty(Empty,ZeroUnits,ZeroLinks,ZeroLinks,zero_empty_family(),b => b)

# Each finite observation family has one link in each member. Source endpoints
# are retained so the forbidden source-inequality exception can be challenged.
def singleton_family(+s0: Bool, +s1: Bool, +t0: Bool, +t1: Bool) -> Family.Code<Bool,Bool,Bools,Units,Units>:
  Family.Code{i => h => Two.pick(s0,s1,i),i => h => Two.pick(t0,t1,i),i => h => h}

def singleton_valid(+s0: Bool, +s1: Bool, +t0: Bool, +t1: Bool) ->
    Family.Valid(Bool,Bool,Bools,Units,Units,singleton_family(s0,s1,t0,t1)):
  i => ((h => (Two.pick(s0,s1,i),{==}),h => (Two.pick(t0,t1,i),{==})),
    (Fn.realize_identity(Unit),h => k => same => Ends.Ends{{==},{==}}))

def different_targets(+t0: Bool, +t1: Bool, different: {Bool.not(Two.equal(t0,t1)) == True{} : Bool}, same: {t0 == t1 : Bool}) -> Empty:
  match t0 t1:
    case False{} False{}:
      Logic.false_true(different)
    case False{} True{}:
      Logic.false_true(same)
    case True{} False{}:
      Logic.false_true(Equal.sym(Bool,True{},False{},same))
    case True{} True{}:
      Logic.false_true(different)

def singleton_distinct(+s0: Bool, +s1: Bool, +t0: Bool, +t1: Bool, accepted: {Bool.not(Two.equal(t0,t1)) == True{} : Bool},
                        +i: Bool, +j: Bool, +h: Unit, +k: Unit,
                        same: Family.TargetSame(Bool,Bool,Bools,Units,Units,singleton_family(s0,s1,t0,t1),i,j,h,k)) -> {i == j : Bool}:
  match i j:
    case False{} False{}:
      {==}
    case False{} True{}:
      Logic.absurd({False{} == True{} : Bool},different_targets(t0,t1,accepted,same))
    case True{} False{}:
      Logic.absurd({True{} == False{} : Bool},different_targets(t0,t1,accepted,Equal.sym(Bool,t1,t0,same)))
    case True{} True{}:
      {==}

def checker_sound(+s0: Bool, +s1: Bool, +t0: Bool, +t1: Bool, accepted: {Bool.not(Two.equal(t0,t1)) == True{} : Bool}) ->
    Meaning.Disjoint(Bool,Bool,Bools,Units,Units,singleton_family(s0,s1,t0,t1)):
  i => j => h => k => same => singleton_distinct(s0,s1,t0,t1,accepted,i,j,h,k,same)

def checker_complete(+s0: Bool, +s1: Bool, +t0: Bool, +t1: Bool,
                       disjoint: Meaning.Disjoint(Bool,Bool,Bools,Units,Units,singleton_family(s0,s1,t0,t1))) ->
    {Bool.not(Two.equal(t0,t1)) == True{} : Bool}:
  match t0 t1:
    case False{} False{}:
      Logic.absurd({False{} == True{} : Bool},Logic.false_true(disjoint(False{},True{},Unit{},Unit{},{==})))
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      Logic.absurd({False{} == True{} : Bool},Logic.false_true(disjoint(False{},True{},Unit{},Unit{},{==})))

# Mutation wrongly permits overlap whenever the two source values are equal.
def candidate(s0: Bool, s1: Bool, t0: Bool, t1: Bool) -> Bool:
  Bool.not(Two.equal(t0,t1))

def read_partition(-b: Bool, result: Meaning.At(Bool,Bool,Units,Bools,Bools,partition(),b)) -> Bool:
  match result:
    case (i,(h,target)):
      i

def partition_index(+b: Bool) -> Bool:
  read_partition(b,partition_cover()(b))

def read_bag_index(-b: Target(), result: Meaning.At(Bool,Target(),Units,Bags,Bags,bag_partition(),b)) -> Bool:
  match result:
    case (i,(h,target)):
      i

def read_bag_link(-b: Target(), result: Meaning.At(Bool,Target(),Units,Bags,Bags,bag_partition(),b)) -> Bag():
  match result:
    case (i,(h,target)):
      h

def infinite_member(+n: Nat) -> Bool:
  read_bag_index(Pair.LinkPair{True{},n},transported_bag_cover()(Pair.LinkPair{True{},n}))

def infinite_link(+n: Nat) -> Nat:
  Pair.left(Nat,Bool,read_bag_link(Pair.LinkPair{True{},n},transported_bag_cover()(Pair.LinkPair{True{},n})))

def main() -> List<&2,Nat>:
  [Logic.bool_tag(candidate(False{},False{},False{},False{})),
   Logic.bool_tag(candidate(False{},True{},False{},False{})),
   Logic.bool_tag(candidate(False{},False{},False{},True{})),
   Logic.bool_tag(candidate(False{},True{},False{},True{})),
   Logic.bool_tag(partition_index(False{})),Logic.bool_tag(partition_index(True{})),
   Logic.bool_tag(infinite_member(5n)),infinite_link(5n)]
