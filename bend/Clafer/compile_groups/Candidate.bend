import Base
import ./Source.bend as Source
import ../structural_semantics/Structural.bend as Structural
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# Parametric group witness configurations (mirroring Clafer.Compile.GroupExamples,
# GroupOverlapExamples, and EmptyGroupExamples):
# 1. Objects(k) = Either<&2,&2,Index.At(3n),Index.At(k)>:
#    - Inl{s0}: Sing root object
#    - Inl{s1}: B / A context object
#    - Inl{s2}: Target shared reference object
#    - Inr{j}:  k distinct child-head occurrences under B (Inl{s1}), all dereferencing
#               to the single shared Target object Inl{s2}.
# 2. overlap_config(+share_identity: Bool) over Objects(2n):
#    - True{}:  own child2 and inherited child6 both contain the SAME ambient object
#               Inr{0} under Inl{s1}, so ambient union cardinality is 1 and xor holds.
#    - False{}: own child2 contains Inr{0} while inherited child6 contains distinct
#               Inr{1} under Inl{s1}; own-only count, target count, and individual 0..1
#               optional head multiplicities all still pass, while ambient union
#               cardinality is 2 and xor rejects it!
# 3. empty_config(+inhabited: Bool) over Unit for zero-arrow concrete groups.

def s0() -> Index.At(3n):
  Index.ZeroIndex{}

def s1() -> Index.At(3n):
  Index.NextIndex{Index.ZeroIndex{}}

def s2() -> Index.At(3n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def Objects(k: Nat) -> Data:
  Either<&2,&2,Index.At(3n),Index.At(k)>

def obj_root(k: Nat) -> Objects(k):
  Inl{s0()}

def obj_ctx(k: Nat) -> Objects(k):
  Inl{s1()}

def obj_target(k: Nat) -> Objects(k):
  Inl{s2()}

def obj_child(-k: Nat, j: Index.At(k)) -> Objects(k):
  Inr{j}

def const_unit(-A: Data, +a: A, u: Unit) -> A:
  match u:
    case Unit{}: a

def empty_fn(-A: Data, e: Empty) -> A:
  Index.absurd(A,e)

def singleton_vcode(-A: Data, +a: A) -> Vertex.Code<A>:
  Vertex.Code{Unit,Fn.Code{const_unit(A,a)}}

def empty_vcode(-A: Data) -> Vertex.Code<A>:
  Vertex.Code{Empty,Fn.Code{empty_fn(A)}}

type SlotHit<-k: Nat, -which: Finite.Vec(Index.At(3n),k), -slot: Index.At(3n)> is Data:
  SlotHit{
    +idx: Index.At(k),
    +eq: {Finite.get(Index.At(3n),k,which,idx) == slot : Index.At(3n)}
  }

def hit_idx(-k: Nat, -which: Finite.Vec(Index.At(3n),k), -slot: Index.At(3n),
    h: SlotHit<k,which,slot>) -> Index.At(k):
  match h:
    case SlotHit{idx,eq}: idx

def hit_eq(-k: Nat, -which: Finite.Vec(Index.At(3n),k), -slot: Index.At(3n),
    +h: SlotHit<k,which,slot>) ->
    {Finite.get(Index.At(3n),k,which,hit_idx(k,which,slot,h)) == slot : Index.At(3n)}:
  match h:
    case SlotHit{idx,eq}: eq

def slot_head_obj(+k: Nat, -which: Finite.Vec(Index.At(3n),k), -slot: Index.At(3n),
    h: SlotHit<k,which,slot>) -> Objects(k):
  Inr{hit_idx(k,which,slot,h)}

def slot_contains_pair(+k: Nat, -which: Finite.Vec(Index.At(3n),k), -slot: Index.At(3n),
    h: SlotHit<k,which,slot>) -> Pair.LinkPair<Objects(k),Objects(k)>:
  Pair.LinkPair{obj_ctx(k),Inr{hit_idx(k,which,slot,h)}}

def slot_deref_pair(+k: Nat, -which: Finite.Vec(Index.At(3n),k), -slot: Index.At(3n),
    h: SlotHit<k,which,slot>) -> Pair.LinkPair<Objects(k),Objects(k)>:
  Pair.LinkPair{Inr{hit_idx(k,which,slot,h)},obj_target(k)}

def slot_head_vcode(+k: Nat, +which: Finite.Vec(Index.At(3n),k), +slot: Index.At(3n)) ->
    Vertex.Code<Objects(k)>:
  Vertex.Code{SlotHit<k,which,slot>,Fn.Code{h => slot_head_obj(k,which,slot,h)}}

def slot_contains_vcode(+k: Nat, +which: Finite.Vec(Index.At(3n),k), +slot: Index.At(3n)) ->
    Vertex.Code<Pair.LinkPair<Objects(k),Objects(k)>>:
  Vertex.Code{SlotHit<k,which,slot>,Fn.Code{h => slot_contains_pair(k,which,slot,h)}}

def slot_deref_vcode(+k: Nat, +which: Finite.Vec(Index.At(3n),k), +slot: Index.At(3n)) ->
    Vertex.Code<Pair.LinkPair<Objects(k),Objects(k)>>:
  Vertex.Code{SlotHit<k,which,slot>,Fn.Code{h => slot_deref_pair(k,which,slot,h)}}

# [impl->req~clafer-compile-groups~1]
def config(+k: Nat, +which: Finite.Vec(Index.At(3n),k)) ->
    Structural.Configuration<7n,Objects(k)>:
  +ep: Vertex.Code<Pair.LinkPair<Objects(k),Objects(k)>> =
    empty_vcode(Pair.LinkPair<Objects(k),Objects(k)>)
  Structural.Configuration{
    obj_root(k),
    Finite.Cell{singleton_vcode(Objects(k),obj_root(k)),
    Finite.Cell{singleton_vcode(Objects(k),obj_ctx(k)),
    Finite.Cell{slot_head_vcode(k,which,s0()),
    Finite.Cell{slot_head_vcode(k,which,s1()),
    Finite.Cell{singleton_vcode(Objects(k),obj_target(k)),
    Finite.Cell{singleton_vcode(Objects(k),obj_ctx(k)),
    Finite.Cell{slot_head_vcode(k,which,s2()),Unit{}}}}}}}},
    Finite.Cell{ep,
    Finite.Cell{singleton_vcode(Pair.LinkPair<Objects(k),Objects(k)>,Pair.LinkPair{obj_root(k),obj_ctx(k)}),
    Finite.Cell{slot_contains_vcode(k,which,s0()),
    Finite.Cell{slot_contains_vcode(k,which,s1()),
    Finite.Cell{singleton_vcode(Pair.LinkPair<Objects(k),Objects(k)>,Pair.LinkPair{obj_root(k),obj_target(k)}),
    Finite.Cell{ep,
    Finite.Cell{slot_contains_vcode(k,which,s2()),Unit{}}}}}}}},
    Finite.Cell{ep,
    Finite.Cell{ep,
    Finite.Cell{slot_deref_vcode(k,which,s0()),
    Finite.Cell{slot_deref_vcode(k,which,s1()),
    Finite.Cell{ep,
    Finite.Cell{ep,
    Finite.Cell{slot_deref_vcode(k,which,s2()),Unit{}}}}}}}}
  }

# Concrete child-distribution vectors for k = 0, 1, 2, 3, 4.
def which_0() -> Finite.Vec(Index.At(3n),0n):
  Unit{}

def which_1_own() -> Finite.Vec(Index.At(3n),1n):
  Finite.Cell{s0(),Unit{}}

def which_1_inh() -> Finite.Vec(Index.At(3n),1n):
  Finite.Cell{s2(),Unit{}}

def which_2_spread() -> Finite.Vec(Index.At(3n),2n):
  Finite.Cell{s0(),Finite.Cell{s1(),Unit{}}}

def which_2_same_decl() -> Finite.Vec(Index.At(3n),2n):
  Finite.Cell{s0(),Finite.Cell{s0(),Unit{}}}

def which_3_spread() -> Finite.Vec(Index.At(3n),3n):
  Finite.Cell{s0(),Finite.Cell{s1(),Finite.Cell{s2(),Unit{}}}}

def which_4_spread() -> Finite.Vec(Index.At(3n),4n):
  Finite.Cell{s0(),Finite.Cell{s1(),Finite.Cell{s2(),Finite.Cell{s0(),Unit{}}}}}

# Overlapping own (child2) + inherited (child6) head visibility over Objects(2n).
def i2_0() -> Index.At(2n):
  Index.ZeroIndex{}

def i2_1() -> Index.At(2n):
  Index.NextIndex{Index.ZeroIndex{}}

def overlap_inh_obj(+share_identity: Bool) -> Objects(2n):
  match share_identity:
    case True{}: Inr{i2_0()}
    case False{}: Inr{i2_1()}

def overlap_config(+share_identity: Bool) -> Structural.Configuration<7n,Objects(2n)>:
  +ep: Vertex.Code<Pair.LinkPair<Objects(2n),Objects(2n)>> =
    empty_vcode(Pair.LinkPair<Objects(2n),Objects(2n)>)
  +ev: Vertex.Code<Objects(2n)> = empty_vcode(Objects(2n))
  +own_obj: Objects(2n) = Inr{i2_0()}
  +inh_obj: Objects(2n) = overlap_inh_obj(share_identity)
  Structural.Configuration{
    obj_root(2n),
    Finite.Cell{singleton_vcode(Objects(2n),obj_root(2n)),
    Finite.Cell{singleton_vcode(Objects(2n),obj_ctx(2n)),
    Finite.Cell{singleton_vcode(Objects(2n),own_obj),
    Finite.Cell{ev,
    Finite.Cell{singleton_vcode(Objects(2n),obj_target(2n)),
    Finite.Cell{singleton_vcode(Objects(2n),obj_ctx(2n)),
    Finite.Cell{singleton_vcode(Objects(2n),inh_obj),Unit{}}}}}}}},
    Finite.Cell{ep,
    Finite.Cell{singleton_vcode(Pair.LinkPair<Objects(2n),Objects(2n)>,Pair.LinkPair{obj_root(2n),obj_ctx(2n)}),
    Finite.Cell{singleton_vcode(Pair.LinkPair<Objects(2n),Objects(2n)>,Pair.LinkPair{obj_ctx(2n),own_obj}),
    Finite.Cell{ep,
    Finite.Cell{singleton_vcode(Pair.LinkPair<Objects(2n),Objects(2n)>,Pair.LinkPair{obj_root(2n),obj_target(2n)}),
    Finite.Cell{ep,
    Finite.Cell{singleton_vcode(Pair.LinkPair<Objects(2n),Objects(2n)>,Pair.LinkPair{obj_ctx(2n),inh_obj}),Unit{}}}}}}}},
    Finite.Cell{ep,
    Finite.Cell{ep,
    Finite.Cell{singleton_vcode(Pair.LinkPair<Objects(2n),Objects(2n)>,Pair.LinkPair{own_obj,obj_target(2n)}),
    Finite.Cell{ep,
    Finite.Cell{ep,
    Finite.Cell{ep,
    Finite.Cell{singleton_vcode(Pair.LinkPair<Objects(2n),Objects(2n)>,Pair.LinkPair{inh_obj,obj_target(2n)}),Unit{}}}}}}}}
  }

def preserve_shared_identity() -> Bool:
  True{}

def selected_config() -> Structural.Configuration<7n,Objects(2n)>:
  overlap_config(preserve_shared_identity())

# Zero-arrow 1-declaration configuration over Unit (Clafer.Compile.EmptyGroupExamples).
def empty_head_vcode(+inhabited: Bool) -> Vertex.Code<Unit>:
  match inhabited:
    case False{}: empty_vcode(Unit)
    case True{}: singleton_vcode(Unit,Unit{})

def empty_config(+inhabited: Bool) -> Structural.Configuration<1n,Unit>:
  Structural.Configuration{
    Unit{},
    Finite.Cell{empty_head_vcode(inhabited),Unit{}},
    Finite.Cell{empty_vcode(Pair.LinkPair<Unit,Unit>),Unit{}},
    Finite.Cell{empty_vcode(Pair.LinkPair<Unit,Unit>),Unit{}}
  }
