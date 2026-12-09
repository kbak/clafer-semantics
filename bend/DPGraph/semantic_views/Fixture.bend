import Base
import ./Span.bend as Span
import ./Candidate.bend as Candidate
import ./Arrow.bend as Arrow
import ./Realization.bend as Realization
import ./Original.bend as Original
import ../ambient/Arrow.bend as RawArrow
import ../admitted/Span.bend as Ends
import ../semantic/Function.bend as Fn
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../span/Iso.bend as Iso
import ../span/Fixture.bend as Old
import ../ambient/Vertex.bend as Vertex
import ../support/Fixture.bend as Support

def constant(-H: Data,+target: Bool) -> Span.Code<Bool>:
  Span.Code{H,Fn.Code{x => Span.Ends{False{},target}}}

def constant_live(-H: Data,+target: Bool) -> Span.Live(Bool,constant(H,target)):
  x => (Span.Ends{False{},target},{==})

def Subsingleton(-H: Data) -> Type:
  @+x: H -> @+y: H -> {x == y : H}

def transfer_subsingleton(-H: Data,-K: Data,+path: {H == K : Data},proof: Subsingleton(H)) -> Subsingleton(K):
  %path : Subsingleton(_)
  proof

# Distinct parallel original keys cannot be replaced by one original key.
# This refutes every head-equality witness, without any UIP premise.
# [proof->req~span-examples~1]
def parallel_distinct(proof: Span.Same(Bool,constant(Unit,False{}),constant(Bool,False{}))) -> Empty:
  match proof:
    case (head,ends): Logic.false_true(transfer_subsingleton(Unit,Bool,head,Support.unit_equal,False{},True{}))

# Changing the only link's endpoint is unequal for every head-equality witness.
# [proof->req~span-examples~1]
def endpoint_changed(proof: Span.Same(Bool,constant(Unit,False{}),constant(Unit,True{}))) -> Empty:
  match proof:
    case (head,ends): Logic.false_true(Equal.cong(Span.Ends<Bool>,Bool,Span.target(Bool),Span.Ends{False{},False{}},Span.Ends{False{},True{}},ends(Unit{})))

def ends(x: Bool) -> Span.Ends<Bool>:
  Span.Ends{False{},x}

def renamed_ends(x: Bool) -> Span.Ends<Bool>:
  Span.Ends{False{},Bool.not(x)}

def original() -> Span.Code<Bool>:
  Span.Code{Bool,Fn.Code{ends}}

def renamed() -> Span.Code<Bool>:
  Span.Code{Bool,Fn.Code{renamed_ends}}

def original_live() -> Span.Live(Bool,original()):
  x => (ends(Vertex.unbox(Bool,x)),{==})

def renamed_live() -> Span.Live(Bool,renamed()):
  x => (renamed_ends(Vertex.unbox(Bool,x)),{==})

def original_span() -> Raw.Code<Bool,Bool,Bool>:
  Raw.Code{Fn.Code{x => False{}},Fn.identity(Bool)}

def renamed_span() -> Raw.Code<Bool,Bool,Bool>:
  Raw.Code{Fn.Code{x => False{}},Fn.Code{Bool.not}}

# Relabeling can preserve the span up to isomorphism while changing the
# endpoint assigned to each fixed original link identity.
# [proof->req~span-examples~1]
def relabeling() -> Iso.Iso<Bool,Bool,Bool,Bool,original_span(),renamed_span()>:
  Iso.Iso{Fn.Code{Bool.not},Fn.Code{Bool.not},
    x => (Bool.not(x),({==},(Old.bool_involution(x),({==},Old.bool_involution(x))))),
    x => (Bool.not(x),({==},(Old.bool_involution(x),({==},{==}))))}

# This explicitly fixes the head witness to reflexivity. No theorem that
# arbitrary universe self-equalities are reflexive is asserted.
# [impl->req~span-representation~1]
def FixedOriginalEndpoints() -> Type:
  @+x: Bool -> {ends(x) == renamed_ends(Span.cast(Bool,Bool,{==},x)) : Span.Ends<Bool>}

# [proof->req~span-examples~1]
def relabeled_original_ids(proof: FixedOriginalEndpoints()) -> Empty:
  Logic.false_true(Equal.cong(Span.Ends<Bool>,Bool,Span.target(Bool),ends(False{}),renamed_ends(False{}),proof(False{})))

def point(+value: Bool) -> Vertex.Code<Bool>:
  Vertex.Code{Unit,Fn.Code{x => value}}

def point_valid(+value: Bool) -> Vertex.Valid(Bool,point(value)):
  Vertex.valid(Unit,Bool,Fn.Code{x => value},(x => (value,{==}),x => y => same => Support.unit_equal(x,y)))

def box_unit(+u: Vertex.Box<Unit>) -> {u == Vertex.Box{Unit{}} : Vertex.Box<Unit>}:
  match u:
    case Vertex.Box{Unit{}}: {==}

def raw_singleton(-H: Data) -> RawArrow.Code<Bool>:
  RawArrow.Code{point(False{}),point(False{}),H,Unit,Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{Unit{}}}},Fn.Code{x => Unit{}}}

def raw_singleton_valid(-H: Data) -> RawArrow.Valid(Bool,raw_singleton(H)):
  RawArrow.admit(Bool,point(False{}),point(False{}),H,Unit,Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{Unit{}}}},Fn.Code{x => Unit{}},point_valid(False{}),point_valid(False{}),
    ((x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{Unit{}},{==})),(x => (Unit{},{==}),x => y => same => Ends.Ends{{==},{==}})))

def singleton_map(-H: Data) -> Fn.Code<RawArrow.Head(Bool,raw_singleton(H)),Span.Head(Bool,constant(Unit,False{}))>:
  Fn.Code{x => Vertex.Box{Unit{}}}

# The realization covers the actual fixed Unit identity. There may be any
# inhabited support carrier, and every support retains that same original key.
# [proof->req~span-examples~1]
def singleton_realization(-H: Data,+witness: H) -> Realization.Valid<Bool,raw_singleton(H),constant(Unit,False{}),singleton_map(H)>:
  Realization.Valid{x => (Vertex.Box{Unit{}},{==}),
    h => (Vertex.Box{witness},box_unit(h)),
    x => y => same => {==},x => y => same => {==},x => {==}}

def singleton(-H: Data) -> Arrow.Code<Bool>:
  Arrow.Code{raw_singleton(H),constant(Unit,False{}),singleton_map(H)}

# [proof->req~span-examples~1]
def singleton_admitted(-H: Data,+witness: H) -> Arrow.Valid(Bool,singleton(H)):
  (raw_singleton_valid(H),singleton_realization(H,witness))

# [proof->req~span-examples~1]
def duplicate_equal() -> Arrow.Same(Bool,singleton(Unit),singleton(Bool)):
  ((Vertex.refl(Bool,point(False{})),Vertex.refl(Bool,point(False{}))),Span.refl(Bool,constant(Unit,False{})))

def raw_parallel() -> RawArrow.Code<Bool>:
  RawArrow.Code{point(False{}),point(False{}),Bool,Bool,Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{Unit{}}}},Fn.identity(Bool)}

def raw_parallel_valid() -> RawArrow.Valid(Bool,raw_parallel()):
  RawArrow.admit(Bool,point(False{}),point(False{}),Bool,Bool,Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{Unit{}}}},Fn.identity(Bool),point_valid(False{}),point_valid(False{}),
    ((x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{Unit{}},{==})),(x => (x,{==}),x => y => same => Ends.Ends{{==},{==}})))

def parallel_map() -> Fn.Code<RawArrow.Head(Bool,raw_parallel()),Span.Head(Bool,constant(Bool,False{}))>:
  Fn.identity(Vertex.Box<Bool>)

def parallel() -> Arrow.Code<Bool>:
  Arrow.Code{raw_parallel(),constant(Bool,False{}),parallel_map()}

# [proof->req~span-examples~1]
def parallel_admitted() -> Arrow.Valid(Bool,parallel()):
  (raw_parallel_valid(),Realization.Valid{x => (x,{==}),h => (h,{==}),
    x => y => same => Vertex.box_equal(Bool,x,y,Equal.cong(Vertex.Box<Bool>,Bool,Vertex.unbox(Bool),Vertex.Box{Vertex.unbox(Bool,x)},Vertex.Box{Vertex.unbox(Bool,y)},same)),
    x => y => same => Equal.cong(Vertex.Box<Bool>,Vertex.Box<Bool>,h => Vertex.Box{Vertex.unbox(Bool,h)},x,y,same),x => {==}})

def collapse() -> Fn.Code<RawArrow.Head(Bool,raw_parallel()),Span.Head(Bool,constant(Unit,False{}))>:
  Fn.Code{x => Vertex.Box{Unit{}}}

# A support realization may collapse duplicate supports, but never different
# original keys, even when both endpoints coincide.
# [proof->req~span-examples~1]
def collapse_rejected(valid: Realization.Valid<Bool,raw_parallel(),constant(Unit,False{}),collapse()>) -> Empty:
  Logic.false_true(Equal.cong(Vertex.Box<Bool>,Bool,Vertex.unbox(Bool),Vertex.Box{False{}},Vertex.Box{True{}},
    Realization.keys_backward(Bool,raw_parallel(),constant(Unit,False{}),collapse(),valid,Vertex.Box{False{}},Vertex.Box{True{}},{==})))

def original_constant(-H: Data) -> Raw.Code<Vertex.Box<Unit>,Vertex.Box<Unit>,H>:
  Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{Unit{}}}}

# Empty and infinite link carriers use the same exact constructor, with no
# enumeration, inhabitance, or decidable-equality premise.
# [proof->req~span-examples~1]
def arbitrary_original(-H: Data) -> Arrow.Valid(Bool,Original.code(Bool,point(False{}),point(False{}),H,original_constant(H))):
  Original.valid(Bool,point(False{}),point(False{}),H,original_constant(H),point_valid(False{}),point_valid(False{}),
    (x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{Unit{}},{==})))

# [proof->req~span-examples~1]
def empty_original() -> Arrow.Valid(Bool,Original.code(Bool,point(False{}),point(False{}),Empty,original_constant(Empty))):
  arbitrary_original(Empty)

# [proof->req~span-examples~1]
def infinite_original() -> Arrow.Valid(Bool,Original.code(Bool,point(False{}),point(False{}),Nat,original_constant(Nat))):
  arbitrary_original(Nat)

def missing_map() -> Fn.Code<RawArrow.Head(Bool,raw_singleton(Unit)),Span.Head(Bool,constant(Bool,False{}))>:
  Fn.Code{x => Vertex.Box{False{}}}

def missed_finish(result: &support: RawArrow.Head(Bool,raw_singleton(Unit)) -> Fn.At(RawArrow.Head(Bool,raw_singleton(Unit)),Span.Head(Bool,constant(Bool,False{})),missing_map(),support,Vertex.Box{True{}})) -> Empty:
  match result:
    case (support,same): Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Vertex.Box<Bool>,Bool,Vertex.unbox(Bool),Vertex.Box{True{}},Vertex.Box{False{}},same)))

# A view may not invent an original identity that has no support witness.
# [proof->req~span-examples~1]
def missed_key_rejected(valid: Realization.Valid<Bool,raw_singleton(Unit),constant(Bool,False{}),missing_map()>) -> Empty:
  missed_finish(Realization.preimage(Bool,raw_singleton(Unit),constant(Bool,False{}),missing_map(),valid,Vertex.Box{True{}}))

def box_unit_equal(+x: Vertex.Box<Unit>,+y: Vertex.Box<Unit>) -> {x == y : Vertex.Box<Unit>}:
  Vertex.box_equal(Unit,x,y,Support.unit_equal(Vertex.unbox(Unit,x),Vertex.unbox(Unit,y)))

# The accepted semantic equality above is strictly more general than raw
# presentation equality: the raw support carriers really are different.
# [proof->req~span-examples~1]
def duplicate_raw_different(same: {singleton(Unit) == singleton(Bool) : Arrow.Code<Bool>}) -> Empty:
  Logic.false_true(Equal.cong(Vertex.Box<Bool>,Bool,Vertex.unbox(Bool),Vertex.Box{False{}},Vertex.Box{True{}},
    transfer_subsingleton(Vertex.Box<Unit>,Vertex.Box<Bool>,Equal.cong(Arrow.Code<Bool>,Data,a => RawArrow.Head(Bool,Arrow.raw(Bool,a)),singleton(Unit),singleton(Bool),same),box_unit_equal,Vertex.Box{False{}},Vertex.Box{True{}})))
