import Base
import ./Source.bend as Source
import ../structural_semantics/Structural.bend as Structural
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Realization.bend as R
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# Concrete candidate configurations and integer realization for #390
# (Clafer.Compile.ConstraintMeaning, SoSyM §6.2.2–5, B.4–B.5, Appendix D.4):
#
# Universe U_of(include_item) = Either<Index.At(1 + AtomRest(include_item)), Z.Integer>:
#   - True{}:  atoms o0_true (Sing) and o1_true (Item/Base), plus all Z.Integer via Inr.
#   - False{}: atom  o0_false (Sing), plus all Z.Integer via Inr (no orphaned atom,
#              so Rooted and full InhCore.Satisfies hold for BOTH True{} and False{}!).
#
# Integer realization integers_of(b) : R.Code<U_of(b)>:
#   - encode(n) = Inr{n}, decode(Inl{_}) = 0, decode(Inr{n}) = n.
#   - R.Valid(U_of(b), integers_of(b)) holds constructively (integers_valid_of).
#   - R.domain(U_of(b), integers_of(b)) = Vertex.Code{Z.Integer, encode}.
#
# Preorder declaration slots matching Source.ast():
#   0: Source.d_sing() -> head {o0},        contains {}
#   1: Source.d_int()  -> head R.domain,    contains {(o0, Inr{n}) | n : Z.Integer}
#   2: Source.d_item() -> head {o1} or {},  contains {(o0, o1)} or {}
#   3: Source.d_base() -> head {o1} or {},  contains {}
#   all deref empty.
#
# Single-site mutation target: flipping `include_item()` from `True{}` to `False{}`
# preserves full InhCore.Satisfies (Typed, Rooted, LocalConditions, Abstracts,
# Groups, DeclarationDisjoint) and Admissible, while breaking authored constraint
# q0 (`some (this . e_head0)`) and whole-model satisfaction.
#
# Fixed non-admissible witness `bad_int_config()` over U_true():
#   Same as config(True{}) except head(d_int) = {} and contains(d_int) = {}.
#   Structurally local-valid (d_int has mult 0..*), but NOT Admissible because
#   head(d_int) = {} != R.domain(U_true(), integers_true()).

# ============================================================================
# 1. Generic vertex-code helpers
# ============================================================================

def const_unit(-A: Data, +a: A, u: Unit) -> A:
  match u:
    case Unit{}: a

def empty_fn(-A: Data, e: Empty) -> A:
  Index.absurd(A,e)

def singleton_vcode(-A: Data, +a: A) -> Vertex.Code<A>:
  Vertex.Code{Unit,Fn.Code{const_unit(A,a)}}

def empty_vcode(-A: Data) -> Vertex.Code<A>:
  Vertex.Code{Empty,Fn.Code{empty_fn(A)}}

def singleton_pair_vcode(-A: Data, +p: A, +x: A) -> Vertex.Code<Pair.LinkPair<A,A>>:
  singleton_vcode(Pair.LinkPair<A,A>,Pair.LinkPair{p,x})

# ============================================================================
# 2. Parametric ambient universe, atoms, and valid integer realization
# ============================================================================

def AtomRest(b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

def U_of(b: Bool) -> Data:
  Either<&2,&2,Index.At(1n+AtomRest(b)),Z.Integer>

def U_true() -> Data:
  U_of(True{})

def U_false() -> Data:
  U_of(False{})

# Single-site mutation target for bend/compile_constraint_meaning.py.
# [impl->req~clafer-constraint-preservation~1]
def include_item() -> Bool:
  True{}

def U() -> Data:
  U_of(include_item())

def o0_of(-b: Bool) -> U_of(b):
  Inl{Index.ZeroIndex{}}

def o0_true() -> U_true():
  Inl{Index.ZeroIndex{}}

def o1_true() -> U_true():
  Inl{Index.NextIndex{Index.ZeroIndex{}}}

def o0_false() -> U_false():
  Inl{Index.ZeroIndex{}}

def o0() -> U():
  o0_of(include_item())

def int_obj_of(-b: Bool, n: Z.Integer) -> U_of(b):
  Inr{n}

def int_obj(n: Z.Integer) -> U():
  Inr{n}

def encode_int_of(-b: Bool, n: Z.Integer) -> U_of(b):
  Inr{n}

def decode_int_of(-b: Bool, x: U_of(b)) -> Z.Integer:
  match x:
    case Inl{a}: Z.Nonnegative{0n}
    case Inr{n}: n

# [impl->req~clafer-constraint-preservation~1]
def integers_of(-b: Bool) -> R.Code<U_of(b)>:
  R.Code{Fn.Code{encode_int_of(b)},Fn.Code{decode_int_of(b)}}

def integers_true() -> R.Code<U_true()>:
  integers_of(True{})

def integers_false() -> R.Code<U_false()>:
  integers_of(False{})

def integers() -> R.Code<U()>:
  integers_of(include_item())

def encode_live_of(-b: Bool) -> Fn.Realizes(Z.Integer,U_of(b),R.encoding(U_of(b),integers_of(b))):
  n => (Inr{n},{==})

def decode_live_of(-b: Bool) -> Fn.Realizes(U_of(b),Z.Integer,R.decoding(U_of(b),integers_of(b))):
  x => (decode_int_of(b,x),{==})

def integers_inverse_of(-b: Bool) -> R.Inverse(U_of(b),integers_of(b)):
  n => {==}

# [proof->req~clafer-constraint-preservation~1]
def integers_valid_of(-b: Bool) -> R.Valid(U_of(b),integers_of(b)):
  ((encode_live_of(b),R.injective(U_of(b),integers_of(b),integers_inverse_of(b),integers_inverse_of(b))),
   (decode_live_of(b),integers_inverse_of(b)))

def integers_valid_true() -> R.Valid(U_true(),integers_true()):
  integers_valid_of(True{})

def integers_valid_false() -> R.Valid(U_false(),integers_false()):
  integers_valid_of(False{})

def integers_valid() -> R.Valid(U(),integers()):
  integers_valid_of(include_item())

# ============================================================================
# 3. Discrimination and injectivity helpers on U_of(b)
# ============================================================================

def is_inr_of(-b: Bool, x: U_of(b)) -> Bool:
  match x:
    case Inl{a}: False{}
    case Inr{n}: True{}

def atom_neq_int_of(-b: Bool, -a: Index.At(1n+AtomRest(b)), -n: Z.Integer,
    eq: {Inl{a} == Inr{n} : U_of(b)}) -> Empty:
  Logic.false_true(Equal.cong(U_of(b),Bool,is_inr_of(b),Inl{a},Inr{n},eq))

def int_neq_atom_of(-b: Bool, -n: Z.Integer, -a: Index.At(1n+AtomRest(b)),
    eq: {Inr{n} == Inl{a} : U_of(b)}) -> Empty:
  atom_neq_int_of(b,a,n,Equal.sym(U_of(b),Inr{n},Inl{a},eq))

def inr_inj_of(-b: Bool, +m: Z.Integer, +n: Z.Integer,
    eq: {Inr{m} == Inr{n} : U_of(b)}) -> {m == n : Z.Integer}:
  Equal.cong(U_of(b),Z.Integer,decode_int_of(b),Inr{m},Inr{n},eq)

def is_o1_true(x: U_true()) -> Bool:
  match x:
    case Inl{Index.ZeroIndex{}}: False{}
    case Inl{Index.NextIndex{Index.ZeroIndex{}}}: True{}
    case Inl{Index.NextIndex{Index.NextIndex{emp}}}: Index.absurd(Bool,emp)
    case Inr{n}: False{}

def o0_neq_o1_true(eq: {o0_true() == o1_true() : U_true()}) -> Empty:
  Logic.false_true(Equal.cong(U_true(),Bool,is_o1_true,o0_true(),o1_true(),eq))

def o1_neq_o0_true(eq: {o1_true() == o0_true() : U_true()}) -> Empty:
  o0_neq_o1_true(Equal.sym(U_true(),o1_true(),o0_true(),eq))

# ============================================================================
# 4. Parametric configuration config(include_item), selected_config, bad_int_config
# ============================================================================

def int_contains_emb(-b: Bool, n: Z.Integer) -> Pair.LinkPair<U_of(b),U_of(b)>:
  Pair.LinkPair{o0_of(b),Inr{n}}

def int_contains_of(-b: Bool) -> Vertex.Code<Pair.LinkPair<U_of(b),U_of(b)>>:
  Vertex.Code{Z.Integer,Fn.Code{int_contains_emb(b)}}

def int_contains_emb_inj(-b: Bool, +m: Z.Integer, +n: Z.Integer,
    eq: {int_contains_emb(b,m) == int_contains_emb(b,n) : Pair.LinkPair<U_of(b),U_of(b)>}) ->
    {m == n : Z.Integer}:
  Equal.cong(Pair.LinkPair<U_of(b),U_of(b)>,Z.Integer,
    p => decode_int_of(b,Pair.right(U_of(b),U_of(b),p)),
    int_contains_emb(b,m),int_contains_emb(b,n),eq)

# [proof->req~clafer-constraint-preservation~1]
def int_contains_valid_of(-b: Bool) ->
    Vertex.Valid(Pair.LinkPair<U_of(b),U_of(b)>,int_contains_of(b)):
  Vertex.valid(Z.Integer,Pair.LinkPair<U_of(b),U_of(b)>,Fn.Code{int_contains_emb(b)},
    (n => (int_contains_emb(b,n),{==}),int_contains_emb_inj(b)))

def item_head(+include_item: Bool) -> Vertex.Code<U_of(include_item)>:
  match include_item:
    case True{}: singleton_vcode(U_true(),o1_true())
    case False{}: empty_vcode(U_false())

def item_contains(+include_item: Bool) -> Vertex.Code<Pair.LinkPair<U_of(include_item),U_of(include_item)>>:
  match include_item:
    case True{}: singleton_pair_vcode(U_true(),o0_true(),o1_true())
    case False{}: empty_vcode(Pair.LinkPair<U_false(),U_false()>)

def heads_vec(+include_item: Bool) -> Finite.Vec(Vertex.Code<U_of(include_item)>,4n):
  Finite.Cell{singleton_vcode(U_of(include_item),o0_of(include_item)),
  Finite.Cell{R.domain(U_of(include_item),integers_of(include_item)),
  Finite.Cell{item_head(include_item),
  Finite.Cell{item_head(include_item),Unit{}}}}}

def contains_vec(+include_item: Bool) ->
    Finite.Vec(Vertex.Code<Pair.LinkPair<U_of(include_item),U_of(include_item)>>,4n):
  Finite.Cell{empty_vcode(Pair.LinkPair<U_of(include_item),U_of(include_item)>),
  Finite.Cell{int_contains_of(include_item),
  Finite.Cell{item_contains(include_item),
  Finite.Cell{empty_vcode(Pair.LinkPair<U_of(include_item),U_of(include_item)>),Unit{}}}}}

def deref_vec(-b: Bool) ->
    Finite.Vec(Vertex.Code<Pair.LinkPair<U_of(b),U_of(b)>>,4n):
  Finite.Cell{empty_vcode(Pair.LinkPair<U_of(b),U_of(b)>),
  Finite.Cell{empty_vcode(Pair.LinkPair<U_of(b),U_of(b)>),
  Finite.Cell{empty_vcode(Pair.LinkPair<U_of(b),U_of(b)>),
  Finite.Cell{empty_vcode(Pair.LinkPair<U_of(b),U_of(b)>),Unit{}}}}}

# [impl->req~clafer-constraint-preservation~1]
def config(+include_item: Bool) -> Structural.Configuration<4n,U_of(include_item)>:
  Structural.Configuration{
    o0_of(include_item),
    heads_vec(include_item),
    contains_vec(include_item),
    deref_vec(include_item)
  }

# [impl->req~clafer-constraint-preservation~1]
def selected_config() -> Structural.Configuration<4n,U()>:
  config(include_item())

def bad_int_heads_vec() -> Finite.Vec(Vertex.Code<U_true()>,4n):
  Finite.Cell{singleton_vcode(U_true(),o0_true()),
  Finite.Cell{empty_vcode(U_true()),
  Finite.Cell{singleton_vcode(U_true(),o1_true()),
  Finite.Cell{singleton_vcode(U_true(),o1_true()),Unit{}}}}}

def bad_int_contains_vec() ->
    Finite.Vec(Vertex.Code<Pair.LinkPair<U_true(),U_true()>>,4n):
  Finite.Cell{empty_vcode(Pair.LinkPair<U_true(),U_true()>),
  Finite.Cell{empty_vcode(Pair.LinkPair<U_true(),U_true()>),
  Finite.Cell{singleton_pair_vcode(U_true(),o0_true(),o1_true()),
  Finite.Cell{empty_vcode(Pair.LinkPair<U_true(),U_true()>),Unit{}}}}}

# [impl->req~clafer-constraint-preservation~1]
def bad_int_config() -> Structural.Configuration<4n,U_true()>:
  Structural.Configuration{
    o0_true(),
    bad_int_heads_vec(),
    bad_int_contains_vec(),
    deref_vec(True{})
  }
