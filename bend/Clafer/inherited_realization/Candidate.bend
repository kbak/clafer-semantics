import Base
import ./Source.bend as Source
import ../structural_semantics/Structural.bend as Structural
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# Concrete candidate configurations for #379 (selected inherited realization):
#
# 1. config(+include_sm: Bool) over Index.At(4n) (o0=Sing, o1=disp/Opt, o2=sz, o3=sm):
#    - True{}:  sm={o3} with contains(sm)={(o2, o3)}; satisfies Realization.Satisfies,
#               local_model, grounded reaches on o3, and View(sz, disp) coverage on o2.
#    - False{}: sm={} with contains(sm)={}; still satisfies Typed, LocalConditions,
#               Abstracts, and local_model, while Realization.Groups at sz (xor) and
#               Realization.Satisfies reject it.
#
# 2. guarded_config() over Index.At(2n) (g0=Sing, g1=Sub/Abs):
#    - Satisfies both Realization.Satisfies and StructuralSatisfies on guarded_ast.
#
# 3. leaf_nonempty_config() over Index.At(2n) (g0=Sing, g1=Leaf):
#    - Places g1 in head(Leaf), violating explicit_leaf_empty / Realization.Abstracts.

def const_unit(-A: Data, +a: A, u: Unit) -> A:
  match u:
    case Unit{}: a

def empty_fn(-A: Data, e: Empty) -> A:
  Index.absurd(A,e)

def singleton_vcode(-A: Data, +a: A) -> Vertex.Code<A>:
  Vertex.Code{Unit,Fn.Code{const_unit(A,a)}}

def empty_vcode(-A: Data) -> Vertex.Code<A>:
  Vertex.Code{Empty,Fn.Code{empty_fn(A)}}

# ============================================================================
# 1. Main 5-declaration candidate over Index.At(4n)
# ============================================================================

def o0() -> Index.At(4n):
  Index.ZeroIndex{}

def o1() -> Index.At(4n):
  Index.NextIndex{Index.ZeroIndex{}}

def o2() -> Index.At(4n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def o3() -> Index.At(4n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def singleton_o(+u: Index.At(4n)) -> Vertex.Code<Index.At(4n)>:
  singleton_vcode(Index.At(4n),u)

def empty_o() -> Vertex.Code<Index.At(4n)>:
  empty_vcode(Index.At(4n))

def singleton_o_pair(+p: Index.At(4n), +x: Index.At(4n)) ->
    Vertex.Code<Pair.LinkPair<Index.At(4n),Index.At(4n)>>:
  singleton_vcode(Pair.LinkPair<Index.At(4n),Index.At(4n)>,Pair.LinkPair{p,x})

def empty_o_pair() -> Vertex.Code<Pair.LinkPair<Index.At(4n),Index.At(4n)>>:
  empty_vcode(Pair.LinkPair<Index.At(4n),Index.At(4n)>)

def sm_head(+include_sm: Bool) -> Vertex.Code<Index.At(4n)>:
  match include_sm:
    case True{}: singleton_o(o3())
    case False{}: empty_o()

def sm_contains(+include_sm: Bool) -> Vertex.Code<Pair.LinkPair<Index.At(4n),Index.At(4n)>>:
  match include_sm:
    case True{}: singleton_o_pair(o2(),o3())
    case False{}: empty_o_pair()

def heads_vec(+include_sm: Bool) -> Finite.Vec(Vertex.Code<Index.At(4n)>,5n):
  Finite.Cell{singleton_o(o0()),
  Finite.Cell{singleton_o(o1()),
  Finite.Cell{singleton_o(o1()),
  Finite.Cell{singleton_o(o2()),
  Finite.Cell{sm_head(include_sm),Unit{}}}}}}

def contains_vec(+include_sm: Bool) ->
    Finite.Vec(Vertex.Code<Pair.LinkPair<Index.At(4n),Index.At(4n)>>,5n):
  Finite.Cell{empty_o_pair(),
  Finite.Cell{singleton_o_pair(o0(),o1()),
  Finite.Cell{empty_o_pair(),
  Finite.Cell{singleton_o_pair(o1(),o2()),
  Finite.Cell{sm_contains(include_sm),Unit{}}}}}}

def deref_vec() -> Finite.Vec(Vertex.Code<Pair.LinkPair<Index.At(4n),Index.At(4n)>>,5n):
  Finite.Cell{empty_o_pair(),
  Finite.Cell{empty_o_pair(),
  Finite.Cell{empty_o_pair(),
  Finite.Cell{empty_o_pair(),
  Finite.Cell{empty_o_pair(),Unit{}}}}}}

# [impl->req~clafer-inherited-realization~1]
def config(+include_sm: Bool) -> Structural.Configuration<5n,Index.At(4n)>:
  Structural.Configuration{
    o0(),
    heads_vec(include_sm),
    contains_vec(include_sm),
    deref_vec()
  }

def include_child() -> Bool:
  True{}

def selected_config() -> Structural.Configuration<5n,Index.At(4n)>:
  config(include_child())

# ============================================================================
# 2. Guarded 3-declaration candidate & explicit-leaf counterexample over Index.At(2n)
# ============================================================================

def g0() -> Index.At(2n):
  Index.ZeroIndex{}

def g1() -> Index.At(2n):
  Index.NextIndex{Index.ZeroIndex{}}

def singleton_g(+u: Index.At(2n)) -> Vertex.Code<Index.At(2n)>:
  singleton_vcode(Index.At(2n),u)

def empty_g() -> Vertex.Code<Index.At(2n)>:
  empty_vcode(Index.At(2n))

def singleton_g_pair(+p: Index.At(2n), +x: Index.At(2n)) ->
    Vertex.Code<Pair.LinkPair<Index.At(2n),Index.At(2n)>>:
  singleton_vcode(Pair.LinkPair<Index.At(2n),Index.At(2n)>,Pair.LinkPair{p,x})

def empty_g_pair() -> Vertex.Code<Pair.LinkPair<Index.At(2n),Index.At(2n)>>:
  empty_vcode(Pair.LinkPair<Index.At(2n),Index.At(2n)>)

def guarded_heads_vec() -> Finite.Vec(Vertex.Code<Index.At(2n)>,3n):
  Finite.Cell{singleton_g(g0()),
  Finite.Cell{singleton_g(g1()),
  Finite.Cell{singleton_g(g1()),Unit{}}}}

def guarded_contains_vec() ->
    Finite.Vec(Vertex.Code<Pair.LinkPair<Index.At(2n),Index.At(2n)>>,3n):
  Finite.Cell{empty_g_pair(),
  Finite.Cell{singleton_g_pair(g0(),g1()),
  Finite.Cell{empty_g_pair(),Unit{}}}}

def guarded_deref_vec() ->
    Finite.Vec(Vertex.Code<Pair.LinkPair<Index.At(2n),Index.At(2n)>>,3n):
  Finite.Cell{empty_g_pair(),
  Finite.Cell{empty_g_pair(),
  Finite.Cell{empty_g_pair(),Unit{}}}}

def guarded_config() -> Structural.Configuration<3n,Index.At(2n)>:
  Structural.Configuration{
    g0(),
    guarded_heads_vec(),
    guarded_contains_vec(),
    guarded_deref_vec()
  }

def leaf_heads_vec() -> Finite.Vec(Vertex.Code<Index.At(2n)>,2n):
  Finite.Cell{singleton_g(g0()),
  Finite.Cell{singleton_g(g1()),Unit{}}}

def leaf_contains_vec() ->
    Finite.Vec(Vertex.Code<Pair.LinkPair<Index.At(2n),Index.At(2n)>>,2n):
  Finite.Cell{empty_g_pair(),
  Finite.Cell{empty_g_pair(),Unit{}}}

def leaf_deref_vec() ->
    Finite.Vec(Vertex.Code<Pair.LinkPair<Index.At(2n),Index.At(2n)>>,2n):
  Finite.Cell{empty_g_pair(),
  Finite.Cell{empty_g_pair(),Unit{}}}

def leaf_nonempty_config() -> Structural.Configuration<2n,Index.At(2n)>:
  Structural.Configuration{
    g0(),
    leaf_heads_vec(),
    leaf_contains_vec(),
    leaf_deref_vec()
  }
