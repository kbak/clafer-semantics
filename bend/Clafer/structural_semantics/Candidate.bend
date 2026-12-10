import Base
import ./Source.bend as Source
import ./Core.bend as Core
import ./Structural.bend as Structural
import ./Interpret.bend as Interpret
import ./Bridge.bend as Bridge
import ./Normalization.bend as Normalization
import ../syntax/Context.bend as Context
import ../mcs_family/Shared.bend as Shared
import ../mcs_family/Occurrence.bend as FamOcc
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index

# Concrete candidate configurations over U = Index.At(3n) (o_root, o_book, o_chap),
# parameterized by +keep_disjoint : Bool:
# - True{}:  Sing={o_root}, Book={o_book}, Chapter={o_chap}, Extra={}, Item={o_book}, Dead={}
#            satisfies StructuralSatisfies, SatisfiesAST, equal_erasure_satisfaction,
#            AbstractMultiplicity.Holds, structural_reaches, structural_rename, and
#            Normalization.normalize_satisfies.
# - False{}: Extra={o_book} with contains(Extra)={(o_book,o_book)} (unrelated class overlap
#            between Book and Extra!). Satisfies Typed, LocalConditions, LocalIsModel, and
#            CompiledIsModel, while DeclarationDisjoint, StructuralSatisfies, and SatisfiesAST
#            reject it (-> Empty).

def o_root() -> Index.At(3n):
  Index.ZeroIndex{}

def o_book() -> Index.At(3n):
  Index.NextIndex{Index.ZeroIndex{}}

def o_chap() -> Index.At(3n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def const_unit(-A: Data, +a: A, u: Unit) -> A:
  match u:
    case Unit{}: a

def empty_fn(-A: Data, e: Empty) -> A:
  Index.absurd(A,e)

def singleton_vcode(-A: Data, +a: A) -> Vertex.Code<A>:
  Vertex.Code{Unit,Fn.Code{const_unit(A,a)}}

def empty_vcode(-A: Data) -> Vertex.Code<A>:
  Vertex.Code{Empty,Fn.Code{empty_fn(A)}}

def singleton_vertex(+u: Index.At(3n)) -> Vertex.Code<Index.At(3n)>:
  singleton_vcode(Index.At(3n),u)

def empty_vertex() -> Vertex.Code<Index.At(3n)>:
  empty_vcode(Index.At(3n))

def singleton_pair(+p: Index.At(3n), +x: Index.At(3n)) -> Vertex.Code<Pair.LinkPair<Index.At(3n),Index.At(3n)>>:
  singleton_vcode(Pair.LinkPair<Index.At(3n),Index.At(3n)>,Pair.LinkPair{p,x})

def empty_pair() -> Vertex.Code<Pair.LinkPair<Index.At(3n),Index.At(3n)>>:
  empty_vcode(Pair.LinkPair<Index.At(3n),Index.At(3n)>)

def extra_head(+keep_disjoint: Bool) -> Vertex.Code<Index.At(3n)>:
  match keep_disjoint:
    case True{}: empty_vertex()
    case False{}: singleton_vertex(o_book())

def extra_contains(+keep_disjoint: Bool) -> Vertex.Code<Pair.LinkPair<Index.At(3n),Index.At(3n)>>:
  match keep_disjoint:
    case True{}: empty_pair()
    case False{}: singleton_pair(o_book(),o_book())

def heads_vec(+keep_disjoint: Bool) -> Finite.Vec(Vertex.Code<Index.At(3n)>,6n):
  Finite.Cell{singleton_vertex(o_root()),
  Finite.Cell{singleton_vertex(o_book()),
  Finite.Cell{singleton_vertex(o_chap()),
  Finite.Cell{extra_head(keep_disjoint),
  Finite.Cell{singleton_vertex(o_book()),
  Finite.Cell{empty_vertex(),Unit{}}}}}}}

def contains_vec(+keep_disjoint: Bool) -> Finite.Vec(Vertex.Code<Pair.LinkPair<Index.At(3n),Index.At(3n)>>,6n):
  Finite.Cell{empty_pair(),
  Finite.Cell{singleton_pair(o_root(),o_book()),
  Finite.Cell{singleton_pair(o_book(),o_chap()),
  Finite.Cell{extra_contains(keep_disjoint),
  Finite.Cell{empty_pair(),
  Finite.Cell{empty_pair(),Unit{}}}}}}}

def deref_vec() -> Finite.Vec(Vertex.Code<Pair.LinkPair<Index.At(3n),Index.At(3n)>>,6n):
  Finite.Cell{empty_pair(),
  Finite.Cell{empty_pair(),
  Finite.Cell{singleton_pair(o_chap(),o_book()),
  Finite.Cell{empty_pair(),
  Finite.Cell{empty_pair(),
  Finite.Cell{empty_pair(),Unit{}}}}}}}

# [impl->req~clafer-structural-satisfaction~1]
def config(+keep_disjoint: Bool) -> Structural.Configuration<6n,Index.At(3n)>:
  Structural.Configuration{
    o_root(),
    heads_vec(keep_disjoint),
    contains_vec(keep_disjoint),
    deref_vec()
  }

def preserve_disjointness() -> Bool:
  True{}

def selected_config() -> Structural.Configuration<6n,Index.At(3n)>:
  config(preserve_disjointness())

def raw_decl_config() -> Bridge.DeclIdConfiguration<Index.At(3n)>:
  Bridge.DeclIdConfiguration{
    o_root(),
    empty_vertex(),
    empty_pair(),
    [Bridge.DeclEntry{Context.DeclId{0n},singleton_vertex(o_root())},
     Bridge.DeclEntry{Context.DeclId{1n},singleton_vertex(o_book())},
     Bridge.DeclEntry{Context.DeclId{2n},singleton_vertex(o_chap())},
     Bridge.DeclEntry{Context.DeclId{3n},empty_vertex()},
     Bridge.DeclEntry{Context.DeclId{4n},singleton_vertex(o_book())},
     Bridge.DeclEntry{Context.DeclId{5n},empty_vertex()}],
    [Bridge.DeclEntry{Context.DeclId{1n},singleton_pair(o_root(),o_book())},
     Bridge.DeclEntry{Context.DeclId{2n},singleton_pair(o_book(),o_chap())}],
    [Bridge.DeclEntry{Context.DeclId{2n},singleton_pair(o_chap(),o_book())}]
  }

# Ambient permutation swapping o_book (1) and o_chap (2) while fixing o_root (0).
def perm_obj(u: Index.At(3n)) -> Index.At(3n):
  match u:
    case Index.ZeroIndex{}: o_root()
    case Index.NextIndex{Index.ZeroIndex{}}: o_chap()
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: o_book()
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}: Index.absurd(Index.At(3n),emp)

def swap_bijection() -> Structural.AmbientBijection<Index.At(3n),Index.At(3n)>:
  Structural.AmbientBijection{Fn.Code{perm_obj},Fn.Code{perm_obj}}

# ModelTable for Normalization.normalize_code over Interpret.interpret_code(..., config(True{})).
def span_table() -> Normalization.ModelTable<6n,Index.At(3n)>:
  +m: Core.Core<6n> = Source.core()
  +s: Structural.Configuration<6n,Index.At(3n)> = config(True{})
  +v0: Vertex.Code<Index.At(3n)> = singleton_vertex(o_root())
  +v1: Vertex.Code<Index.At(3n)> = singleton_vertex(o_book())
  +v2: Vertex.Code<Index.At(3n)> = singleton_vertex(o_chap())
  +v3: Vertex.Code<Index.At(3n)> = empty_vertex()
  +v4: Vertex.Code<Index.At(3n)> = singleton_vertex(o_book())
  +v5: Vertex.Code<Index.At(3n)> = empty_vertex()
  Normalization.ModelTable{
    heads_vec(True{}),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v0,v0),
    Finite.Cell{Interpret.head_arrow(6n,Index.At(3n),m,s,Source.c1()),
    Finite.Cell{Interpret.head_arrow(6n,Index.At(3n),m,s,Source.c2()),
    Finite.Cell{Interpret.head_arrow(6n,Index.At(3n),m,s,Source.c3()),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v4,v4),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v5,v5),Unit{}}}}}}},
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v0,v0),
    Finite.Cell{Interpret.parent_arrow(6n,Index.At(3n),m,s,Source.c1()),
    Finite.Cell{Interpret.parent_arrow(6n,Index.At(3n),m,s,Source.c2()),
    Finite.Cell{Interpret.parent_arrow(6n,Index.At(3n),m,s,Source.c3()),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v4,v4),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v5,v5),Unit{}}}}}}},
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v0,v0),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v1,v1),
    Finite.Cell{Interpret.deref_arrow(6n,Index.At(3n),m,s,Source.c2()),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v3,v3),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v4,v4),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v5,v5),Unit{}}}}}}},
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v0,v0),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v0,v1),
    Finite.Cell{Interpret.target_arrow(6n,Index.At(3n),m,s,Source.c2()),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v1,v3),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v4,v4),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v5,v5),Unit{}}}}}}},
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v0,v0),
    Finite.Cell{Interpret.inclusion_arrow(6n,Index.At(3n),m,s,Source.c1(),FamOcc.SelectedBox{Shared.Head{}}),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v2,v2),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v3,v3),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v4,v4),
    Finite.Cell{Normalization.empty_arrow(Index.At(3n),v5,v5),Unit{}}}}}}}
  }

def normalized_config() -> Structural.Configuration<6n,Index.At(3n)>:
  Normalization.normalize_code(6n,Index.At(3n),span_table(),o_root())
