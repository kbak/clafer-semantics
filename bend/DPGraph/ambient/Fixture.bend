import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../span/Fixture.bend as Old
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ../isomorphism/Fixture.bend as IsoFixture
import ../inclusion/Ambient.bend as Ambient
import ./Vertex.bend as Vertex
import ./Arrow.bend as Arrow
import ./Binding.bend as Binding

def singleton(+b: Bool) -> Vertex.Code<Bool>:
  Vertex.Code{Unit,Fn.Code{x => b}}

def singleton_valid(+b: Bool) -> Vertex.Valid(Bool,singleton(b)):
  Vertex.valid(Unit,Bool,Fn.Code{x => b},(x => (b,{==}),x => y => same => Support.unit_equal(x,y)))

type OtherUnit is Data:
  Sole{}

def alternate() -> Vertex.Code<Bool>:
  Vertex.Code{OtherUnit,Fn.Code{x => False{}}}

def other_equal(+x: OtherUnit, +y: OtherUnit) -> {x == y : OtherUnit}:
  match x y:
    case Sole{} Sole{}:
      {==}

def alternate_valid() -> Vertex.Valid(Bool,alternate()):
  Vertex.valid(OtherUnit,Bool,Fn.Code{x => False{}},(x => (False{},{==}),x => y => same => other_equal(x,y)))

# [proof->req~setmap-semantic-graph~1]
def same_singleton() -> Vertex.SameExtent(Bool,singleton(False{}),alternate()):
  (x => (Vertex.Box{Sole{}},{==}),x => (Vertex.Box{Unit{}},{==}))

# The two admitted subsets overlap at the same ambient False object.
def overlap_small() -> Vertex.Contains(Bool,singleton(False{}),False{}):
  (Vertex.Box{Unit{}},{==})

def overlap_whole() -> Vertex.Contains(Bool,Vertex.whole(Bool),False{}):
  (Vertex.Box{False{}},{==})

def singleton_subset() -> Vertex.Subset(Bool,singleton(False{}),Vertex.whole(Bool)):
  x => (Vertex.Box{False{}},{==})

def distinct_result(result: Vertex.LiftAt(Bool,singleton(False{}),singleton(True{}),Vertex.Box{Unit{}})) -> Empty:
  match result:
    case (y,same):
      Logic.false_true(same)

# A bijection of one-element carriers cannot identify different ambient objects.
def distinct_extents(same: Vertex.SameExtent(Bool,singleton(False{}),singleton(True{}))) -> Empty:
  match same:
    case (forth,back):
      distinct_result(forth(Vertex.Box{Unit{}}))

def permuted() -> Vertex.Code<Bool>:
  Vertex.Code{Bool,Fn.Code{Bool.not}}

def permuted_valid() -> Vertex.Valid(Bool,permuted()):
  Vertex.valid(Bool,Bool,Fn.Code{Bool.not},(b => (Bool.not(b),{==}),x => y => same => IsoFixture.not_reflect(x,y,same)))

def correct_lift(+b: Bool) -> Vertex.Equal(Bool,Vertex.whole(Bool),permuted(),Vertex.Box{b},Vertex.Box{Bool.not(b)}):
  Equal.sym(Bool,Bool.not(Bool.not(b)),b,Old.bool_involution(b))

# Relabeling carrier indices is permitted precisely when it fixes ambient values.
def permutation_extent() -> Vertex.SameExtent(Bool,Vertex.whole(Bool),permuted()):
  (x => (Vertex.Box{Bool.not(Vertex.unbox(Bool,x))},correct_lift(Vertex.unbox(Bool,x))),
   x => (Vertex.Box{Bool.not(Vertex.unbox(Bool,x))},{==}))

# The mutation keeps raw indices instead, thereby moving the ambient object.
def candidate_bool(b: Bool) -> Bool:
  Bool.not(b)

def candidate_image(x: Vertex.Carrier(Bool,Vertex.whole(Bool))) -> Vertex.Carrier(Bool,permuted()):
  Vertex.Box{candidate_bool(Vertex.unbox(Bool,x))}

def candidate_code() -> Fn.Code<Vertex.Carrier(Bool,Vertex.whole(Bool)),Vertex.Carrier(Bool,permuted())>:
  Fn.Code{candidate_image}

def candidate_live() -> Fn.Realizes(Vertex.Carrier(Bool,Vertex.whole(Bool)),Vertex.Carrier(Bool,permuted()),candidate_code()):
  x => (candidate_image(x),{==})

def moved_rejected(same: Vertex.Equal(Bool,Vertex.whole(Bool),permuted(),Vertex.Box{False{}},Vertex.Box{False{}})) -> Empty:
  Logic.false_true(same)

def observe_permuted(+x: Vertex.Carrier(Bool,permuted())) -> Bool:
  Fn.observe(Vertex.Carrier(Bool,permuted()),Bool,Vertex.embedding(Bool,permuted()),x,
    y => (Bool.not(Vertex.unbox(Bool,y)),{==}))

def empty_value(-U: Data, x: Empty) -> U:
  match x:

def empty(-U: Data) -> Vertex.Code<U>:
  Vertex.Code{Empty,Fn.Code{empty_value(U)}}

def empty_valid(-U: Data) -> Vertex.Valid(U,empty(U)):
  Vertex.valid(Empty,U,Fn.Code{empty_value(U)},
    (x => Logic.absurd(Fn.RealizationAt(Empty,U,Fn.Code{empty_value(U)},x),x),
     x => y => same => Logic.absurd({x == y : Empty},x)))

def infinite_extent() -> Vertex.SameExtent(Nat,Vertex.whole(Nat),Vertex.whole(Nat)):
  Vertex.refl(Nat,Vertex.whole(Nat))

def read_infinite(-x: Vertex.Carrier(Nat,Vertex.whole(Nat)), result: Vertex.LiftAt(Nat,Vertex.whole(Nat),Vertex.whole(Nat),x)) -> Nat:
  match result:
    case (y,same):
      Vertex.unbox(Nat,y)

def infinite_result(+n: Nat, same: Vertex.SameExtent(Nat,Vertex.whole(Nat),Vertex.whole(Nat))) -> Nat:
  match same:
    case (forth,back):
      read_infinite(Vertex.Box{n},forth(Vertex.Box{n}))

def infinite_image(+n: Nat) -> Nat:
  infinite_result(n,infinite_extent())

# Parallel links share endpoints and remain different semantic keys.
def parallel_span() -> Raw.Code<Vertex.Carrier(Bool,singleton(False{})),Vertex.Carrier(Bool,Vertex.whole(Bool)),Bool>:
  Raw.Code{Fn.Code{x => Vertex.Box{Unit{}}},Fn.Code{x => Vertex.Box{False{}}}}

def parallel() -> Arrow.Code<Bool>:
  Arrow.Code{singleton(False{}),Vertex.whole(Bool),Bool,Bool,parallel_span(),Fn.identity(Bool)}

def parallel_valid() -> Arrow.Valid(Bool,parallel()):
  Arrow.admit(Bool,singleton(False{}),Vertex.whole(Bool),Bool,Bool,parallel_span(),Fn.identity(Bool),
    singleton_valid(False{}),Vertex.whole_valid(Bool),
    ((x => (Vertex.Box{Unit{}},{==}),x => (Vertex.Box{False{}},{==})),
      (Fn.realize_identity(Bool),x => y => same => Ends.Ends{{==},{==}})))

def parallel_distinct(same: Key.Same(Arrow.Head(Bool,parallel()),Arrow.Identity(Bool,parallel()),Arrow.key(Bool,parallel()),Vertex.Box{False{}},Vertex.Box{True{}})) -> Empty:
  Logic.false_true(Arrow.same_forward(Bool,Bool,Fn.identity(Bool),Vertex.Box{False{}},Vertex.Box{True{}},same))

def parallel_key(+b: Bool) -> Bool:
  Vertex.unbox(Bool,Fn.observe(Arrow.Head(Bool,parallel()),Arrow.Identity(Bool,parallel()),Arrow.key(Bool,parallel()),Vertex.Box{b},
    x => (Vertex.Box{Vertex.unbox(Bool,x)},{==})))

type Site is Data:
  SourceSite{}
  TargetSite{}
  IsolatedSite{}

def source_shape() -> Graph.Shape<Site,Unit>:
  Graph.Shape{Fn.Code{e => SourceSite{}},Fn.Code{e => TargetSite{}}}

def vertex_at(+isolated: Vertex.Code<Bool>, v: Site) -> Vertex.Code<Bool>:
  match v:
    case SourceSite{}:
      singleton(False{})
    case TargetSite{}:
      Vertex.whole(Bool)
    case IsolatedSite{}:
      isolated

def binding_code(+isolated: Vertex.Code<Bool>) -> Graph.Code<Site,Unit,Vertex.Code<Bool>,Arrow.Code<Bool>>:
  Graph.Code{Fn.Code{vertex_at(isolated)},Fn.Code{e => parallel()}}

def map_valid(+isolated: Vertex.Code<Bool>) -> Graph.Valid(Site,Unit,Vertex.Code<Bool>,Arrow.Code<Bool>,source_shape(),Binding.shape(Bool),binding_code(isolated)):
  (v => (vertex_at(isolated,v),{==}),e => (parallel(),({==},({==},{==}))))

def vertex_admitted(+isolated: Vertex.Code<Bool>, valid: Vertex.Valid(Bool,isolated), +v: Site) ->
    Binding.VertexAt(Bool,Site,Fn.Code{vertex_at(isolated)},v):
  match v:
    case SourceSite{}:
      (singleton(False{}),({==},singleton_valid(False{})))
    case TargetSite{}:
      (Vertex.whole(Bool),({==},Vertex.whole_valid(Bool)))
    case IsolatedSite{}:
      (isolated,({==},valid))

def admitted(+isolated: Vertex.Code<Bool>, valid: Vertex.Valid(Bool,isolated)) -> Binding.Admission(Bool,Site,Unit,binding_code(isolated)):
  (v => vertex_admitted(isolated,valid,v),e => (parallel(),({==},parallel_valid())))

# [proof->req~setmap-semantic-graph~1]
def binding(+isolated: Vertex.Code<Bool>, valid: Vertex.Valid(Bool,isolated)) -> Binding.Binding<Bool,Site,Unit,source_shape()>:
  Binding.Binding{binding_code(isolated),(map_valid(isolated),admitted(isolated,valid))}

def bad_vertex() -> Vertex.Code<Bool>:
  Vertex.Code{Bool,Fn.Code{x => False{}}}

def bad_rejected(valid: Vertex.Valid(Bool,bad_vertex())) -> Empty:
  match valid:
    case (live,injective):
      Logic.false_true(Equal.cong(Vertex.Box<Bool>,Bool,Vertex.unbox(Bool),Vertex.Box{False{}},Vertex.Box{True{}},
        injective(Vertex.Box{False{}},Vertex.Box{True{}},{==})))

def isolated_result(result: Binding.VertexAt(Bool,Site,Fn.Code{vertex_at(bad_vertex())},IsolatedSite{})) -> Empty:
  match result:
    case (v,(same,valid)):
      bad_rejected(Vertex.transport_valid(Bool,v,bad_vertex(),same,valid))

# Raw incidence alone cannot admit an invalid isolated vertex.
# [proof->req~setmap-semantic-graph~1]
def isolated_required(admission: Binding.Admission(Bool,Site,Unit,binding_code(bad_vertex()))) -> Empty:
  match admission:
    case (vertices,arrows):
      isolated_result(vertices(IsolatedSite{}))

def isolated_observation(+b: Bool) -> Vertex.Code<Bool>:
  Binding.read_vertex(Bool,Site,Fn.Code{vertex_at(singleton(b))},IsolatedSite{},
    vertex_admitted(singleton(b),singleton_valid(b),IsolatedSite{}))

def singleton_observation(+b: Bool) -> Bool:
  Fn.observe(Vertex.Carrier(Bool,isolated_observation(b)),Bool,Vertex.embedding(Bool,isolated_observation(b)),Vertex.Box{Unit{}},x => (b,{==}))

def main() -> List<&2,Nat>:
  [Logic.bool_tag(Vertex.unbox(Bool,candidate_image(Vertex.Box{False{}}))),
   Logic.bool_tag(observe_permuted(candidate_image(Vertex.Box{False{}}))),
   Logic.bool_tag(singleton_observation(False{})),Logic.bool_tag(singleton_observation(True{})),
   Logic.bool_tag(parallel_key(False{})),Logic.bool_tag(parallel_key(True{})),infinite_image(5n)]
