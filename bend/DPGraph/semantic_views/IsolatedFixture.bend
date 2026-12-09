import Base
import ./Fixture.bend as Fixture
import ./Arrow.bend as Arrow
import ./Binding.bend as Binding
import ./Equality.bend as Equality
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Fixture.bend as Logic
import ../ambient/Vertex.bend as Vertex

# False is incident to the only edge. True is an isolated original vertex.
def shape() -> Graph.Shape<Bool,Unit>:
  Graph.Shape{Fn.Code{x => False{}},Fn.Code{x => False{}}}

def shape_valid() -> Graph.ShapeValid(Bool,Unit,shape()):
  (x => (False{},{==}),x => (False{},{==}))

def vertex(+moved: Bool,n: Bool) -> Vertex.Code<Bool>:
  match n:
    case False{}: Fixture.point(False{})
    case True{}: Fixture.point(moved)

def vertex_valid(+moved: Bool,+n: Bool) -> Vertex.Valid(Bool,vertex(moved,n)):
  match n:
    case False{}: Fixture.point_valid(False{})
    case True{}: Fixture.point_valid(moved)

def code(+moved: Bool) -> Graph.Code<Bool,Unit,Vertex.Code<Bool>,Arrow.Code<Bool>>:
  Graph.Code{Fn.Code{vertex(moved)},Fn.Code{x => Fixture.singleton(Unit)}}

def wrong_point(result: Vertex.LiftAt(Bool,Fixture.point(False{}),Fixture.point(True{}),Vertex.Box{Unit{}})) -> Empty:
  match result:
    case (target,same): Logic.false_true(same)

# [proof->req~setmap-semantic-graph~1]
def points_differ(same: Vertex.SameExtent(Bool,Fixture.point(False{}),Fixture.point(True{}))) -> Empty:
  match same:
    case (forth,back): wrong_point(forth(Vertex.Box{Unit{}}))

# [proof->req~setmap-semantic-graph~1]
def admitted(+moved: Bool) -> Binding.Valid(Bool,Bool,Unit,shape(),code(moved)):
  ((n => (vertex(moved,n),{==}),e => (Fixture.singleton(Unit),({==},({==},{==})))),
   (n => (vertex(moved,n),({==},vertex_valid(moved,n))),e => (Fixture.singleton(Unit),({==},Fixture.singleton_admitted(Unit,Unit{})))))

# [proof->req~setmap-semantic-graph~1]
def full(+moved: Bool) -> Binding.Binding<Bool,Bool,Unit,shape()>:
  Binding.Binding{code(moved),admitted(moved)}

def right_fixed(-right: Vertex.Code<Bool>,same: {right == Fixture.point(True{}) : Vertex.Code<Bool>},proof: Vertex.SameExtent(Bool,Fixture.point(False{}),right)) -> Vertex.SameExtent(Bool,Fixture.point(False{}),Fixture.point(True{})):
  %same : Vertex.SameExtent(Bool,Fixture.point(False{}),_)
  proof

def observed_points(+left: Vertex.Code<Bool>,+right: Vertex.Code<Bool>,left_at: {left == Fixture.point(False{}) : Vertex.Code<Bool>},right_at: {right == Fixture.point(True{}) : Vertex.Code<Bool>},proof: Vertex.SameExtent(Bool,left,right)) -> Empty:
  points_differ(right_fixed(right,right_at,Equality.replace_left(Vertex.Code<Bool>,Vertex.SameExtent(Bool),Fixture.point(False{}),left,right,Equal.sym(Vertex.Code<Bool>,left,Fixture.point(False{}),left_at),proof)))

def isolated_at(-X: Data,-first: X -> Vertex.Code<Bool>,-second: X -> Vertex.Code<Bool>,-x: X,
    first_fixed: {first(x) == Fixture.point(False{}) : Vertex.Code<Bool>},second_fixed: {second(x) == Fixture.point(True{}) : Vertex.Code<Bool>},
    same: Equality.At<X,Vertex.Code<Bool>,Vertex.SameExtent(Bool),first,second,x>) -> Empty:
  match same:
    case Equality.At{left,right,left_at,right_at,proof}:
      observed_points(left,right,Equal.trans(Vertex.Code<Bool>,left,first(x),Fixture.point(False{}),left_at,first_fixed),
        Equal.trans(Vertex.Code<Bool>,right,second(x),Fixture.point(True{}),right_at,second_fixed),proof)

# Every incident arrow is unchanged; the full binding still distinguishes the
# isolated vertex's actual ambient extent.
# [proof->req~dpgraph-morphisms~1]
def isolated_rejected(same: Binding.Same(Bool,Bool,Unit,code(False{}),code(True{}))) -> Empty:
  match same:
    case (vertices,arrows): isolated_at(Bool,vertex(False{}),vertex(True{}),True{},{==},{==},vertices(True{}))

# [proof->req~dpgraph-morphisms~1]
def arrows_equal() -> Equality.Same(Unit,Arrow.Code<Bool>,Arrow.Same(Bool),Graph.edge_code(Bool,Unit,Vertex.Code<Bool>,Arrow.Code<Bool>,code(False{})),Graph.edge_code(Bool,Unit,Vertex.Code<Bool>,Arrow.Code<Bool>,code(True{}))):
  e => Equality.At{Fixture.singleton(Unit),Fixture.singleton(Unit),{==},{==},Arrow.refl(Bool,Fixture.singleton(Unit))}

def duplicate(-H: Data) -> Graph.Code<Bool,Unit,Vertex.Code<Bool>,Arrow.Code<Bool>>:
  Graph.Code{Fn.Code{x => Fixture.point(False{})},Fn.Code{x => Fixture.singleton(H)}}

# [proof->req~setmap-semantic-graph~1]
def duplicate_admitted(-H: Data,+support: H) -> Binding.Valid(Bool,Bool,Unit,shape(),duplicate(H)):
  ((n => (Fixture.point(False{}),{==}),e => (Fixture.singleton(H),({==},({==},{==})))),
   (n => (Fixture.point(False{}),({==},Fixture.point_valid(False{}))),e => (Fixture.singleton(H),({==},Fixture.singleton_admitted(H,support)))))

# The support regression is accepted as equality of the complete binding.
# [proof->req~dpgraph-morphisms~1]
def duplicate_equal() -> Binding.Same(Bool,Bool,Unit,duplicate(Unit),duplicate(Bool)):
  (n => Equality.At{Fixture.point(False{}),Fixture.point(False{}),{==},{==},Vertex.refl(Bool,Fixture.point(False{}))},
   e => Equality.At{Fixture.singleton(Unit),Fixture.singleton(Bool),{==},{==},Fixture.duplicate_equal()})

# [proof->req~dpgraph-morphisms~1]
def duplicate_raw_different(same: Graph.Same(Bool,Unit,Vertex.Code<Bool>,Arrow.Code<Bool>,duplicate(Unit),duplicate(Bool))) -> Empty:
  match same:
    case (vertices,arrows): Fixture.duplicate_raw_different(arrows(Unit{}))
