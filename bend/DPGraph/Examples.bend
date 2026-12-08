import Base
import ./Fixture.bend as Fixture
import ./Graph.bend as Graph
import ./Formula.bend as Formula
import ./Semantics.bend as Semantics

type Vertex is Data:
  Source{}
  Target{}
  Isolated{}

# Two parallel occurrences; endpoint equalities exclude an isolated incident edge.
type Arrow<-x: Vertex, -y: Vertex> is Data:
  Arc{label: Bool, source: {x == Source{} : Vertex}, target: {y == Target{} : Vertex}}

def arity(-p: Unit) -> Type:
  Vertex

def arrows(-p: Unit, -x: Vertex, -y: Vertex) -> Type:
  Arrow<x,y>

def vertex_value(x: Vertex) -> Nat:
  match x:
    case Source{}: 0n
    case Target{}: 1n
    case Isolated{}: 2n

def label_value(b: Bool) -> Nat:
  match b:
    case False{}: 0n
    case True{}: 1n

def arrow_value(-x: Vertex, -y: Vertex, e: Arrow<x,y>) -> Nat:
  match e:
    case Arc{label, source, target}:
      label_value(label)

def binding() -> Graph.GraphMap<Vertex,arrows(Unit{}),Nat,Fixture.complete>:
  Graph.MkMap{vertex_value, x => y => e => arrow_value(x,y,e)}

def formula() -> Formula.Formula<Unit,arity,arrows,Nat,Fixture.complete>:
  Formula.Formula{Unit{}, binding()}

def interpreted(phi: Formula.Formula<Unit,arity,arrows,Nat,Fixture.complete>) ->
    Graph.GraphMap<Vertex,arrows(Unit{}),Nat,Fixture.complete>:
  match phi:
    case Formula.Formula{Unit{},b}:
      Graph.compose(Vertex,arrows(Unit{}),Nat,Fixture.complete,Nat,Fixture.complete,b,Fixture.model())

def translated(collapse: Bool, vshift: Nat, eshift: Nat) ->
    Graph.GraphMap<Vertex,arrows(Unit{}),Nat,Fixture.complete>:
  interpreted(Formula.translate(Unit,arity,arrows,Nat,Fixture.complete,Nat,Fixture.complete,
    formula(),Fixture.mapping(collapse,vshift,eshift)))

def vertex_at(collapse: Bool, vshift: Nat, eshift: Nat, x: Vertex) -> Nat:
  Graph.vertex(Vertex,arrows(Unit{}),Nat,Fixture.complete,translated(collapse,vshift,eshift),x)

def edge_at(collapse: Bool, vshift: Nat, eshift: Nat, label: Bool) -> Nat:
  Graph.edge(Vertex,arrows(Unit{}),Nat,Fixture.complete,translated(collapse,vshift,eshift),
    Source{},Target{},Arc{label,{==},{==}})

# Independent predicate on the full arity diagram: isolated vertex and edge.
def meaning(-p: Unit, -b: Graph.GraphMap<arity(p),arrows(p),Nat,Fixture.complete>) -> Type:
  {Graph.vertex(arity(p),arrows(p),Nat,Fixture.complete,b,Isolated{}) == 4n : Nat} &
  {Graph.edge(arity(p),arrows(p),Nat,Fixture.complete,b,Source{},Target{},Arc{True{},{==},{==}}) == 6n : Nat}

def accepted(+collapse: Bool, +vshift: Nat, +eshift: Nat) -> Bool:
  vertex arrow = vertex_at(collapse,vshift,eshift,Isolated{}) edge_at(collapse,vshift,eshift,True{})
  Bool.and(Nat.is_eq(vertex,4n),Nat.is_eq(arrow,6n))

# Rebuild the affine maps for each observation; no copying of function values.
def observations(+collapse: Bool, +vshift: Nat, +eshift: Nat) -> List<&2,Nat>:
  [vertex_at(collapse,vshift,eshift,Source{}),
   vertex_at(collapse,vshift,eshift,Target{}),
   vertex_at(collapse,vshift,eshift,Isolated{}),
   edge_at(collapse,vshift,eshift,False{}),
   edge_at(collapse,vshift,eshift,True{}),
   label_value(accepted(collapse,vshift,eshift))]
