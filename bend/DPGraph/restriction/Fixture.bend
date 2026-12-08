import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../semantic/Finite.bend as Finite
import ../semantic/Fixture.bend as Infinite
import ./Model.bend as Model

# An illustrative meaning: every arity arrow maps to True. It has satisfying
# and failing diagrams; it is not a concrete Clafer/span predicate.
# [impl->req~dpgraph-semantics-examples~1]
def Meaning(p: Unit, b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool>) -> Type:
  match b:
    case Graph.Code{v,Fn.Code{e}}:
      @+x: Bool -> {e(x) == True{} : Bool}

def meaning_respects(+p: Unit, +b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool>,
                     +c: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool>,
                     eq: Graph.Same(Finite.Vertex,Bool,Finite.Vertex,Bool,b,c), h: Meaning(p,b)) -> Meaning(p,c):
  match b c:
    case Graph.Code{bv,Fn.Code{be}} Graph.Code{cv,Fn.Code{ce}}:
      match eq:
        case (ev,ee):
          x => Equal.trans(Bool,ce(x),be(x),True{},Equal.sym(Bool,be(x),ce(x),ee(x)),h(x))

def interpretation() -> Semantics.Interpretation<Unit,Finite.Vertices,Finite.Arrows,Finite.Vertex,Bool>:
  Semantics.Interpretation{Finite.target_shape(),Finite.target_valid(),Meaning,p => b => c => eq => h => meaning_respects(p,b,c,eq,h)}

def target_holds(+p: Unit, +b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool>,
                 dec: Diagram.Declared(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.target_shape(),Finite.Target,p,b)) ->
    Semantics.CodeSatisfies(Unit,Finite.Vertices,Finite.Arrows,Finite.Vertex,Bool,Finite.Vertex,Bool,Meaning,p,b,Finite.swap()):
  match b:
    case Graph.Code{bv,Fn.Code{be}}:
      match dec:
        case (valid,(ev,ee)):
          x => Equal.cong(Bool,Bool,Bool.not,be(x),False{},ee(x))

def final_holds(+p: Unit, +b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool>,
                dec: Diagram.Declared(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.target_shape(),Finite.Final,p,b)) ->
    Semantics.CodeSatisfies(Unit,Finite.Vertices,Finite.Arrows,Finite.Vertex,Bool,Finite.Vertex,Bool,Meaning,p,b,Graph.identity(Finite.Vertex,Bool)):
  match b:
    case Graph.Code{bv,Fn.Code{be}}:
      match dec:
        case (valid,(ev,ee)):
          ee

def target_model() -> Model.Model<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.target_shape(),Finite.target_shape(),Finite.Target,Meaning>:
  Model.Model{Finite.swap(),Finite.swap_valid(),p => b => dec => target_holds(p,b,dec)}

def final_model() -> Model.Model<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.target_shape(),Finite.target_shape(),Finite.Final,Meaning>:
  Model.Model{Graph.identity(Finite.Vertex,Bool),Graph.valid_identity(Finite.Vertex,Bool,Finite.target_shape()),p => b => dec => final_holds(p,b,dec)}

def restricted_model() -> Model.Model<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Finite.Source,Meaning>:
  Model.reduct(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,
    Finite.source_shape(),Finite.target_shape(),Finite.target_shape(),Finite.Source,Finite.Target,Meaning,Finite.collapse_hom(),target_model())

def composed_model() -> Model.Model<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Finite.Source,Meaning>:
  Model.reduct(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,
    Finite.source_shape(),Finite.target_shape(),Finite.target_shape(),Finite.Source,Finite.Final,Meaning,Finite.composed_hom(),final_model())

def twice_model() -> Model.Model<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Finite.Source,Meaning>:
  Model.reduct(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,
    Finite.source_shape(),Finite.target_shape(),Finite.target_shape(),Finite.Source,Finite.Target,Meaning,Finite.collapse_hom(),
    Model.reduct(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,
      Finite.target_shape(),Finite.target_shape(),Finite.target_shape(),Finite.Target,Finite.Final,Meaning,Finite.swap_hom(),final_model()))

def identity_not_model(h: Model.IsModel(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,
                       Finite.source_shape(),Finite.Source,Meaning,Graph.identity(Finite.Vertex,Bool))) -> Empty:
  Infinite.false_true(h(Unit{},Graph.identity(Finite.Vertex,Bool),Finite.source_declaration())(False{}))

# Identity is a valid graph map to the target carrier, but it is not the
# declaration-preserving collapse. Its precomposition with the target model fails.
def bare_map_fails(h: Model.IsModel(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,
                   Finite.source_shape(),Finite.Source,Meaning,Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Graph.identity(Finite.Vertex,Bool),Finite.swap()))) -> Empty:
  Infinite.false_true(h(Unit{},Graph.identity(Finite.Vertex,Bool),Finite.source_declaration())(True{}))

def empty_holds(+p: Unit, +b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool>,
                dec: Diagram.Declared(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.source_shape(),Finite.Missing,p,b)) ->
    Semantics.CodeSatisfies(Unit,Finite.Vertices,Finite.Arrows,Finite.Vertex,Bool,Finite.Vertex,Bool,Meaning,p,b,Graph.identity(Finite.Vertex,Bool)):
  Infinite.absurd(Semantics.CodeSatisfies(Unit,Finite.Vertices,Finite.Arrows,Finite.Vertex,Bool,Finite.Vertex,Bool,Meaning,p,b,Graph.identity(Finite.Vertex,Bool)),Finite.missing_result(p,b,dec))

def empty_model() -> Model.Model<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Finite.Missing,Meaning>:
  Model.Model{Graph.identity(Finite.Vertex,Bool),Graph.valid_identity(Finite.Vertex,Bool,Finite.source_shape()),p => b => dec => empty_holds(p,b,dec)}

def inclusion_preserves(+p: Unit, +b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool>,
                       dec: Diagram.Declared(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.source_shape(),Finite.Missing,p,b)) ->
    Diagram.Declared(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.source_shape(),Finite.Source,p,Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,b,Graph.identity(Finite.Vertex,Bool))):
  Infinite.absurd(Diagram.Declared(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.source_shape(),Finite.Source,p,Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,b,Graph.identity(Finite.Vertex,Bool))),Finite.missing_result(p,b,dec))

def inclusion() -> Diagram.Hom<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.source_shape(),Finite.Missing,Finite.Source>:
  Diagram.Hom{Graph.identity(Finite.Vertex,Bool),Graph.valid_identity(Finite.Vertex,Bool,Finite.source_shape()),p => b => dec => inclusion_preserves(p,b,dec)}

# Project the actual restricted model to an executable certified map.
def restricted_map(m: Model.Model<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Finite.Source,Meaning>) ->
    Graph.CertifiedMap<Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape()>:
  match m:
    case Model.Model{code,valid,holds}:
      Graph.Mapping{code,valid}


# A well-typed wrong order: swap then collapse, rather than collapse then swap.
def reversed_candidate() -> Graph.CertifiedMap<Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape()>:
  Graph.Mapping{Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.swap(),Finite.collapse()),
    Graph.valid_compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Finite.target_shape(),Finite.swap(),Finite.collapse(),Finite.swap_valid(),Finite.collapse_valid())}

def candidate() -> Graph.CertifiedMap<Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape()>:
  restricted_map(restricted_model())


def edge_read(+x: Bool, m: Graph.CertifiedMap<Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape()>) -> Bool:
  match m:
    case Graph.Mapping{code,valid}:
      Finite.edge_read(code,x,Graph.realizes(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),code,valid))

def vertex_read(+x: Finite.Vertex, m: Graph.CertifiedMap<Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape()>) -> Finite.Vertex:
  match m:
    case Graph.Mapping{Graph.Code{v,e},valid}:
      match valid:
        case (rv,re):
          Fn.observe(Finite.Vertex,Finite.Vertex,v,x,rv)

def InfiniteMeaning(p: Unit, b: Graph.Code<Nat,Bool,Nat,Bool>) -> Type:
  match b:
    case Graph.Code{v,Fn.Code{e}}:
      @+x: Bool -> {e(x) == True{} : Bool}

def embed() -> Graph.Code<Nat,Unit,Nat,Bool>:
  Graph.Code{Fn.Code{x => x},Fn.Code{x => True{}}}

def embed_valid() -> Graph.Valid(Nat,Unit,Nat,Bool,Infinite.target_shape(),Infinite.source_shape(),embed()):
  (x => (x,{==}),x => (True{},({==},({==},{==}))))

def infinite_holds(+p: Unit, +b: Graph.Code<Nat,Bool,Nat,Unit>, dec: Diagram.Declared(Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,Unit,Infinite.target_shape(),Infinite.Target,p,b)) ->
    Semantics.CodeSatisfies(Unit,Infinite.Vertices,Infinite.Arrows,Nat,Unit,Nat,Bool,InfiniteMeaning,p,b,embed()):
  match b:
    case Graph.Code{v,Fn.Code{e}}:
      x => {==}

def infinite_target() -> Model.Model<Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,Unit,Nat,Bool,Infinite.target_shape(),Infinite.source_shape(),Infinite.Target,InfiniteMeaning>:
  Model.Model{embed(),embed_valid(),p => b => dec => infinite_holds(p,b,dec)}

def infinite_reduct() -> Model.Model<Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,Bool,Nat,Bool,Infinite.source_shape(),Infinite.source_shape(),Infinite.Source,InfiniteMeaning>:
  Model.reduct(Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,Bool,Nat,Unit,Nat,Bool,Infinite.source_shape(),Infinite.target_shape(),Infinite.source_shape(),Infinite.Source,Infinite.Target,InfiniteMeaning,Infinite.collapse_hom(),infinite_target())

def infinite_read(+x: Nat, m: Model.Model<Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,Bool,Nat,Bool,Infinite.source_shape(),Infinite.source_shape(),Infinite.Source,InfiniteMeaning>) -> Nat:
  match m:
    case Model.Model{Graph.Code{v,e},valid,holds}:
      match valid:
        case (rv,re):
          Fn.observe(Nat,Nat,v,x,rv)

def main() -> List<&2,Nat>:
  [Finite.bool_tag(edge_read(False{},candidate())),Finite.bool_tag(edge_read(True{},candidate())),
   Finite.vertex_tag(vertex_read(Finite.Isolated{},candidate())),
   Finite.bool_tag(edge_read(False{},restricted_map(composed_model()))),Finite.bool_tag(edge_read(True{},restricted_map(twice_model()))),
   Finite.bool_tag(edge_read(False{},reversed_candidate())),infinite_read(5n,infinite_reduct())]
