import Base
import ./FixtureCommon.bend as Common
import ../vocabulary/Extension.bend as Extension
import ../../DPGraph/semantic/Finite.bend as Finite
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/restriction/Model.bend as Model

def extra() -> Extension.Extra<Unit,Finite.Vertices,Finite.Arrows>:
  Extension.Extra{p => e => Finite.Start{},p => e => Finite.Finish{}}

def vertices(p: Extension.Symbols(Unit)) -> Data:
  Extension.vertices(Unit,Finite.Vertices,p)

def edges(p: Extension.Symbols(Unit)) -> Data:
  Extension.edges(Unit,Finite.Arrows,p)

def arity(p: Extension.Symbols(Unit)) -> Graph.Shape<vertices(p),edges(p)>:
  Extension.shape(Unit,Finite.Vertices,Finite.Arrows,extra(),p)

def Lift(P: @p: Unit -> @b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> -> Type,
         p: Extension.Symbols(Unit), b: Graph.Code<vertices(p),edges(p),Finite.Vertex,Bool>) -> Type:
  match p:
    case Inl{builtin}: Empty
    case Inr{unit}: P(unit,b)

def respects(-P: @p: Unit -> @b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> -> Type,
             ext: Diagram.Extensional(Unit,Finite.Vertices,Finite.Arrows,Finite.Vertex,Bool,P),
             +p: Extension.Symbols(Unit), +b: Graph.Code<vertices(p),edges(p),Finite.Vertex,Bool>, +c: Graph.Code<vertices(p),edges(p),Finite.Vertex,Bool>,
             same: Graph.Same(vertices(p),edges(p),Finite.Vertex,Bool,b,c), member: Lift(P,p,b)) -> Lift(P,p,c):
  match p:
    case Inl{builtin}: member
    case Inr{unit}: ext(unit,b,c,same,member)

def object(-P: @p: Unit -> @b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> -> Type,
           ext: Diagram.Extensional(Unit,Finite.Vertices,Finite.Arrows,Finite.Vertex,Bool,P)) ->
    Diagram.Object<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Finite.Vertex,Bool>:
  Diagram.Object{Finite.source_shape(),Finite.source_valid(),Lift(P),p => b => c => same => member => respects(P,ext,p,b,c,same,member)}

def preserves(-P: @p: Unit -> @b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> -> Type,
              -Q: @p: Unit -> @b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> -> Type,
              +map: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool>,
              preserve: @+p: Unit -> @+b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> ->
                Diagram.Declared(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.source_shape(),P,p,b) ->
                Diagram.Declared(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.source_shape(),Q,p,Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,b,map)),
              +p: Extension.Symbols(Unit), +b: Graph.Code<vertices(p),edges(p),Finite.Vertex,Bool>,
              member: Diagram.Declared(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,extra()),Finite.Vertex,Bool,Finite.source_shape(),Lift(P),p,b)) ->
    Diagram.Declared(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,extra()),Finite.Vertex,Bool,Finite.source_shape(),Lift(Q),p,
      Graph.compose(vertices(p),edges(p),Finite.Vertex,Bool,Finite.Vertex,Bool,b,map)):
  match p:
    case Inl{builtin}:
      match member:
        case (valid,impossible): Logic.absurd(Diagram.Declared(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,extra()),Finite.Vertex,Bool,Finite.source_shape(),Lift(Q),Inl{builtin},Graph.compose(vertices(Inl{builtin}),edges(Inl{builtin}),Finite.Vertex,Bool,Finite.Vertex,Bool,b,map)),impossible)
    case Inr{unit}: preserve(unit,b,member)

def hom(-P: @p: Unit -> @b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> -> Type,
        -Q: @p: Unit -> @b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> -> Type,
        f: Diagram.Hom<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.source_shape(),P,Q>) ->
    Diagram.Hom<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,extra()),Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.source_shape(),Lift(P),Lift(Q)>:
  match f:
    case Diagram.Hom{map,valid,preserve}:
      Diagram.Hom{map,valid,p => b => member => preserves(P,Q,map,preserve,p,b,member)}

def holds(-P: @p: Unit -> @b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> -> Type,
          -meaning: @p: Unit -> @b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> -> Type,
          +map: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool>,
          hold: @+p: Unit -> @+b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> ->
            Diagram.Declared(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.source_shape(),P,p,b) ->
            meaning(p,Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,b,map)),
          +p: Extension.Symbols(Unit), +b: Graph.Code<vertices(p),edges(p),Finite.Vertex,Bool>,
          member: Diagram.Declared(Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,extra()),Finite.Vertex,Bool,Finite.source_shape(),Lift(P),p,b)) ->
    Lift(meaning,p,Graph.compose(vertices(p),edges(p),Finite.Vertex,Bool,Finite.Vertex,Bool,b,map)):
  match p:
    case Inl{builtin}:
      match member:
        case (valid,impossible): impossible
    case Inr{unit}: hold(unit,b,member)

def model(-P: @p: Unit -> @b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> -> Type,
          -meaning: @p: Unit -> @b: Graph.Code<Finite.Vertex,Bool,Finite.Vertex,Bool> -> Type,
          m: Model.Model<Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.source_shape(),P,meaning>) ->
    Model.Model<Extension.Symbols(Unit),Extension.vertices(Unit,Finite.Vertices),Extension.edges(Unit,Finite.Arrows),Extension.shape(Unit,Finite.Vertices,Finite.Arrows,extra()),Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.source_shape(),Lift(P),Lift(meaning)>:
  match m:
    case Model.Model{map,valid,hold}: Model.Model{map,valid,p => b => member => holds(P,meaning,map,hold,p,b,member)}
