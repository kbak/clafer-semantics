import Base
import ./ModelsBuiltins.bend as Builtins
import ./Declarations.bend as Declarations
import ./Basic.bend as Basic
import ../vc/Fixture.bend as Fixture
import ../vc/FixtureModel.bend as ModelMap
import ../vc/FixtureSatisfaction.bend as VCSatisfaction
import ../vc/Shape.bend as Shape
import ../vc/Graph.bend as Carrier
import ../vc/Vocabulary.bend as Meta
import ../vc/Interpretation.bend as Interpretation
import ../integer/Integer.bend as Z
import ../integer/Fixture.bend as Integer
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/restriction/Model.bend as Model

def valid_live(+f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Shape.Node,Carrier.Edge>, valid: Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Shape.Node,Carrier.Edge,Carrier.shape(),f)) -> FormulaSatisfaction.Live(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Shape.Node,Carrier.Edge,f):
  match f:
    case Formula.Formula{p,b}:
      Graph.realizes(Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),Shape.Node,Carrier.Edge,Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra())(p),Carrier.shape(),b,valid)

def respects() -> Diagram.Extensional(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Interpretation.meaning(Integer.Object,Integer.realization())):
  Extension.meaning_respects(Meta.Extra,Meta.vertices,Meta.edges,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Concrete.Meaning(Integer.Object),Interpretation.extra(Integer.Object,Integer.realization()),
    Concrete.respects(Integer.Object),Interpretation.extra_respects(Integer.Object,Integer.realization()))

# Every entry is checked at its authored symbol and complete graph binding.
# [proof->req~formalcd-figure21-example~1]
def declaration(+served: Bool, +display: Z.Integer, +ecu: Z.Integer,
    +yes: {Fixture.accepted(served,display,ecu) == True{} : Bool}, +d: Declarations.Declaration) -> Builtins.Holds(served,display,ecu,Declarations.declaration(d)):
  match d:
    case Declarations.Disjoint{}: Builtins.disjoint(served,display,ecu)
    case Declarations.Cover{}: Builtins.cover(served,display,ecu)
    case Declarations.Inverse{}: Builtins.inverse(served,display,ecu)
    case Declarations.I1{}: Builtins.i1(served,display,ecu)
    case Declarations.I2{}: Builtins.i2(served,display,ecu)
    case Declarations.DisplayMult{}: Builtins.display_bound(served,display,ecu)
    case Declarations.VersionMult{}: Builtins.version_bound(served,display,ecu)
    case Declarations.ServerMult{}: Builtins.server_bound(served,display,ecu)
    case Declarations.VersionSet{}: Builtins.version_set(served,display,ecu)
    case Declarations.ServerSet{}: Builtins.server_set(served,display,ecu)
    case Declarations.DisplaySet{}: Builtins.display_set(served,display,ecu)
    case Declarations.VCDeclaration{}: VCSatisfaction.checker_sound(served,display,ecu,yes)

def to_at(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Shape.Node,Carrier.Edge>, proof: Builtins.Holds(served,display,ecu,f)) ->
    FormulaSatisfaction.At(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Interpretation.meaning(Integer.Object,Integer.realization()),ModelMap.model(served,display,ecu),f):
  match f:
    case Formula.Formula{p,b}: proof

def entry(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +yes: {Fixture.accepted(served,display,ecu) == True{} : Bool},
    +p: Meta.Symbol(), +b: Graph.Code<Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),Shape.Node,Carrier.Edge>,
    member: Declarations.Entry<Formula.Formula{p,b}>) -> Builtins.Holds(served,display,ecu,Formula.Formula{p,b}):
  match member:
    case Declarations.Member{d,same}:
      FormulaSatisfaction.transport(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Interpretation.meaning(Integer.Object,Integer.realization()),respects(),ModelMap.model(served,display,ecu),Declarations.declaration(d),Formula.Formula{p,b},
        valid_live(Declarations.declaration(d),Declarations.valid(d)),same,to_at(served,display,ecu,Declarations.declaration(d),declaration(served,display,ecu,yes,d)))

def declared(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +yes: {Fixture.accepted(served,display,ecu) == True{} : Bool},
    +p: Meta.Symbol(), +b: Graph.Code<Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),Shape.Node,Carrier.Edge>,
    proof: Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Shape.Node,Carrier.Edge,Carrier.shape(),Declarations.declarations,p,b)) -> Builtins.Holds(served,display,ecu,Formula.Formula{p,b}):
  match proof:
    case (valid,member): entry(served,display,ecu,yes,p,b,member)

# [impl->req~formalcd-figure21-example~1]
def IsModel(+served: Bool, +display: Z.Integer, +ecu: Z.Integer) -> Type:
  Model.IsModel(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Carrier.shape(),Declarations.declarations,Interpretation.meaning(Integer.Object,Integer.realization()),ModelMap.model(served,display,ecu))

# This quantifies all declared full bindings, including their equality closure.
# [proof->req~formalcd-figure21-example~1]
def checker_sound(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +yes: {Fixture.accepted(served,display,ecu) == True{} : Bool}) -> IsModel(served,display,ecu):
  p => b => proof => declared(served,display,ecu,yes,p,b,proof)

# The actual complete model retains the original five-arrow interpretation map.
# [proof->req~formalcd-figure21-example~1]
def model(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, +yes: {Fixture.accepted(served,display,ecu) == True{} : Bool}) ->
    Model.Model<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Carrier.shape(),Ambient.shape(Integer.Object),Declarations.declarations,Interpretation.meaning(Integer.Object,Integer.realization())>:
  Model.Model{ModelMap.model(served,display,ecu),ModelMap.valid(served,display,ecu),checker_sound(served,display,ecu,yes)}

# The VC requirement is an actual member of the same complete declaration bank.
# [proof->req~formalcd-figure21-example~1]
def vc(+served: Bool, +display: Z.Integer, +ecu: Z.Integer, proof: IsModel(served,display,ecu)) -> VCSatisfaction.Satisfies(served,display,ecu):
  proof(Inr{Meta.VC{}},Carrier.binding(),(Meta.formula_valid(),Declarations.indexed(Declarations.VCDeclaration{})))
