import Base
import ./Candidate.bend as Candidate
import ./Observation.bend as Observation
import ./Arguments.bend as Arguments
import ./Admission.bend as Admission
import ../realization/Bank.bend as Bank
import ../realization/Arguments.bend as Original
import ../reification/Candidate.bend as Registry
import ../reification/Fixture.bend as RegistryProof
import ../reification/Tags.bend as Tags
import ../vocabulary/Formula.bend as Formula
import ../metamodel/Shape.bend as Shape
import ../metamodel/Fixture.bend as ShapeProof
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/ambient/Binding.bend as Binding
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/support/Core.bend as Key

# The canonical full-binding law is fixed while the executable target is mutated.
# [proof->req~formalcd-metamodel-realization~1]
def argument_target(+f: Unit, +i: Bool) ->
    Fn.At(Bool,Bool,Graph.edge_code(Arity.Opposite,Bool,Unit,Bool,
      Formula.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Bool,Candidate.decode(f))),i,Candidate.evaluate(f,i)):
  {==}

# [proof->req~formalcd-metamodel-realization~1]
def arguments() -> Original.Exact<Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Bool,Candidate.decode,Candidate.evaluate>:
  Original.Exact{f => i => (Candidate.evaluate(f,i),{==}),argument_target}

# [proof->req~formalcd-metamodel-realization~1]
def canonical_binding() -> Binding.Binding<Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Shape.Node,Shape.Edge,Shape.shape()>:
  Admission.binding(Unit,Bool,Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,
    Registry.registry(),Candidate.metadata(),Registry.image(),Candidate.shape(),Candidate.decode,Candidate.evaluate,
    RegistryProof.exact_image(),Admission.Inputs{RegistryProof.exact_image(),RegistryProof.exact_image(),RegistryProof.exact_image(),
      Candidate.metadata_live(),Candidate.shape_valid(),f => (Candidate.decode(f),{==}),arguments()})

def member(p: Symbol.Symbol, b: Graph.Code<Arity.vertices(p),Arity.edges(p),Unit,Bool>) -> Type:
  Formula.Same(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Bool,Candidate.decode(Unit{}),Formula.Formula{p,b})

def formula_valid(+f: Unit) -> Formula.Valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Bool,Candidate.shape(),Candidate.decode(f)):
  (x => (Unit{},{==}),i => (False{},({==},({==},{==}))))

def covers(+c: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Bool>,
    valid: Formula.Valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Bool,Candidate.shape(),c),
    mem: member(Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Bool,c),Formula.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Bool,c))) ->
    &f: Unit -> Formula.Same(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Bool,Candidate.decode(f),c):
  match c:
    case Formula.Formula{p,b}: (Unit{},mem)

# [proof->req~formalcd-formula-identity~1]
def bank() -> Bank.Exact<Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Bool,Candidate.shape(),Candidate.decode,member>:
  Bank.Exact{f => (Candidate.decode(f),{==}),f => (formula_valid(f),Formula.refl(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Bool,Candidate.decode(f))),
    covers,x => y => same => Registry.unit_equal(x,y)}

# [proof->req~span-representation~1]
def repeated_distinct(same: Key.Same(
    Arrow.Head(Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Candidate.arrow(Shape.Args{})),
    Arrow.Identity(Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Candidate.arrow(Shape.Args{})),
    Arrow.key(Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Candidate.arrow(Shape.Args{})),Observation.arg(False{}),Observation.arg(True{}))) -> Empty:
  Logic.false_true(Equal.cong(Arrow.Head(Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Candidate.arrow(Shape.Args{})),Bool,
    Observation.position,Observation.arg(False{}),Observation.arg(True{}),same))

# [proof->req~formalcd-metamodel-realization~1]
def repeated_targets() -> {Observation.endpoint(Shape.Args{},Observation.arg(False{})) == Observation.endpoint(Shape.Args{},Observation.arg(True{})) : Tags.Object<Unit,Bool,Unit,Symbol.Symbol>}:
  {==}

# [proof->req~formalcd-metamodel-shape~1]
def name_arrows_distinct(same: {Shape.Name{} == Shape.PredefName{} : Shape.Edge}) -> Empty:
  ShapeProof.name_distinct(same)
