import Base
import ../encoding/Construct.bend as Encoding
import ../metamodel/Shape.bend as Shape
import ../reification/Tags.bend as Tags
import ../../DPGraph/ambient/Binding.bend as Ambient
import ./Candidate.bend as Candidate
import ./Source.bend as Source
import ./FixtureSource.bend as Context
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_reflection/KeyFixture.bend as Prior
import ../encoding/Admission.bend as Admission
import ../canonical_arities/Construct.bend as Arities
import ../realization/Arguments.bend as Exact
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic

# Each resource observes the same fixed source data. None assumes a model,
# support, separation, or a selected arity-discipline proof.

def empty_valid(+f: Empty) -> Formula.Valid(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Syntax.empty_decode(f)):
  match f:

def empty_formulas() -> Fn.Realizes(Empty,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,Fn.Code{Syntax.empty_decode}):
  f => (Syntax.empty_decode(f),{==})

def empty_arguments() -> Exact.Exact<Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.empty_decode,Syntax.empty_evaluate>:
  Prior.empty_arguments()

# [proof->req~formalcd-realization-boundaries~1]
def empty_admission() -> Admission.Inputs<Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate>:
  Admission.Inputs{Context.image_valid(),Context.image_valid(),Context.image_valid(),Context.metadata_live(),Syntax.endpoint_live(),empty_formulas(),empty_arguments()}

# [proof->req~formalcd-formula-identity~1]
def empty_arities() -> Arities.Inputs<Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate>:
  Arities.Inputs{Syntax.endpoint_live(),empty_formulas(),empty_arguments(),empty_formulas(),empty_valid,empty_arguments()}

# [proof->req~formalcd-realization-boundaries~1]
def empty_inputs() -> Source.Inputs<Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity>:
  Source.Inputs{empty_admission(),empty_admission(),empty_admission(),Context.image_valid(),Context.name_inputs(),empty_arities(),Syntax.endpoint_live(),empty_formulas(),empty_arguments(),Context.kinds(),Context.annotations(),Context.annotations(),Context.annotations()}

def repeated_formulas() -> Fn.Realizes(Unit,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,Fn.Code{Syntax.positive_decode}):
  f => (Syntax.positive_decode(f),{==})

def repeated_arguments() -> Exact.Exact<Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.positive_decode,Syntax.positive_evaluate>:
  Syntax.positive_arguments()

# [proof->req~formalcd-realization-boundaries~1]
def repeated_admission() -> Admission.Inputs<Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate>:
  Admission.Inputs{Context.image_valid(),Context.image_valid(),Context.image_valid(),Context.metadata_live(),Syntax.endpoint_live(),repeated_formulas(),repeated_arguments()}

# [proof->req~formalcd-formula-identity~1]
def repeated_arities() -> Arities.Inputs<Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate>:
  Arities.Inputs{Syntax.endpoint_live(),repeated_formulas(),repeated_arguments(),repeated_formulas(),f => Syntax.full_valid(True{}),repeated_arguments()}

# [proof->req~formalcd-realization-boundaries~1]
def repeated_inputs() -> Source.Inputs<Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity>:
  Source.Inputs{repeated_admission(),repeated_admission(),repeated_admission(),Context.image_valid(),Context.name_inputs(),repeated_arities(),Syntax.endpoint_live(),repeated_formulas(),repeated_arguments(),Context.kinds(),Context.annotations(),Context.annotations(),Context.annotations()}

def zero_formulas() -> Fn.Realizes(Unit,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,Fn.Code{Syntax.zero_decode}):
  f => (Syntax.zero_decode(f),{==})

def zero_arguments() -> Exact.Exact<Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.zero_decode,Syntax.zero_evaluate>:
  Exact.Exact{Syntax.zero_argument_live,Syntax.zero_argument_target}

# [proof->req~formalcd-realization-boundaries~1]
def zero_admission() -> Admission.Inputs<Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate>:
  Admission.Inputs{Context.image_valid(),Context.image_valid(),Context.image_valid(),Context.metadata_live(),Syntax.endpoint_live(),zero_formulas(),zero_arguments()}

# [proof->req~formalcd-formula-identity~1]
def zero_arities() -> Arities.Inputs<Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate>:
  Arities.Inputs{Syntax.endpoint_live(),zero_formulas(),zero_arguments(),zero_formulas(),f => Syntax.zero_valid(),zero_arguments()}

# [proof->req~formalcd-realization-boundaries~1]
def zero_inputs() -> Source.Inputs<Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity>:
  Source.Inputs{zero_admission(),zero_admission(),zero_admission(),Context.image_valid(),Context.name_inputs(),zero_arities(),Syntax.endpoint_live(),zero_formulas(),zero_arguments(),Context.kinds(),Context.annotations(),Context.annotations(),Context.annotations()}

def collision_formulas() -> Fn.Realizes(Bool,Formula.Code<Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge>,Fn.Code{Syntax.collision_decode}):
  f => (Syntax.collision_decode(f),{==})

def collision_arguments() -> Exact.Exact<Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.collision_decode,Syntax.collision_evaluate>:
  Syntax.collision_arguments()

# [proof->req~formalcd-realization-boundaries~1]
def collision_admission() -> Admission.Inputs<Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate>:
  Admission.Inputs{Context.image_valid(),Context.image_valid(),Context.image_valid(),Context.metadata_live(),Syntax.endpoint_live(),collision_formulas(),collision_arguments()}

# [proof->req~formalcd-formula-identity~1]
def collision_arities() -> Arities.Inputs<Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate>:
  Arities.Inputs{Syntax.endpoint_live(),collision_formulas(),collision_arguments(),collision_formulas(),f => Syntax.full_valid(f),collision_arguments()}

# [proof->req~formalcd-realization-boundaries~1]
def collision_inputs() -> Source.Inputs<Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity>:
  Source.Inputs{collision_admission(),collision_admission(),collision_admission(),Context.image_valid(),Context.name_inputs(),collision_arities(),Syntax.endpoint_live(),collision_formulas(),collision_arguments(),Context.kinds(),Context.annotations(),Context.annotations(),Context.annotations()}

# Admission remains checked when the actual candidate changes arity.
# [proof->req~formalcd-realization-boundaries~1]
def candidate_admission() -> Admission.Inputs<Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Candidate.decode(),Candidate.evaluate()>:
  Admission.Inputs{Context.image_valid(),Context.image_valid(),Context.image_valid(),Context.metadata_live(),Syntax.endpoint_live(),Candidate.formulas(),Candidate.arguments()}

# [proof->req~formalcd-formula-identity~1]
def candidate_arities() -> Arities.Inputs<Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Syntax.shape(),Candidate.decode(),Candidate.evaluate()>:
  Arities.Inputs{Syntax.endpoint_live(),Candidate.formulas(),Candidate.arguments(),Candidate.formulas(),Candidate.valid,Candidate.arguments()}

# [proof->req~formalcd-realization-boundaries~1]
def candidate_inputs() -> Source.Inputs<Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Candidate.decode(),Candidate.evaluate(),Syntax.arity>:
  Source.Inputs{candidate_admission(),candidate_admission(),candidate_admission(),Context.image_valid(),Context.name_inputs(),candidate_arities(),Syntax.endpoint_live(),Candidate.formulas(),Candidate.arguments(),Context.kinds(),Context.annotations(),Context.annotations(),Context.annotations()}

# All actual encoded vertices and arrows, including isolated vertices, are
# admitted independently of the candidate whole-model law.
# [proof->req~setmap-semantic-graph~1]
def candidate_full_admission() -> Ambient.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Shape.Node,Shape.Edge,Shape.shape(),Encoding.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Candidate.decode(),Candidate.evaluate())):
  (Encoding.incidence(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Candidate.decode(),Candidate.evaluate()),
   Admission.admission(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context.registry(),Context.metadata(),Context.image(),Syntax.shape(),Candidate.decode(),Candidate.evaluate(),Context.image_valid(),candidate_admission()))
