import Base
import ../disciplines/FiberArity.bend as Arity
import ./Whole.bend as Whole
import ./Model.bend as Model
import ./Context.bend as Context
import ./Interpretation.bend as Interpretation
import ../canonical_model/Fixture.bend as Previous
import ../canonical_model/FixtureResources.bend as Resources
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_restrictions/Support.bend as Support
import ../canonical_restrictions/LiteralKey.bend as Key
import ../canonical_reflection/KeyFixture.bend as Original
import ../canonical_names/Context.bend as NameContext
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_arities/Packet.bend as Packet
import ../canonical_arities/Descriptor.bend as Descriptor
import ../disciplines/FiberDescriptor.bend as FiberDescriptor
import ../disciplines/ArityPacket.bend as ArityPacket
import ../reification/Tags.bend as Tags
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../metamodel/Declarations.bend as Declarations
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../encoding/Construct.bend as Encoding
import ../encoding/Admission.bend as Admission
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/restriction/Model.bend as DPModel
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Ambient
import ../../DPGraph/semantic/Fixture.bend as Logic

import ./Default.bend as Default
import ./Reference.bend as Reference

def map_valid(-U:Data,-V:Data,-E:Data,+shape:Graph.Shape<V,E>,+code:Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,admitted:Ambient.Valid(U,V,E,shape,code)) -> Graph.Valid(V,E,Vertex.Code<U>,Arrow.Code<U>,shape,Ambient.shape(U),code):
  match admitted:
    case (valid,admission): valid

def empty_binding() -> Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>>,Arrow.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>>>:
  Default.code(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate)

# [proof->req~setmap-semantic-graph~1]
def empty_admitted() -> Ambient.Valid(Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Shape.Node,Shape.Edge,Shape.shape(),empty_binding()):
  Default.valid(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Source.image_valid(),Resources.empty_admission())

def empty_reference() -> Reference.Inputs<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Shape.Node,Shape.Edge,Shape.shape(),Encoding.code(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate),empty_binding()>:
  Reference.Inputs{empty_admitted(),empty_admitted(),empty_admitted(),Default.exact(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate)}

# [proof->req~formalcd-metamodel-realization~1]
def empty_holds() -> Model.IsModel(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity,empty_binding()):
  Whole.of_conditions(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity,empty_binding(),empty_reference(),Resources.empty_inputs(),Previous.empty_conditions())

# This is the actual closed model, with no selector or alignment parameter.
# [proof->req~formalcd-metamodel-realization~1]
def empty_model() -> DPModel.Model<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>>,Arrow.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>>,Shape.shape(),Ambient.shape(Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>),Declarations.declarations,Interpretation.meaning(Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),Source.registry(),Model.context(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity,empty_binding()))>:
  Whole.model(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity,empty_binding(),map_valid(Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Shape.Node,Shape.Edge,Shape.shape(),empty_binding(),empty_admitted()),empty_reference(),Resources.empty_inputs(),Previous.empty_conditions())

def repeated_binding() -> Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,Arrow.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>>:
  Default.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)

# [proof->req~setmap-semantic-graph~1]
def repeated_admitted() -> Ambient.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Shape.Node,Shape.Edge,Shape.shape(),repeated_binding()):
  Default.valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Source.image_valid(),Resources.repeated_admission())

def repeated_reference() -> Reference.Inputs<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Shape.Node,Shape.Edge,Shape.shape(),Encoding.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate),repeated_binding()>:
  Reference.Inputs{repeated_admitted(),repeated_admitted(),repeated_admitted(),Default.exact(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)}

# [proof->req~formalcd-metamodel-realization~1]
def repeated_holds() -> Model.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,repeated_binding()):
  Whole.of_conditions(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,repeated_binding(),repeated_reference(),Resources.repeated_inputs(),Previous.repeated_conditions())

# This is the actual closed model, with no selector or alignment parameter.
# [proof->req~formalcd-metamodel-realization~1]
def repeated_model() -> DPModel.Model<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,Arrow.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,Shape.shape(),Ambient.shape(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>),Declarations.declarations,Interpretation.meaning(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Syntax.arity,Syntax.shape(),Source.registry(),Model.context(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,repeated_binding()))>:
  Whole.model(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,repeated_binding(),map_valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Shape.Node,Shape.Edge,Shape.shape(),repeated_binding(),repeated_admitted()),repeated_reference(),Resources.repeated_inputs(),Previous.repeated_conditions())

def zero_binding() -> Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>,Arrow.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>>>:
  Default.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate)

# [proof->req~setmap-semantic-graph~1]
def zero_admitted() -> Ambient.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Shape.Node,Shape.Edge,Shape.shape(),zero_binding()):
  Default.valid(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Source.image_valid(),Resources.zero_admission())

# [proof->req~formalcd-realization-boundaries~1]
def zero_rejected(model: Model.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity,zero_binding())) -> Empty:
  Support.empty_result(Empty,Logic.absurd(Empty),Whole.supported(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity,zero_binding(),Default.exact(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate),model)(Unit{}))

def collision_binding() -> Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>>,Arrow.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>>>:
  Default.code(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate)

# [proof->req~setmap-semantic-graph~1]
def collision_admitted() -> Ambient.Valid(Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Shape.Node,Shape.Edge,Shape.shape(),collision_binding()):
  Default.valid(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Source.image_valid(),Resources.collision_admission())

# [proof->req~formalcd-realization-boundaries~1]
def collision_rejected(model: Model.IsModel(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity,collision_binding())) -> Empty:
  Syntax.collision_not_key(Key.of_separated(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Whole.separated(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity,collision_binding(),Default.exact(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Source.registry(),Source.metadata(),Source.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate),model)))
