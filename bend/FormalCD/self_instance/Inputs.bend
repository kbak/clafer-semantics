import Base
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Metadata.bend as MetaData
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../reification/Reserved.bend as Reserved
import ../canonical_names/Construct.bend as Names
import ../canonical_names/Square.bend as Square
import ../canonical_arities/Construct.bend as Arities
import ../canonical_model/Source.bend as Source
import ../canonical_restrictions/Choice.bend as Choice
import ../canonical_restrictions/LiteralKey.bend as Key
import ../realization/Conditions.bend as Conditions
import ../closed_arity/ClosedDefault.bend as ClosedDefault
import ../encoding/Admission.bend as Admission
import ../self_inventory/Bank.bend as Bank
import ../self_inventory/Classifier.bend as Classifier
import ../self_inventory/Separation.bend as Separation
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Function.bend as Fn

# SoSyM §6.1.3 Figure 21c. These are observations of the actual source
# metamodel, independently constructed for each affine consumer.
def image() -> Image.Code<Unit,Name.Name,Unit>:
  Image.Code{Fn.identity(Unit),Fn.Code{i => MetaData.canonical_name()},Fn.identity(Unit)}

def unit_equal(+x: Unit, +y: Unit) -> {x == y : Unit}:
  match x y:
    case Unit{} Unit{}: {==}

# [proof->req~formalcd-metamodel-self-instance~1]
def image_valid() -> Image.Valid<Unit,Name.Name,Unit,Reserved.names(Unit,MetaData.registry()),image()>:
  Image.Valid{x => y => Image.Images{x,y,{==},{==}},
    x => (MetaData.canonical_name(),{==}),x => (x,{==}),
    x => y => Image.Factors{{==},{==}},x => y => same => unit_equal(x,y),x => {==}}

def annotations() -> Fn.Realizes(Shape.Node,Metadata.Annotation<Unit>,Metadata.annotations(Shape.Node,Shape.Edge,Unit,MetaData.code())):
  v => (MetaData.predefined(v),{==})

def classes() -> Fn.Realizes(Shape.Node,Name.Name,Metadata.class_names(Shape.Node,Shape.Edge,Unit,MetaData.code())):
  v => (MetaData.class_name(v),{==})

def modes() -> Fn.Realizes(Shape.Edge,Metadata.Mode,Metadata.modes(Shape.Node,Shape.Edge,Unit,MetaData.code())):
  e => (MetaData.mode(e),{==})

def kind_values() -> Fn.Realizes(Unit,Metadata.PredefinedKind,Fn.Code{i => Metadata.Singleton{}}):
  i => (Metadata.Singleton{},{==})

def kinds() -> Metadata.RegistryLive(Unit,MetaData.registry()):
  (i => (MetaData.canonical_name(),{==}),kind_values())

def agreement() -> Square.AgreementInputs<Shape.Node,Shape.Edge,Unit,Unit,MetaData.registry(),MetaData.code(),image()>:
  Square.AgreementInputs{MetaData.naming(),image_valid(),annotations(),classes(),i => (MetaData.canonical_name(),{==})}

def square() -> Square.Inputs<Shape.Node,Shape.Edge,Unit,Unit,MetaData.registry(),MetaData.code(),image()>:
  Square.Inputs{agreement(),agreement(),agreement(),agreement(),MetaData.live(),image_valid(),MetaData.live(),image_valid()}

def names() -> Names.Inputs<Shape.Node,Shape.Edge,Unit,Unit,MetaData.registry(),MetaData.code(),image()>:
  Names.Inputs{MetaData.naming(),MetaData.naming(),MetaData.naming(),MetaData.naming(),annotations(),image_valid(),image_valid(),annotations(),kind_values(),annotations(),kind_values(),modes(),square()}

def formulas() -> Fn.Realizes(Declarations.Declaration,Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>,Fn.Code{Declarations.declaration}):
  d => (Declarations.declaration(d),{==})

# [proof->req~formalcd-metamodel-self-instance~1]
def admission() -> Admission.Inputs<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),image(),Shape.shape(),Declarations.declaration,Classifier.evaluate>:
  Admission.Inputs{image_valid(),image_valid(),image_valid(),MetaData.live(),Shape.valid(),formulas(),Bank.arguments()}

def arities() -> Arities.Inputs<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.shape(),Declarations.declaration,Classifier.evaluate>:
  Arities.Inputs{Shape.valid(),formulas(),Bank.arguments(),formulas(),Declarations.valid,Bank.arguments()}

# [proof->req~formalcd-metamodel-self-instance~1]
def source() -> Source.Inputs<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),image(),Shape.shape(),Declarations.declaration,Classifier.evaluate,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra())>:
  Source.Inputs{admission(),admission(),admission(),image_valid(),names(),arities(),Shape.valid(),formulas(),Bank.arguments(),kinds(),annotations(),annotations(),annotations()}

def references() -> ClosedDefault.Inputs<Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Unit,Unit,MetaData.registry(),MetaData.code(),image(),Shape.shape(),Declarations.declaration,Classifier.evaluate,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra())>:
  ClosedDefault.Inputs{image_valid(),admission(),image_valid(),admission(),image_valid(),admission()}

# [proof->req~formalcd-metamodel-self-instance~1]
def conditions() -> Source.SourceConditions(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Declarations.declaration,Classifier.evaluate):
  Choice.of_pair(Conditions.Supported(Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration),Key.Separated(Shape.Node,Shape.Edge,Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Declarations.declaration,Classifier.evaluate),Classifier.supported(),Separation.separated())
