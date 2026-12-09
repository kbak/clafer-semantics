import Base
import ./Partitions.bend as Partitions
import ../../DPGraph/semantic/Function.bend as Fn
import ./Unary.bend as Unary
import ./Inclusions.bend as Inclusions
import ../encoding/Construct.bend as Encoding
import ../encoding/Admission.bend as Admission
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/Extension.bend as Extension
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Vocabulary.bend as Meta
import ../metamodel/Shape.bend as Shape
import ../disciplines/Context.bend as Context
import ../disciplines/Interpretation.bend as Interpretation
import ../reification/Tags.bend as Tags
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow

# The actual Figure 21c declaration under the existing extended interpretation.
# No validity or selection property of the discipline context is needed here.
# [impl->req~formalcd-metamodel-realization~1]
def FormulaMeaning(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>, +formula: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>) -> Type:
  match formula:
    case Formula.Formula{p,b}:
      Semantics.CodeSatisfies(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Interpretation.meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,registry,context),p,b,Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))

def Satisfied(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>, +d: Declarations.Declaration) -> Type:
  FormulaMeaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Declarations.declaration(d))

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-interpretation~1]
def inclusion(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>, +which: Inclusions.Case, inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>, inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>, inputs2: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>) -> Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Inclusions.declaration(which)):
  match which:
    case Inclusions.Classes{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.Classes{},inputs0,inputs1,inputs2)
    case Inclusions.Maps{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.Maps{},inputs0,inputs1,inputs2)
    case Inclusions.InclusionMaps{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.InclusionMaps{},inputs0,inputs1,inputs2)
    case Inclusions.Predefined{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.Predefined{},inputs0,inputs1,inputs2)
    case Inclusions.Singletons{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.Singletons{},inputs0,inputs1,inputs2)
    case Inclusions.Domains{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.Domains{},inputs0,inputs1,inputs2)
    case Inclusions.ReservedStrings{}: Inclusions.inclusion_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Inclusions.ReservedStrings{},inputs0,inputs1,inputs2)

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-interpretation~1]
def total(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>, +which: Unary.FunctionCase, inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>, inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>) -> Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Unary.total_declaration(which)):
  match which:
    case Unary.Names{}: Unary.total_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Names{},inputs0,inputs1)
    case Unary.ReservedNames{}: Unary.total_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.ReservedNames{},inputs0,inputs1)
    case Unary.Sources{}: Unary.total_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Sources{},inputs0,inputs1)
    case Unary.Targets{}: Unary.total_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Targets{},inputs0,inputs1)
    case Unary.Predicates{}: Unary.total_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Predicates{},inputs0,inputs1)

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-interpretation~1]
def single(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>, +which: Unary.FunctionCase, inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>, inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>) -> Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Unary.single_declaration(which)):
  match which:
    case Unary.Names{}: Unary.single_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Names{},inputs0,inputs1)
    case Unary.ReservedNames{}: Unary.single_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.ReservedNames{},inputs0,inputs1)
    case Unary.Sources{}: Unary.single_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Sources{},inputs0,inputs1)
    case Unary.Targets{}: Unary.single_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Targets{},inputs0,inputs1)
    case Unary.Predicates{}: Unary.single_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Predicates{},inputs0,inputs1)

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-interpretation~1]
def set(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>, +which: Unary.FunctionCase, inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>, inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>) -> Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Unary.set_declaration(which)):
  match which:
    case Unary.Names{}: Unary.set_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Names{},inputs0,inputs1)
    case Unary.ReservedNames{}: Unary.set_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.ReservedNames{},inputs0,inputs1)
    case Unary.Sources{}: Unary.set_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Sources{},inputs0,inputs1)
    case Unary.Targets{}: Unary.set_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Targets{},inputs0,inputs1)
    case Unary.Predicates{}: Unary.set_from_inputs(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Unary.Predicates{},inputs0,inputs1)

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-cover~1]
def classifiers_cover(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>) -> Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Declarations.ClassifiersCover{}):
  Partitions.classifiers_cover_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-disjointness~1]
def classifiers_disjoint(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>) -> Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Declarations.ClassifiersDisjoint{}):
  Partitions.classifiers_disjoint_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-cover~1]
def predefined_cover(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>, kinds: Metadata.RegistryLive(Id,registry), annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)), refinement: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)), admission_annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))) -> Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Declarations.PredefinedCover{}):
  Partitions.predefined_cover_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,kinds,annotations,refinement,admission_annotations)

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-disjointness~1]
def predefined_disjoint(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @p: S -> Graph.Shape<A(p),R(p)>, +context: Context.Code<Tags.Object<V,E,F,S>,Id,S,A,R,V,E>, kinds: Metadata.RegistryLive(Id,registry), annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata)), admission_annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))) -> Satisfied(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,context,Declarations.PredefinedDisjoint{}):
  Partitions.predefined_disjoint_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,kinds,annotations,admission_annotations)
