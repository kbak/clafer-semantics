import Base
import ../encoding/Admission.bend as Admission
import ./Packet.bend as Complete
import ../canonical_restrictions/WrappedFunction.bend as Wrapped
import ../encoding/Construct.bend as Construct
import ../encoding/Spans.bend as Spans
import ../encoding/Actions.bend as Actions
import ../encoding/Functions.bend as Functions
import ../encoding/Predefined.bend as Predefined
import ../reification/Tags.bend as Tags
import ../reification/Extents.bend as Extents
import ../reification/Basic.bend as Basic
import ../reification/Classification.bend as Classification
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../metamodel/Declarations.bend as Declarations
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/predicates/Unary.bend as Law
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/signature/Vocabulary.bend as Vocabulary
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/referent/Image.bend as Image

# SoSyM Figure 21c/Table 3: these five arrows have one original link per source.
# This does not require their target values (in particular names) to be injective.
# [impl->req~formalcd-metamodel-realization~1]
type FunctionCase is Data:
  Names{}
  ReservedNames{}
  Sources{}
  Targets{}
  Predicates{}

def edge(which: FunctionCase) -> Shape.Edge:
  match which:
    case Names{}: Shape.Name{}
    case ReservedNames{}: Shape.PredefName{}
    case Sources{}: Shape.So{}
    case Targets{}: Shape.Ta{}
    case Predicates{}: Shape.Pred{}

# [proof->req~predicate-unary-maps~1]
def function_total(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>) ->
    Dispatch.total(U,Complete.packet(U,Spans.function(U,s,t,f))):
  match s t f:
    case Vertex.Code{A,a} Vertex.Code{B,b} Fn.Code{action}:
      x => (Vertex.Box{x},{==})

# [proof->req~predicate-unary-maps~1]
def function_single(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>) ->
    Dispatch.single_valued(U,Complete.packet(U,Spans.function(U,s,t,f))):
  Wrapped.single(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f)

# [proof->req~predicate-unary-maps~1]
def function_set(-U: Data, +s: Vertex.Code<U>, +t: Vertex.Code<U>, +f: Fn.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t)>) ->
    Dispatch.set_valued(U,Complete.packet(U,Spans.function(U,s,t,f))):
  Law.single_to_set(Vertex.Carrier(U,s),Vertex.Carrier(U,t),Vertex.Box<Vertex.Carrier(U,s)>,Vertex.Box<Vertex.Carrier(U,s)>,Wrapped.span(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f),Wrapped.key(Vertex.Carrier(U,s)),Wrapped.single(Vertex.Carrier(U,s),Vertex.Carrier(U,t),f))

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-unary-maps~1]
def total(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +which: FunctionCase) -> Dispatch.total(Tags.Object<V,E,F,S>,Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))):
  match which:
    case Names{}: function_total(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata)))
    case ReservedNames{}: function_total(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Predefined.action(V,E,Id,H,metadata,image))
    case Sources{}: function_total(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.source(V,E,shape)))
    case Targets{}: function_total(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.target(V,E,shape)))
    case Predicates{}: function_total(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Formula{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Signature{}),Functions.boxed(F,S,Functions.predicate(F,S,A,R,V,E,decode)))

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-unary-maps~1]
def single(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +which: FunctionCase) -> Dispatch.single_valued(Tags.Object<V,E,F,S>,Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))):
  match which:
    case Names{}: function_single(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata)))
    case ReservedNames{}: function_single(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Predefined.action(V,E,Id,H,metadata,image))
    case Sources{}: function_single(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.source(V,E,shape)))
    case Targets{}: function_single(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.target(V,E,shape)))
    case Predicates{}: function_single(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Formula{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Signature{}),Functions.boxed(F,S,Functions.predicate(F,S,A,R,V,E,decode)))

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-unary-maps~1]
def set(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +which: FunctionCase) -> Dispatch.set_valued(Tags.Object<V,E,F,S>,Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))):
  match which:
    case Names{}: function_set(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Classifier{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.StringClass{}),Functions.boxed(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata)))
    case ReservedNames{}: function_set(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Predef{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.PredefStr{}),Predefined.action(V,E,Id,H,metadata,image))
    case Sources{}: function_set(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.source(V,E,shape)))
    case Targets{}: function_set(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Map{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Class{}),Functions.boxed(E,V,Functions.target(V,E,shape)))
    case Predicates{}: function_set(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Formula{}),Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.Signature{}),Functions.boxed(F,S,Functions.predicate(F,S,A,R,V,E,decode)))

def total_declaration(which: FunctionCase) -> Declarations.Declaration:
  match which:
    case Names{}: Declarations.NameTotal{}
    case ReservedNames{}: Declarations.PredefNameTotal{}
    case Sources{}: Declarations.SoTotal{}
    case Targets{}: Declarations.TaTotal{}
    case Predicates{}: Declarations.PredTotal{}

def single_declaration(which: FunctionCase) -> Declarations.Declaration:
  match which:
    case Names{}: Declarations.NameSingle{}
    case ReservedNames{}: Declarations.PredefNameSingle{}
    case Sources{}: Declarations.SoSingle{}
    case Targets{}: Declarations.TaSingle{}
    case Predicates{}: Declarations.PredSingle{}

def set_declaration(which: FunctionCase) -> Declarations.Declaration:
  match which:
    case Names{}: Declarations.NameSet{}
    case ReservedNames{}: Declarations.PredefNameSet{}
    case Sources{}: Declarations.SoSet{}
    case Targets{}: Declarations.TaSet{}
    case Predicates{}: Declarations.PredSet{}

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-interpretation~1]
def total_meaning(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +which: FunctionCase,
    vertices: Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.source(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))) & Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.target(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))),
    admitted: Arrow.Valid(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Vocabulary.Total{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which))):
  Concrete.respects(Tags.Object<V,E,F,S>)(Vocabulary.Total{},Packet.unary_code(Tags.Object<V,E,F,S>,Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))),Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),Complete.binding_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),
    Concrete.introduce(Tags.Object<V,E,F,S>,Vocabulary.Total{},Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which))),Complete.admitted(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),vertices,admitted),total(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which)))

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-interpretation~1]
def single_meaning(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +which: FunctionCase,
    vertices: Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.source(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))) & Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.target(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))),
    admitted: Arrow.Valid(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Vocabulary.SingleValued{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which))):
  Concrete.respects(Tags.Object<V,E,F,S>)(Vocabulary.SingleValued{},Packet.unary_code(Tags.Object<V,E,F,S>,Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))),Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),Complete.binding_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),
    Concrete.introduce(Tags.Object<V,E,F,S>,Vocabulary.SingleValued{},Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which))),Complete.admitted(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),vertices,admitted),single(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which)))

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-interpretation~1]
def set_meaning(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +which: FunctionCase,
    vertices: Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.source(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))) & Vertex.Valid(Tags.Object<V,E,F,S>,Arrow.target(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))),
    admitted: Arrow.Valid(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Vocabulary.SetValued{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which))):
  Concrete.respects(Tags.Object<V,E,F,S>)(Vocabulary.SetValued{},Packet.unary_code(Tags.Object<V,E,F,S>,Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)))),Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),Complete.binding_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),
    Concrete.introduce(Tags.Object<V,E,F,S>,Vocabulary.SetValued{},Complete.packet(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which))),Complete.admitted(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),vertices,admitted),set(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which)))

# All resources refer to the same fixed source descriptions. These are source
# admission observations, not satisfaction of any target predicate.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-realization-boundaries~1]
def total_from_inputs(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +which: FunctionCase,
    inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>, inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Vocabulary.Total{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which))):
  total_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,Complete.vertices(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs0,edge(which))),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs1,edge(which)))

# All resources refer to the same fixed source descriptions. These are source
# admission observations, not satisfaction of any target predicate.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-realization-boundaries~1]
def single_from_inputs(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +which: FunctionCase,
    inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>, inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Vocabulary.SingleValued{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which))):
  single_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,Complete.vertices(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs0,edge(which))),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs1,edge(which)))

# All resources refer to the same fixed source descriptions. These are source
# admission observations, not satisfaction of any target predicate.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-realization-boundaries~1]
def set_from_inputs(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, +which: FunctionCase,
    inputs0: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>, inputs1: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>) -> Concrete.Meaning(Tags.Object<V,E,F,S>,Vocabulary.SetValued{},Complete.binding(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which))):
  set_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,which,Complete.vertices(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge(which)),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs0,edge(which))),Admission.arrow_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,inputs1,edge(which)))
