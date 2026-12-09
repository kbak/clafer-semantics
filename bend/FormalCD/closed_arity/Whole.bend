import Base
import ./Context.bend as Context
import ./Interpretation.bend as Interpretation
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../disciplines/ArityPacket.bend as ArityPacket
import ../disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../canonical_names/Context.bend as NameContext
import ../canonical_names/Construct.bend as Names
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_arities/Construct.bend as Arities
import ../canonical_arities/Descriptor.bend as CanonicalDescriptor
import ../canonical_arities/Packet.bend as CanonicalPacket
import ../canonical_builtins/Inclusions.bend as Inclusions
import ../canonical_builtins/Unary.bend as Unary
import ../canonical_builtins/Partitions.bend as Partitions
import ../canonical_restrictions/Choice.bend as Choice
import ../canonical_restrictions/LiteralKey.bend as Key
import ../canonical_reflection/Arguments.bend as Total
import ../canonical_reflection/KeySatisfaction.bend as LiteralKey
import ../encoding/Admission.bend as Admission
import ../encoding/Construct.bend as Encoding
import ../realization/Arguments.bend as Arguments
import ../realization/Conditions.bend as Conditions
import ../reification/Reserved.bend as Reserved
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Bindings.bend as Bindings
import ../structure/Arrow.bend as UnaryBinding
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/Extension.bend as Extension
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic_views/Arrow.bend as Arrow
import ../../DPGraph/semantic_views/Binding.bend as Ambient
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

import ../canonical_model/Source.bend as Source
import ./Model.bend as Closed
import ./Construct.bend as Construct
import ./Declarations.bend as Cases
import ./Reference.bend as Reference
import ./Projection.bend as Projection
import ./Lift.bend as Lift
import ../../DPGraph/ambient/Arrow.bend as RawArrow
import ../../DPGraph/signature/Arity.bend as BuiltinArity

def valid_live(+f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, valid: Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),f)) -> FormulaSatisfaction.Live(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,f):
  match f:
    case Formula.Formula{p,b}:
      Graph.realizes(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge,Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra())(p),Shape.shape(),b,valid)

# Full symbol equality and every vertex/edge observation are transported.
# [proof->req~formalcd-formula-identity~1]
def entry(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>,
    reference:Reference.Inputs<Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Shape.shape(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),view>,inputs: Source.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>, conditions: Source.SourceConditions(V,E,F,S,A,R,decode,evaluate),
    +p: Meta.Symbol(), +binding: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>,
    member: Declarations.Entry<Formula.Formula{p,binding}>) -> Closed.Holds(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,Formula.Formula{p,binding}):
  match member:
    case Declarations.Member{d,same}:
      FormulaSatisfaction.transport(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Interpretation.meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,registry,Closed.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view)),Interpretation.respects(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,registry,Closed.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view)),view,Declarations.declaration(d),Formula.Formula{p,binding},valid_live(Declarations.declaration(d),Declarations.valid(d)),same,Cases.declaration(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs,conditions,d))

def declared(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>,
    reference:Reference.Inputs<Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Shape.shape(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),view>,inputs: Source.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>, conditions: Source.SourceConditions(V,E,F,S,A,R,decode,evaluate),
    +p: Meta.Symbol(), +binding: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>,
    proof: Diagram.Declared(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Declarations.declarations,p,binding)) -> Closed.Holds(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,Formula.Formula{p,binding}):
  match proof:
    case (valid,member): entry(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs,conditions,p,binding,member)

# This is the existing whole-model predicate over the entire declaration bank.
# [proof->req~formalcd-metamodel-realization~1]
def of_conditions(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>,
    reference:Reference.Inputs<Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Shape.shape(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),view>,inputs: Source.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>, conditions: Source.SourceConditions(V,E,F,S,A,R,decode,evaluate)) -> Closed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view):
  p => binding => proof => declared(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs,conditions,p,binding,proof)

# The certified model retains the actual canonical graph map.
# [proof->req~formalcd-metamodel-realization~1]
def model(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>,
    map:Graph.Valid(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.shape(),Ambient.shape(Tags.Object<V,E,F,S>),view),reference:Reference.Inputs<Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Shape.shape(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),view>,inputs: Source.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>, conditions: Source.SourceConditions(V,E,F,S,A,R,decode,evaluate)) ->
    Model.Model<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.shape(),Ambient.shape(Tags.Object<V,E,F,S>),Declarations.declarations,Interpretation.meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,registry,Closed.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view))>:
  Model.Model{view,map,of_conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs,conditions)}

# Necessity consumes one existing whole-model witness and queries a real member.
# [proof->req~formalcd-metamodel-realization~1]
def supported(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>,
    exact:Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Projection.binding(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,view),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),model: Closed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view)) -> Conditions.Supported(F,S,A,R,V,E,decode):
  Total.reflect(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Lift.reflect(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Builtin.Total{},UnaryBinding.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Args{}),view,Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Graph.realizes(BuiltinArity.vertices(Builtin.Total{}),BuiltinArity.edges(Builtin.Total{}),Shape.Node,Shape.Edge,BuiltinArity.shape(Builtin.Total{}),Shape.shape(),UnaryBinding.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Args{}),Declarations.valid(Declarations.ArgsTotal{})),exact,model(Inl{Builtin.Total{}},UnaryBinding.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Args{}),(Declarations.valid(Declarations.ArgsTotal{}),Declarations.indexed(Declarations.ArgsTotal{})))))

# [proof->req~formalcd-metamodel-realization~1]
def separated(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>,
    exact:Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Projection.binding(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,view),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),model: Closed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view)) -> Key.Separated(V,E,F,S,A,R,decode,evaluate):
  LiteralKey.separated(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Lift.reflect(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Builtin.KeyFamily{2n},Bindings.key(),view,Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Graph.realizes(BuiltinArity.vertices(Builtin.KeyFamily{2n}),BuiltinArity.edges(Builtin.KeyFamily{2n}),Shape.Node,Shape.Edge,BuiltinArity.shape(Builtin.KeyFamily{2n}),Shape.shape(),Bindings.key(),Declarations.valid(Declarations.LiteralKey{})),exact,model(Inl{Builtin.KeyFamily{2n}},Bindings.key(),(Declarations.valid(Declarations.LiteralKey{}),Declarations.indexed(Declarations.LiteralKey{})))))

# A single affine model yields the exact indexed conjunction.
# [proof->req~formalcd-metamodel-realization~1]
def conditions_at(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>,
    +i: Index.At(2n), exact:Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Projection.binding(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,view),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),model: Closed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view)) -> Choice.Branch(Conditions.Supported(F,S,A,R,V,E,decode),Key.Separated(V,E,F,S,A,R,decode,evaluate),i):
  match i:
    case Index.ZeroIndex{}: supported(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,exact,model)
    case Index.NextIndex{j}: separated(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,exact,model)

# [proof->req~formalcd-metamodel-realization~1]
def conditions(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>,
    exact:Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Projection.binding(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,view),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),model: Closed.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view)) -> Source.SourceConditions(V,E,F,S,A,R,decode,evaluate):
  i => conditions_at(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,i,exact,model)

# The certified result's graph map is the actual encoding, with every observation.
# [proof->req~formalcd-metamodel-realization~1]
def model_code(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>,
    map:Graph.Valid(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.shape(),Ambient.shape(Tags.Object<V,E,F,S>),view),reference:Reference.Inputs<Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Shape.shape(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),view>,inputs: Source.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>, conditions: Source.SourceConditions(V,E,F,S,A,R,decode,evaluate)) ->
    {Model.underlying(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.shape(),Ambient.shape(Tags.Object<V,E,F,S>),Declarations.declarations,Interpretation.meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,registry,Closed.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view)),model(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,map,reference,inputs,conditions)) == view : Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>}:
  {==}
