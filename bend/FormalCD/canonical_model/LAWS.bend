import Base
import ../disciplines/FiberContext.bend as Context
import ../disciplines/NameMeaning.bend as NameMeaning
import ../disciplines/FiberArityMeaning.bend as ArityMeaning
import ../structure/Metadata.bend as Registry
import ../metamodel/Shape.bend as Shape
import ../metamodel/Bindings.bend as Bindings
import ../../DPGraph/signature/Index.bend as Index
import ../metamodel/Vocabulary.bend as Vocabulary
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Meaning.bend as Restriction
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../disciplines/FiberInterpretation.bend as Interpretation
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
import ../structure/Name.bend as Name
import ../metamodel/Declarations.bend as Declarations
import ../structure/Arrow.bend as UnaryBinding
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/referent/Image.bend as Image
import ./Source.bend as Source
import ./Declarations.bend as Cases
import ./Whole.bend as Whole
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../canonical_arities/Fiber.bend as Fiber
import ../canonical_names/Square.bend as Square
import ../canonical_reflection/KeyFixture.bend as Prior
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_restrictions/Support.bend as Support
import ../reification/Classification.bend as Classification
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./FixtureResources.bend as Resources
import ./FixtureSource.bend as Context2
import ./Comparison.bend as Comparison

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_extra_respects:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +registry: Registry.Registry<Id>
  for +context: Context.Code<U,Id,S,A,R,V,E>
  (Diagram.Extensional(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vertex.Code<U>,Arrow.Code<U>,Interpretation.extra(U,Id,S,A,R,V,E,arity,target,registry,context)))

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_interpretation:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +registry: Registry.Registry<Id>
  for +context: Context.Code<U,Id,S,A,R,V,E>
  (Semantics.Interpretation<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Vertex.Code<U>,Arrow.Code<U>>)

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_builtin_forward:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +registry: Registry.Registry<Id>
  for +context: Context.Code<U,Id,S,A,R,V,E>
  for +p: Builtin.Symbol
  for +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>
  for proof: Interpretation.meaning(U,Id,S,A,R,V,E,arity,target,registry,context,Inl{p},binding)
  (Concrete.Meaning(U,p,binding))

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_builtin_backward:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +registry: Registry.Registry<Id>
  for +context: Context.Code<U,Id,S,A,R,V,E>
  for +p: Builtin.Symbol
  for +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>
  for proof: Concrete.Meaning(U,p,binding)
  (Interpretation.meaning(U,Id,S,A,R,V,E,arity,target,registry,context,Inl{p},binding))

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_restricted_forward:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +registry: Registry.Registry<Id>
  for +context: Context.Code<U,Id,S,A,R,V,E>
  for +p: Builtin.Symbol
  for +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>
  for proof: Restriction.Restricted<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Extension.include(Vocabulary.Discipline),Vertex.Code<U>,Arrow.Code<U>,Vocabulary.code(),Interpretation.meaning(U,Id,S,A,R,V,E,arity,target,registry,context),p,binding>
  (Concrete.Meaning(U,p,binding))

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_restricted_backward:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +registry: Registry.Registry<Id>
  for +context: Context.Code<U,Id,S,A,R,V,E>
  for +p: Builtin.Symbol
  for +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>
  for proof: Concrete.Meaning(U,p,binding)
  (Restriction.Restricted<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Extension.include(Vocabulary.Discipline),Vertex.Code<U>,Arrow.Code<U>,Vocabulary.code(),Interpretation.meaning(U,Id,S,A,R,V,E,arity,target,registry,context),p,binding>)

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_satisfies_nd_forward:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +registry: Registry.Registry<Id>
  for +context: Context.Code<U,Id,S,A,R,V,E>
  for +model: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>
  for proof: Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Interpretation.meaning(U,Id,S,A,R,V,E,arity,target,registry,context),Inr{Vocabulary.Nd{}},Shape.name_binding(),model)
  (NameMeaning.Meaning(U,Id,Context.names(U,Id,S,A,R,V,E,context),registry,Graph.compose(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.name_binding(),model)))

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_satisfies_nd_backward:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +registry: Registry.Registry<Id>
  for +context: Context.Code<U,Id,S,A,R,V,E>
  for +model: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>
  for proof: NameMeaning.Meaning(U,Id,Context.names(U,Id,S,A,R,V,E,context),registry,Graph.compose(Shape.NameNode,Shape.NameEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.name_binding(),model))
  (Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Interpretation.meaning(U,Id,S,A,R,V,E,arity,target,registry,context),Inr{Vocabulary.Nd{}},Shape.name_binding(),model))

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_satisfies_ad_forward:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +registry: Registry.Registry<Id>
  for +context: Context.Code<U,Id,S,A,R,V,E>
  for +model: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>
  for proof: Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Interpretation.meaning(U,Id,S,A,R,V,E,arity,target,registry,context),Inr{Vocabulary.Ad{}},Shape.arity_binding(),model)
  (ArityMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,context,Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_binding(),model)))

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_satisfies_ad_backward:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +registry: Registry.Registry<Id>
  for +context: Context.Code<U,Id,S,A,R,V,E>
  for +model: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>
  for proof: ArityMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,context,Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.arity_binding(),model))
  (Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Interpretation.meaning(U,Id,S,A,R,V,E,arity,target,registry,context),Inr{Vocabulary.Ad{}},Shape.arity_binding(),model))

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_satisfies_literal_key_forward:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +registry: Registry.Registry<Id>
  for +context: Context.Code<U,Id,S,A,R,V,E>
  for +model: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>
  for proof: Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Interpretation.meaning(U,Id,S,A,R,V,E,arity,target,registry,context),Inl{Builtin.KeyFamily{2n}},Bindings.key(),model)
  (Concrete.Meaning(U,Builtin.KeyFamily{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Bindings.key(),model)))

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_satisfies_literal_key_backward:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +registry: Registry.Registry<Id>
  for +context: Context.Code<U,Id,S,A,R,V,E>
  for +model: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>
  for proof: Concrete.Meaning(U,Builtin.KeyFamily{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Bindings.key(),model))
  (Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Interpretation.meaning(U,Id,S,A,R,V,E,arity,target,registry,context),Inl{Builtin.KeyFamily{2n}},Bindings.key(),model))

# [proof->req~formalcd-metamodel-disciplines~1]
law interpretation_respects:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +registry: Registry.Registry<Id>
  for +context: Context.Code<U,Id,S,A,R,V,E>
  (Diagram.Extensional(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Vertex.Code<U>,Arrow.Code<U>,Interpretation.meaning(U,Id,S,A,R,V,E,arity,target,registry,context)))

# [proof->req~formalcd-metamodel-realization~1]
law cases_declaration:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Registry.Registry<Id>
  for +metadata: Registry.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> Graph.Shape<A(s),R(s)>
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  for +selected: {CanonicalDescriptor.code(V,E,F,S,A,R,shape,decode,evaluate) == describe(CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)) : Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)>}
  for inputs: Source.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for conditions: Source.SourceConditions(V,E,F,S,A,R,decode,evaluate)
  for +d: Declarations.Declaration
  (Source.Holds(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,Declarations.declaration(d)))

# [proof->req~formalcd-metamodel-realization~1]
law whole_entry:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Registry.Registry<Id>
  for +metadata: Registry.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> Graph.Shape<A(s),R(s)>
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  for +selected: {CanonicalDescriptor.code(V,E,F,S,A,R,shape,decode,evaluate) == describe(CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)) : Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)>}
  for inputs: Source.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for conditions: Source.SourceConditions(V,E,F,S,A,R,decode,evaluate)
  for +p: Vocabulary.Symbol()
  for +binding: Graph.Code<Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices)(p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges)(p),Shape.Node,Shape.Edge>
  for member: Declarations.Entry<Formula.Formula{p,binding}>
  (Source.Holds(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,Formula.Formula{p,binding}))

# [proof->req~formalcd-metamodel-realization~1]
law whole_of_conditions:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Registry.Registry<Id>
  for +metadata: Registry.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> Graph.Shape<A(s),R(s)>
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  for +selected: {CanonicalDescriptor.code(V,E,F,S,A,R,shape,decode,evaluate) == describe(CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)) : Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)>}
  for inputs: Source.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for conditions: Source.SourceConditions(V,E,F,S,A,R,decode,evaluate)
  (Source.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe))

# [proof->req~formalcd-metamodel-realization~1]
law whole_model:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Registry.Registry<Id>
  for +metadata: Registry.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> Graph.Shape<A(s),R(s)>
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  for +selected: {CanonicalDescriptor.code(V,E,F,S,A,R,shape,decode,evaluate) == describe(CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)) : Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)>}
  for inputs: Source.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for conditions: Source.SourceConditions(V,E,F,S,A,R,decode,evaluate)
  (Model.Model<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Extension.shape(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vocabulary.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.shape(),Ambient.shape(Tags.Object<V,E,F,S>),Declarations.declarations,Interpretation.meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,registry,Context.Code{NameContext.code(V,E,F,S,Id,metadata),ArityContext.code(V,E,F,S),describe})>)

# [proof->req~formalcd-metamodel-realization~1]
law whole_supported:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Registry.Registry<Id>
  for +metadata: Registry.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> Graph.Shape<A(s),R(s)>
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  for model: Source.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe)
  (Conditions.Supported(F,S,A,R,V,E,decode))

# [proof->req~formalcd-metamodel-realization~1]
law whole_separated:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Registry.Registry<Id>
  for +metadata: Registry.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> Graph.Shape<A(s),R(s)>
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  for model: Source.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe)
  (Key.Separated(V,E,F,S,A,R,decode,evaluate))

# [proof->req~formalcd-metamodel-realization~1]
law whole_conditions:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Registry.Registry<Id>
  for +metadata: Registry.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> Graph.Shape<A(s),R(s)>
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  for model: Source.IsModel(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe)
  (Source.SourceConditions(V,E,F,S,A,R,decode,evaluate))

# [proof->req~formalcd-metamodel-realization~1]
law whole_model_code:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Registry.Registry<Id>
  for +metadata: Registry.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for -arity: @s: S -> Graph.Shape<A(s),R(s)>
  for -describe: @p: ArityPacket.Code<Tags.Object<V,E,F,S>> -> Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,p>
  for +selected: {CanonicalDescriptor.code(V,E,F,S,A,R,shape,decode,evaluate) == describe(CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)) : Descriptor.Code<Tags.Object<V,E,F,S>,S,A,R,V,E,CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)>}
  for inputs: Source.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity>
  for conditions: Source.SourceConditions(V,E,F,S,A,R,decode,evaluate)
  ({Model.underlying(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Extension.shape(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vocabulary.extra()),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.shape(),Ambient.shape(Tags.Object<V,E,F,S>),Declarations.declarations,Interpretation.meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,registry,Context.Code{NameContext.code(V,E,F,S,Id,metadata),ArityContext.code(V,E,F,S),describe}),Whole.model(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,selected,inputs,conditions)) == Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate) : Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>})

# Alignment is to the actual candidate, never an assumed model or discipline.
law candidate_model:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> Descriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for +selected: {CanonicalDescriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Candidate.decode(),Candidate.evaluate()) == describe(CanonicalPacket.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Candidate.decode(),Candidate.evaluate())) : Descriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,CanonicalPacket.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Candidate.decode(),Candidate.evaluate())>}
  (Source.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context2.registry(),Context2.metadata(),Context2.image(),Syntax.shape(),Candidate.decode(),Candidate.evaluate(),Syntax.arity,describe))

law fixturesource_naming:
  (Registry.Naming<Bool,Syntax.Edge,Empty,Context2.registry(),Context2.metadata()>)

law fixturesource_image_valid:
  (Image.Valid<Empty,Name.Name,Empty,Reserved.names(Empty,Context2.registry()),Context2.image()>)

law fixturesource_name_inputs:
  (Names.Inputs<Bool,Syntax.Edge,Empty,Empty,Context2.registry(),Context2.metadata(),Context2.image()>)

law fixtureresources_empty_inputs:
  (Source.Inputs<Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context2.registry(),Context2.metadata(),Context2.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity>)

law fixtureresources_repeated_inputs:
  (Source.Inputs<Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context2.registry(),Context2.metadata(),Context2.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity>)

law fixtureresources_zero_inputs:
  (Source.Inputs<Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context2.registry(),Context2.metadata(),Context2.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity>)

law fixtureresources_collision_inputs:
  (Source.Inputs<Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context2.registry(),Context2.metadata(),Context2.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity>)

law fixtureresources_candidate_inputs:
  (Source.Inputs<Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context2.registry(),Context2.metadata(),Context2.image(),Syntax.shape(),Candidate.decode(),Candidate.evaluate(),Syntax.arity>)

law fixtureresources_candidate_full_admission:
  (Ambient.Valid(Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Shape.Node,Shape.Edge,Shape.shape(),Encoding.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context2.registry(),Context2.metadata(),Context2.image(),Syntax.shape(),Candidate.decode(),Candidate.evaluate())))

law candidate_valid:
  for +f: Unit
  (Formula.Valid(Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.arity,Bool,Syntax.Edge,Syntax.shape(),Candidate.decode()(f)))

law candidate_arguments:
  (Arguments.Exact<Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Candidate.decode(),Candidate.evaluate()>)

law candidate_complete:
  for +i: Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Candidate.decode()(Unit{})))
  (Candidate.Listed(Syntax.edges(Formula.symbol(Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Candidate.decode()(Unit{}))),i,Candidate.occurrences()))

law fixture_empty_conditions:
  (Source.SourceConditions(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.empty_decode,Syntax.empty_evaluate))

law fixture_repeated_conditions:
  (Source.SourceConditions(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.positive_decode,Syntax.positive_evaluate))

law fixture_empty_model:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>> -> Descriptor.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for +selected: {CanonicalDescriptor.code(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate) == describe(CanonicalPacket.packet(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate)) : Descriptor.Code<Tags.Object<Bool,Syntax.Edge,Empty,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,CanonicalPacket.packet(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate)>}
  (Source.IsModel(Bool,Syntax.Edge,Empty,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context2.registry(),Context2.metadata(),Context2.image(),Syntax.shape(),Syntax.empty_decode,Syntax.empty_evaluate,Syntax.arity,describe))

law fixture_repeated_model:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> Descriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for +selected: {CanonicalDescriptor.code(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate) == describe(CanonicalPacket.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)) : Descriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,CanonicalPacket.packet(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate)>}
  (Source.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context2.registry(),Context2.metadata(),Context2.image(),Syntax.shape(),Syntax.positive_decode,Syntax.positive_evaluate,Syntax.arity,describe))

law fixture_zero_rejected:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>> -> Descriptor.Code<Tags.Object<Bool,Syntax.Edge,Unit,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for model: Source.IsModel(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context2.registry(),Context2.metadata(),Context2.image(),Syntax.shape(),Syntax.zero_decode,Syntax.zero_evaluate,Syntax.arity,describe)
  (Empty)

law fixture_collision_rejected:
  for -describe: @p: ArityPacket.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>> -> Descriptor.Code<Tags.Object<Bool,Syntax.Edge,Bool,Syntax.Symbol>,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,p>
  for model: Source.IsModel(Bool,Syntax.Edge,Bool,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context2.registry(),Context2.metadata(),Context2.image(),Syntax.shape(),Syntax.collision_decode,Syntax.collision_evaluate,Syntax.arity,describe)
  (Empty)

law fixture_candidate_separated:
  (Key.Separated(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Candidate.decode(),Candidate.evaluate()))

law fixture_repeated_count:
  ({Prior.occurrence_count() == 2n : Nat})

law fixture_repeated_targets_equal:
  ({Fixture.repeated_targets() == True{} : Bool})

law fixture_candidate_link_original:
  for +i: Fixture.candidate_indices(Unit{})
  ({Fixture.candidate_link(i) == Vertex.Box{Dependent.Head{Unit{},i}} : Vertex.Box<Dependent.Head<Unit,Fixture.candidate_indices>>})

law fixture_candidate_roundtrip:
  for +fiber: Fiber.Fiber(Unit,Syntax.Edge,Fixture.candidate_indices,Candidate.evaluate(),Vertex.Box{Unit{}})
  ({Fiber.head(Unit,Syntax.Edge,Fixture.candidate_indices,Candidate.evaluate(),Vertex.Box{Unit{}},Fiber.backward(Unit,Syntax.Edge,Fixture.candidate_indices,Candidate.evaluate(),Vertex.Box{Unit{}},Fiber.index(Unit,Syntax.Edge,Fixture.candidate_indices,Candidate.evaluate(),Vertex.Box{Unit{}},fiber))) == Fiber.head(Unit,Syntax.Edge,Fixture.candidate_indices,Candidate.evaluate(),Vertex.Box{Unit{}},fiber) : Vertex.Box<Dependent.Head<Unit,Fixture.candidate_indices>>})

law observations:
  ({Comparison.main() == [1n,1n,0n,0n,2n,1n,2n] : List<&2,Nat>})
