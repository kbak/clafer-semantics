import Base
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/bagkeys/Members.bend as Members
import ../../DPGraph/inclusion/Ambient.bend as Embedding
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Packet.bend as PrimitivePacket
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Raw
import ../metamodel/Bindings.bend as Bindings
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Vocabulary
import ../structure/Metadata.bend as Registry
import ../structure/Name.bend as Name
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as Equality
import ../vocabulary/Meaning.bend as Restriction
import ./Arity.bend as ArityMeaningCore
import ./ArityContext.bend as ArityContext
import ./ArityFixture.bend as ArityFixture
import ./ArityMeaning.bend as ArityMeaning
import ./ArityPacket.bend as Packet
import ./Context.bend as Context
import ./Descriptor.bend as Descriptor
import ./Envelope.bend as Envelope
import ./FormulaSatisfaction.bend as FormulaSatisfaction
import ./Fragment.bend as Fragment
import ./FragmentBuiltins.bend as FragmentBuiltins
import ./Interpretation.bend as Interpretation
import ./NameContext.bend as Names
import ./NameMeaning.bend as NameMeaning

law context_describe:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +c: Context.Code<U,Id,S,A,R,V,E>
  for +p: Packet.Code<U>
  for valid: Context.Valid(U,Id,S,A,R,V,E,c)
  (Context.At(U,Id,S,A,R,V,E,c,p))

law context_unique:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +c: Context.Code<U,Id,S,A,R,V,E>
  for -p: Packet.Code<U>
  for -d: Descriptor.Code<U,S,A,R,V,E,p>
  for -e: Descriptor.Code<U,S,A,R,V,E,p>
  for first: Context.Selected(U,Id,S,A,R,V,E,c,p,d)
  for second: Context.Selected(U,Id,S,A,R,V,E,c,p,e)
  ({d == e : Descriptor.Code<U,S,A,R,V,E,p>})

law context_transport:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for +c: Context.Code<U,Id,S,A,R,V,E>
  for -p: Packet.Code<U>
  for -q: Packet.Code<U>
  for +path: {p == q : Packet.Code<U>}
  for +d: Descriptor.Code<U,S,A,R,V,E,p>
  for selected: Context.Selected(U,Id,S,A,R,V,E,c,p,d)
  (Context.Selected(U,Id,S,A,R,V,E,c,q,Context.cast(U,S,A,R,V,E,p,q,path,d)))

law aritymeaning_introduce:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +c: Context.Code<U,Id,S,A,R,V,E>
  for +packet: Packet.Code<U>
  for +descriptor: Descriptor.Code<U,S,A,R,V,E,packet>
  for +selected: Context.Selected(U,Id,S,A,R,V,E,c,packet,descriptor)
  for context: ArityContext.Valid(U,S,V,E,Context.arities(U,Id,S,A,R,V,E,c))
  for proof: ArityMeaningCore.Meaning<U,S,A,R,V,E,arity,target,Context.arities(U,Id,S,A,R,V,E,c),packet,descriptor>
  (ArityMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,c,Packet.binding(U,packet)))

law aritymeaning_transport:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +c: Context.Code<U,Id,S,A,R,V,E>
  for +binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>
  for +next: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>
  for same: Graph.Same(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>,binding,next)
  for proof: ArityMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,c,binding)
  (ArityMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,c,next))

law aritymeaning_selected_witness:
  for -U: Data
  for -Id: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for +target: Graph.Shape<V,E>
  for +c: Context.Code<U,Id,S,A,R,V,E>
  for +binding: Graph.Code<Shape.ArityNode,Shape.ArityEdge,Vertex.Code<U>,Arrow.Code<U>>
  for evidence: ArityMeaning.Meaning(U,Id,S,A,R,V,E,arity,target,c,binding)
  (ArityMeaning.SelectedWitness<U,Id,S,A,R,V,E,arity,target,c,binding>)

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
  for valid: Context.Valid(U,Id,S,A,R,V,E,context)
  (Semantics.Interpretation<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Vertex.Code<U>,Arrow.Code<U>>)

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

law formulasatisfaction_transport:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -U: Data
  for -G: Data
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for ext: Diagram.Extensional(S,A,R,U,G,meaning)
  for +model: Graph.Code<V,E,U,G>
  for +f: Formula.Code<S,A,R,V,E>
  for +g: Formula.Code<S,A,R,V,E>
  for live: FormulaSatisfaction.Live(S,A,R,V,E,f)
  for same: Formula.Same(S,A,R,V,E,f,g)
  for sat: FormulaSatisfaction.At(S,A,R,V,E,U,G,meaning,model,f)
  (FormulaSatisfaction.At(S,A,R,V,E,U,G,meaning,model,g))

law fragment_context_valid:
  (Context.Valid(String,Empty,Unit,ArityFixture.vertices,ArityFixture.edges(Unit),Unit,Unit,Fragment.context()))

law fragment_admitted:
  (Ambient.Valid(String,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),Fragment.model_code()))

law fragment_meaning:
  (ArityMeaning.Meaning(String,Empty,Unit,ArityFixture.vertices,ArityFixture.edges(Unit),Unit,Unit,ArityFixture.arity(Unit),ArityFixture.graph(Unit),Fragment.context(),Fragment.model_code()))

law fragment_chosen:
  (Context.At(String,Empty,Unit,ArityFixture.vertices,ArityFixture.edges(Unit),Unit,Unit,Fragment.context(),ArityFixture.packet(Unit)))

law fragment_satisfied:
  for +d: Fragment.Declaration
  (FormulaSatisfaction.At(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,Fragment.semantics,Fragment.model_code(),Fragment.declaration(d)))

law fragment_model:
  (Model.Model<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Extension.shape(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vocabulary.extra()),Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,Shape.arity_shape(),Ambient.shape(String),Fragment.declarations,Fragment.semantics>)

law fragment_declaration_valid:
  for +d: Fragment.Declaration
  (Formula.Valid(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Extension.shape(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vocabulary.extra()),Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),Fragment.declaration(d)))

law fragment_declared:
  for +d: Fragment.Declaration
  (Diagram.Declared(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Extension.shape(Vocabulary.Discipline,Vocabulary.extra_vertices,Vocabulary.extra_edges,Vocabulary.extra()),Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),Fragment.declarations,Formula.symbol(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,Fragment.declaration(d)),Formula.binding(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge,Fragment.declaration(d))))

law fragment_declarations_respects:
  for +p: Vocabulary.Symbol()
  for +b: Graph.Code<Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices)(p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges)(p),Shape.ArityNode,Shape.ArityEdge>
  for +c: Graph.Code<Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices)(p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges)(p),Shape.ArityNode,Shape.ArityEdge>
  for same: Graph.Same(Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices)(p),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges)(p),Shape.ArityNode,Shape.ArityEdge,b,c)
  for member: Fragment.declarations(p,b)
  (Fragment.declarations(p,c))

law fragment_object:
  (Diagram.Object<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Discipline,Vocabulary.extra_vertices),Extension.edges(Vocabulary.Discipline,Vocabulary.extra_edges),Shape.ArityNode,Shape.ArityEdge>)

law fragmentbuiltins_key_binding_valid:
  (Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.ArityNode,Shape.ArityEdge,Arity.fan_out(2n),Shape.arity_shape(),FragmentBuiltins.key_binding()))

law fragmentbuiltins_total_binding_valid:
  (Graph.Valid(Arity.Unary,Unit,Shape.ArityNode,Shape.ArityEdge,Arity.unary(),Shape.arity_shape(),FragmentBuiltins.total_binding()))

law fragmentbuiltins_key:
  (Concrete.Meaning(String,Builtin.KeyFamily{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,FragmentBuiltins.key_binding(),FragmentBuiltins.model_code())))

law fragmentbuiltins_total:
  (Concrete.Meaning(String,Builtin.Total{},Graph.compose(Arity.Unary,Unit,Shape.ArityNode,Shape.ArityEdge,Vertex.Code<String>,Arrow.Code<String>,FragmentBuiltins.total_binding(),FragmentBuiltins.model_code())))
