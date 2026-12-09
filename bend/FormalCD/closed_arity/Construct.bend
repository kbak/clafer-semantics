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

import ./Model.bend as Closed
import ./Meaning.bend as Meaning
import ./Reference.bend as Reference
import ./Projection.bend as Projection
import ../../DPGraph/ambient/Arrow.bend as RawArrow

# [proof->req~setmap-semantic-graph~1]
def restricted(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>,valid:Ambient.Valid(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Shape.shape(),view)) -> Ambient.Valid(Tags.Object<V,E,F,S>,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),view)):
  Reference.restrict_valid(Tags.Object<V,E,F,S>,Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Shape.arity_shape(),Shape.shape(),Shape.arity_binding(),view,Shape.arity_binding_valid(),Graph.realizes(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Shape.arity_shape(),Shape.shape(),Shape.arity_binding(),Shape.arity_binding_valid()),valid)

# The fixed descriptor belongs to the original source packet. Exact projection
# connects that packet to the designated reference without choosing new heads.
# [proof->req~formalcd-realization-boundaries~1]
def context_valid(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>,valid:Ambient.Valid(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Shape.shape(),view),exact:Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Projection.binding(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,view),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate))) -> Context.Valid(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,Closed.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view)):
  (ArityContext.valid(V,E,F,S),
   (restricted(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,valid),
    Graph.trans(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Projection.binding(Tags.Object<V,E,F,S>,Shape.ArityNode,Shape.ArityEdge,Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),view)),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),ArityPacket.binding(Tags.Object<V,E,F,S>,CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),
      Projection.restrict_exact(Tags.Object<V,E,F,S>,Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Shape.arity_binding(),view,Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),Graph.realizes(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Shape.arity_shape(),Shape.shape(),Shape.arity_binding(),Shape.arity_binding_valid()),exact),
      Graph.sym(Shape.ArityNode,Shape.ArityEdge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,ArityPacket.binding(Tags.Object<V,E,F,S>,CanonicalPacket.packet(V,E,F,S,A,R,shape,decode,evaluate)),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,RawArrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),CanonicalPacket.full_map_same(V,E,F,S,Id,H,registry,metadata,image,A,R,shape,decode,evaluate)))))

# [proof->req~formalcd-metamodel-realization~1]
def full_meaning(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, -arity: @s: S -> Graph.Shape<A(s),R(s)>,+view:Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>>,reference:Reference.Inputs<Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Shape.shape(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),view>,inputs:Arities.Inputs<V,E,F,S,A,R,arity,shape,decode,evaluate>) ->
    Meaning.Meaning(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,Closed.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),view)):
  match reference:
    case Reference.Inputs{admitted,context,observed,exact}:
      Meaning.canonical(Tags.Object<V,E,F,S>,Id,S,A,R,V,E,arity,shape,Closed.context(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),view),context_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,context,exact),restricted(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,admitted),Reference.observed_refl(Tags.Object<V,E,F,S>,Shape.ArityNode,Shape.ArityEdge,Shape.arity_shape(),Graph.compose(Shape.ArityNode,Shape.ArityEdge,Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.arity_binding(),view),restricted(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,observed)),Arities.discipline(V,E,F,S,A,R,shape,decode,evaluate,arity,inputs))
