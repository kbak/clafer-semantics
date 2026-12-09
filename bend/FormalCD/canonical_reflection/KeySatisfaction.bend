import Base
import ./KeyReflection.bend as Reflection
import ./KeyPacketAdmission.bend as PacketAdmission
import ../canonical_arities/Structural.bend as Structural
import ../realization/Arguments.bend as Arguments
import ../canonical_arities/Packet.bend as Canonical
import ../canonical_restrictions/KeyPacket.bend as KeyPacket
import ../canonical_restrictions/Full.bend as Full
import ../canonical_restrictions/LiteralKey.bend as Source
import ../encoding/Construct.bend as Encoding
import ../metamodel/Bindings.bend as Bindings
import ../metamodel/Shape.bend as Shape
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ../reification/Tags.bend as Tags
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Vocabulary
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/referent/Image.bend as Image

# Actual Figure 21c key(args,pred), with the complete original binding.
# [impl->req~formalcd-metamodel-realization~1]
def Satisfies(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E) -> Type:
  Concrete.Meaning(Tags.Object<V,E,F,S>,Vocabulary.KeyFamily{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.key(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)))

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~predicate-key~1]
def primitive(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, evidence: Satisfies(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)) -> Dispatch.key(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))):
  Reflection.reflect(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),Concrete.respects(Tags.Object<V,E,F,S>)(Vocabulary.KeyFamily{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.key(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),Packet.fan_out_code(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))),
    Graph.sym(Arity.Fan<Index.At(2n)>,Index.At(2n),Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Packet.fan_out_code(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.key(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),Full.key_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),evidence))

# Necessity consumes one existing satisfaction witness, not a prepared copy.
# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-realization-boundaries~1]
def separated(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, evidence: Satisfies(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)) -> Source.Separated(V,E,F,S,A,R,decode,evaluate):
  Source.to_separated(V,E,F,S,A,R,shape,decode,evaluate,primitive(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,evidence))

# [proof->req~formalcd-metamodel-realization~1]
def introduce(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, admitted: Ambient.Valid(Tags.Object<V,E,F,S>,Arity.Fan<Index.At(2n)>,Index.At(2n),Arity.fan_out(2n),Packet.fan_out_code(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)))), separate: Source.Separated(V,E,F,S,A,R,decode,evaluate)) -> Satisfies(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate):
  Concrete.respects(Tags.Object<V,E,F,S>)(Vocabulary.KeyFamily{2n},Packet.fan_out_code(Tags.Object<V,E,F,S>,2n,KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate))),Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Bindings.key(),Encoding.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)),Full.key_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate),
    Concrete.introduce(Tags.Object<V,E,F,S>,Vocabulary.KeyFamily{2n},KeyPacket.packet(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate)),admitted,Source.of_separated(V,E,F,S,A,R,shape,decode,evaluate,separate)))

# All admission comes from ordinary live source observations of the fixed code.
# [proof->req~formalcd-metamodel-realization~1]
def from_inputs(-V: Data, -E: Data, -F: Data, -S: Data, -A: @s: S -> Data, -R: @s: S -> Data, -Id: Data, -H: Data,
    +registry: Metadata.Registry<Id>, +metadata: Metadata.Code<V,E,Id>, +image: Image.Code<Id,Name.Name,H>, +shape: Graph.Shape<V,E>,
    -decode: F -> Formula.Code<S,A,R,V,E>, -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E, endpoints: Graph.ShapeValid(V,E,shape),
    formulas: Fn.Realizes(F,Formula.Code<S,A,R,V,E>,Fn.Code{decode}),
    arguments: Arguments.Exact<F,S,A,R,V,E,decode,evaluate>,
    separate: Source.Separated(V,E,F,S,A,R,decode,evaluate)) -> Satisfies(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate):
  introduce(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,PacketAdmission.admitted(Tags.Object<V,E,F,S>,Canonical.packet(V,E,F,S,A,R,shape,decode,evaluate),Structural.admitted(V,E,F,S,A,R,shape,decode,evaluate,endpoints,formulas,arguments)),separate)
