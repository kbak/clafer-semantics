import Base

# SoSyM §6.1.3/Figure 21c and Appendix 2 Definition 8.
import ./Fixture.bend as Fixture
import ./Candidate.bend as Candidate
import ./Descriptor.bend as Canonical
import ../disciplines/FiberDescriptor.bend as Descriptor
import ../realization/Repeated.bend as Repeated
import ../../DPGraph/ambient/Vertex.bend as Vertex

# Equal chosen indices must reflect equality of original semantic argument keys.
# This fixed law refers to the actual candidate descriptor on the admitted packet.
# [proof->req~formalcd-metamodel-disciplines~1]
# [proof->req~span-representation~1]
def candidate_injective(+f: Vertex.Box<Unit>) ->
    Descriptor.Injective(Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Fixture.packet(),Candidate.code(),f):
  Canonical.injective(Unit,Unit,Unit,Unit,Repeated.Vertices,Repeated.Edges,Fixture.source_shape(),Repeated.decode,Repeated.evaluate,f)

# [proof->req~span-family-correspondence~1]
def candidate_coherent(+f: Vertex.Box<Unit>) ->
    Descriptor.Coherent(Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Fixture.packet(),Candidate.code(),f):
  Canonical.coherent(Unit,Unit,Unit,Unit,Repeated.Vertices,Repeated.Edges,Fixture.source_shape(),Repeated.decode,Repeated.evaluate,f)

# Every successful index also preserves the actual original occurrence value.
# [proof->req~formalcd-metamodel-realization~1]
def candidate_action(+i: Bool) ->
    Descriptor.IndexAt(Fixture.Ambient(),Unit,Repeated.Vertices,Repeated.Edges,Unit,Unit,Fixture.packet(),Candidate.code(),Vertex.Box{Unit{}},Fixture.link(i),Vertex.Box{i}):
  {==}
