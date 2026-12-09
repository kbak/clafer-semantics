import Base
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as AmbientBinding
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/interpretation/Packet.bend as PrimitivePacket
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key
import ../binding/Admission.bend as Admission
import ../metamodel/Shape.bend as Shape
import ../vocabulary/Formula.bend as Formula
import ./Arity.bend as Arity
import ./ArityCandidate.bend as ArityCandidate
import ./ArityContext.bend as Context
import ./ArityEndpoint.bend as ArityEndpoint
import ./ArityFixture.bend as ArityFixture
import ./ArityNegative.bend as ArityNegative
import ./ArityPacket.bend as Packet
import ./Descriptor.bend as Descriptor
import ./DescriptorFold.bend as Fold
import ./DescriptorIndex.bend as Index
import ./ArityLAWS.bend as Laws

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.candidate_indexed():
  ArityFixture.meaning(Bool)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.aritypacket_binding_valid(U,p):
  Packet.binding_valid(U,p)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.aritypacket_admitted_binding(U,p,admitted):
  Packet.admitted_binding(U,p,admitted)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.aritycontext_extent_valid(U,S,V,E,c,valid):
  Context.extent_valid(U,S,V,E,c,valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.descriptorindex_coherent(X,I,Y,key,index,x,x2,y,y2,same,first,second):
  Index.coherent(X,I,Y,key,index,x,x2,y,y2,same,first,second)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.descriptor_represented(U,S,A,R,V,E,arity,target,context,p,d,f,valid):
  Descriptor.represented(U,S,A,R,V,E,arity,target,context,p,d,f,valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.descriptor_index_coherent(U,S,A,R,V,E,p,d,f,c,l,m,e,e2,same,first,second):
  Descriptor.index_coherent(U,S,A,R,V,E,p,d,f,c,l,m,e,e2,same,first,second)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.descriptor_missing_rejected(U,S,A,R,V,E,arity,target,context,p,f,valid):
  Descriptor.missing_rejected(U,S,A,R,V,E,arity,target,context,p,f,valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.descriptor_zero_arrow_not_total(U,S,A,R,V,E,context,p,d,f,c,empty,forward,total):
  Descriptor.zero_arrow_not_total(U,S,A,R,V,E,context,p,d,f,c,empty,forward,total)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arity_admitted(U,S,A,R,V,E,arity,target,context,p,d,meaning):
  Arity.admitted(U,S,A,R,V,E,arity,target,context,p,d,meaning)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arity_formula(U,S,A,R,V,E,arity,target,context,p,d,f,meaning):
  Arity.formula(U,S,A,R,V,E,arity,target,context,p,d,f,meaning)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityfixture_candidate_valid(R):
  ArityFixture.candidate_valid(R)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityfixture_context_valid():
  ArityFixture.context_valid()

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityfixture_admitted(R):
  ArityFixture.admitted(R)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityfixture_forward(R,f,l):
  ArityFixture.forward(R,f,l)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityfixture_backward(R,f,r):
  ArityFixture.backward(R,f,r)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityfixture_injective(R,f,l,m,e,first,second):
  ArityFixture.injective(R,f,l,m,e,first,second)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityfixture_at(R,f):
  ArityFixture.at(R,f)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityfixture_meaning(R):
  ArityFixture.meaning(R)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityfixture_total(R,chosen):
  ArityFixture.total(R,chosen)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityfixture_zero_not_total(total):
  ArityFixture.zero_not_total(total)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityfixture_unit_meaning():
  ArityFixture.unit_meaning()

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.aritynegative_missing_candidate_rejected(valid):
  ArityNegative.missing_candidate_rejected(valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.aritynegative_missing_index_rejected(valid):
  ArityNegative.missing_index_rejected(valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.aritynegative_duplicate_index_rejected(valid):
  ArityNegative.duplicate_index_rejected(valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.aritynegative_wrong_argument_context_valid():
  ArityNegative.wrong_argument_context_valid()

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.aritynegative_wrong_argument_rejected(valid):
  ArityNegative.wrong_argument_rejected(valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.aritynegative_wrong_pred_context_valid():
  ArityNegative.wrong_pred_context_valid()

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.aritynegative_wrong_pred_rejected(valid):
  ArityNegative.wrong_pred_rejected(valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityendpoint_context_valid():
  ArityEndpoint.context_valid()

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityendpoint_candidate_rejected(valid):
  ArityEndpoint.candidate_rejected(valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.arityendpoint_rejected(valid):
  ArityEndpoint.rejected(valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.natural_image(n):
  {==}

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.observations():
  {==}
