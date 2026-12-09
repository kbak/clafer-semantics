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
import ./LAWS.bend as Laws

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.context_describe(U,Id,S,A,R,V,E,c,p,valid):
  Context.describe(U,Id,S,A,R,V,E,c,p,valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.context_unique(U,Id,S,A,R,V,E,c,p,d,e,first,second):
  Context.unique(U,Id,S,A,R,V,E,c,p,d,e,first,second)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.context_transport(U,Id,S,A,R,V,E,c,p,q,path,d,selected):
  Context.transport(U,Id,S,A,R,V,E,c,p,q,path,d,selected)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.aritymeaning_introduce(U,Id,S,A,R,V,E,arity,target,c,packet,descriptor,selected,context,proof):
  ArityMeaning.introduce(U,Id,S,A,R,V,E,arity,target,c,packet,descriptor,selected,context,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.aritymeaning_transport(U,Id,S,A,R,V,E,arity,target,c,binding,next,same,proof):
  ArityMeaning.transport(U,Id,S,A,R,V,E,arity,target,c,binding,next,same,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.aritymeaning_selected_witness(U,Id,S,A,R,V,E,arity,target,c,binding,evidence):
  ArityMeaning.selected_witness(U,Id,S,A,R,V,E,arity,target,c,binding,evidence)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.interpretation_interpretation(U,Id,S,A,R,V,E,arity,target,registry,context,valid):
  Interpretation.interpretation(U,Id,S,A,R,V,E,arity,target,registry,context,valid)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.interpretation_builtin_forward(U,Id,S,A,R,V,E,arity,target,registry,context,p,binding,proof):
  Interpretation.builtin_forward(U,Id,S,A,R,V,E,arity,target,registry,context,p,binding,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.interpretation_builtin_backward(U,Id,S,A,R,V,E,arity,target,registry,context,p,binding,proof):
  Interpretation.builtin_backward(U,Id,S,A,R,V,E,arity,target,registry,context,p,binding,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.interpretation_restricted_forward(U,Id,S,A,R,V,E,arity,target,registry,context,p,binding,proof):
  Interpretation.restricted_forward(U,Id,S,A,R,V,E,arity,target,registry,context,p,binding,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.interpretation_restricted_backward(U,Id,S,A,R,V,E,arity,target,registry,context,p,binding,proof):
  Interpretation.restricted_backward(U,Id,S,A,R,V,E,arity,target,registry,context,p,binding,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.interpretation_satisfies_nd_forward(U,Id,S,A,R,V,E,arity,target,registry,context,model,proof):
  Interpretation.satisfies_nd_forward(U,Id,S,A,R,V,E,arity,target,registry,context,model,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.interpretation_satisfies_nd_backward(U,Id,S,A,R,V,E,arity,target,registry,context,model,proof):
  Interpretation.satisfies_nd_backward(U,Id,S,A,R,V,E,arity,target,registry,context,model,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.interpretation_satisfies_ad_forward(U,Id,S,A,R,V,E,arity,target,registry,context,model,proof):
  Interpretation.satisfies_ad_forward(U,Id,S,A,R,V,E,arity,target,registry,context,model,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.interpretation_satisfies_ad_backward(U,Id,S,A,R,V,E,arity,target,registry,context,model,proof):
  Interpretation.satisfies_ad_backward(U,Id,S,A,R,V,E,arity,target,registry,context,model,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.interpretation_satisfies_literal_key_forward(U,Id,S,A,R,V,E,arity,target,registry,context,model,proof):
  Interpretation.satisfies_literal_key_forward(U,Id,S,A,R,V,E,arity,target,registry,context,model,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.interpretation_satisfies_literal_key_backward(U,Id,S,A,R,V,E,arity,target,registry,context,model,proof):
  Interpretation.satisfies_literal_key_backward(U,Id,S,A,R,V,E,arity,target,registry,context,model,proof)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.formulasatisfaction_transport(S,A,R,V,E,U,G,meaning,ext,model,f,g,live,same,sat):
  FormulaSatisfaction.transport(S,A,R,V,E,U,G,meaning,ext,model,f,g,live,same,sat)

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragment_context_valid():
  Fragment.context_valid()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragment_admitted():
  Fragment.admitted()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragment_meaning():
  Fragment.meaning()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragment_chosen():
  Fragment.chosen()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragment_satisfied(d):
  Fragment.satisfied(d)

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragment_model():
  Fragment.model()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragment_declaration_valid(d):
  Fragment.declaration_valid(d)

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragment_declared(d):
  Fragment.declared(d)

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragment_declarations_respects(p,b,c,same,member):
  Fragment.declarations_respects(p,b,c,same,member)

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragment_object():
  Fragment.object()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragmentbuiltins_key_binding_valid():
  FragmentBuiltins.key_binding_valid()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragmentbuiltins_total_binding_valid():
  FragmentBuiltins.total_binding_valid()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragmentbuiltins_key():
  FragmentBuiltins.key()

# [proof->req~formalcd-metamodel-examples~1]
def Laws.fragmentbuiltins_total():
  FragmentBuiltins.total()
