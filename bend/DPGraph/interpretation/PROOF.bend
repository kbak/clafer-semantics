import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../semantic/Fixture.bend as Logic
import ../restriction/Model.bend as Model
import ../span/Span.bend as Raw
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../inclusion/Inclusion.bend as Literal
import ../ambient/Vertex.bend as Vertex
import ../ambient/Arrow.bend as Arrow
import ../ambient/Binding.bend as Ambient
import ../signature/Arity.bend as Arity
import ../signature/Index.bend as Index
import ../signature/Vocabulary.bend as Vocabulary
import ../coverage/Family.bend as Family
import ../coverage/Meaning.bend as Coverage
import ./Packet.bend as Packet
import ./Dispatch.bend as Dispatch
import ./Concrete.bend as Concrete
import ./Witness.bend as Witness
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~predicate-interpretation~1]
def Laws.dispatch_disjoint(U,n,packet,proof):
  proof

# [proof->req~predicate-interpretation~1]
def Laws.dispatch_inverse(U,packet,proof):
  proof

# [proof->req~predicate-interpretation~1]
def Laws.dispatch_commutation(U,packet,proof):
  proof

# [proof->req~predicate-interpretation~1]
def Laws.dispatch_key(U,n,packet,proof):
  proof

# [proof->req~predicate-interpretation~1]
def Laws.dispatch_cover(U,n,packet,proof):
  proof

# [proof->req~predicate-interpretation~1]
def Laws.dispatch_set_valued(U,packet,proof):
  proof

# [proof->req~predicate-interpretation~1]
def Laws.dispatch_total(U,packet,proof):
  proof

# [proof->req~predicate-interpretation~1]
def Laws.dispatch_single_valued(U,packet,proof):
  proof

# [proof->req~predicate-interpretation~1]
def Laws.dispatch_inclusion(U,packet,proof):
  proof

# [proof->req~predicate-interpretation~1]
def Laws.dispatch_target_multiplicity(U,range,packet,proof):
  proof

# [proof->req~predicate-interpretation~1]
def Laws.dispatch_source_multiplicity(U,range,packet,proof):
  proof

# [proof->req~predicate-interpretation~1]
def Laws.selected_repeated_rejected(proof):
  Fixture.repeated_rejected(Unit,Unit{},proof)

# [proof->req~predicate-arities~1]
def Laws.binding_disjoint(U,n,packet):
  {==}

# [proof->req~predicate-arities~1]
def Laws.binding_inverse(U,packet):
  {==}

# [proof->req~predicate-arities~1]
def Laws.binding_commutation(U,packet):
  {==}

# [proof->req~predicate-arities~1]
def Laws.binding_key(U,n,packet):
  {==}

# [proof->req~predicate-arities~1]
def Laws.binding_cover(U,n,packet):
  {==}

# [proof->req~predicate-arities~1]
def Laws.binding_set_valued(U,packet):
  {==}

# [proof->req~predicate-arities~1]
def Laws.binding_total(U,packet):
  {==}

# [proof->req~predicate-arities~1]
def Laws.binding_single_valued(U,packet):
  {==}

# [proof->req~predicate-arities~1]
def Laws.binding_inclusion(U,packet):
  {==}

# [proof->req~predicate-arities~1]
def Laws.binding_target_multiplicity(U,range,packet):
  {==}

# [proof->req~predicate-arities~1]
def Laws.binding_source_multiplicity(U,range,packet):
  {==}

# [proof->req~predicate-interpretation~1]
def Laws.witness_introduce(S,A,R,V,E,P,p,binding,primitive):
  Witness.introduce(S,A,R,V,E,P,p,binding,primitive)

# [proof->req~predicate-interpretation~1]
def Laws.witness_transport(S,A,R,V,E,P,p,binding,next,equal,evidence):
  Witness.transport(S,A,R,V,E,P,p,binding,next,equal,evidence)

# [proof->req~predicate-interpretation~1]
def Laws.witness_respects(S,A,R,V,E,P):
  Witness.respects(S,A,R,V,E,P)

# [proof->req~predicate-interpretation~1]
def Laws.witness_eliminate(S,A,R,V,E,P,ext,p,binding,evidence):
  Witness.eliminate(S,A,R,V,E,P,ext,p,binding,evidence)

# [proof->req~predicate-interpretation~1]
def Laws.witness_interpretation(S,A,R,V,E,shape,endpoints,P):
  Witness.interpretation(S,A,R,V,E,shape,endpoints,P)

# [proof->req~predicate-interpretation~1]
def Laws.concrete_introduce(U,p,packet,admission,proof):
  Concrete.introduce(U,p,packet,admission,proof)

# [proof->req~predicate-interpretation~1]
def Laws.concrete_respects(U):
  Concrete.respects(U)

# [proof->req~predicate-interpretation~1]
def Laws.concrete_interpretation(U):
  Concrete.interpretation(U)

# [proof->req~predicate-interpretation~1]
def Laws.identity_valid(U):
  Fixture.identity_valid(U)

# [proof->req~predicate-interpretation~1]
def Laws.repeated_admission(U):
  Fixture.repeated_admission(U)

# [proof->req~predicate-interpretation~1]
def Laws.repeated_cover(U):
  Fixture.repeated_cover(U)

# [proof->req~predicate-interpretation~1]
def Laws.repeated_rejected(U,u,proof):
  Fixture.repeated_rejected(U,u,proof)

# [proof->req~predicate-interpretation~1]
def Laws.repeated_meaning(U):
  Fixture.repeated_meaning(U)

# [proof->req~predicate-interpretation~1]
def Laws.collapse_valid():
  Fixture.collapse_valid()

# [proof->req~predicate-interpretation~1]
def Laws.collapse_not_identity(same):
  Fixture.collapse_not_identity(same)

# [proof->req~predicate-interpretation~1]
def Laws.source_object():
  Fixture.source_object()

# [proof->req~predicate-interpretation~1]
def Laws.target_object():
  Fixture.target_object()

# [proof->req~predicate-interpretation~1]
def Laws.source_declaration():
  Fixture.source_declaration()

# [proof->req~dpgraph-model-reduct~1]
def Laws.collapse_hom():
  Fixture.collapse_hom()

# [proof->req~dpgraph-model-reduct~1]
def Laws.target_model(U):
  Fixture.target_model(U)

# [proof->req~dpgraph-model-reduct~1]
def Laws.restricted_model(U):
  Fixture.restricted_model(U)

# [proof->req~dpgraph-model-reduct~1]
def Laws.target_admitted(U):
  Fixture.target_admitted(U)

# [proof->req~dpgraph-model-reduct~1]
def Laws.restricted_admitted(U):
  Fixture.restricted_admitted(U)

# [proof->req~dpgraph-model-reduct~1]
def Laws.restricted_satisfies(U):
  Fixture.restricted_satisfies(U)

# [proof->req~predicate-interpretation~1]
def Laws.parallel_valid():
  Fixture.parallel_valid()

# [proof->req~predicate-interpretation~1]
def Laws.parallel_not_set(proof):
  Fixture.parallel_not_set(proof)

# [proof->req~predicate-interpretation~1]
def Laws.zero_admission(U):
  Fixture.zero_admission(U)

# [proof->req~predicate-interpretation~1]
def Laws.zero_disjoint(U):
  Fixture.zero_disjoint(U)

# [proof->req~predicate-interpretation~1]
def Laws.zero_cover_rejected(U,u,proof):
  Fixture.zero_cover_rejected(U,u,proof)

# [proof->req~predicate-interpretation~1]
def Laws.zero_empty_cover():
  Fixture.zero_empty_cover()

# [proof->req~predicate-interpretation~1]
def Laws.empty_meaning():
  Fixture.empty_meaning()

# [proof->req~predicate-interpretation~1]
def Laws.moving_valid():
  Fixture.moving_valid()

# [proof->req~predicate-interpretation~1]
def Laws.moving_rejected(proof):
  Fixture.moving_rejected(proof)

# [proof->req~dpgraph-interpretation~1]
def Laws.translate_forward(U,V,E,W,F,p,b,f,m,sat):
  Semantics.translate_forward(Vocabulary.Symbol,Arity.vertices,Arity.edges,V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),p,b,f,m,sat)

# [proof->req~dpgraph-interpretation~1]
def Laws.translate_backward(U,V,E,W,F,p,b,f,m,sat):
  Semantics.translate_backward(Vocabulary.Symbol,Arity.vertices,Arity.edges,V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,Concrete.Meaning(U),p,b,f,m,sat)

# [proof->req~dpgraph-model-reduct~1]
def Laws.reduct_identity(U):
  Graph.refl(Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Fixture.repeated_code(U))

# [proof->req~dpgraph-model-reduct~1]
def Laws.reduct_composition(U):
  Graph.refl(Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Graph.compose(Fixture.V(),Fixture.I(),Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Fixture.collapse(),Fixture.repeated_code(U)))

# [proof->req~setmap-semantic-graph~1]
def Laws.admitted_model_actions(U):
  Graph.refl(Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Graph.compose(Fixture.V(),Fixture.I(),Fixture.V(),Fixture.I(),Vertex.Code<U>,Arrow.Code<U>,Fixture.collapse(),Fixture.repeated_code(U)))

# [proof->req~predicate-interpretation~1]
def Laws.chosen_index(U,u):
  {==}

# [proof->req~predicate-interpretation~1]
def Laws.chosen_value(U,u):
  {==}

# [proof->req~dpgraph-model-reduct~1]
def Laws.restricted_center(U):
  {==}

# [proof->req~dpgraph-model-reduct~1]
def Laws.restricted_value(n):
  {==}

# [proof->req~dpgraph-model-reduct~1]
def Laws.collapsed_index(i):
  {==}

# [proof->req~predicate-arities~1]
def Laws.zero_center(U):
  {==}

# [proof->req~predicate-arities~1]
def Laws.zero_value(b):
  {==}

# [proof->req~predicate-examples~1]
def Laws.observations():
  {==}
