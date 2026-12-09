import Base
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/bagkeys/Bag.bend as Bag
import ../../DPGraph/bagkeys/Fiber.bend as BagFiber
import ../../DPGraph/bagkeys/Meaning.bend as Meaning
import ../../DPGraph/bagkeys/Members.bend as Members
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/functionalkeys/Function.bend as Function
import ../../DPGraph/functionalkeys/Normalize.bend as Normalize
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Packet.bend as Packet2
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key
import ../canonical_arities/Fiber.bend as Fiber
import ../canonical_arities/Packet.bend as Canonical
import ../canonical_arities/Structural.bend as Structural
import ../disciplines/ArityPacket.bend as Packet
import ../encoding/Construct.bend as Construct
import ../encoding/Functions.bend as Functions
import ../metamodel/Bindings.bend as Bindings
import ../metamodel/Shape.bend as Shape
import ../realization/Arguments.bend as Exact
import ../realization/Conditions.bend as Conditions
import ../reification/Extents.bend as Extents
import ../reification/Tags.bend as Tags
import ../structure/Arrow.bend as SchemaArrow
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ./Arguments.bend as Arguments
import ./Candidate.bend as Candidate
import ./Choice.bend as Choice
import ./Comparison.bend as Comparison
import ./Fixture.bend as Fixture
import ./Full.bend as Full
import ./IdentityLaw.bend as IdentityLaw
import ./KeyIso.bend as KeyIso
import ./KeyPacket.bend as KeyPacket
import ./LiteralKey.bend as LiteralKey
import ./Pair.bend as Pair
import ./Predicate.bend as Predicate
import ./Source.bend as Source
import ./Support.bend as Support
import ./WrappedFunction.bend as WrappedFunction
import ./LAWS.bend as Laws

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_full_valid(f):
  Fixture.full_valid(f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_zero_valid():
  Fixture.zero_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_positive_admitted():
  Fixture.positive_admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_collision_admitted():
  Fixture.collision_admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_empty_admitted():
  Fixture.empty_admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_zero_admitted():
  Fixture.zero_admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_mixed_admitted():
  Fixture.mixed_admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_empty_total():
  Fixture.empty_total()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_empty_key():
  Fixture.empty_key()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_zero_not_total(total):
  Fixture.zero_not_total(total)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_positive_total():
  Fixture.positive_total()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_positive_key():
  Fixture.positive_key()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_collision_arguments_same(f,g):
  Fixture.collision_arguments_same(f,g)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_collision_not_key(key):
  Fixture.collision_not_key(key)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_same_symbol_bags():
  Fixture.same_symbol_bags()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_distinct_symbols_rejected(bags):
  Fixture.distinct_symbols_rejected(bags)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_isolated_exact(f):
  Fixture.isolated_exact(f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_original_count(f):
  Fixture.original_count(f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_distinct_occurrences(f,same):
  Fixture.distinct_occurrences(f,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_occurrences_complete(f,i):
  Fixture.occurrences_complete(f,i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_same_bags_sound(a,b,accepted):
  Fixture.same_bags_sound(a,b,accepted)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_same_bags_complete(a,b,bags):
  Fixture.same_bags_complete(a,b,bags)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_full_injective(a,b,same):
  Fixture.full_injective(a,b,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_full_distinct(same):
  Fixture.full_distinct(same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_identity_sound(a,b,accepted):
  Fixture.identity_sound(a,b,accepted)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_identity_complete(a,b,same):
  Fixture.identity_complete(a,b,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_full_identity_sound(a,b,accepted):
  IdentityLaw.full_identity_sound(a,b,accepted)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_full_identity_complete(a,b,same):
  IdentityLaw.full_identity_complete(a,b,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_empty_checker_sound(accepted):
  IdentityLaw.empty_checker_sound(accepted)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_positive_checker_sound(accepted):
  IdentityLaw.positive_checker_sound(accepted)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_collision_checker_sound(accepted):
  IdentityLaw.collision_checker_sound(accepted)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_empty_checker_complete(key):
  IdentityLaw.empty_checker_complete(key)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_positive_checker_complete(key):
  IdentityLaw.positive_checker_complete(key)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.identitylaw_collision_checker_complete(key):
  IdentityLaw.collision_checker_complete(key)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.support_total_of_inhabited(F,E,I,eval,support):
  Support.total_of_inhabited(F,E,I,eval,support)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.support_inhabited_of_total(F,E,I,eval,total):
  Support.inhabited_of_total(F,E,I,eval,total)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.support_total_of_supported(V,E,F,S,A,R,shape,decode,evaluate,support):
  Support.total_of_supported(V,E,F,S,A,R,shape,decode,evaluate,support)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.support_supported_of_total(V,E,F,S,A,R,shape,decode,evaluate,total):
  Support.supported_of_total(V,E,F,S,A,R,shape,decode,evaluate,total)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.support_witness_index(F,E,I,eval,f,i):
  Support.witness_index(F,E,I,eval,f,i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.support_empty_index_refutes_total(F,E,I,eval,f,none,total):
  Support.empty_index_refutes_total(F,E,I,eval,f,none,total)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.support_empty_arity_refutes_total(V,E,F,S,A,R,shape,decode,evaluate,f,none,total):
  Support.empty_arity_refutes_total(V,E,F,S,A,R,shape,decode,evaluate,f,none,total)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.support_empty_supported(S,A,R,V,E,decode):
  Support.empty_supported(S,A,R,V,E,decode)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.support_empty_total(V,E,S,A,R,shape,decode,evaluate):
  Support.empty_total(V,E,S,A,R,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.source_refl(F,E,I,eval,f):
  Source.refl(F,E,I,eval,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.source_symm(F,E,I,eval,f,g,same):
  Source.symm(F,E,I,eval,f,g,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.source_respect(F,E,I,eval,f,i,j,same):
  Source.respect(F,E,I,eval,f,i,j,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_forth_rel(F,E,I,eval,f,i):
  Arguments.forth_rel(F,E,I,eval,f,i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_back_key(F,E,I,eval,f,l):
  Arguments.back_key(F,E,I,eval,f,l)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_back_rel(F,E,I,eval,f,l):
  Arguments.back_rel(F,E,I,eval,f,l)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_bridge(F,E,I,eval,f):
  Arguments.bridge(F,E,I,eval,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_to_encoded(F,E,I,eval,f,g,same):
  Arguments.to_encoded(F,E,I,eval,f,g,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_from_encoded(F,E,I,eval,f,g,same):
  Arguments.from_encoded(F,E,I,eval,f,g,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_to_packet(V,E,F,S,A,R,shape,decode,evaluate,f,g,same):
  Arguments.to_packet(V,E,F,S,A,R,shape,decode,evaluate,f,g,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_from_packet(V,E,F,S,A,R,shape,decode,evaluate,f,g,same):
  Arguments.from_packet(V,E,F,S,A,R,shape,decode,evaluate,f,g,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.wrappedfunction_certificate(A,B,f):
  WrappedFunction.certificate(A,B,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.wrappedfunction_single(A,B,f):
  WrappedFunction.single(A,B,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.wrappedfunction_respect(A,B,f):
  WrappedFunction.respect(A,B,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.wrappedfunction_iso(A,B,f):
  WrappedFunction.iso(A,B,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.wrappedfunction_to_value(A,B,f,a,b,bags):
  WrappedFunction.to_value(A,B,f,a,b,bags)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.wrappedfunction_of_value(A,B,f,a,b,same):
  WrappedFunction.of_value(A,B,f,a,b,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.predicate_to_symbol(V,E,F,S,A,R,shape,decode,evaluate,f,g,bags):
  Predicate.to_symbol(V,E,F,S,A,R,shape,decode,evaluate,f,g,bags)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.predicate_of_symbol(V,E,F,S,A,R,shape,decode,evaluate,f,g,same):
  Predicate.of_symbol(V,E,F,S,A,R,shape,decode,evaluate,f,g,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.choice_of_pair(P,Q,first,second):
  Choice.of_pair(P,Q,first,second)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.choice_map(P,Q,P2,Q2,first,second,values):
  Choice.map(P,Q,P2,Q2,first,second,values)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.pair_to_pair(U,center,left,right,H,K,I,J,q,r,fi,gi,key):
  Pair.to_pair(U,center,left,right,H,K,I,J,q,r,fi,gi,key)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.pair_to_bags(U,center,left,right,H,K,I,J,q,r,fi,gi,x,y,values):
  Pair.to_bags(U,center,left,right,H,K,I,J,q,r,fi,gi,x,y,values)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.pair_from_bags(U,center,left,right,H,K,I,J,q,r,fi,gi,x,y,values):
  Pair.from_bags(U,center,left,right,H,K,I,J,q,r,fi,gi,x,y,values)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.pair_key_of_choice(U,center,left,right,H,K,I,J,q,r,fi,gi,separate):
  Pair.key_of_choice(U,center,left,right,H,K,I,J,q,r,fi,gi,separate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.pair_choice_of_key(U,center,left,right,H,K,I,J,q,r,fi,gi,key):
  Pair.choice_of_key(U,center,left,right,H,K,I,J,q,r,fi,gi,key)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keypacket_vertex_exact(U,p,v):
  KeyPacket.vertex_exact(U,p,v)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keypacket_edge_exact(U,p):
  KeyPacket.edge_exact(U,p)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keypacket_binding_exact(U,p):
  KeyPacket.binding_exact(U,p)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.keypacket_to_pair(U,p,key):
  KeyPacket.to_pair(U,p,key)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.full_key_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate):
  Full.key_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.full_args_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate):
  Full.args_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.literalkey_packet_to_key(U,p,separate):
  LiteralKey.packet_to_key(U,p,separate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.literalkey_packet_of_key(U,p,key):
  LiteralKey.packet_of_key(U,p,key)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.literalkey_to_packet_bags(V,E,F,S,A,R,shape,decode,evaluate,f,g,source):
  LiteralKey.to_packet_bags(V,E,F,S,A,R,shape,decode,evaluate,f,g,source)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.literalkey_from_packet_bags(V,E,F,S,A,R,shape,decode,evaluate,f,g,bags):
  LiteralKey.from_packet_bags(V,E,F,S,A,R,shape,decode,evaluate,f,g,bags)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.literalkey_of_separated(V,E,F,S,A,R,shape,decode,evaluate,separate):
  LiteralKey.of_separated(V,E,F,S,A,R,shape,decode,evaluate,separate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.literalkey_to_separated(V,E,F,S,A,R,shape,decode,evaluate,key):
  LiteralKey.to_separated(V,E,F,S,A,R,shape,decode,evaluate,key)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observations():
  {==}
