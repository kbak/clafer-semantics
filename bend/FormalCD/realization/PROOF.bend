import Base
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/isomorphism/Fixture.bend as IsoFixture
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/span/Span.bend as Span
import ../../DPGraph/support/Fixture.bend as Support
import ../binding/Fixture.bend as Old
import ../vocabulary/Formula.bend as Formula
import ./Arguments.bend as Arguments
import ./Bank.bend as Bank
import ./Candidate.bend as Candidate
import ./Conditions.bend as Conditions
import ./Fiber.bend as Fiber
import ./Fixture.bend as Fixture
import ./Observation.bend as Observation
import ./Repeated.bend as Repeated
import ./LAWS.bend as Laws

# [proof->req~formalcd-metamodel-realization~1]
def Laws.bank_identity_forward(F,S,A,R,V,E,decode,f,g,path,live):
  Bank.identity_forward(F,S,A,R,V,E,decode,f,g,path,live)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.bank_identity_of_keys(F,S,A,R,arity,V,E,shape,decode,P,proof,f,g,path):
  Bank.identity_of_keys(F,S,A,R,arity,V,E,shape,decode,P,proof,f,g,path)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.bank_keys_of_identity(F,S,A,R,arity,V,E,shape,decode,P,proof,f,g,same):
  Bank.keys_of_identity(F,S,A,R,arity,V,E,shape,decode,P,proof,f,g,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.bank_registered(F,S,A,R,arity,V,E,shape,decode,P,proof,f):
  Bank.registered(F,S,A,R,arity,V,E,shape,decode,P,proof,f)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.bank_complete(F,S,A,R,arity,V,E,shape,decode,P,proof,c,valid,member):
  Bank.complete(F,S,A,R,arity,V,E,shape,decode,P,proof,c,valid,member)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_family(F,S,A,R,V,E,decode,evaluate,exact):
  Arguments.family(F,S,A,R,V,E,decode,evaluate,exact)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.arguments_target_exact(F,S,A,R,V,E,decode,evaluate,exact,f,i):
  Arguments.target_exact(F,S,A,R,V,E,decode,evaluate,exact,f,i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_head_extract(F,I,f,h,path):
  Fiber.head_extract(F,I,f,h,path)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_extract_head(F,I,f,i):
  Fiber.extract_head(F,I,f,i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_index_roundtrip(F,E,I,code,f,i):
  Fiber.index_roundtrip(F,E,I,code,f,i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fiber_fiber_roundtrip(F,E,I,code,f,x):
  Fiber.fiber_roundtrip(F,E,I,code,f,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.conditions_arguments_refl(S,A,R,V,E,c):
  Conditions.arguments_refl(S,A,R,V,E,c)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.conditions_arguments_symm(S,A,R,V,E,f,g,same):
  Conditions.arguments_symm(S,A,R,V,E,f,g,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_canonical_identity(a,b,same):
  Fixture.canonical_identity(a,b,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_infinite_bank():
  Fixture.infinite_bank()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_isolated_distinct(same):
  Fixture.isolated_distinct(same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_unsupported(proof):
  Fixture.unsupported(proof)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_zero_arguments():
  Fixture.zero_arguments()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_empty_bank():
  Fixture.empty_bank()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_empty_supported():
  Fixture.empty_supported()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_same_empty_bags(a,b):
  Fixture.same_empty_bags(a,b)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_not_separated(proof):
  Fixture.not_separated(proof)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.repeated_bank():
  Repeated.bank()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.repeated_arguments():
  Repeated.arguments()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.repeated_repeated_distinct(same):
  Repeated.repeated_distinct(same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.repeated_recovered(i):
  Repeated.recovered(i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.repeated_reorder():
  Repeated.reorder()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.repeated_supported():
  Repeated.supported()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.repeated_separated():
  Repeated.separated()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.repeated_count_exact():
  Repeated.count_exact()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observations():
  {==}
