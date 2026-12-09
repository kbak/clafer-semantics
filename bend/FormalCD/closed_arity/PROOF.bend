import Base
import ./Projection.bend as ImplProjection
import ../../DPGraph/semantic/Graph.bend as ProjectionGraph
import ../../DPGraph/ambient/Vertex.bend as ProjectionVertex
import ../../DPGraph/ambient/Arrow.bend as ProjectionRawArrow
import ../../DPGraph/ambient/Binding.bend as ProjectionRawBinding
import ../../DPGraph/semantic_views/Arrow.bend as ProjectionArrow
import ../../DPGraph/semantic_views/Binding.bend as ProjectionBinding
import ./Lifted.bend as ImplLifted
import ../../DPGraph/semantic/Diagram.bend as LiftedDiagram
import ./Builtin.bend as ImplBuiltin
import ../../DPGraph/signature/Vocabulary.bend as BuiltinVocabulary
import ../../DPGraph/signature/Arity.bend as BuiltinArity
import ../../DPGraph/interpretation/Concrete.bend as BuiltinConcrete
import ./Name.bend as ImplName
import ../disciplines/NameContext.bend as NameContext
import ../disciplines/NameMeaning.bend as NameNames
import ../structure/Metadata.bend as NameMetadata
import ../metamodel/Shape.bend as NameShape
import ./Meaning.bend as ImplMeaning
import ./Context.bend as MeaningContext
import ../disciplines/ArityPacket.bend as MeaningPacket
import ../disciplines/FiberDescriptor.bend as MeaningDescriptor
import ../disciplines/FiberArity.bend as MeaningArity
import ../disciplines/ArityContext.bend as MissingContext
import ./Interpretation.bend as ImplInterpretation
import ../metamodel/Vocabulary.bend as InterpretationVocabulary
import ../vocabulary/Extension.bend as InterpretationExtension
import ./Default.bend as ImplDefault
import ../reification/Tags.bend as DefaultTags
import ../reification/Extents.bend as DefaultExtents
import ../structure/Name.bend as DefaultName
import ../vocabulary/Formula.bend as DefaultFormula
import ../../DPGraph/referent/Image.bend as DefaultImage
import ../encoding/Admission.bend as DefaultAdmission
import ../encoding/Construct.bend as DefaultEncoding
import ../reification/Reserved.bend as DefaultReserved
import ../canonical_arities/Construct.bend as ConstructArities
import ./Model.bend as ConstructClosed
import ./Reference.bend as ConstructReference
import ../metamodel/Declarations.bend as DeclarationsDeclarations
import ../canonical_model/Source.bend as DeclarationsSource
import ./Whole.bend as ImplWhole
import ../canonical_restrictions/LiteralKey.bend as WholeKey
import ../realization/Conditions.bend as WholeConditions
import ../../DPGraph/restriction/Model.bend as WholeModel
import ./ClosedDefault.bend as ImplClosedDefault
import ./Missing.bend as ImplMissing
import ./Construct.bend as ImplConstruct
import ./Declarations.bend as ImplDeclarations
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic_views/Equality.bend as Equality
import ../../DPGraph/semantic_views/Original.bend as Original2
import ../../DPGraph/semantic_views/Realization.bend as Realization
import ../../DPGraph/semantic_views/Span.bend as Span
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Fixture.bend as Support2
import ../canonical_arities/Context.bend as ArityContext
import ../canonical_arities/Descriptor.bend as Descriptor
import ../canonical_arities/Fiber.bend as Fiber
import ../canonical_arities/Packet.bend as Packet
import ../canonical_arities/Structural.bend as Structural
import ../canonical_model/Fixture.bend as Previous
import ../canonical_model/FixtureResources.bend as Resources
import ../canonical_model/FixtureSource.bend as Source
import ../canonical_names/Context.bend as NameContext2
import ../canonical_reflection/KeyFixture.bend as Original
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_restrictions/Support.bend as Support
import ../encoding/Arguments.bend as Arguments
import ../encoding/Functions.bend as Functions
import ../realization/Arguments.bend as Exact
import ../reification/Basic.bend as Basic
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./MinimalFixture.bend as MinimalFixture
import ./MinimalViewFixture.bend as MinimalViewFixture
import ./ReferenceFixture.bend as ReferenceFixture
import ./SupportFixture.bend as SupportFixture
import ./SupportViewFixture.bend as SupportViewFixture
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.projection_valid(U):
  ImplProjection.valid(U)

def Laws.projection_forget_admission(U,V,E,view,admitted):
  ImplProjection.forget_admission(U,V,E,view,admitted)

def Laws.projection_forget_valid(U,V,E,source,view,admitted):
  ImplProjection.forget_valid(U,V,E,source,view,admitted)

def Laws.projection_same(U,V,E,first,second,equal):
  ImplProjection.same(U,V,E,first,second,equal)

def Laws.projection_restrict_exact(U,V,E,W,F,f,view,raw,live,exact):
  ImplProjection.restrict_exact(U,V,E,W,F,f,view,raw,live,exact)

def Laws.lifted_introduce(U,S,A,R,arity,P,p,binding,admitted,proof):
  ImplLifted.introduce(U,S,A,R,arity,P,p,binding,admitted,proof)

def Laws.lifted_transport(U,S,A,R,arity,P,p,binding,next,same,proof):
  ImplLifted.transport(U,S,A,R,arity,P,p,binding,next,same,proof)

def Laws.lifted_respects(U,S,A,R,arity,P):
  ImplLifted.respects(U,S,A,R,arity,P)

def Laws.lifted_raw(U,S,A,R,arity,P,extensional,p,binding,proof):
  ImplLifted.raw(U,S,A,R,arity,P,extensional,p,binding,proof)

def Laws.builtin_introduce(U,p,binding,admitted,proof):
  ImplBuiltin.introduce(U,p,binding,admitted,proof)

def Laws.builtin_raw(U,p,binding,proof):
  ImplBuiltin.raw(U,p,binding,proof)

def Laws.builtin_respects(U):
  ImplBuiltin.respects(U)

def Laws.name_introduce(U,Id,context,registry,binding,admitted,proof):
  ImplName.introduce(U,Id,context,registry,binding,admitted,proof)

def Laws.name_transport(U,Id,context,registry,binding,next,same,proof):
  ImplName.transport(U,Id,context,registry,binding,next,same,proof)

def Laws.meaning_canonical(U,Id,S,A,R,V,E,arity,target,c,binding,context,admitted,same,proof):
  ImplMeaning.canonical(U,Id,S,A,R,V,E,arity,target,c,binding,context,admitted,same,proof)

def Laws.meaning_missing(U,Id,S,A,R,V,E,arity,target,c,binding,packet,context,admitted,same,proof):
  ImplMeaning.missing(U,Id,S,A,R,V,E,arity,target,c,binding,packet,context,admitted,same,proof)

def Laws.meaning_transport(U,Id,S,A,R,V,E,arity,target,c,binding,next,same,proof):
  ImplMeaning.transport(U,Id,S,A,R,V,E,arity,target,c,binding,next,same,proof)

def Laws.missing_no_formula(U,S,A,R,V,E,arity,target,context,p,f,proof):
  ImplMissing.no_formula(U,S,A,R,V,E,arity,target,context,p,f,proof)

def Laws.missing_replace(U,S,A,R,V,E,arity,target,context,p,d,proof):
  ImplMissing.replace(U,S,A,R,V,E,arity,target,context,p,d,proof)

def Laws.interpretation_respects(U,Id,S,A,R,V,E,arity,target,registry,context):
  ImplInterpretation.respects(U,Id,S,A,R,V,E,arity,target,registry,context)

def Laws.reference_restrict_valid(U,V,E,W,F,source,middle,f,view,valid,live,admitted):
  ConstructReference.restrict_valid(U,V,E,W,F,source,middle,f,view,valid,live,admitted)

def Laws.reference_observed_refl(U,V,E,source,view,admitted):
  ConstructReference.observed_refl(U,V,E,source,view,admitted)

def Laws.default_source_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge):
  ImplDefault.source_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)

def Laws.default_target_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge):
  ImplDefault.target_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)

def Laws.default_incidence(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate):
  ImplDefault.incidence(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)

def Laws.default_projected(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge):
  ImplDefault.projected(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)

def Laws.default_exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate):
  ImplDefault.exact(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)

def Laws.default_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,vertex_image,inputs):
  ImplDefault.valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,vertex_image,inputs)

def Laws.construct_context_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,valid,exact):
  ImplConstruct.context_valid(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,valid,exact)

def Laws.construct_full_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs):
  ImplConstruct.full_meaning(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs)

def Laws.declarations_declaration(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs,conditions,d):
  ImplDeclarations.declaration(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs,conditions,d)

def Laws.whole_entry(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs,conditions,p,binding,member):
  ImplWhole.entry(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs,conditions,p,binding,member)

def Laws.whole_declared(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs,conditions,p,binding,proof):
  ImplWhole.declared(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs,conditions,p,binding,proof)

def Laws.whole_of_conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs,conditions):
  ImplWhole.of_conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,reference,inputs,conditions)

def Laws.whole_model(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,map,reference,inputs,conditions):
  ImplWhole.model(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,map,reference,inputs,conditions)

def Laws.whole_supported(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,exact,model):
  ImplWhole.supported(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,exact,model)

def Laws.whole_separated(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,exact,model):
  ImplWhole.separated(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,exact,model)

def Laws.whole_conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,exact,model):
  ImplWhole.conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,exact,model)

def Laws.whole_model_code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,map,reference,inputs,conditions):
  ImplWhole.model_code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,view,map,reference,inputs,conditions)

def Laws.closeddefault_reference(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,inputs):
  ImplClosedDefault.reference(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,inputs)

def Laws.closeddefault_of_conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,references,inputs,conditions):
  ImplClosedDefault.of_conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,references,inputs,conditions)

def Laws.closeddefault_model(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,references,inputs,conditions):
  ImplClosedDefault.model(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,references,inputs,conditions)

def Laws.closeddefault_supported(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,model):
  ImplClosedDefault.supported(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,model)

def Laws.closeddefault_separated(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,model):
  ImplClosedDefault.separated(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,model)

def Laws.closeddefault_conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,model):
  ImplClosedDefault.conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,model)

def main() -> Nat:
  Zero{}

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_model():
  Fixture.repeated_holds()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_empty_admitted():
  Fixture.empty_admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_empty_holds():
  Fixture.empty_holds()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_empty_model():
  Fixture.empty_model()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_repeated_admitted():
  Fixture.repeated_admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_repeated_holds():
  Fixture.repeated_holds()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_repeated_model():
  Fixture.repeated_model()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_zero_admitted():
  Fixture.zero_admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_zero_rejected(model):
  Fixture.zero_rejected(model)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_collision_admitted():
  Fixture.collision_admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_collision_rejected(model):
  Fixture.collision_rejected(model)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_names_valid():
  Candidate.names_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_arities_valid():
  Candidate.arities_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_admitted():
  Candidate.admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_context_valid():
  Candidate.context_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_view_admitted():
  Candidate.view_admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_full_admitted():
  Candidate.full_admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.referencefixture_projected(V,E,F,S,A,R,shape,decode,evaluate):
  ReferenceFixture.projected(V,E,F,S,A,R,shape,decode,evaluate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.referencefixture_valid(V,E,F,S,A,R,shape,decode,evaluate,endpoints,formulas,arguments):
  ReferenceFixture.valid(V,E,F,S,A,R,shape,decode,evaluate,endpoints,formulas,arguments)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.minimalfixture_duplicate_valid():
  MinimalFixture.duplicate_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.minimalfixture_admitted():
  MinimalFixture.admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.minimalfixture_missing():
  MinimalFixture.missing()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.minimalviewfixture_context_valid():
  MinimalViewFixture.context_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.minimalviewfixture_admitted():
  MinimalViewFixture.admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.minimalviewfixture_projected():
  MinimalViewFixture.projected()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.minimalviewfixture_meaning():
  MinimalViewFixture.meaning()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.minimalviewfixture_noncanonical(same):
  MinimalViewFixture.noncanonical(same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportfixture_duplicate_valid():
  SupportFixture.duplicate_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportfixture_admitted():
  SupportFixture.admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportfixture_key_image_covered(k):
  SupportFixture.key_image_covered(k)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportfixture_key_image_preserved(x):
  SupportFixture.key_image_preserved(x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportfixture_target_by_original_key(x):
  SupportFixture.target_by_original_key(x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportfixture_distinct_supports(e,same):
  SupportFixture.distinct_supports(e,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportfixture_same_original_key(e):
  SupportFixture.same_original_key(e)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportfixture_missing_rejected(proof):
  SupportFixture.missing_rejected(proof)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportfixture_discipline():
  SupportFixture.discipline()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportfixture_single():
  SupportFixture.single()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportviewfixture_context_valid():
  SupportViewFixture.context_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportviewfixture_realized():
  SupportViewFixture.realized()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportviewfixture_duplicate_valid():
  SupportViewFixture.duplicate_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportviewfixture_admitted():
  SupportViewFixture.admitted()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportviewfixture_projected():
  SupportViewFixture.projected()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportviewfixture_same():
  SupportViewFixture.same()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.supportviewfixture_meaning():
  SupportViewFixture.meaning()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observations():
  {==}
