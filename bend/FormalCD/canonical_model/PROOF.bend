import Base
import ../disciplines/FiberContext.bend as Context
import ../disciplines/NameMeaning.bend as NameMeaning
import ../disciplines/FiberArityMeaning.bend as ArityMeaning
import ../structure/Metadata.bend as Registry
import ../metamodel/Shape.bend as Shape
import ../metamodel/Bindings.bend as Bindings
import ../../DPGraph/signature/Index.bend as Index
import ../metamodel/Vocabulary.bend as Vocabulary
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Meaning.bend as Restriction
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../disciplines/FiberInterpretation.bend as Interpretation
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
import ../structure/Name.bend as Name
import ../metamodel/Declarations.bend as Declarations
import ../structure/Arrow.bend as UnaryBinding
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/referent/Image.bend as Image
import ./Source.bend as Source
import ./Declarations.bend as Cases
import ./Whole.bend as Whole
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../canonical_arities/Fiber.bend as Fiber
import ../canonical_names/Square.bend as Square
import ../canonical_reflection/KeyFixture.bend as Prior
import ../canonical_restrictions/Fixture.bend as Syntax
import ../canonical_restrictions/Support.bend as Support
import ../reification/Classification.bend as Classification
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./FixtureResources.bend as Resources
import ./FixtureSource.bend as Context2
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.interpretation_extra_respects(U,Id,S,A,R,V,E,arity,target,registry,context):
  Interpretation.extra_respects(U,Id,S,A,R,V,E,arity,target,registry,context)

# [proof->req~formalcd-metamodel-disciplines~1]
def Laws.interpretation_interpretation(U,Id,S,A,R,V,E,arity,target,registry,context):
  Interpretation.interpretation(U,Id,S,A,R,V,E,arity,target,registry,context)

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
def Laws.interpretation_respects(U,Id,S,A,R,V,E,arity,target,registry,context):
  Interpretation.respects(U,Id,S,A,R,V,E,arity,target,registry,context)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.cases_declaration(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,selected,inputs,conditions,d):
  Cases.declaration(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,selected,inputs,conditions,d)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.whole_entry(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,selected,inputs,conditions,p,binding,member):
  Whole.entry(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,selected,inputs,conditions,p,binding,member)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.whole_of_conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,selected,inputs,conditions):
  Whole.of_conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,selected,inputs,conditions)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.whole_model(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,selected,inputs,conditions):
  Whole.model(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,selected,inputs,conditions)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.whole_supported(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,model):
  Whole.supported(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,model)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.whole_separated(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,model):
  Whole.separated(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,model)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.whole_conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,model):
  Whole.conditions(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,model)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.whole_model_code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,selected,inputs,conditions):
  Whole.model_code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,arity,describe,selected,inputs,conditions)

# The fixed whole-model proof needs an original occurrence. Changing the
# declared formula to zero arity leaves admission intact and defeats this law.
# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_model(describe,selected):
  Whole.of_conditions(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Empty,Empty,Context2.registry(),Context2.metadata(),Context2.image(),Syntax.shape(),Candidate.decode(),Candidate.evaluate(),Syntax.arity,describe,selected,Resources.candidate_inputs(),
    Choice.of_pair(Conditions.Supported(Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Bool,Syntax.Edge,Candidate.decode()),Key.Separated(Bool,Syntax.Edge,Unit,Syntax.Symbol,Syntax.vertices,Syntax.edges,Candidate.decode(),Candidate.evaluate()),
      f => (False{},Unit{}),Fixture.candidate_separated()))

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixturesource_naming():
  Context2.naming()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixturesource_image_valid():
  Context2.image_valid()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixturesource_name_inputs():
  Context2.name_inputs()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixtureresources_empty_inputs():
  Resources.empty_inputs()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixtureresources_repeated_inputs():
  Resources.repeated_inputs()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixtureresources_zero_inputs():
  Resources.zero_inputs()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixtureresources_collision_inputs():
  Resources.collision_inputs()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixtureresources_candidate_inputs():
  Resources.candidate_inputs()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixtureresources_candidate_full_admission():
  Resources.candidate_full_admission()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.candidate_valid(f):
  Candidate.valid(f)

# [proof->req~formalcd-realization-boundaries~1]
def Laws.candidate_arguments():
  Candidate.arguments()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.candidate_complete(i):
  Candidate.complete(i)

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixture_empty_conditions():
  Fixture.empty_conditions()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixture_repeated_conditions():
  Fixture.repeated_conditions()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixture_empty_model(describe,selected):
  Fixture.empty_model(describe,selected)

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixture_repeated_model(describe,selected):
  Fixture.repeated_model(describe,selected)

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixture_zero_rejected(describe,model):
  Fixture.zero_rejected(describe,model)

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixture_collision_rejected(describe,model):
  Fixture.collision_rejected(describe,model)

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixture_candidate_separated():
  Fixture.candidate_separated()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixture_repeated_count():
  Fixture.repeated_count()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixture_repeated_targets_equal():
  Fixture.repeated_targets_equal()

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixture_candidate_link_original(i):
  Fixture.candidate_link_original(i)

# [proof->req~formalcd-realization-boundaries~1]
def Laws.fixture_candidate_roundtrip(fiber):
  Fixture.candidate_roundtrip(fiber)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observations():
  {==}
