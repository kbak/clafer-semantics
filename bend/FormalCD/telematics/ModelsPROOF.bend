import Base
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Ambient
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/bagkeys/Fiber.bend as Fiber
import ../../DPGraph/coverage/Family.bend as Family2
import ../../DPGraph/coverage/Meaning.bend as Coverage
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/isomorphism/Iso.bend as Iso
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Meaning.bend as Multiplicity
import ../../DPGraph/navigation/FiniteEmbedding.bend as FiniteEmbedding
import ../../DPGraph/navigation/One.bend as One
import ../../DPGraph/predicates/Unary.bend as Unary
import ../../DPGraph/restriction/Model.bend as Model2
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Vocabulary
import ../../DPGraph/span/Span.bend as Raw
import ../disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../integer/Fixture.bend as Integer
import ../integer/Integer.bend as Z
import ../integer/Order.bend as Order
import ../structure/Arrow.bend as Binding
import ../vc/Candidate.bend as Candidate
import ../vc/Extraction.bend as Extraction
import ../vc/Fixture.bend as Fixture
import ../vc/FixtureBase.bend as BaseFixture
import ../vc/FixtureDeclarations.bend as Declarations
import ../vc/FixtureExtraction.bend as FixtureExtraction
import ../vc/FixtureModel.bend as Model
import ../vc/FixtureNavigation.bend as Navigation
import ../vc/FixtureSatisfaction.bend as VCSatisfaction
import ../vc/Graph.bend as Carrier
import ../vc/Interpretation.bend as Interpretation
import ../vc/Observation.bend as Observation
import ../vc/Packet.bend as VCPacket
import ../vc/Shape.bend as Shape
import ../vc/Vocabulary.bend as Meta
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ./Basic.bend as Basic
import ./Bindings.bend as Bindings
import ./Declarations.bend as Declarations2
import ./ModelsBuiltins.bend as ModelsBuiltins
import ./ModelsCoverage.bend as ModelsCoverage
import ./ModelsFixture.bend as ModelsFixture
import ./ModelsInverse.bend as ModelsInverse
import ./ModelsPackets.bend as ModelsPackets
import ./ModelsProtocol.bend as ModelsProtocol
import ./ModelsUnary.bend as ModelsUnary
import ./ModelsWhole.bend as ModelsWhole
import ./ModelsLAWS.bend as Laws

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelspackets_admitted(served,display,ecu,e):
  ModelsPackets.admitted(served,display,ecu,e)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelspackets_bound(served,display,ecu,e):
  ModelsPackets.bound(served,display,ecu,e)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsunary_server_bound(served,display,ecu):
  ModelsUnary.server_bound(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsunary_display_bound(served,display,ecu):
  ModelsUnary.display_bound(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsunary_version_bound(served,display,ecu):
  ModelsUnary.version_bound(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsunary_server_set(served,display,ecu):
  ModelsUnary.server_set(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsunary_display_set(served,display,ecu):
  ModelsUnary.display_set(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsunary_version_set(served,display,ecu):
  ModelsUnary.version_set(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsunary_i1(served,display,ecu):
  ModelsUnary.i1(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsunary_i2(served,display,ecu):
  ModelsUnary.i2(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelscoverage_admitted():
  ModelsCoverage.admitted()

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelscoverage_cover():
  ModelsCoverage.cover()

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelscoverage_disjoint():
  ModelsCoverage.disjoint()

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelscoverage_bound(served,display,ecu):
  ModelsCoverage.bound(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsinverse_inverse(served):
  ModelsInverse.inverse(served)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsinverse_admitted(served):
  ModelsInverse.admitted(served)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsinverse_bound(served,display,ecu):
  ModelsInverse.bound(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsbuiltins_cover(served,display,ecu):
  ModelsBuiltins.cover(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsbuiltins_disjoint(served,display,ecu):
  ModelsBuiltins.disjoint(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsbuiltins_inverse(served,display,ecu):
  ModelsBuiltins.inverse(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsbuiltins_i1(served,display,ecu):
  ModelsBuiltins.i1(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsbuiltins_i2(served,display,ecu):
  ModelsBuiltins.i2(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsbuiltins_server_bound(served,display,ecu):
  ModelsBuiltins.server_bound(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsbuiltins_display_bound(served,display,ecu):
  ModelsBuiltins.display_bound(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsbuiltins_version_bound(served,display,ecu):
  ModelsBuiltins.version_bound(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsbuiltins_server_set(served,display,ecu):
  ModelsBuiltins.server_set(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsbuiltins_display_set(served,display,ecu):
  ModelsBuiltins.display_set(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsbuiltins_version_set(served,display,ecu):
  ModelsBuiltins.version_set(served,display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelswhole_declaration(served,display,ecu,yes,d):
  ModelsWhole.declaration(served,display,ecu,yes,d)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelswhole_checker_sound(served,display,ecu,yes):
  ModelsWhole.checker_sound(served,display,ecu,yes)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelswhole_model(served,display,ecu,yes):
  ModelsWhole.model(served,display,ecu,yes)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelswhole_vc(served,display,ecu,proof):
  ModelsWhole.vc(served,display,ecu,proof)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsprotocol_construct(served,display,ecu,yes):
  ModelsProtocol.construct(served,display,ecu,yes)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsprotocol_complete(served,display,ecu,proof):
  ModelsProtocol.complete(served,display,ecu,proof)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsprotocol_whole(served,display,ecu,proof):
  ModelsProtocol.whole(served,display,ecu,proof)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsprotocol_actual(served,display,ecu,proof):
  ModelsProtocol.actual(served,display,ecu,proof)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsprotocol_greater():
  ModelsProtocol.greater()

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsprotocol_equal():
  ModelsProtocol.equal()

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsprotocol_negative():
  ModelsProtocol.negative()

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsprotocol_crossing():
  ModelsProtocol.crossing()

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsprotocol_unserved(display,ecu):
  ModelsProtocol.unserved(display,ecu)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsprotocol_lower_rejected(proof):
  ModelsProtocol.lower_rejected(proof)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsfixture_sound(served,display,ecu,yes):
  ModelsFixture.sound(served,display,ecu,yes)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsfixture_complete(served,display,ecu,proof):
  ModelsFixture.complete(served,display,ecu,proof)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsfixture_no_link(display,ecu,h):
  ModelsFixture.no_link(display,ecu,h)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsfixture_sole_link(display,ecu,h):
  ModelsFixture.sole_link(display,ecu,h)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsfixture_unserved_not_total(display,ecu,total):
  ModelsFixture.unserved_not_total(display,ecu,total)

# [proof->req~formalcd-vc-witnesses~1]
def Laws.modelsfixture_inhabited():
  ModelsFixture.inhabited()

# [proof->req~formalcd-vc-witnesses~1]
def Laws.observations():
  {==}
