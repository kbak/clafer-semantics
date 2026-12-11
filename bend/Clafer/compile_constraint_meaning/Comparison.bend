import Base
import ./Admissible.bend as Adm
import ./Bridge.bend as Bridge
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ../structural_semantics/Bridge.bend as StructBridge

def accept(-P: Type, proof: P) -> Nat:
  1n

def reject(-P: Type, proof: P -> Empty) -> Nat:
  0n

def selected_glued_verdict(+b: Bool) -> Nat:
  match b:
    case True{}:
      accept(
        Bridge.GluedModelFor(
          Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
          Source.domains,Candidate.U_true(),Candidate.integers_true(),Candidate.config(True{})),
        Fixture.config_true_glued_model())
    case False{}:
      reject(
        Bridge.GluedModelFor(
          Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
          Source.domains,Candidate.U_false(),Candidate.integers_false(),Candidate.config(False{})),
        Fixture.config_false_glued_model_rejected)

# [itest->req~clafer-compile-groups~1]
def main() -> List<&2,Nat>:
  [accept(
     Fixture.RepeatedMapsSameBoundArrow(),
     Fixture.q0_repeated_maps_same_bound_arrow()),
   accept(
     Fixture.VIntResolvesToPrimitiveInt(),
     Fixture.v_int_resolves_to_primitive_int()),
   accept(
     Fixture.Q0ContextResolvesToDSing(),
     Fixture.q0_context_resolves_to_d_sing()),
   accept(
     Bridge.GluedConstraintDeclared(
       Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),Source.q0()),
     Fixture.q0_declared_in_glued()),
   accept(
     Adm.Admissible<Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.integers_true(),
       StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.config(True{}))>,
     Fixture.config_true_admissible()),
   accept(
     Bridge.ConfigSourceHolds(
       Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
       Source.domains,Candidate.U_true(),Candidate.integers_true(),Candidate.config(True{})),
     Fixture.config_true_source_holds()),
   accept(
     Fixture.ConfigWholeModel(True{}),
     Fixture.config_true_whole_model()),
   accept(
     Fixture.StructuralAndAdmissible(False{}),
     Fixture.config_false_satisfies_and_admissible()),
   reject(
     Bridge.ConfigSourceHolds(
       Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
       Source.domains,Candidate.U_false(),Candidate.integers_false(),Candidate.config(False{})),
     Fixture.config_false_source_holds_rejected),
   reject(
     Bridge.GluedModelFor(
       Source.ast(),Source.d_sing(),Source.hnodup(),Source.attachments(),
       Source.domains,Candidate.U_false(),Candidate.integers_false(),Candidate.config(False{})),
     Fixture.config_false_glued_model_rejected),
   reject(
     Adm.Admissible<Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.integers_true(),
       StructBridge.interpret_ast_code(Source.ast(),Source.d_sing(),Candidate.U_true(),Candidate.bad_int_config())>,
     Fixture.bad_int_config_admissible_rejected),
   selected_glued_verdict(Candidate.include_item())]
