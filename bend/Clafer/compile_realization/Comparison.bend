import Base
import ./Bank.bend as Bank
import ./Semantics.bend as Semantics
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ../../DPGraph/signature/Index.bend as Index

# [itest->req~clafer-compile-groups~1]
def accept(-P: Type, proof: P) -> Nat:
  1n

def reject(-P: Type, proof: P -> Empty) -> Nat:
  0n

def selected_glued_verdict(+b: Bool) -> Nat:
  match b:
    case True{}:
      accept(
        Semantics.GluedRealizedIsModel(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),
          Candidate.attachments(),Index.At(4n),Fixture.empty_authored,
          Bank.descend(Candidate.ast(),Candidate.d_sing(),Index.At(4n),Candidate.config(True{}))),
        Fixture.config_true_glued_model())
    case False{}:
      reject(
        Semantics.GluedRealizedIsModel(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),
          Candidate.attachments(),Index.At(4n),Fixture.empty_authored,
          Bank.descend(Candidate.ast(),Candidate.d_sing(),Index.At(4n),Candidate.config(False{}))),
        Fixture.config_false_glued_model_rejected)

def main() -> List<&2,Nat>:
  [accept(
     Fixture.ForgetWitness(),
     Fixture.forget_recovers_augmented()),
   accept(
     Fixture.OptAbstractWitness(),
     Fixture.opt_abstract_declared_and_glued()),
   accept(
     Fixture.SzFieldWitness(),
     Fixture.sz_field_declared_and_glued()),
   accept(
     Fixture.ConfigCoverDOpt(True{}) & Fixture.ConfigDisjointDOpt(True{}),
     Fixture.config_true_cover_and_disjoint_dopt()),
   accept(
     Fixture.ConfigFieldDSz(True{}),
     Fixture.config_true_field_dsz()),
   accept(
     Fixture.ConfigWholeModel(True{}),
     Fixture.config_true_whole_model()),
   accept(
     Fixture.BaseObligationsFor(Candidate.config(False{})),
     Fixture.config_bank_and_abstracts(False{})),
   reject(
     Fixture.ConfigFieldDSz(False{}),
     Fixture.config_false_field_dsz_rejected),
   reject(
     Semantics.GluedRealizedIsModel(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),
       Candidate.attachments(),Index.At(4n),Fixture.empty_authored,
       Bank.descend(Candidate.ast(),Candidate.d_sing(),Index.At(4n),Candidate.config(False{}))),
     Fixture.config_false_glued_model_rejected),
   reject(
     Fixture.LeafCoverFormulaSat(),
     Fixture.leaf_nonempty_cover_rejected),
   accept(
     Fixture.BaseObligationsFor(Candidate.selected_config()),
     Fixture.selected_base()),
   selected_glued_verdict(Candidate.include_child())]
