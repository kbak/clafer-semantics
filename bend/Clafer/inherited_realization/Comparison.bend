import Base
import ./Core.bend as Core
import ./Views.bend as Views
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Bridge.bend as Bridge
import ../../DPGraph/signature/Index.bend as Index

# [itest->req~clafer-effective-core~1]
def accept(-P: Type, proof: P) -> Nat:
  1n

def reject(-P: Type, proof: P -> Empty) -> Nat:
  0n

def main() -> List<&2,Nat>:
  [accept(
     Core.Selected(5n,Fixture.main_core()) &
       {Core.eff(5n,Fixture.main_core()) == Source.core() : EffCore.Core<5n>},
     (Fixture.main_selected(),Core.forget_ast(Source.ast(),Source.d_sing()))),
   accept(
     Core.Satisfies<5n,Index.At(4n),Fixture.main_core(),Candidate.config(True{})>,
     Fixture.main_true_satisfies()),
   accept(
     Bridge.LocalIsModel(5n,Index.At(4n),Source.core(),
       Interpret.interpret_code(5n,Index.At(4n),Source.core(),Candidate.config(True{}))),
     Fixture.main_local_model(True{})),
   accept(
     Structural.Reaches<5n,Index.At(4n),Candidate.config(True{}),Candidate.o3()>,
     Fixture.main_true_reaches_o3()),
   accept(
     Views.View<5n,Index.At(4n),Candidate.config(True{}),Source.d_sz(),Source.d_disp(),Candidate.o2()>,
     Fixture.main_true_view_sz_disp()),
   accept(
     Bridge.LocalConditions(5n,Index.At(4n),Source.core(),Candidate.config(False{})) &
       (Core.Abstracts(5n,Index.At(4n),Fixture.main_core(),Candidate.config(False{})) &
        Bridge.LocalIsModel(5n,Index.At(4n),Source.core(),
          Interpret.interpret_code(5n,Index.At(4n),Source.core(),Candidate.config(False{})))),
     (Fixture.main_local(False{}),
      (Fixture.main_abstracts(False{}),
       Fixture.main_local_model(False{})))),
   reject(
     Core.Groups(5n,Index.At(4n),Fixture.main_core(),Candidate.config(False{})),
     Fixture.main_false_groups_rejected),
   reject(
     Core.Satisfies<5n,Index.At(4n),Fixture.main_core(),Candidate.config(False{})>,
     Fixture.main_false_satisfies_rejected),
   accept(
     Fixture.GuardedCompatWitness(),
     Fixture.guarded_compat_witness()),
   reject(
     Core.Abstracts(2n,Index.At(2n),Fixture.leaf_rcore(),Candidate.leaf_nonempty_config()),
     Fixture.leaf_nonempty_rejected),
   accept(
     Bridge.LocalConditions(5n,Index.At(4n),Source.core(),Candidate.selected_config()) &
       Core.Abstracts(5n,Index.At(4n),Fixture.main_core(),Candidate.selected_config()),
     Fixture.selected_local_and_abstracts()),
   Fixture.selected_verdict()]
