import Base
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Core.bend as Core
import ./Structural.bend as Structural
import ./AbstractMultiplicity.bend as AbstractMultiplicity
import ./Bridge.bend as Bridge
import ./Fixture.bend as Fixture
import ../../DPGraph/signature/Index.bend as Index

# [itest->req~clafer-effective-core~1]
def accept(-P: Type, proof: P) -> Nat:
  1n

def reject(-P: Type, proof: P -> Empty) -> Nat:
  0n

def main() -> List<&2,Nat>:
  [accept(
     Structural.StructuralSatisfies<6n,Index.At(3n),Source.core(),Candidate.config(True{})>,
     Fixture.satisfies_true()),
   accept(
     Bridge.SatisfiesAST(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),
       Source.constraint_free(),Index.At(3n),Candidate.config(True{})),
     Fixture.satisfies_ast_true()),
   accept(
     Bridge.SatisfiesAST(Source.ast_alt(),Source.c0(),Source.hnodup_alt(),Source.attachments_alt(),
       Source.constraint_free_alt(),Index.At(3n),
       Bridge.pullback_decl_id(6n,Index.At(3n),Candidate.raw_decl_config(),Core.core_ids(6n,Source.core_alt()))),
     Fixture.equal_erasure_alt_satisfies()),
   accept(
     Bridge.CompiledIsModel(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.constraint_free(),
       Index.At(3n),Bridge.interpret_ast_code(Source.ast(),Source.c0(),Index.At(3n),Candidate.config(False{}))),
     Fixture.overlap_compiled_model_accepted()),
   reject(
     Structural.DeclarationDisjoint(6n,Index.At(3n),Source.core(),Candidate.config(False{})),
     Fixture.overlap_disjoint_rejected),
   reject(
     Structural.StructuralSatisfies<6n,Index.At(3n),Source.core(),Candidate.config(False{})>,
     Fixture.overlap_satisfies_rejected),
   reject(
     Bridge.SatisfiesAST(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),
       Source.constraint_free(),Index.At(3n),Candidate.config(False{})),
     Fixture.overlap_satisfies_ast_rejected),
   accept(
     AbstractMultiplicity.Holds(6n,Index.At(3n),Source.core_parents(),Source.core_abstracts(),
       AbstractMultiplicity.none_ranges(6n),Candidate.config(True{})),
     Fixture.abstract_mult_omitted_holds()),
   accept(
     AbstractMultiplicity.Holds(6n,Index.At(3n),Source.core_parents(),Source.core_abstracts(),
       Source.authored_abstract_ok(),Candidate.config(True{})),
     Fixture.abstract_mult_exact_holds()),
   reject(
     AbstractMultiplicity.Holds(6n,Index.At(3n),Source.core_parents(),Source.core_abstracts(),
       Source.authored_abstract_bad(),Candidate.config(True{})),
     Fixture.abstract_mult_tight_rejected),
   accept(
     Structural.Reaches<6n,Index.At(3n),Candidate.config(True{}),Candidate.o_root()>,
     Fixture.all_objects_reachable(Candidate.o_root())),
   accept(
     Structural.Reaches<6n,Index.At(3n),Candidate.config(True{}),Candidate.o_book()>,
     Fixture.all_objects_reachable(Candidate.o_book())),
   accept(
     Structural.Reaches<6n,Index.At(3n),Candidate.config(True{}),Candidate.o_chap()>,
     Fixture.all_objects_reachable(Candidate.o_chap())),
   accept(
     Structural.StructuralSatisfies<6n,Index.At(3n),Source.core(),
       Structural.rename(6n,Index.At(3n),Index.At(3n),Candidate.config(True{}),Candidate.swap_bijection(),Candidate.o_root())>,
     Fixture.renamed_satisfies()),
   accept(
     Structural.StructuralSatisfies<6n,Index.At(3n),Source.core(),Candidate.normalized_config()>,
     Fixture.normalized_satisfies()),
   accept(
     Bridge.CompiledIsModel(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.constraint_free(),
       Index.At(3n),Bridge.interpret_ast_code(Source.ast(),Source.c0(),Index.At(3n),Candidate.selected_config())),
     Fixture.selected_compiled_model_accepted()),
   Fixture.selected_is_disjoint()]
