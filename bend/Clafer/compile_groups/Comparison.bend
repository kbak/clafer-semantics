import Base
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Support.bend as Support
import ./Groups.bend as Groups
import ./Fixture.bend as Fixture
import ../compile_structure/Family.bend as CompileFamily
import ../compile_basic/Compile.bend as Compile
import ../syntax/Data.bend as Syntax
import ../validity/Occurrence.bend as Occurrence
import ../../DPGraph/signature/Index.bend as Index

# [itest->req~clafer-compile-groups~1]
def accept(-P: Type, proof: P) -> Nat:
  1n

def reject(-P: Type, proof: P -> Empty) -> Nat:
  0n

def main() -> List<&2,Nat>:
  [accept(
     Groups.GroupDeclared(Source.ast_xor(),Source.d0(),Source.hnodup_for(None{}),
       Source.attachments_for(None{}),Source.parent_gid(None{})),
     Fixture.emitted_in_complete()),
   accept(
     Groups.GluedGroupDeclared(Source.ast_xor(),Source.d0(),Source.hnodup_for(None{}),
       Source.attachments_for(None{}),Source.parent_gid(None{})),
     Fixture.glued_emitted_in_diagram()),
   accept(
     {Groups.forget_augmented(Source.ast_xor(),Source.d0(),
        Groups.compile_augmented(Source.ast_xor(),Source.d0(),Source.input_xor())) ==
      Compile.compile(Source.ast_xor(),Source.d0(),Source.input_xor()) :
      Groups.CompiledMCS(Source.ast_xor(),Source.d0())},
     Fixture.forget_recovers_compile()),
   reject(
     &gid: Groups.GroupId(Source.ast_xor(),Source.d0()) ->
       {Support.id_val(Occurrence.At(Source.ast_xor()),
          CompileFamily.family_code(Source.ast_xor(),Source.d0()),gid) ==
        Source.d5() : Index.At(7n)},
     Fixture.abstract_has_no_group(None{})),
   accept(
     Fixture.CompiledSat(None{},1n,Candidate.which_1_own()),
     Fixture.xor_1_own_compiled()),
   accept(
     Fixture.GluedSat(None{},1n,Candidate.which_1_own()),
     Fixture.xor_1_own_glued()),
   accept(
     Fixture.GluedSat(None{},1n,Candidate.which_1_inh()),
     Fixture.xor_1_inh_glued()),
   reject(
     Fixture.GluedCert(None{},0n,Candidate.which_0()),
     Fixture.xor_0_glued_cert_rejected),
   reject(
     Fixture.GluedCert(None{},2n,Candidate.which_2_spread()),
     Fixture.xor_2_glued_cert_rejected),
   accept(
     Fixture.AllChildrenOptional(0n,Candidate.config(0n,Candidate.which_0())),
     Fixture.xor_0_all_optional()),
   accept(
     Fixture.AllChildrenOptional(1n,Candidate.config(1n,Candidate.which_1_own())),
     Fixture.xor_1_all_optional()),
   accept(
     Fixture.AllChildrenOptional(2n,Candidate.config(2n,Candidate.which_2_spread())),
     Fixture.xor_2_all_optional()),
   accept(
     Fixture.GluedSat(Some{Syntax.Opt{}},2n,Candidate.which_2_spread()),
     Fixture.override_opt_2_glued()),
   accept(
     Fixture.GluedSat(Some{Syntax.Numeric{Source.range_2_3()}},2n,Candidate.which_2_spread()),
     Fixture.numeric_2_glued()),
   accept(
     Fixture.GluedSat(Some{Syntax.Numeric{Source.range_2_3()}},3n,Candidate.which_3_spread()),
     Fixture.numeric_3_glued()),
   reject(
     Fixture.GluedCert(Some{Syntax.Numeric{Source.range_2_3()}},1n,Candidate.which_1_own()),
     Fixture.numeric_1_glued_cert_rejected),
   reject(
     Fixture.GluedCert(Some{Syntax.Numeric{Source.range_2_3()}},4n,Candidate.which_4_spread()),
     Fixture.numeric_4_glued_cert_rejected),
   accept(
     Fixture.GluedSat(Some{Syntax.Or{}},2n,Candidate.which_2_spread()),
     Fixture.keyword_or_2_glued()),
   reject(
     Fixture.GluedCert(Some{Syntax.Or{}},0n,Candidate.which_0()),
     Fixture.keyword_or_0_glued_cert_rejected),
   accept(
     Fixture.GluedSat(Some{Syntax.Mux{}},0n,Candidate.which_0()),
     Fixture.keyword_mux_0_glued()),
   accept(
     Fixture.GluedSat(Some{Syntax.Mux{}},1n,Candidate.which_1_own()),
     Fixture.keyword_mux_1_glued()),
   reject(
     Fixture.GluedCert(Some{Syntax.Mux{}},2n,Candidate.which_2_spread()),
     Fixture.keyword_mux_2_glued_cert_rejected),
   accept(
     Fixture.GluedSat(Some{Syntax.Opt{}},0n,Candidate.which_0()),
     Fixture.keyword_opt_0_glued()),
   accept(
     Fixture.GluedSat(Some{Syntax.Numeric{Source.range_2_3()}},2n,Candidate.which_2_same_decl()),
     Fixture.one_decl_two_objects_2_3_glued()),
   reject(
     Fixture.GluedCert(None{},2n,Candidate.which_2_same_decl()),
     Fixture.one_decl_two_objects_xor_rejected),
   accept(
     Fixture.OverlapCompiledSat(True{}),
     Fixture.overlap_true_compiled()),
   accept(
     Fixture.OverlapGluedSat(True{}),
     Fixture.overlap_true_glued()),
   reject(
     Fixture.OverlapGluedCert(False{}),
     Fixture.overlap_false_glued_cert_rejected),
   accept(
     Fixture.EmptyGluedSat(Syntax.Xor{},False{}),
     Fixture.empty_context_xor_glued()),
   reject(
     Fixture.EmptyGluedCert(Syntax.Xor{},True{}),
     Fixture.inhabited_context_xor_glued_cert_rejected),
   accept(
     Fixture.EmptyGluedSat(Syntax.Opt{},True{}),
     Fixture.inhabited_context_opt_glued()),
   accept(
     Fixture.EmptyGluedSat(Syntax.Mux{},True{}),
     Fixture.inhabited_context_mux_glued()),
   accept(
     Fixture.EmptyGluedSat(Syntax.Numeric{Source.range_0_0()},True{}),
     Fixture.inhabited_context_zero_glued()),
   accept(
     Fixture.AllChildrenOptional(2n,Candidate.selected_config()),
     Fixture.overlap_optional_fibers_hold(Candidate.preserve_shared_identity())),
   Fixture.selected_overlap_verdict()]
