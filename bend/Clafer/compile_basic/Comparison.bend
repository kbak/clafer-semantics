import Base
import ./Binding.bend as CompileBinding
import ./Compile.bend as Compile
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/Fixture.bend as StructFixture
import ../syntax/Context.bend as Context
import ../validity/Occurrence.bend as Occurrence
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bundle.bend as Bundle
import ../constraint_support/Support.bend as Support
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Embed.bend as Embed
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# [itest->req~clafer-mcs-formulas~1]
# [itest->req~formalcd-signature-extension~1]
def accept(-P: Type, proof: P) -> Nat:
  1n

def reject(-P: Type, proof: P -> Empty) -> Nat:
  0n

def main() -> List<&2,Nat>:
  [accept(
     (&att: CompileInput.Attachments(Source.ast()) ->
       &code: Bundle.Code<Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),
         Compile.FormulaId(Source.ast(),Source.c0()),
         Context.DeclId,
         FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
         Compile.Symbols(Source.ast()),
         Compile.VocabVertices(Source.ast(),att),
         Compile.VocabEdges(Source.ast(),att)> ->
         Bundle.Valid(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),
           Compile.FormulaId(Source.ast(),Source.c0()),
           Context.DeclId,
           FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
           Compile.Symbols(Source.ast()),
           Compile.VocabVertices(Source.ast(),att),
           Compile.VocabEdges(Source.ast(),att),
           code)),
     Fixture.output_valid()),
   accept(
     (({Source.e1() == Source.e6() : Index.At(7n)} -> Empty) &
      {CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e1()) ==
       CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e6()) :
       FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>}),
     Fixture.repeated_support_maps()),
   accept(
     (({Source.v3() == Source.v4() : Index.At(5n)} -> Empty) &
      {CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),Source.v3()) ==
       CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),Source.v4()) :
       Occurrence.At(Source.ast())}),
     Fixture.repeated_support_vertices()),
   accept(
     ({CompileInput.boundary(Source.ast(),Source.q0()) ==
       CompileInput.boundary(Source.ast(),Source.q1()) : Context.Constraint} &
      (({Source.q0() == Source.q1() : CompileInput.ConstraintId<Source.ast()>} -> Empty) &
       ({Formula.symbol(Compile.Symbols(Source.ast()),
           Compile.VocabVertices(Source.ast(),Source.attachments()),
           Compile.VocabEdges(Source.ast(),Source.attachments()),
           Occurrence.At(Source.ast()),
           FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
           Compile.formula_at(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Inr{Source.q0()})) ==
         Formula.symbol(Compile.Symbols(Source.ast()),
           Compile.VocabVertices(Source.ast(),Source.attachments()),
           Compile.VocabEdges(Source.ast(),Source.attachments()),
           Occurrence.At(Source.ast()),
           FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
           Compile.formula_at(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Inr{Source.q1()})) :
         Compile.Symbols(Source.ast())} -> Empty))),
     Fixture.repeated_constraint_boundaries_distinct_symbols()),
   accept(
     BankCode.Member(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),
       FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
       Compile.FormulaId(Source.ast(),Source.c0()),
       Compile.Symbols(Source.ast()),
       Compile.VocabVertices(Source.ast(),Source.attachments()),
       Compile.VocabEdges(Source.ast(),Source.attachments()),
       Compile.formulas_code(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments()),
       Inr{Source.q0()},
       CompileBinding.binding_code(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0())),
     Fixture.compiled_constraint_present()),
   accept(
     BankCode.Member(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),
       FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
       Compile.FormulaId(Source.ast(),Source.c0()),
       Compile.Symbols(Source.ast()),
       Compile.VocabVertices(Source.ast(),Source.attachments()),
       Compile.VocabEdges(Source.ast(),Source.attachments()),
       Compile.formulas_code(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments()),
       Inl{Builtin.Inclusion{}},
       Embed.binding(Compile.Symbols(Source.ast()),
         Compile.VocabVertices(Source.ast(),Source.attachments()),
         Compile.VocabEdges(Source.ast(),Source.attachments()),
         Extension.include(CompileInput.ConstraintId<Source.ast()>),
         Occurrence.At(Source.ast()),
         FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
         Compile.vocabulary_code(Source.ast(),Source.attachments()),
         Builtin.Inclusion{},
         Arrow.inclusion(Builtin.Symbol,Arity.vertices,Arity.edges,Builtins.include,
           Occurrence.At(Source.ast()),
           FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
           Builtins.code(),
           Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),
             CompileFamily.family_code(Source.ast(),Source.c0()),
             CompileFamily.roles_code(Source.ast(),Source.c0())),
           FamOcc.Inclusion{Source.derived(),Source.derived_head_inclusion_slot()}))),
     Fixture.compiled_inclusion_present()),
   accept(
     ((@+e: Index.At(7n) ->
        (({Support.map_source(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e) == Source.v4() : Index.At(5n)} -> Empty) &
         ({Support.map_target(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e) == Source.v4() : Index.At(5n)} -> Empty))) &
      {CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),Source.v4()) == Source.basic() :
       Occurrence.At(Source.ast())}),
     Fixture.isolated_vertex_retained()),
   accept(
     {CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),
        Support.context(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()))) ==
      Source.derived() : Occurrence.At(Source.ast())},
     Fixture.binding_context_derived()),
   reject(
     {Inl{Builtin.Inclusion{}} == Inr{Source.q0()} : Compile.Symbols(Source.ast())},
     eq => Compile.inl_inr_absurd(Builtin.Symbol,CompileInput.ConstraintId<Source.ast()>,Empty,Builtin.Inclusion{},Source.q0(),eq)),
   reject(
     {Inr{Source.q0()} == Inr{Source.q1()} : Compile.Symbols(Source.ast())},
     Fixture.distinct_constraint_symbols_rejected),
   StructFixture.occ_index(Candidate.candidate_vertex(Source.v4()))]
