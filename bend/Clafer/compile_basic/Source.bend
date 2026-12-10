import Base
import ./Binding.bend as CompileBinding
import ./Compile.bend as Compile
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/Source.bend as StructSource
import ../syntax/Context.bend as Context
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../mcs_family/Shared.bend as Shared
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_formulas/Bundle.bend as Bundle
import ../constraint_support/Support.bend as Support
import ../constraint_support/Source.bend as SupportSource
import ../../DPGraph/signature/Index.bend as Index

# Complete 10-declaration structural Compile witness from Clafer.Compile.Examples,
# including two constraint attachments q0 and q1 sharing one boundary ID,
# repeated support vertices v3/v4, repeated dereference edges e1/e6, and
# isolated support vertex v4 -> basic (c2).

def ast() -> Traversal.AST:
  StructSource.ast()

def c0() -> Occurrence.At(ast()):
  StructSource.c0()

def basic() -> Occurrence.At(ast()):
  StructSource.basic()

def derived() -> Occurrence.At(ast()):
  StructSource.derived()

def abstract_ref() -> Occurrence.At(ast()):
  StructSource.abstract_ref()

def q0() -> CompileInput.ConstraintId<ast()>:
  StructSource.q0()

def q1() -> CompileInput.ConstraintId<ast()>:
  StructSource.q1()

def attachments() -> CompileInput.Attachments(ast()):
  StructSource.attachments()

def input() -> CompileInput.Input<ast()>:
  StructSource.input()

def hnodup() -> {Lookup.is_nodup_ids(Traversal.ast_entries(ast())) == True{} : Bool}:
  {==}

def v0() -> Index.At(5n):
  SupportSource.v0()

def v1() -> Index.At(5n):
  SupportSource.v1()

def v2() -> Index.At(5n):
  SupportSource.v2()

def v3() -> Index.At(5n):
  SupportSource.v3()

def v4() -> Index.At(5n):
  SupportSource.v4()

def e0() -> Index.At(7n):
  SupportSource.e0()

def e1() -> Index.At(7n):
  SupportSource.e1()

def e2() -> Index.At(7n):
  SupportSource.e2()

def e3() -> Index.At(7n):
  SupportSource.e3()

def e4() -> Index.At(7n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}

def e5() -> Index.At(7n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}

def e6() -> Index.At(7n):
  SupportSource.e6()

def derived_head_inclusion_slot() ->
    FamOcc.At(Occurrence.At(ast()),CompileFamily.family_code(ast(),c0()),derived()):
  FamOcc.SelectedBox{Shared.Head{}}

# [impl->req~clafer-compile-structure~1]
def compiled_code() ->
    Bundle.Code<Occurrence.At(ast()),Occurrence.At(ast()),
      Compile.FormulaId(ast(),c0()),
      Context.DeclId,
      FamOcc.MapId<Occurrence.At(ast()),CompileFamily.family_code(ast(),c0())>,
      Compile.Symbols(ast()),
      Compile.VocabVertices(ast(),attachments()),
      Compile.VocabEdges(ast(),attachments())>:
  Compile.compile_code(ast(),c0(),hnodup(),attachments())
