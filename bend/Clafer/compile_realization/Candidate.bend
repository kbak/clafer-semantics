import Base
import ../inherited_realization/Source.bend as InhSource
import ../inherited_realization/Candidate.bend as InhCand
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Lookup.bend as Lookup
import ../syntax/Traversal.bend as Traversal
import ../validity/Rank.bend as ValRank
import ../validity/WellFormed.bend as WellFormed
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/signature/Index.bend as Index

# Concrete fixtures and candidate configurations for #381
# (compiled inherited realization declarations, gluing, and whole-model correspondence):
#
# Re-exports the 5-declaration selected AST (`Sing`, `disp : Opt`, `Opt`, `sz` with
# `xor` group and `authoredAbstract=False`/`isAbstract=True`, `sm` optional) over
# `Index.At(4n)` and the 2-declaration explicit abstract leaf AST (`Sing`, `Leaf`)
# over `Index.At(2n)` from `../inherited_realization/{Source,Candidate}.bend`, with
# its own single-site mutation target (`include_child` / `selected_config`).
#
# Flipping `include_child()` from `True{}` to `False{}` preserves `#65` concrete-owner
# `complete_bank` satisfaction and explicit abstract cover/disjointness at `d_opt`,
# while `field_formula` at `d_sz` and full glued `IsModel` reject `selected_config()`.

# ============================================================================
# 1. Main 5-declaration Selected AST & Input (from InhSource)
# ============================================================================

def ast() -> Traversal.AST:
  InhSource.ast()

def d_sing() -> Index.At(5n):
  InhSource.d_sing()

def d_disp() -> Index.At(5n):
  InhSource.d_disp()

def d_opt() -> Index.At(5n):
  InhSource.d_opt()

def d_sz() -> Index.At(5n):
  InhSource.d_sz()

def d_sm() -> Index.At(5n):
  InhSource.d_sm()

def rank_table() -> List<&2,ValRank.Entry>:
  InhSource.rank_table()

def hnodup() -> {Lookup.is_nodup_ids(Traversal.ast_entries(ast())) == True{} : Bool}:
  InhSource.hnodup()

def attachments() -> CompileInput.Attachments(ast()):
  InhSource.attachments()

def ast_valid() -> WellFormed.WellFormed<ast()>:
  InhSource.ast_valid()

def input() -> CompileInput.Input<ast()>:
  InhSource.input()

def core() -> EffCore.Core<5n>:
  InhSource.core()

def core_wf() -> EffCore.WellFormed<5n,core()>:
  InhSource.core_wf()

def explicit_flags() -> Finite.Vec(Bool,5n):
  InhSource.explicit_flags()

def rank_vec() -> Finite.Vec(Nat,5n):
  InhSource.rank_vec()

# ============================================================================
# 2. Main 5-declaration Candidate & Single-Site Mutation Target (from InhCand)
# ============================================================================

def o0() -> Index.At(4n):
  InhCand.o0()

def o1() -> Index.At(4n):
  InhCand.o1()

def o2() -> Index.At(4n):
  InhCand.o2()

def o3() -> Index.At(4n):
  InhCand.o3()

# [impl->req~clafer-compile-realization~1]
def config(+include_sm: Bool) -> Structural.Configuration<5n,Index.At(4n)>:
  InhCand.config(include_sm)

def include_child() -> Bool:
  True{}

def selected_config() -> Structural.Configuration<5n,Index.At(4n)>:
  InhCand.config(include_child())

# ============================================================================
# 3. Explicit Abstract Leaf 2-declaration AST & Candidate (arity-0 cover witness)
# ============================================================================

def leaf_ast() -> Traversal.AST:
  InhSource.leaf_ast()

def l_sing() -> Index.At(2n):
  InhSource.l_sing()

def l_leaf() -> Index.At(2n):
  InhSource.l_leaf()

def leaf_hnodup() -> {Lookup.is_nodup_ids(Traversal.ast_entries(leaf_ast())) == True{} : Bool}:
  InhSource.leaf_hnodup()

def leaf_attachments() -> CompileInput.Attachments(leaf_ast()):
  InhSource.leaf_attachments()

def leaf_ast_valid() -> WellFormed.WellFormed<leaf_ast()>:
  InhSource.leaf_ast_valid()

def leaf_input() -> CompileInput.Input<leaf_ast()>:
  InhSource.leaf_input()

def leaf_core() -> EffCore.Core<2n>:
  InhSource.leaf_core()

def leaf_core_wf() -> EffCore.WellFormed<2n,leaf_core()>:
  InhSource.leaf_core_wf()

def leaf_core_supported() -> EffCore.Supported<2n,leaf_core()>:
  InhSource.leaf_core_supported()

def leaf_explicit_flags() -> Finite.Vec(Bool,2n):
  InhSource.leaf_explicit_flags()

def leaf_rank_vec() -> Finite.Vec(Nat,2n):
  InhSource.leaf_rank_vec()

def g0() -> Index.At(2n):
  InhCand.g0()

def g1() -> Index.At(2n):
  InhCand.g1()

def leaf_nonempty_config() -> Structural.Configuration<2n,Index.At(2n)>:
  InhCand.leaf_nonempty_config()
