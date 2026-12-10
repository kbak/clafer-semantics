import Base
import ../structural_semantics/Core.bend as EffCore
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Labels.bend as CompileLabels
import ../compile_structure/DecideWF.bend as DecideWF
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Forest.bend as Forest
import ../syntax/Traversal.bend as Traversal
import ../validity/Rank.bend as ValRank
import ../validity/WellFormed.bend as WellFormed
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/signature/Index.bend as Index

# Concrete fixtures for #379 (selected inherited realization):
#
# 1. Main 5-declaration Selected AST (`ast`) modeling Appendix 6's
#    options/size/small + display : options pattern.
#    Tree order: [Tree(d0:Sing, [Tree(d4:disp, [])]),
#                 Tree(d1:Opt,  [Tree(d2:sz, [Tree(d3:sm, [])])])]
#    Preorder occurrences (Index.At(5n)):
#      0: d_sing (DeclId 0, Sing, synthetic root, basic, concrete, 1..1, group 0..*)
#      1: d_disp (DeclId 4, disp, parent Sing, super Opt, basic, concrete, 1..1, group 0..*)
#      2: d_opt  (DeclId 1, Opt,  parentless explicit abstract, basic, authored 0..*, group 0..*)
#      3: d_sz   (DeclId 2, sz,   parent Opt, basic, authoredAbstract=False, isAbstract=True, 1..1, group xor)
#      4: d_sm   (DeclId 3, sm,   parent sz,  basic, authoredAbstract=False, isAbstract=True, 0..1, group 0..*)
#    Realization rank: Sing=0, disp=1, Opt=2, sz=3, sm=4.
#
# 2. Guarded 3-declaration AST (`guarded_ast`) satisfying Supported + Selected:
#    Preorder: [0: g_sing (DeclId 0), 1: g_sub (DeclId 2, super 1), 2: g_abs (DeclId 1, explicit abstract)].
#
# 3. Explicit abstract leaf 2-declaration AST (`leaf_ast`):
#    Preorder: [0: l_sing (DeclId 0), 1: l_leaf (DeclId 1, explicit abstract leaf with no subtypes)].

def leaf(d: Syntax.Declaration) -> Forest.Tree:
  Forest.Tree{d,Forest.EmptyForest{}}

# ============================================================================
# 1. Main 5-declaration Selected AST (Appendix 6 options/size/small + display)
# ============================================================================

def sing_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{0n},Name.Name{"Sing",{==}},Syntax.SyntheticRoot{},
    Syntax.BasicReference{},None{},False{},False{},
    Syntax.Multiplicity{None{},Defaults.one()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def opt_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{1n},Name.Name{"Opt",{==}},Syntax.User{},
    Syntax.BasicReference{},None{},True{},True{},
    Syntax.Multiplicity{Some{Defaults.unrestricted()},Defaults.unrestricted()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def sz_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{2n},Name.Name{"sz",{==}},Syntax.User{},
    Syntax.BasicReference{},None{},False{},True{},
    Syntax.Multiplicity{None{},Defaults.one()},
    Syntax.GroupMultiplicity{Some{Syntax.Xor{}},Syntax.Xor{}},[]
  }

def sm_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{3n},Name.Name{"sm",{==}},Syntax.User{},
    Syntax.BasicReference{},None{},False{},True{},
    Syntax.Multiplicity{Some{Defaults.optional()},Defaults.optional()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def disp_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{4n},Name.Name{"disp",{==}},Syntax.User{},
    Syntax.BasicReference{},Some{Context.DeclId{1n}},False{},False{},
    Syntax.Multiplicity{None{},Defaults.one()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

# [impl->req~clafer-inherited-realization~1]
def ast() -> Traversal.AST:
  Traversal.AST{
    Context.DeclId{0n},
    [Forest.branch(sing_decl(),
       [leaf(disp_decl())]),
     Forest.branch(opt_decl(),
       [Forest.branch(sz_decl(),
          [leaf(sm_decl())])])]
  }

def d_sing() -> Index.At(5n):
  Index.ZeroIndex{}

def d_disp() -> Index.At(5n):
  Index.NextIndex{Index.ZeroIndex{}}

def d_opt() -> Index.At(5n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def d_sz() -> Index.At(5n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def d_sm() -> Index.At(5n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}

def rank_table() -> List<&2,ValRank.Entry>:
  [ValRank.Entry{Context.DeclId{4n},1n}]

def hnodup() -> {Lookup.is_nodup_ids(Traversal.ast_entries(ast())) == True{} : Bool}:
  {==}

def attachments() -> CompileInput.Attachments(ast()):
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},Unit{}}}}}}

def ast_valid() -> WellFormed.WellFormed<ast()>:
  DecideWF.well_formed_of_check(ast(),rank_table(),{==})

def input() -> CompileInput.Input<ast()>:
  CompileInput.Input{
    ast_valid(),
    c => horig => CompileLabels.root_name_at(ast(),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(ast(),{==},c,horig,res),
    attachments()
  }

def core() -> EffCore.Core<5n>:
  EffCore.erase_code(ast(),d_sing())

def core_wf() -> EffCore.WellFormed<5n,core()>:
  EffCore.erase_well_formed(ast(),d_sing(),input())

def explicit_flags() -> Finite.Vec(Bool,5n):
  Finite.Cell{False{},
  Finite.Cell{False{},
  Finite.Cell{True{},
  Finite.Cell{False{},
  Finite.Cell{False{},Unit{}}}}}}

def rank_vec() -> Finite.Vec(Nat,5n):
  Finite.Cell{0n,
  Finite.Cell{1n,
  Finite.Cell{2n,
  Finite.Cell{3n,
  Finite.Cell{4n,Unit{}}}}}}

# ============================================================================
# 2. Guarded 3-declaration AST (Supported + Selected compatibility witness)
# ============================================================================

def g_sing_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{0n},Name.Name{"Sing",{==}},Syntax.SyntheticRoot{},
    Syntax.BasicReference{},None{},False{},False{},
    Syntax.Multiplicity{None{},Defaults.one()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def g_abs_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{1n},Name.Name{"Abs",{==}},Syntax.User{},
    Syntax.BasicReference{},None{},True{},True{},
    Syntax.Multiplicity{Some{Defaults.unrestricted()},Defaults.unrestricted()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def g_sub_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{2n},Name.Name{"Sub",{==}},Syntax.User{},
    Syntax.BasicReference{},Some{Context.DeclId{1n}},False{},False{},
    Syntax.Multiplicity{None{},Defaults.one()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def guarded_ast() -> Traversal.AST:
  Traversal.AST{
    Context.DeclId{0n},
    [Forest.branch(g_sing_decl(),
       [leaf(g_sub_decl())]),
     leaf(g_abs_decl())]
  }

def g_sing() -> Index.At(3n):
  Index.ZeroIndex{}

def g_sub() -> Index.At(3n):
  Index.NextIndex{Index.ZeroIndex{}}

def g_abs() -> Index.At(3n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def guarded_rank_table() -> List<&2,ValRank.Entry>:
  [ValRank.Entry{Context.DeclId{2n},1n}]

def guarded_hnodup() -> {Lookup.is_nodup_ids(Traversal.ast_entries(guarded_ast())) == True{} : Bool}:
  {==}

def guarded_attachments() -> CompileInput.Attachments(guarded_ast()):
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},Unit{}}}}

def guarded_ast_valid() -> WellFormed.WellFormed<guarded_ast()>:
  DecideWF.well_formed_of_check(guarded_ast(),guarded_rank_table(),{==})

def guarded_input() -> CompileInput.Input<guarded_ast()>:
  CompileInput.Input{
    guarded_ast_valid(),
    c => horig => CompileLabels.root_name_at(guarded_ast(),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(guarded_ast(),{==},c,horig,res),
    guarded_attachments()
  }

def guarded_core() -> EffCore.Core<3n>:
  EffCore.erase_code(guarded_ast(),g_sing())

def guarded_core_wf() -> EffCore.WellFormed<3n,guarded_core()>:
  EffCore.erase_well_formed(guarded_ast(),g_sing(),guarded_input())

def guarded_core_supported() -> EffCore.Supported<3n,guarded_core()>:
  EffCore.Supported{{==}}

def guarded_explicit_flags() -> Finite.Vec(Bool,3n):
  Finite.Cell{False{},
  Finite.Cell{False{},
  Finite.Cell{True{},Unit{}}}}

def guarded_rank_vec() -> Finite.Vec(Nat,3n):
  Finite.Cell{0n,
  Finite.Cell{1n,
  Finite.Cell{2n,Unit{}}}}

# ============================================================================
# 3. Explicit Abstract Leaf 2-declaration AST (explicit_leaf_empty witness)
# ============================================================================

def l_sing_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{0n},Name.Name{"Sing",{==}},Syntax.SyntheticRoot{},
    Syntax.BasicReference{},None{},False{},False{},
    Syntax.Multiplicity{None{},Defaults.one()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def l_leaf_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{1n},Name.Name{"Leaf",{==}},Syntax.User{},
    Syntax.BasicReference{},None{},True{},True{},
    Syntax.Multiplicity{Some{Defaults.unrestricted()},Defaults.unrestricted()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def leaf_ast() -> Traversal.AST:
  Traversal.AST{
    Context.DeclId{0n},
    [leaf(l_sing_decl()),
     leaf(l_leaf_decl())]
  }

def l_sing() -> Index.At(2n):
  Index.ZeroIndex{}

def l_leaf() -> Index.At(2n):
  Index.NextIndex{Index.ZeroIndex{}}

def leaf_hnodup() -> {Lookup.is_nodup_ids(Traversal.ast_entries(leaf_ast())) == True{} : Bool}:
  {==}

def leaf_attachments() -> CompileInput.Attachments(leaf_ast()):
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},Unit{}}}

def leaf_ast_valid() -> WellFormed.WellFormed<leaf_ast()>:
  DecideWF.well_formed_of_check(leaf_ast(),[],{==})

def leaf_input() -> CompileInput.Input<leaf_ast()>:
  CompileInput.Input{
    leaf_ast_valid(),
    c => horig => CompileLabels.root_name_at(leaf_ast(),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(leaf_ast(),{==},c,horig,res),
    leaf_attachments()
  }

def leaf_core() -> EffCore.Core<2n>:
  EffCore.erase_code(leaf_ast(),l_sing())

def leaf_core_wf() -> EffCore.WellFormed<2n,leaf_core()>:
  EffCore.erase_well_formed(leaf_ast(),l_sing(),leaf_input())

def leaf_core_supported() -> EffCore.Supported<2n,leaf_core()>:
  EffCore.Supported{{==}}

def leaf_explicit_flags() -> Finite.Vec(Bool,2n):
  Finite.Cell{False{},
  Finite.Cell{True{},Unit{}}}

def leaf_rank_vec() -> Finite.Vec(Nat,2n):
  Finite.Cell{0n,
  Finite.Cell{1n,Unit{}}}
