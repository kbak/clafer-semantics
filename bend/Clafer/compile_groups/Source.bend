import Base
import ./Support.bend as Support
import ./Groups.bend as Groups
import ../structural_semantics/Core.bend as Core
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/Labels.bend as CompileLabels
import ../compile_structure/DecideWF.bend as DecideWF
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Forest.bend as Forest
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../validity/Rank.bend as ValRank
import ../validity/WellFormed.bend as WellFormed
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# 7-declaration group witness AST family (mirroring Clafer.Compile.GroupExamples):
# d0 (id 0): Sing   (synthetic root, basic, 1..1)
# d1 (id 1): B      (child of Sing, super A (id 5), concrete, group g with effective g.getD xor)
# d2 (id 2): child  (child of B, bag -> Target (id 4), concrete, optional 0..1)
# d3 (id 3): child  (child of B, bag -> Target (id 4), concrete, optional 0..1)
# d4 (id 4): Target (child of Sing, basic, concrete, 1..1)
# d5 (id 5): A      (top-level parentless abstract, authored xor group)
# d6 (id 6): child  (child of A, bag -> Target (id 4), abstract, optional 0..1)
#
# Plus 1-declaration zero-arrow group AST family (mirroring Clafer.Compile.EmptyGroupExamples):
# e0 (id 0): Sing   (synthetic root, basic, 1..1, group Some{gc})

def range_0_0() -> Builtin.Range:
  Builtin.Range{0n,Builtin.Finite{0n}}

def range_2_3() -> Builtin.Range:
  Builtin.Range{2n,Builtin.Finite{3n}}

def leaf(d: Syntax.Declaration) -> Forest.Tree:
  Forest.Tree{d,Forest.EmptyForest{}}

def get_or_xor(g: Maybe<&2,Syntax.GroupCard>) -> Syntax.GroupCard:
  match g:
    case None{}: Syntax.Xor{}
    case Some{gc}: gc

def root_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{0n},Name.Name{"Sing",{==}},Syntax.SyntheticRoot{},
    Syntax.BasicReference{},None{},False{},False{},
    Syntax.Multiplicity{None{},Defaults.one()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def parent_decl(+g: Maybe<&2,Syntax.GroupCard>) -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{1n},Name.Name{"B",{==}},Syntax.User{},
    Syntax.BasicReference{},Some{Context.DeclId{5n}},False{},False{},
    Syntax.Multiplicity{None{},Defaults.one()},
    Syntax.GroupMultiplicity{g,get_or_xor(g)},[]
  }

def child_decl(+id: Nat, +is_abs: Bool) -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{id},Name.Name{"child",{==}},Syntax.User{},
    Syntax.BagReference{Context.DeclId{4n}},None{},is_abs,is_abs,
    Syntax.Multiplicity{Some{Defaults.optional()},Defaults.optional()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def target_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{4n},Name.Name{"Target",{==}},Syntax.User{},
    Syntax.BasicReference{},None{},False{},False{},
    Syntax.Multiplicity{None{},Defaults.one()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def super_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{5n},Name.Name{"A",{==}},Syntax.User{},
    Syntax.BasicReference{},None{},True{},True{},
    Syntax.Multiplicity{None{},Defaults.one()},
    Syntax.GroupMultiplicity{Some{Syntax.Xor{}},Syntax.Xor{}},[]
  }

# [impl->req~clafer-compile-groups~1]
def ast(+g: Maybe<&2,Syntax.GroupCard>) -> Traversal.AST:
  Traversal.AST{
    Context.DeclId{0n},
    [Forest.branch(root_decl(),
       [Forest.branch(parent_decl(g),
          [leaf(child_decl(2n,False{})),
           leaf(child_decl(3n,False{}))]),
        leaf(target_decl())]),
     Forest.branch(super_decl(),
       [leaf(child_decl(6n,True{}))])]
  }

def ast_xor() -> Traversal.AST:
  ast(None{})

def ast_opt() -> Traversal.AST:
  ast(Some{Syntax.Opt{}})

def ast_or() -> Traversal.AST:
  ast(Some{Syntax.Or{}})

def ast_mux() -> Traversal.AST:
  ast(Some{Syntax.Mux{}})

def ast_bounds_2_3() -> Traversal.AST:
  ast(Some{Syntax.Numeric{range_2_3()}})

def rank_table() -> List<&2,ValRank.Entry>:
  [ValRank.Entry{Context.DeclId{1n},1n}]

def d0() -> Index.At(7n):
  Index.ZeroIndex{}

def d1() -> Index.At(7n):
  Index.NextIndex{Index.ZeroIndex{}}

def d2() -> Index.At(7n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def d3() -> Index.At(7n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def d4() -> Index.At(7n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}

def d5() -> Index.At(7n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}

def d6() -> Index.At(7n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}

def attachments_for(+g: Maybe<&2,Syntax.GroupCard>) -> CompileInput.Attachments(ast(g)):
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},Unit{}}}}}}}}

def hnodup_for(+g: Maybe<&2,Syntax.GroupCard>) ->
    {Lookup.is_nodup_ids(Traversal.ast_entries(ast(g))) == True{} : Bool}:
  {==}

def input_xor() -> CompileInput.Input<ast_xor()>:
  CompileInput.Input{
    DecideWF.well_formed_of_check(ast_xor(),rank_table(),{==}),
    c => horig => CompileLabels.root_name_at(ast_xor(),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(ast_xor(),{==},c,horig,res),
    attachments_for(None{})
  }

def input_opt() -> CompileInput.Input<ast_opt()>:
  CompileInput.Input{
    DecideWF.well_formed_of_check(ast_opt(),rank_table(),{==}),
    c => horig => CompileLabels.root_name_at(ast_opt(),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(ast_opt(),{==},c,horig,res),
    attachments_for(Some{Syntax.Opt{}})
  }

def input_or() -> CompileInput.Input<ast_or()>:
  CompileInput.Input{
    DecideWF.well_formed_of_check(ast_or(),rank_table(),{==}),
    c => horig => CompileLabels.root_name_at(ast_or(),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(ast_or(),{==},c,horig,res),
    attachments_for(Some{Syntax.Or{}})
  }

def input_mux() -> CompileInput.Input<ast_mux()>:
  CompileInput.Input{
    DecideWF.well_formed_of_check(ast_mux(),rank_table(),{==}),
    c => horig => CompileLabels.root_name_at(ast_mux(),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(ast_mux(),{==},c,horig,res),
    attachments_for(Some{Syntax.Mux{}})
  }

def input_bounds_2_3() -> CompileInput.Input<ast_bounds_2_3()>:
  CompileInput.Input{
    DecideWF.well_formed_of_check(ast_bounds_2_3(),rank_table(),{==}),
    c => horig => CompileLabels.root_name_at(ast_bounds_2_3(),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(ast_bounds_2_3(),{==},c,horig,res),
    attachments_for(Some{Syntax.Numeric{range_2_3()}})
  }

def core_for(+g: Maybe<&2,Syntax.GroupCard>) -> Core.Core<7n>:
  Core.erase_code(ast(g),d0())

def parent_gid(+g: Maybe<&2,Syntax.GroupCard>) -> Groups.GroupId(ast(g),d0()):
  Support.GroupId{d1(),{==}}

def core_parent_gid(+g: Maybe<&2,Syntax.GroupCard>) -> Support.Id<Index.At(7n),Core.core_family(7n,core_for(g))>:
  Support.GroupId{d1(),{==}}

# Zero-arrow 1-declaration AST family (Clafer.Compile.EmptyGroupExamples).
def empty_root_decl(+gc: Syntax.GroupCard) -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{0n},Name.Name{"Sing",{==}},Syntax.SyntheticRoot{},
    Syntax.BasicReference{},None{},False{},False{},
    Syntax.Multiplicity{None{},Defaults.one()},
    Syntax.GroupMultiplicity{Some{gc},gc},[]
  }

def empty_ast(+gc: Syntax.GroupCard) -> Traversal.AST:
  Traversal.AST{
    Context.DeclId{0n},
    [leaf(empty_root_decl(gc))]
  }

def e0() -> Index.At(1n):
  Index.ZeroIndex{}

def empty_attachments(+gc: Syntax.GroupCard) -> CompileInput.Attachments(empty_ast(gc)):
  Finite.Cell{Unit{},Unit{}}

def empty_hnodup(+gc: Syntax.GroupCard) ->
    {Lookup.is_nodup_ids(Traversal.ast_entries(empty_ast(gc))) == True{} : Bool}:
  {==}

def empty_input_xor() -> CompileInput.Input<empty_ast(Syntax.Xor{})>:
  CompileInput.Input{
    DecideWF.well_formed_of_check(empty_ast(Syntax.Xor{}),[],{==}),
    c => horig => CompileLabels.root_name_at(empty_ast(Syntax.Xor{}),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(empty_ast(Syntax.Xor{}),{==},c,horig,res),
    empty_attachments(Syntax.Xor{})
  }

def empty_input_opt() -> CompileInput.Input<empty_ast(Syntax.Opt{})>:
  CompileInput.Input{
    DecideWF.well_formed_of_check(empty_ast(Syntax.Opt{}),[],{==}),
    c => horig => CompileLabels.root_name_at(empty_ast(Syntax.Opt{}),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(empty_ast(Syntax.Opt{}),{==},c,horig,res),
    empty_attachments(Syntax.Opt{})
  }

def empty_input_mux() -> CompileInput.Input<empty_ast(Syntax.Mux{})>:
  CompileInput.Input{
    DecideWF.well_formed_of_check(empty_ast(Syntax.Mux{}),[],{==}),
    c => horig => CompileLabels.root_name_at(empty_ast(Syntax.Mux{}),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(empty_ast(Syntax.Mux{}),{==},c,horig,res),
    empty_attachments(Syntax.Mux{})
  }

def empty_input_zero() -> CompileInput.Input<empty_ast(Syntax.Numeric{range_0_0()})>:
  CompileInput.Input{
    DecideWF.well_formed_of_check(empty_ast(Syntax.Numeric{range_0_0()}),[],{==}),
    c => horig => CompileLabels.root_name_at(empty_ast(Syntax.Numeric{range_0_0()}),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(empty_ast(Syntax.Numeric{range_0_0()}),{==},c,horig,res),
    empty_attachments(Syntax.Numeric{range_0_0()})
  }

def empty_core(+gc: Syntax.GroupCard) -> Core.Core<1n>:
  Core.erase_code(empty_ast(gc),e0())

def empty_gid(+gc: Syntax.GroupCard) -> Groups.GroupId(empty_ast(gc),e0()):
  Support.GroupId{e0(),{==}}
