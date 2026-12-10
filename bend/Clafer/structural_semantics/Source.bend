import Base
import ./Core.bend as Core
import ./Bridge.bend as Bridge
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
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

# 6-declaration constraint-free guarded S-fragment fixture for #375:
# c0 (0): Sing      (synthetic root, 1..1)
# c1 (1): Book      (child of Sing, super Item (c4), concrete, 1..2, group 1..2)
# c2 (2): Chapter   (child of Book, set reference -> Book (c1), concrete, 1..2)
# c3 (3): Extra     (child of Book, basic, concrete, 0..2)
# c4 (4): Item      (top-level parentless abstract, 0..*)
# c5 (5): Dead      (top-level parentless unused abstract, 0..0)

def range_1_2() -> Builtin.Range:
  Builtin.Range{1n,Builtin.Finite{2n}}

def range_0_2() -> Builtin.Range:
  Builtin.Range{0n,Builtin.Finite{2n}}

def range_0_0() -> Builtin.Range:
  Builtin.Range{0n,Builtin.Finite{0n}}

def range_1_1() -> Builtin.Range:
  Builtin.Range{1n,Builtin.Finite{1n}}

def range_2_2() -> Builtin.Range:
  Builtin.Range{2n,Builtin.Finite{2n}}

def leaf(d: Syntax.Declaration) -> Forest.Tree:
  Forest.Tree{d,Forest.EmptyForest{}}

def sing_decl(+explicit_prov: Bool) -> Syntax.Declaration:
  match explicit_prov:
    case False{}:
      Syntax.Declaration{
        Context.DeclId{0n},Name.Name{"Sing",{==}},Syntax.SyntheticRoot{},
        Syntax.BasicReference{},None{},False{},False{},
        Syntax.Multiplicity{None{},Defaults.one()},
        Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
      }
    case True{}:
      Syntax.Declaration{
        Context.DeclId{0n},Name.Name{"Sing",{==}},Syntax.SyntheticRoot{},
        Syntax.BasicReference{},None{},True{},False{},
        Syntax.Multiplicity{Some{Defaults.one()},Defaults.one()},
        Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
      }

def book_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{1n},Name.Name{"Book",{==}},Syntax.User{},
    Syntax.BasicReference{},Some{Context.DeclId{4n}},False{},False{},
    Syntax.Multiplicity{Some{range_1_2()},range_1_2()},
    Syntax.GroupMultiplicity{Some{Syntax.Numeric{range_1_2()}},Syntax.Numeric{range_1_2()}},[]
  }

def chapter_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{2n},Name.Name{"Chapter",{==}},Syntax.User{},
    Syntax.SetReference{Context.DeclId{1n}},None{},False{},False{},
    Syntax.Multiplicity{Some{range_1_2()},range_1_2()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def extra_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{3n},Name.Name{"Extra",{==}},Syntax.User{},
    Syntax.BasicReference{},None{},False{},False{},
    Syntax.Multiplicity{Some{range_0_2()},range_0_2()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def item_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{4n},Name.Name{"Item",{==}},Syntax.User{},
    Syntax.BasicReference{},None{},True{},True{},
    Syntax.Multiplicity{Some{Defaults.unrestricted()},Defaults.unrestricted()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def dead_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{5n},Name.Name{"Dead",{==}},Syntax.User{},
    Syntax.BasicReference{},None{},True{},True{},
    Syntax.Multiplicity{Some{range_0_0()},range_0_0()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},[]
  }

def ast_with(+explicit_prov: Bool) -> Traversal.AST:
  Traversal.AST{
    Context.DeclId{0n},
    [Forest.branch(sing_decl(explicit_prov),
       [Forest.branch(book_decl(),
          [leaf(chapter_decl()),
           leaf(extra_decl())])]),
     leaf(item_decl()),
     leaf(dead_decl())]
  }

# [impl->req~clafer-effective-core~1]
def ast() -> Traversal.AST:
  ast_with(False{})

def ast_alt() -> Traversal.AST:
  ast_with(True{})

def rank_table() -> List<&2,ValRank.Entry>:
  [ValRank.Entry{Context.DeclId{1n},1n}]

def c0() -> Index.At(6n):
  Index.ZeroIndex{}

def c1() -> Index.At(6n):
  Index.NextIndex{Index.ZeroIndex{}}

def c2() -> Index.At(6n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def c3() -> Index.At(6n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def c4() -> Index.At(6n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}

def c5() -> Index.At(6n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}

def hnodup() -> {Lookup.is_nodup_ids(Traversal.ast_entries(ast())) == True{} : Bool}:
  {==}

def hnodup_alt() -> {Lookup.is_nodup_ids(Traversal.ast_entries(ast_alt())) == True{} : Bool}:
  {==}

def constraint_free() -> Bridge.ConstraintFree(ast()):
  {==}

def constraint_free_alt() -> Bridge.ConstraintFree(ast_alt()):
  {==}

def attachments() -> CompileInput.Attachments(ast()):
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},Unit{}}}}}}}

def attachments_alt() -> CompileInput.Attachments(ast_alt()):
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},Unit{}}}}}}}

def ast_valid() -> WellFormed.WellFormed<ast()>:
  DecideWF.well_formed_of_check(ast(),rank_table(),{==})

def ast_alt_valid() -> WellFormed.WellFormed<ast_alt()>:
  DecideWF.well_formed_of_check(ast_alt(),rank_table(),{==})

def input() -> CompileInput.Input<ast()>:
  CompileInput.Input{
    ast_valid(),
    c => horig => CompileLabels.root_name_at(ast(),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(ast(),{==},c,horig,res),
    attachments()
  }

def input_alt() -> CompileInput.Input<ast_alt()>:
  CompileInput.Input{
    ast_alt_valid(),
    c => horig => CompileLabels.root_name_at(ast_alt(),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(ast_alt(),{==},c,horig,res),
    attachments_alt()
  }

# [impl->req~clafer-effective-core~1]
def core() -> Core.Core<6n>:
  Core.erase_code(ast(),c0())

def core_alt() -> Core.Core<6n>:
  Core.erase_code(ast_alt(),c0())

def same_erasure() ->
    {Bridge.ErasedCore{Core.entry_count(ast()),Core.erase_code(ast(),c0())} ==
     Bridge.ErasedCore{Core.entry_count(ast_alt()),Core.erase_code(ast_alt(),c0())} : Bridge.ErasedCore}:
  {==}

def core_wf() -> Core.WellFormed<6n,core()>:
  Core.erase_well_formed(ast(),c0(),input())

def core_supported() -> Core.Supported<6n,core()>:
  Core.Supported{{==}}

def core_alt_supported() -> Core.Supported<6n,core_alt()>:
  Core.Supported{{==}}

def core_parents() -> Finite.Vec(Maybe<&2,Index.At(6n)>,6n):
  Finite.Cell{None{},
  Finite.Cell{Some{c0()},
  Finite.Cell{Some{c1()},
  Finite.Cell{Some{c1()},
  Finite.Cell{None{},
  Finite.Cell{None{},Unit{}}}}}}}

def core_abstracts() -> Finite.Vec(Bool,6n):
  Finite.Cell{False{},
  Finite.Cell{False{},
  Finite.Cell{False{},
  Finite.Cell{False{},
  Finite.Cell{True{},
  Finite.Cell{True{},Unit{}}}}}}}

def authored_abstract_ok() -> Finite.Vec(Maybe<&2,Builtin.Range>,6n):
  Finite.Cell{None{},
  Finite.Cell{None{},
  Finite.Cell{None{},
  Finite.Cell{None{},
  Finite.Cell{Some{range_1_1()},
  Finite.Cell{Some{range_0_0()},Unit{}}}}}}}

def authored_abstract_bad() -> Finite.Vec(Maybe<&2,Builtin.Range>,6n):
  Finite.Cell{None{},
  Finite.Cell{None{},
  Finite.Cell{None{},
  Finite.Cell{None{},
  Finite.Cell{Some{range_2_2()},
  Finite.Cell{Some{range_0_0()},Unit{}}}}}}}
