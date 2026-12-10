import Base
import ./Lookup.bend as Lookup
import ./Input.bend as CompileInput
import ./Family.bend as CompileFamily
import ./Labels.bend as CompileLabels
import ./DecideWF.bend as DecideWF
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Forest.bend as Forest
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../validity/Rank.bend as ValRank
import ../validity/SourceFixture.bend as ValiditySource
import ../validity/WellFormed.bend as WellFormed
import ../shape/Slots.bend as Slots
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as FamOcc
import ../constraint_support/Support.bend as Support
import ../constraint_support/Resolution.bend as SupportRes
import ../constraint_support/Boundary.bend as SupportBound
import ../constraint_support/Source.bend as SupportSource
import ../constraint_support/Fixture.bend as SupportFixture
import ../constraint_typing/Scope.bend as Scope
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Constraint.bend as ConstraintTyping
import ../constraint_typing/Source.bend as TypingSource
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/signature/Index.bend as Index

# Exact 10-declaration structural Compile witness from Clafer.Compile.Examples:
# root, primitive int, repeated "same" declarations across containment, childless
# xor group metadata, mutual set/bag reference cycle, two attached constraint
# occurrences sharing one boundary ID, and top-level abstract declarations.
def nested_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{9n},
    Name.Name{"same",{==}},
    Syntax.User{},
    Syntax.BasicReference{},
    None{},
    False{},
    False{},
    Syntax.Multiplicity{None{},Defaults.one()},
    Syntax.GroupMultiplicity{Some{Syntax.Xor{}},Syntax.Xor{}},
    []
  }

def with_constraints_decl() -> Syntax.Declaration:
  ValiditySource.with_constraints(ValiditySource.derived(),
    [SupportSource.boundary(),SupportSource.boundary()])

# [impl->req~clafer-compile-structure~1]
def ast() -> Traversal.AST:
  Traversal.AST{
    Context.DeclId{0n},
    [Forest.branch(ValiditySource.root(),
       [ValiditySource.leaf(ValiditySource.primitive()),
        Forest.branch(ValiditySource.basic(2n),[ValiditySource.leaf(nested_decl())]),
        ValiditySource.leaf(ValiditySource.set()),
        ValiditySource.leaf(ValiditySource.bag()),
        ValiditySource.leaf(with_constraints_decl())]),
     Forest.branch(ValiditySource.abstract(),
       [ValiditySource.leaf(ValiditySource.abstract_child())]),
     ValiditySource.leaf(ValiditySource.abstract_reference())]
  }

def rank_table() -> List<&2,ValRank.Entry>:
  [ValRank.Entry{Context.DeclId{7n},1n}]

# Preorder indices in ast() (10 entries):
# 0: root(0), 1: int(1), 2: basic(2), 3: nested(9), 4: set(3),
# 5: bag(4), 6: withConstraints(7), 7: abstract(5), 8: abstractChild(8), 9: abstractRef(6)
def c0() -> Occurrence.At(ast()):
  Index.ZeroIndex{}

def c1() -> Occurrence.At(ast()):
  Index.NextIndex{Index.ZeroIndex{}}

def c2() -> Occurrence.At(ast()):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def c3() -> Occurrence.At(ast()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def c4() -> Occurrence.At(ast()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}

def c5() -> Occurrence.At(ast()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}

def c6() -> Occurrence.At(ast()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}

def c7() -> Occurrence.At(ast()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}

def c8() -> Occurrence.At(ast()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}

def c9() -> Occurrence.At(ast()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}

def basic() -> Occurrence.At(ast()):
  c2()

def nested() -> Occurrence.At(ast()):
  c3()

def derived() -> Occurrence.At(ast()):
  c6()

def abstract_ref() -> Occurrence.At(ast()):
  c9()

def q0() -> CompileInput.ConstraintId<ast()>:
  CompileInput.ConstraintId{derived(),Index.ZeroIndex{}}

def q1() -> CompileInput.ConstraintId<ast()>:
  CompileInput.ConstraintId{derived(),Index.NextIndex{Index.ZeroIndex{}}}

def ast_valid() -> WellFormed.WellFormed<ast()>:
  DecideWF.well_formed_of_check(ast(),rank_table(),{==})

def classes_resolved() ->
    Support.AllD(Support.ClassNode,n => SupportRes.KnownAt<ast(),Support.node_id(n)>,SupportSource.support_classes()):
  Support.PairD{SupportRes.KnownAt{c0(),{==}},
  Support.PairD{SupportRes.KnownAt{c6(),{==}},
  Support.PairD{SupportRes.KnownAt{c9(),{==}},
  Support.PairD{SupportRes.KnownAt{c2(),{==}},
  Support.PairD{SupportRes.KnownAt{c2(),{==}},
  Unit{}}}}}}

def maps_resolved() ->
    Support.AllD(Support.MapRef<5n>,r => SupportRes.MapRefResolved<ast(),SupportSource.support(),r>,Support.maps(SupportSource.support())):
  Support.PairD{SupportRes.MapRefResolved{c6(),{==},Support.PairD{{==},{==}}},
  Support.PairD{SupportRes.MapRefResolved{c6(),{==},Support.PairD{{==},{==}}},
  Support.PairD{SupportRes.MapRefResolved{c9(),{==},Support.PairD{{==},{==}}},
  Support.PairD{SupportRes.MapRefResolved{c6(),{==},Support.PairD{{==},{==}}},
  Support.PairD{SupportRes.MapRefResolved{c6(),{==},Support.PairD{{==},{==}}},
  Support.PairD{SupportRes.MapRefResolved{c6(),{==},Support.PairD{{==},{==}}},
  Support.PairD{SupportRes.MapRefResolved{c6(),{==},Support.PairD{{==},{==}}},
  Unit{}}}}}}}}

def integers_resolved() ->
    Support.AllD(Support.ClassNode,n => SupportRes.NodeIntegerResolved(ast(),n),SupportSource.support_classes()):
  Support.PairD{Unit{},
  Support.PairD{Unit{},
  Support.PairD{Unit{},
  Support.PairD{Unit{},
  Support.PairD{Unit{},
  Unit{}}}}}}

def support_resolved() -> SupportRes.Resolved<ast(),SupportSource.support()>:
  SupportRes.Resolved{classes_resolved(),maps_resolved(),integers_resolved()}

def attachment() -> CompileInput.Attachment<ast(),SupportSource.boundary()>:
  CompileInput.Attachment{
    TypingSource.constraint(),
    support_resolved(),
    SupportFixture.boundary_valid(),
    {==},
    ConstraintTyping.domains_nil(SupportSource.support()),
    Unit{}
  }

def attachments() -> CompileInput.Attachments(ast()):
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Finite.Cell{attachment(),Finite.Cell{attachment(),Unit{}}},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},Unit{}}}}}}}}}}}

# [impl->req~clafer-compile-contract~1]
def input() -> CompileInput.Input<ast()>:
  CompileInput.Input{
    ast_valid(),
    c => horig => CompileLabels.root_name_at(ast(),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(ast(),{==},c,horig,res),
    attachments()
  }

def family() -> Family.Code<Occurrence.At(ast())>:
  CompileFamily.family_code(ast(),c0())

def derived_dref() -> FamOcc.MapId<Occurrence.At(ast()),family()>:
  FamOcc.Ordinary{derived(),Family.MapBox{Slots.DereferenceMap{Unit{}}}}

def abstract_dref() -> FamOcc.MapId<Occurrence.At(ast()),family()>:
  FamOcc.Ordinary{abstract_ref(),Family.MapBox{Slots.DereferenceMap{Unit{}}}}

def derived_target_map() -> FamOcc.MapId<Occurrence.At(ast()),family()>:
  FamOcc.Ordinary{derived(),Family.MapBox{Slots.TargetMap{Unit{},Unit{}}}}

def nested_child() -> CompileFamily.DirectChild<ast(),c0(),basic()>:
  CompileFamily.DirectChild{nested(),{==}}

def derived_child() -> CompileFamily.DirectChild<ast(),c0(),c0()>:
  CompileFamily.DirectChild{derived(),{==}}

# Negative witnesses: reserved user name, non-"Sing" synthetic root, and zero-map support.
def reserved_user_decl() -> Syntax.Declaration:
  ValiditySource.decl(2n,Name.Name{"int",{==}},Syntax.User{},Syntax.BasicReference{},None{},False{},False{},[])

def reserved_user_ast() -> Traversal.AST:
  ValiditySource.under_root([ValiditySource.leaf(reserved_user_decl())])

def bad_root_decl() -> Syntax.Declaration:
  ValiditySource.decl(0n,Name.Name{"Root",{==}},Syntax.SyntheticRoot{},Syntax.BasicReference{},None{},False{},False{},[])

def bad_root_name_ast() -> Traversal.AST:
  Traversal.AST{Context.DeclId{0n},[ValiditySource.leaf(bad_root_decl())]}

def zero_support() -> Support.Support:
  Support.Support{SupportSource.support_classes(),[],SupportSource.v1()}

def zero_constraint() -> ConstraintTyping.Constraint:
  ConstraintTyping.Constraint{zero_support(),[],Expr.BooleanExpr{True{},{==}}}
