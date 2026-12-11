import Base
import ../inherited_realization/Core.bend as InhCore
import ../inherited_realization/Views.bend as Views
import ../structural_semantics/Core.bend as EffCore
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Labels.bend as CompileLabels
import ../compile_structure/DecideWF.bend as DecideWF
import ../constraint_support/Support.bend as Support
import ../constraint_support/Resolution.bend as SupportRes
import ../constraint_support/Boundary.bend as SupportBound
import ../constraint_typing/Scope.bend as Scope
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Constraint.bend as Constraint
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Forest.bend as Forest
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../validity/Rank.bend as ValRank
import ../validity/WellFormed.bend as WellFormed
import ../mcs_family/Reference.bend as FamilyRef
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# Concrete 4-declaration Selected AST fixture for #390
# (Clafer.Compile.ConstraintMeaning, SoSyM §6.2.2–5, B.4–B.5, Appendix D.4):
#
# Forest order:
#   [Forest.branch(Sing, [leaf(int), leaf(Item)]), leaf(Base)]
# Preorder occurrences (Occurrence.At(ast()) = Index.At(4n)):
#   0: d_sing (DeclId 0, "Sing", SyntheticRoot, parent None, super None, basic,
#              concrete, mult 0..*, group 0..*, 1 constraint boundary c0)
#   1: d_int  (DeclId 1, "int",  Primitive IntDomain, parent Some 0, super None,
#              basic, concrete, mult 0..*, group 0..*, 0 constraints)
#   2: d_item (DeclId 3, "Item", User, parent Some 0, super Some 2, basic,
#              concrete, mult 0..1, group 0..*, 0 constraints)
#   3: d_base (DeclId 2, "Base", User, parent None, super None, basic,
#              explicit abstract, mult 0..*, group 0..*, 0 constraints)
#
# Unique constraint q0 at (d_sing, 0):
#   Support s0:
#     4 classes: v_sing=0 (id 0, int=False, context),
#                v_int=1  (id 1, int=True, isolated primitive vertex),
#                v_base=2 (id 2, int=False),
#                v_item=3 (id 3, int=False)
#     3 maps:    e_head0=0 (owner 3, HeadKind,      v_sing -> v_item, "item"),
#                e_incl=1  (owner 3, InclusionKind, v_item -> v_base, "incl"),
#                e_head1=2 (owner 3, HeadKind,      v_sing -> v_item, "item_dup")
#   Locals: [] (closed constraint, Constraint.domains_nil(s0()))
#   Body:   some (this . e_head0)

def leaf(d: Syntax.Declaration) -> Forest.Tree:
  Forest.Tree{d,Forest.EmptyForest{}}

# ============================================================================
# 1. Support graph s0, constraint body0, constraint0, and boundary0
# ============================================================================

def v_sing() -> Index.At(4n):
  Index.ZeroIndex{}

def v_int() -> Index.At(4n):
  Index.NextIndex{Index.ZeroIndex{}}

def v_base() -> Index.At(4n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def v_item() -> Index.At(4n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def e_head0() -> Index.At(3n):
  Index.ZeroIndex{}

def e_incl() -> Index.At(3n):
  Index.NextIndex{Index.ZeroIndex{}}

def e_head1() -> Index.At(3n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def s0_classes() -> List<&2,Support.ClassNode>:
  [Support.ClassNode{Context.DeclId{0n},False{}},
   Support.ClassNode{Context.DeclId{1n},True{}},
   Support.ClassNode{Context.DeclId{2n},False{}},
   Support.ClassNode{Context.DeclId{3n},False{}}]

def s0_maps() -> List<&2,Support.MapRef<4n>>:
  [Support.MapRef{Context.DeclId{3n},Support.HeadKind{},v_sing(),v_item(),Name.Name{"item",{==}}},
   Support.MapRef{Context.DeclId{3n},Support.InclusionKind{},v_item(),v_base(),Name.Name{"incl",{==}}},
   Support.MapRef{Context.DeclId{3n},Support.HeadKind{},v_sing(),v_item(),Name.Name{"item_dup",{==}}}]

# [impl->req~clafer-constraint-preservation~1]
def s0() -> Support.Support:
  Support.Support{s0_classes(),s0_maps(),v_sing()}

# [impl->req~clafer-constraint-preservation~1]
def body0() -> Expr.Expr<s0(),[],Scope.BooleanTy{}>:
  Expr.some_expr(s0(),[],Scope.Objects{v_item()},
    Expr.image_expr(s0(),[],v_sing(),v_item(),
      Expr.this_expr(s0(),[]),
      Expr.map_expr(s0(),[],e_head0())))

# [impl->req~clafer-constraint-preservation~1]
def constraint0() -> Constraint.Constraint:
  Constraint.Constraint{s0(),[],body0()}

def boundary0() -> Context.Constraint:
  Context.Constraint{
    1n,
    Context.DeclId{0n},
    [Context.DeclId{0n},Context.DeclId{1n},Context.DeclId{2n},Context.DeclId{3n}],
    []
  }

# ============================================================================
# 2. 4-declaration Selected AST and preorder occurrences
# ============================================================================

def sing_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{0n},Name.Name{"Sing",{==}},Syntax.SyntheticRoot{},
    Syntax.BasicReference{},None{},False{},False{},
    Syntax.Multiplicity{None{},Defaults.unrestricted()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},
    [boundary0()]
  }

def int_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{1n},Name.Name{"int",{==}},Syntax.Primitive{Syntax.IntDomain{}},
    Syntax.BasicReference{},None{},False{},False{},
    Syntax.Multiplicity{Some{Defaults.unrestricted()},Defaults.unrestricted()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},
    []
  }

def base_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{2n},Name.Name{"Base",{==}},Syntax.User{},
    Syntax.BasicReference{},None{},True{},True{},
    Syntax.Multiplicity{Some{Defaults.unrestricted()},Defaults.unrestricted()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},
    []
  }

def item_decl() -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{3n},Name.Name{"Item",{==}},Syntax.User{},
    Syntax.BasicReference{},Some{Context.DeclId{2n}},False{},False{},
    Syntax.Multiplicity{Some{Defaults.optional()},Defaults.optional()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},
    []
  }

# [impl->req~clafer-constraint-preservation~1]
def ast() -> Traversal.AST:
  Traversal.AST{
    Context.DeclId{0n},
    [Forest.branch(sing_decl(),[leaf(int_decl()),leaf(item_decl())]),
     leaf(base_decl())]
  }

def d_sing() -> Index.At(4n):
  Index.ZeroIndex{}

def d_int() -> Index.At(4n):
  Index.NextIndex{Index.ZeroIndex{}}

def d_item() -> Index.At(4n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def d_base() -> Index.At(4n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

# [impl->req~clafer-constraint-preservation~1]
def q0() -> CompileInput.ConstraintId<ast()>:
  CompileInput.ConstraintId{d_sing(),Index.ZeroIndex{}}

def rank_table() -> List<&2,ValRank.Entry>:
  [ValRank.Entry{Context.DeclId{3n},1n}]

def hnodup() -> {Lookup.is_nodup_ids(Traversal.ast_entries(ast())) == True{} : Bool}:
  {==}

# ============================================================================
# 3. Support resolution, boundary validity, attachments, domains, and input
# ============================================================================

def s0_classes_resolved() ->
    Support.AllD(Support.ClassNode,n => SupportRes.KnownAt<ast(),Support.node_id(n)>,s0_classes()):
  Support.PairD{SupportRes.KnownAt{d_sing(),{==}},
  Support.PairD{SupportRes.KnownAt{d_int(),{==}},
  Support.PairD{SupportRes.KnownAt{d_base(),{==}},
  Support.PairD{SupportRes.KnownAt{d_item(),{==}},
  Unit{}}}}}

def s0_maps_resolved() ->
    Support.AllD(Support.MapRef<4n>,r => SupportRes.MapRefResolved<ast(),s0(),r>,Support.maps(s0())):
  Support.PairD{SupportRes.MapRefResolved{d_item(),{==},Support.PairD{{==},{==}}},
  Support.PairD{SupportRes.MapRefResolved{d_item(),{==},Support.PairD{{==},{==}}},
  Support.PairD{SupportRes.MapRefResolved{d_item(),{==},Support.PairD{{==},{==}}},
  Unit{}}}}

def s0_integers_resolved() ->
    Support.AllD(Support.ClassNode,n => SupportRes.NodeIntegerResolved(ast(),n),s0_classes()):
  Support.PairD{Unit{},
  Support.PairD{SupportRes.IntOrigin{d_int(),{==},{==}},
  Support.PairD{Unit{},
  Support.PairD{Unit{},
  Unit{}}}}}

# [proof->req~clafer-constraint-preservation~1]
def support_resolved() -> SupportRes.Resolved<ast(),s0()>:
  SupportRes.Resolved{s0_classes_resolved(),s0_maps_resolved(),s0_integers_resolved()}

def boundary0_occurrences() ->
    Support.AllD(Context.DeclId,id => SupportBound.VertexFor<s0(),id>,Context.constraint_scope(boundary0())):
  Support.PairD{SupportBound.VertexFor{v_sing(),{==}},
  Support.PairD{SupportBound.VertexFor{v_int(),{==}},
  Support.PairD{SupportBound.VertexFor{v_base(),{==}},
  Support.PairD{SupportBound.VertexFor{v_item(),{==}},
  Unit{}}}}}

def boundary_valid() -> SupportBound.Boundary<s0(),boundary0()>:
  SupportBound.Boundary{{==},boundary0_occurrences(),Unit{}}

def attachment0() -> CompileInput.Attachment<ast(),boundary0()>:
  CompileInput.Attachment{
    constraint0(),
    support_resolved(),
    boundary_valid(),
    {==},
    Constraint.domains_nil(s0()),
    Unit{}
  }

# [impl->req~clafer-constraint-preservation~1]
def attachments() -> CompileInput.Attachments(ast()):
  Finite.Cell{Finite.Cell{attachment0(),Unit{}},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},
  Finite.Cell{Unit{},Unit{}}}}}

# [proof->req~clafer-constraint-preservation~1]
def q0_unique(+q: CompileInput.ConstraintId<ast()>) ->
    {q == q0() : CompileInput.ConstraintId<ast()>}:
  match q:
    case CompileInput.ConstraintId{owner,index}:
      match owner:
        case Index.ZeroIndex{}:
          match index:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{emp}:
              Index.absurd(
                {CompileInput.ConstraintId{d_sing(),Index.NextIndex{emp}} == q0() :
                  CompileInput.ConstraintId<ast()>},
                emp)
        case Index.NextIndex{Index.ZeroIndex{}}:
          Index.absurd(
            {CompileInput.ConstraintId{d_int(),index} == q0() :
              CompileInput.ConstraintId<ast()>},
            index)
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
          Index.absurd(
            {CompileInput.ConstraintId{d_item(),index} == q0() :
              CompileInput.ConstraintId<ast()>},
            index)
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
          Index.absurd(
            {CompileInput.ConstraintId{d_base(),index} == q0() :
              CompileInput.ConstraintId<ast()>},
            index)
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
          Index.absurd(
            {CompileInput.ConstraintId{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}},index} == q0() :
              CompileInput.ConstraintId<ast()>},
            emp)

# [impl->req~clafer-constraint-preservation~1]
def domains(+q: CompileInput.ConstraintId<ast()>) ->
    Constraint.Domains<
      Constraint.constraint_support(CompileInput.constraint_at(ast(),attachments(),q)),
      Constraint.constraint_locals(CompileInput.constraint_at(ast(),attachments(),q))>:
  match q:
    case CompileInput.ConstraintId{owner,index}:
      match owner:
        case Index.ZeroIndex{}:
          match index:
            case Index.ZeroIndex{}: Constraint.domains_nil(s0())
            case Index.NextIndex{emp}:
              Index.absurd(
                Constraint.Domains<
                  Constraint.constraint_support(CompileInput.constraint_at(ast(),attachments(),
                    CompileInput.ConstraintId{d_sing(),Index.NextIndex{emp}})),
                  Constraint.constraint_locals(CompileInput.constraint_at(ast(),attachments(),
                    CompileInput.ConstraintId{d_sing(),Index.NextIndex{emp}}))>,
                emp)
        case Index.NextIndex{Index.ZeroIndex{}}:
          Index.absurd(
            Constraint.Domains<
              Constraint.constraint_support(CompileInput.constraint_at(ast(),attachments(),
                CompileInput.ConstraintId{d_int(),index})),
              Constraint.constraint_locals(CompileInput.constraint_at(ast(),attachments(),
                CompileInput.ConstraintId{d_int(),index}))>,
            index)
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
          Index.absurd(
            Constraint.Domains<
              Constraint.constraint_support(CompileInput.constraint_at(ast(),attachments(),
                CompileInput.ConstraintId{d_item(),index})),
              Constraint.constraint_locals(CompileInput.constraint_at(ast(),attachments(),
                CompileInput.ConstraintId{d_item(),index}))>,
            index)
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
          Index.absurd(
            Constraint.Domains<
              Constraint.constraint_support(CompileInput.constraint_at(ast(),attachments(),
                CompileInput.ConstraintId{d_base(),index})),
              Constraint.constraint_locals(CompileInput.constraint_at(ast(),attachments(),
                CompileInput.ConstraintId{d_base(),index}))>,
            index)
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
          Index.absurd(
            Constraint.Domains<
              Constraint.constraint_support(CompileInput.constraint_at(ast(),attachments(),
                CompileInput.ConstraintId{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}},index})),
              Constraint.constraint_locals(CompileInput.constraint_at(ast(),attachments(),
                CompileInput.ConstraintId{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}},index}))>,
            emp)

# [proof->req~clafer-constraint-preservation~1]
def ctx_resolved(+q: CompileInput.ConstraintId<ast()>) ->
    {Context.constraint_context(CompileInput.boundary(ast(),q)) ==
      Lookup.source_id(ast(),CompileInput.constraint_owner(ast(),q)) : Context.DeclId}:
  match q:
    case CompileInput.ConstraintId{owner,index}:
      match owner:
        case Index.ZeroIndex{}:
          match index:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{emp}:
              Index.absurd(
                {Context.constraint_context(CompileInput.boundary(ast(),
                   CompileInput.ConstraintId{d_sing(),Index.NextIndex{emp}})) ==
                 Lookup.source_id(ast(),d_sing()) : Context.DeclId},
                emp)
        case Index.NextIndex{Index.ZeroIndex{}}:
          Index.absurd(
            {Context.constraint_context(CompileInput.boundary(ast(),
               CompileInput.ConstraintId{d_int(),index})) ==
             Lookup.source_id(ast(),d_int()) : Context.DeclId},
            index)
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
          Index.absurd(
            {Context.constraint_context(CompileInput.boundary(ast(),
               CompileInput.ConstraintId{d_item(),index})) ==
             Lookup.source_id(ast(),d_item()) : Context.DeclId},
            index)
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
          Index.absurd(
            {Context.constraint_context(CompileInput.boundary(ast(),
               CompileInput.ConstraintId{d_base(),index})) ==
             Lookup.source_id(ast(),d_base()) : Context.DeclId},
            index)
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
          Index.absurd(
            {Context.constraint_context(CompileInput.boundary(ast(),
               CompileInput.ConstraintId{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}},index})) ==
             Lookup.source_id(ast(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}) : Context.DeclId},
            emp)

# [proof->req~clafer-constraint-preservation~1]
def ast_valid() -> WellFormed.WellFormed<ast()>:
  DecideWF.well_formed_of_check(ast(),rank_table(),{==})

# [impl->req~clafer-constraint-preservation~1]
def input() -> CompileInput.Input<ast()>:
  CompileInput.Input{
    ast_valid(),
    c => horig => CompileLabels.root_name_at(ast(),{==},c,horig),
    c => horig => res => CompileLabels.user_name_not_reserved(ast(),{==},c,horig,res),
    attachments()
  }

# ============================================================================
# 4. Effective core, inherited realization core, and Selected proof
# ============================================================================

def core() -> EffCore.Core<4n>:
  EffCore.erase_code(ast(),d_sing())

def core_wf() -> EffCore.WellFormed<4n,core()>:
  EffCore.erase_well_formed(ast(),d_sing(),input())

def inh_core() -> InhCore.Core<4n>:
  InhCore.of_ast(ast(),d_sing())

def explicit_flags() -> Finite.Vec(Bool,4n):
  Finite.Cell{False{},
  Finite.Cell{False{},
  Finite.Cell{False{},
  Finite.Cell{True{},Unit{}}}}}

def rank_vec() -> Finite.Vec(Nat,4n):
  Finite.Cell{0n,
  Finite.Cell{1n,
  Finite.Cell{1n,
  Finite.Cell{2n,Unit{}}}}}

def is_some_idx(-A: Data, m: Maybe<&2,A>) -> Bool:
  match m:
    case None{}: False{}
    case Some{x}: True{}

def none_some_absurd(-A: Data, -R: Type, -x: A, eq: {None{} == Some{x} : Maybe<&2,A>}) -> R:
  Index.absurd(R,Logic.false_true(Equal.cong(Maybe<&2,A>,Bool,is_some_idx(A),None{},Some{x},eq)))

def some_none_absurd(-A: Data, -R: Type, -x: A, eq: {Some{x} == None{} : Maybe<&2,A>}) -> R:
  Index.absurd(R,Logic.false_true(Equal.sym(Bool,True{},False{},
    Equal.cong(Maybe<&2,A>,Bool,is_some_idx(A),Some{x},None{},eq))))

def main_sel_exp_ok(+d: Index.At(4n),
    hd: {InhCore.explicit_abstract_at(4n,inh_core(),d) == True{} : Bool}) ->
    ({EffCore.row_abstract(4n,core(),d) == True{} : Bool} &
     {EffCore.row_parent(4n,core(),d) == None{} : Maybe<&2,Index.At(4n)>}):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd({EffCore.row_abstract(4n,core(),d_sing()) == True{} : Bool} &
        {EffCore.row_parent(4n,core(),d_sing()) == None{} : Maybe<&2,Index.At(4n)>},Logic.false_true(hd))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd({EffCore.row_abstract(4n,core(),d_int()) == True{} : Bool} &
        {EffCore.row_parent(4n,core(),d_int()) == None{} : Maybe<&2,Index.At(4n)>},Logic.false_true(hd))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Index.absurd({EffCore.row_abstract(4n,core(),d_item()) == True{} : Bool} &
        {EffCore.row_parent(4n,core(),d_item()) == None{} : Maybe<&2,Index.At(4n)>},Logic.false_true(hd))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      ({==},{==})
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd({EffCore.row_abstract(4n,core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}) == True{} : Bool} &
        {EffCore.row_parent(4n,core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}) == None{} : Maybe<&2,Index.At(4n)>},emp)

def main_sel_par_none_exp(+d: Index.At(4n),
    hp: {EffCore.row_parent(4n,core(),d) == None{} : Maybe<&2,Index.At(4n)>},
    ha: {EffCore.row_abstract(4n,core(),d) == True{} : Bool}) ->
    {InhCore.explicit_abstract_at(4n,inh_core(),d) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(ha))
    case Index.NextIndex{Index.ZeroIndex{}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(ha))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(ha))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd({InhCore.explicit_abstract_at(4n,inh_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}) == True{} : Bool},emp)

def main_sel_sup_ok(+d: Index.At(4n), +c: Index.At(4n),
    hs: {EffCore.row_super(4n,core(),d) == Some{c} : Maybe<&2,Index.At(4n)>}) ->
    ({InhCore.explicit_abstract_at(4n,inh_core(),c) == True{} : Bool} &
     {EffCore.row_ref(4n,core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(4n)>}):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(4n),
        {InhCore.explicit_abstract_at(4n,inh_core(),c) == True{} : Bool} &
        {EffCore.row_ref(4n,core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(4n)>},c,hs)
    case Index.NextIndex{Index.ZeroIndex{}}:
      none_some_absurd(Index.At(4n),
        {InhCore.explicit_abstract_at(4n,inh_core(),c) == True{} : Bool} &
        {EffCore.row_ref(4n,core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(4n)>},c,hs)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      %Views.some_idx_inj(4n,d_base(),c,hs) :
        ({InhCore.explicit_abstract_at(4n,inh_core(),_) == True{} : Bool} &
         {EffCore.row_ref(4n,core(),_) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(4n)>})
      ({==},{==})
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      none_some_absurd(Index.At(4n),
        {InhCore.explicit_abstract_at(4n,inh_core(),c) == True{} : Bool} &
        {EffCore.row_ref(4n,core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(4n)>},c,hs)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(
        {InhCore.explicit_abstract_at(4n,inh_core(),c) == True{} : Bool} &
        {EffCore.row_ref(4n,core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(4n)>},emp)

def main_sel_tgt_ok(+d: Index.At(4n), +t: Index.At(4n),
    ht: {EffCore.row_target(4n,core(),d) == Some{t} : Maybe<&2,Index.At(4n)>}) ->
    {FamilyRef.present(Index.At(4n),EffCore.row_parent(4n,core(),d)) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(4n),{FamilyRef.present(Index.At(4n),EffCore.row_parent(4n,core(),d_sing())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.ZeroIndex{}}:
      none_some_absurd(Index.At(4n),{FamilyRef.present(Index.At(4n),EffCore.row_parent(4n,core(),d_int())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(4n),{FamilyRef.present(Index.At(4n),EffCore.row_parent(4n,core(),d_item())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      none_some_absurd(Index.At(4n),{FamilyRef.present(Index.At(4n),EffCore.row_parent(4n,core(),d_base())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd({FamilyRef.present(Index.At(4n),EffCore.row_parent(4n,core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}})) == True{} : Bool},emp)

def main_sel_subrank(+d: Index.At(4n), +c: Index.At(4n),
    hd: {InhCore.explicit_abstract_at(4n,inh_core(),d) == True{} : Bool},
    hs: {EffCore.row_super(4n,core(),c) == Some{d} : Maybe<&2,Index.At(4n)>}) ->
    Order.LE(1n+Finite.get(Nat,4n,rank_vec(),c),Finite.get(Nat,4n,rank_vec(),d)):
  match c:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(4n),Order.LE(1n+Finite.get(Nat,4n,rank_vec(),d_sing()),Finite.get(Nat,4n,rank_vec(),d)),d,hs)
    case Index.NextIndex{Index.ZeroIndex{}}:
      none_some_absurd(Index.At(4n),Order.LE(1n+Finite.get(Nat,4n,rank_vec(),d_int()),Finite.get(Nat,4n,rank_vec(),d)),d,hs)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      %Views.some_idx_inj(4n,d_base(),d,hs) :
        Order.LE(1n+Finite.get(Nat,4n,rank_vec(),d_item()),Finite.get(Nat,4n,rank_vec(),_))
      Unit{}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      none_some_absurd(Index.At(4n),Order.LE(1n+Finite.get(Nat,4n,rank_vec(),d_base()),Finite.get(Nat,4n,rank_vec(),d)),d,hs)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(Order.LE(1n+Finite.get(Nat,4n,rank_vec(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}),Finite.get(Nat,4n,rank_vec(),d)),emp)

def main_sel_parentrank(+d: Index.At(4n), +p: Index.At(4n),
    hd: {InhCore.explicit_abstract_at(4n,inh_core(),d) == False{} : Bool},
    hp: {EffCore.row_parent(4n,core(),d) == Some{p} : Maybe<&2,Index.At(4n)>}) ->
    Order.LE(1n+Finite.get(Nat,4n,rank_vec(),p),Finite.get(Nat,4n,rank_vec(),d)):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(4n),Order.LE(1n+Finite.get(Nat,4n,rank_vec(),p),Finite.get(Nat,4n,rank_vec(),d_sing())),p,hp)
    case Index.NextIndex{Index.ZeroIndex{}}:
      %Views.some_idx_inj(4n,d_sing(),p,hp) :
        Order.LE(1n+Finite.get(Nat,4n,rank_vec(),_),Finite.get(Nat,4n,rank_vec(),d_int()))
      Unit{}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      %Views.some_idx_inj(4n,d_sing(),p,hp) :
        Order.LE(1n+Finite.get(Nat,4n,rank_vec(),_),Finite.get(Nat,4n,rank_vec(),d_item()))
      Unit{}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      none_some_absurd(Index.At(4n),Order.LE(1n+Finite.get(Nat,4n,rank_vec(),p),Finite.get(Nat,4n,rank_vec(),d_base())),p,hp)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}:
      Index.absurd(Order.LE(1n+Finite.get(Nat,4n,rank_vec(),p),Finite.get(Nat,4n,rank_vec(),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}})),emp)

# [proof->req~clafer-constraint-preservation~1]
def main_selected() -> InhCore.Selected(4n,inh_core()):
  (main_sel_exp_ok,
   (main_sel_par_none_exp,
    (main_sel_sup_ok,
     (main_sel_tgt_ok,
      (rank_vec(),(main_sel_subrank,main_sel_parentrank))))))
