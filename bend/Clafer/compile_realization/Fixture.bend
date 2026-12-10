import Base
import ./Fan.bend as Fan
import ./Bank.bend as Bank
import ./Semantics.bend as Semantics
import ./Candidate.bend as Candidate
import ../inherited_realization/Core.bend as InhCore
import ../inherited_realization/Fixture.bend as InhFixture
import ../compile_groups/Support.bend as GroupSupport
import ../compile_groups/Groups.bend as Groups
import ../compile_groups/Semantics.bend as GroupSemantics
import ../structural_semantics/Core.bend as EffCore
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Bridge.bend as Bridge
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_basic/Compile.bend as Compile
import ../validity/Occurrence.bend as Occurrence
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_formulas/Code.bend as BankCode
import ../../FormalCD/vocabulary/Embed.bend as Embed
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/disciplines/FormulaSatisfaction.bend as FormulaSatisfaction
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# Kernel-checked positive & negative witnesses for #381
# (req~clafer-compile-realization~1), mirroring
# Clafer.BendCompileRealizationExamples across:
# 1. Main 5-decl Selected AST (`Sing`, `disp : Opt`, `Opt`, `sz` with `xor`, `sm`)
#    with parametric candidate `Candidate.config(include_sm)` over `Index.At(4n)`.
# 2. Explicit abstract leaf 2-decl AST (`Sing`, `Leaf`) with
#    `Candidate.leaf_nonempty_config()` over `Index.At(2n)` (arity-0 cover rejection).

# ============================================================================
# Section 1: Authored Interpretations, Realization IDs & BatchChildTyped
# ============================================================================

def no_constraints_main(q: CompileInput.ConstraintId<Candidate.ast()>) -> Empty:
  match q:
    case CompileInput.ConstraintId{c,k}:
      match c:
        case Index.ZeroIndex{}: k
        case Index.NextIndex{Index.ZeroIndex{}}: k
        case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: k
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}: k
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}: k
        case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}: emp

def empty_authored(
    q: CompileInput.ConstraintId<Candidate.ast()>,
    b: Graph.Code<Compile.extra_vertices(Candidate.ast(),Candidate.attachments(),q),
      Compile.extra_edges(Candidate.ast(),Candidate.attachments(),q),
      Vertex.Code<Index.At(4n)>,Arrow.Code<Index.At(4n)>>) -> Type:
  Empty

def empty_authored_ext() ->
    Diagram.Extensional(CompileInput.ConstraintId<Candidate.ast()>,
      Compile.extra_vertices(Candidate.ast(),Candidate.attachments()),
      Compile.extra_edges(Candidate.ast(),Candidate.attachments()),
      Vertex.Code<Index.At(4n)>,Arrow.Code<Index.At(4n)>,empty_authored):
  q => d1 => d2 => same => ev => ev

def config_authored_holds(+b: Bool) ->
    Semantics.AuthoredHolds(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),
      Candidate.attachments(),Index.At(4n),empty_authored,Candidate.config(b)):
  q =>
    Index.absurd(
      FormulaSatisfaction.At(
        Groups.GroupSymbols(Candidate.ast(),Candidate.d_sing()),
        Groups.GroupVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
        Groups.GroupVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
        Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
        Vertex.Code<Index.At(4n)>,Arrow.Code<Index.At(4n)>,
        Groups.group_meaning(Candidate.ast(),Candidate.d_sing(),Candidate.attachments(),Index.At(4n),empty_authored),
        Bridge.interpret_ast_code(Candidate.ast(),Candidate.d_sing(),Index.At(4n),Candidate.config(b)),
        Groups.promote(Candidate.ast(),Candidate.d_sing(),Candidate.attachments(),
          Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
          Compile.formula_at(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments(),Inr{q}))),
      no_constraints_main(q))

def opt_explicit_id() -> Bank.ExplicitId<Candidate.ast(),Candidate.d_sing()>:
  Bank.ExplicitId{Candidate.d_opt(),{==}}

def sz_field_id() -> Bank.FieldId<Candidate.ast(),Candidate.d_sing()>:
  Bank.FieldId{Candidate.d_sz(),{==},{==}}

def leaf_explicit_id() -> Bank.ExplicitId<Candidate.leaf_ast(),Candidate.l_sing()>:
  Bank.ExplicitId{Candidate.l_leaf(),{==}}

def main_bct_one(+b: Bool, +d: Index.At(5n), +x: Index.At(4n),
    +w: GroupSupport.ChildObjectsFiber<5n,Index.At(4n),
      CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),Candidate.config(b),d,x>) ->
    Pair.LinkPair<
      Structural.InHead(5n,Index.At(4n),Candidate.config(b),
        GroupSemantics.child_witness_anc(5n,Index.At(4n),
          CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),Candidate.config(b),d,x,w),x),
      Structural.InHead(5n,Index.At(4n),Candidate.config(b),
        GroupSemantics.child_witness_decl(5n,Index.At(4n),
          CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),Candidate.config(b),d,x,w),
        GroupSupport.child_objects_obj(5n,Index.At(4n),
          CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),Candidate.config(b),d,x,w))>:
  match w:
    case GroupSupport.ChildObjectWitness{a,ha,c,pe,y0,hcont}:
      +a: Index.At(5n) = a
      +c: Index.At(5n) = c
      +y0: Index.At(4n) = y0
      GroupSemantics.child_fiber_heads_of_typed_res(5n,Index.At(4n),Candidate.core(),Candidate.config(b),a,c,
        GroupSemantics.ast_parent_to_core(Candidate.ast(),Candidate.d_sing(),c,a,pe),x,y0,
        InhFixture.main_contains_typed_at(b,c,x,y0,hcont))

def main_bct_vec(+b: Bool, +d: Index.At(5n), +x: Index.At(4n), +len: Nat,
    +ws: Finite.Vec(GroupSupport.ChildObjectsFiber<5n,Index.At(4n),
      CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),Candidate.config(b),d,x>,len)) ->
    GroupSemantics.ChildTypedVec(5n,Index.At(4n),
      CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),Candidate.config(b),d,x,len,ws):
  match len:
    case 0n: Unit{}
    case 1n+q:
      match ws:
        case Finite.Cell{w,wt}:
          Finite.Cell{main_bct_one(b,d,x,w),main_bct_vec(b,d,x,q,wt)}

def main_bct(+b: Bool, +d: Index.At(5n)) ->
    GroupSemantics.BatchChildTyped(5n,Index.At(4n),
      CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),Candidate.config(b),d):
  x => len => ws => main_bct_vec(b,d,x,len,ws)

# ============================================================================
# Section 2: Forgetfulness & Bank/Glued Declaration Emission (Witnesses 1–3)
# ============================================================================

def ForgetWitness() -> Type:
  {Bank.forget(Candidate.ast(),Candidate.d_sing(),
     Bank.compile_realized(Candidate.ast(),Candidate.d_sing(),Candidate.input())) ==
   Groups.compile_augmented(Candidate.ast(),Candidate.d_sing(),Candidate.input()) :
   Groups.Augmented<Candidate.ast(),Candidate.d_sing()>}

# [proof->req~clafer-compile-realization~1]
def forget_recovers_augmented() -> ForgetWitness():
  Bank.forget_recovers_augmented(Candidate.ast(),Candidate.d_sing(),Candidate.input())

def opt_cover_sym() -> Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()):
  Inl{Builtin.Cover{Fan.ast_member_count(Candidate.ast(),Candidate.d_sing(),Candidate.d_opt())}}

def opt_cover_glued_binding() ->
    Graph.Code<
      Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments())(opt_cover_sym()),
      Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments())(opt_cover_sym()),
      Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing())>:
  Graph.compose(
    Arity.Fan<Index.At(Fan.ast_member_count(Candidate.ast(),Candidate.d_sing(),Candidate.d_opt()))>,
    Index.At(Fan.ast_member_count(Candidate.ast(),Candidate.d_sing(),Candidate.d_opt())),
    Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
    Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
    Embed.binding(
      Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()),
      Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
      Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
      Extension.include(Bank.RealizedExtraSymbol(Candidate.ast(),Candidate.d_sing())),
      Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
      Bank.realized_vocabulary_code(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
      Builtin.Cover{Fan.ast_member_count(Candidate.ast(),Candidate.d_sing(),Candidate.d_opt())},
      Fan.ast_fan_binding(Candidate.ast(),Candidate.d_sing(),Candidate.d_opt())),
    Groups.group_label(Candidate.ast(),Candidate.d_sing()))

def opt_disjoint_sym() -> Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()):
  Inl{Builtin.Disjoint{Fan.ast_member_count(Candidate.ast(),Candidate.d_sing(),Candidate.d_opt())}}

def opt_disjoint_glued_binding() ->
    Graph.Code<
      Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments())(opt_disjoint_sym()),
      Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments())(opt_disjoint_sym()),
      Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing())>:
  Graph.compose(
    Arity.Fan<Index.At(Fan.ast_member_count(Candidate.ast(),Candidate.d_sing(),Candidate.d_opt()))>,
    Index.At(Fan.ast_member_count(Candidate.ast(),Candidate.d_sing(),Candidate.d_opt())),
    Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
    Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
    Embed.binding(
      Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()),
      Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
      Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
      Extension.include(Bank.RealizedExtraSymbol(Candidate.ast(),Candidate.d_sing())),
      Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
      Bank.realized_vocabulary_code(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
      Builtin.Disjoint{Fan.ast_member_count(Candidate.ast(),Candidate.d_sing(),Candidate.d_opt())},
      Fan.ast_fan_binding(Candidate.ast(),Candidate.d_sing(),Candidate.d_opt())),
    Groups.group_label(Candidate.ast(),Candidate.d_sing()))

def OptAbstractWitness() -> Type:
  Bank.CoverDeclared(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments(),opt_explicit_id()) &
  (Bank.DisjointDeclared(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments(),opt_explicit_id()) &
   (BankCode.Member(Occurrence.At(Candidate.ast()),Occurrence.At(Candidate.ast()),
      Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
      Bank.RealizedFormulaId<Candidate.ast(),Candidate.d_sing()>,
      Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()),
      Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
      Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
      Bank.glued_bank_code(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments()),
      opt_cover_sym(),opt_cover_glued_binding()) &
    BankCode.Member(Occurrence.At(Candidate.ast()),Occurrence.At(Candidate.ast()),
      Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
      Bank.RealizedFormulaId<Candidate.ast(),Candidate.d_sing()>,
      Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()),
      Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
      Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
      Bank.glued_bank_code(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments()),
      opt_disjoint_sym(),opt_disjoint_glued_binding())))

# [proof->req~clafer-compile-realization~1]
def opt_abstract_declared_and_glued() -> OptAbstractWitness():
  (Bank.cover_declared(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments(),opt_explicit_id()),
   (Bank.disjoint_declared(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments(),opt_explicit_id()),
    (Bank.glued_declarations_of(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments(),
       opt_cover_sym(),opt_cover_glued_binding(),
       (Bank.FromAbstract{opt_explicit_id(),False{}},
        Formula.refl(Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()),
          Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
          Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
          Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
          Formula.Formula{opt_cover_sym(),opt_cover_glued_binding()}))),
     Bank.glued_declarations_of(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments(),
       opt_disjoint_sym(),opt_disjoint_glued_binding(),
       (Bank.FromAbstract{opt_explicit_id(),True{}},
        Formula.refl(Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()),
          Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
          Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
          Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
          Formula.Formula{opt_disjoint_sym(),opt_disjoint_glued_binding()}))))))

def sz_field_sym() -> Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()):
  Inr{Inr{sz_field_id()}}

def sz_field_glued_binding() ->
    Graph.Code<
      Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments())(sz_field_sym()),
      Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments())(sz_field_sym()),
      Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing())>:
  Graph.compose(
    Bank.field_vertices(Candidate.ast(),Candidate.d_sing(),sz_field_id()),
    Bank.field_edges(Candidate.ast(),Candidate.d_sing(),sz_field_id()),
    Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
    Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
    GroupSupport.binding_code(Occurrence.At(Candidate.ast()),
      CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),Candidate.d_sz()),
    Groups.group_label(Candidate.ast(),Candidate.d_sing()))

def SzFieldWitness() -> Type:
  ({Family.abstract(Occurrence.At(Candidate.ast()),
      CompileFamily.row_at(Candidate.ast(),Candidate.d_sz())) == True{} : Bool} &
   {InhCore.explicit_abstract_at(5n,InhFixture.main_core(),Candidate.d_sz()) == False{} : Bool}) &
  (Bank.FieldDeclared(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments(),sz_field_id()) &
   BankCode.Member(Occurrence.At(Candidate.ast()),Occurrence.At(Candidate.ast()),
     Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
     Bank.RealizedFormulaId<Candidate.ast(),Candidate.d_sing()>,
     Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()),
     Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
     Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
     Bank.glued_bank_code(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments()),
     sz_field_sym(),sz_field_glued_binding()))

# [proof->req~clafer-compile-realization~1]
def sz_field_declared_and_glued() -> SzFieldWitness():
  (({==},{==}),
   (Bank.field_declared(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments(),sz_field_id()),
    Bank.glued_declarations_of(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),Candidate.attachments(),
      sz_field_sym(),sz_field_glued_binding(),
      (Bank.FromField{sz_field_id()},
       Formula.refl(Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()),
         Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
         Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
         Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
         Formula.Formula{sz_field_sym(),sz_field_glued_binding()})))))

# ============================================================================
# Section 3: Cover, Disjoint, Field & Whole-Model Correspondence (Witnesses 4–6)
# ============================================================================

def ConfigCoverDOpt(+b: Bool) -> Type:
  FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
    Index.At(5n),FamOcc.MapId<Index.At(5n),EffCore.core_family(5n,Candidate.core())>,
    Vertex.Code<Index.At(4n)>,Arrow.Code<Index.At(4n)>,
    Concrete.Meaning(Index.At(4n)),
    Interpret.interpret_code(5n,Index.At(4n),Candidate.core(),Candidate.config(b)),
    Fan.core_cover_formula(5n,Candidate.core(),Candidate.d_opt()))

def ConfigDisjointDOpt(+b: Bool) -> Type:
  FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
    Index.At(5n),FamOcc.MapId<Index.At(5n),EffCore.core_family(5n,Candidate.core())>,
    Vertex.Code<Index.At(4n)>,Arrow.Code<Index.At(4n)>,
    Concrete.Meaning(Index.At(4n)),
    Interpret.interpret_code(5n,Index.At(4n),Candidate.core(),Candidate.config(b)),
    Fan.core_disjoint_formula(5n,Candidate.core(),Candidate.d_opt()))

def config_cover_dopt(+b: Bool) -> ConfigCoverDOpt(b):
  InhFixture.with_pair_type(
    Structural.AbstractCoverAt(5n,Index.At(4n),Candidate.core(),Candidate.config(b),Candidate.d_opt()),
    Structural.AbstractDisjointAt(5n,Index.At(4n),Candidate.core(),Candidate.config(b),Candidate.d_opt()),
    ConfigCoverDOpt(b),
    InhFixture.main_abstracts_at(b,Candidate.d_opt(),{==}),
    cov => disj =>
      Fan.cover_of(5n,Index.At(4n),Candidate.core(),Candidate.config(b),Candidate.d_opt(),
        InhFixture.main_admitted_copies(4n,b),cov))

def config_disjoint_dopt(+b: Bool) -> ConfigDisjointDOpt(b):
  InhFixture.with_pair_type(
    Structural.AbstractCoverAt(5n,Index.At(4n),Candidate.core(),Candidate.config(b),Candidate.d_opt()),
    Structural.AbstractDisjointAt(5n,Index.At(4n),Candidate.core(),Candidate.config(b),Candidate.d_opt()),
    ConfigDisjointDOpt(b),
    InhFixture.main_abstracts_at(b,Candidate.d_opt(),{==}),
    cov => disj =>
      Fan.disjoint_of(5n,Index.At(4n),Candidate.core(),Candidate.config(b),Candidate.d_opt(),
        InhFixture.main_admitted_copies(4n,b),disj))

# [proof->req~clafer-compile-realization~1]
def config_true_cover_and_disjoint_dopt() -> (ConfigCoverDOpt(True{}) & ConfigDisjointDOpt(True{})):
  (config_cover_dopt(True{}),config_disjoint_dopt(True{}))

def ConfigFieldDSz(+b: Bool) -> Type:
  FormulaSatisfaction.At(
    Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()),
    Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
    Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
    Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
    Vertex.Code<Index.At(4n)>,Arrow.Code<Index.At(4n)>,
    Bank.realized_meaning(Candidate.ast(),Candidate.d_sing(),Candidate.attachments(),Index.At(4n),empty_authored),
    Bridge.interpret_ast_code(Candidate.ast(),Candidate.d_sing(),Index.At(4n),Candidate.config(b)),
    Bank.field_formula(Candidate.ast(),Candidate.d_sing(),Candidate.attachments(),sz_field_id()))

# [proof->req~clafer-compile-realization~1]
def config_true_field_dsz() -> ConfigFieldDSz(True{}):
  Semantics.field_of(Candidate.ast(),Candidate.d_sing(),Candidate.attachments(),
    Index.At(4n),empty_authored,Candidate.config(True{}),sz_field_id(),
    main_bct(True{},Candidate.d_sz()),
    Semantics.core_holds_to_ast_holds(Candidate.ast(),Candidate.d_sing(),Index.At(4n),
      Candidate.config(True{}),Candidate.d_sz(),
      InhFixture.main_true_groups()(Candidate.d_sz(),{==})))

def ConfigWholeModel(+b: Bool) -> Type:
  Structural.Typed(5n,Index.At(4n),Candidate.core(),Candidate.config(b)) &
  (Structural.Rooted(5n,Index.At(4n),Candidate.core(),Candidate.config(b)) &
   (Structural.DeclarationDisjoint(5n,Index.At(4n),Candidate.core(),Candidate.config(b)) &
    Semantics.GluedRealizedIsModel(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),
      Candidate.attachments(),Index.At(4n),empty_authored,
      Bank.descend(Candidate.ast(),Candidate.d_sing(),Index.At(4n),Candidate.config(b)))))

# [proof->req~clafer-compile-realization~1]
def config_true_whole_model() -> ConfigWholeModel(True{}):
  Semantics.whole_model_of(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),
    Candidate.attachments(),Index.At(4n),empty_authored,empty_authored_ext(),
    Candidate.config(True{}),
    InhFixture.main_selected(),
    InhFixture.main_typed_copies(3n,True{}),
    InhFixture.main_admitted_copies(13n,True{}),
    InhFixture.main_batch_contains_heads(True{}),
    InhFixture.main_batch_deref_targets(True{}),
    InhFixture.main_batch_deref_targets(True{}),
    d => main_bct(True{},d),
    InhFixture.main_local_copies(3n,True{}),
    (InhFixture.main_true_satisfies(),config_authored_holds(True{})))

def extract_glued_model(+b: Bool, wm: ConfigWholeModel(b)) ->
    Semantics.GluedRealizedIsModel(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),
      Candidate.attachments(),Index.At(4n),empty_authored,
      Bank.descend(Candidate.ast(),Candidate.d_sing(),Index.At(4n),Candidate.config(b))):
  match wm:
    case (ht,(hr,(hd,hm))): hm

def config_true_glued_model() ->
    Semantics.GluedRealizedIsModel(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),
      Candidate.attachments(),Index.At(4n),empty_authored,
      Bank.descend(Candidate.ast(),Candidate.d_sing(),Index.At(4n),Candidate.config(True{}))):
  extract_glued_model(True{},config_true_whole_model())

# ============================================================================
# Section 4: Separation on config(False{}) (Witnesses 7–9)
# ============================================================================

def main_concrete_groups_at(+b: Bool, +d: Index.At(5n),
    hconc: Family.AbstractAt(Occurrence.At(Candidate.ast()),
      CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),d,False{})) ->
    GroupSupport.Holds(5n,Index.At(4n),
      CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),Candidate.config(b),d):
  match d:
    case Index.ZeroIndex{}:
      x => hx =>
        GroupSupport.GroupRangeBox{
          Range.zero_unbounded(
            GroupSupport.ChildObjectsFiber<5n,Index.At(4n),
              CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),
              Candidate.config(b),Candidate.d_sing(),x>,
            Index.At(4n),
            GroupSupport.child_objects_key(5n,Index.At(4n),
              CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),
              Candidate.config(b),Candidate.d_sing(),x))}
    case Index.NextIndex{Index.ZeroIndex{}}:
      x => hx =>
        GroupSupport.GroupRangeBox{
          Range.zero_unbounded(
            GroupSupport.ChildObjectsFiber<5n,Index.At(4n),
              CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),
              Candidate.config(b),Candidate.d_disp(),x>,
            Index.At(4n),
            GroupSupport.child_objects_key(5n,Index.At(4n),
              CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),
              Candidate.config(b),Candidate.d_disp(),x))}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Index.absurd(
        GroupSupport.Holds(5n,Index.At(4n),
          CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),Candidate.config(b),Candidate.d_opt()),
        Logic.false_true(Equal.sym(Bool,True{},False{},hconc)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Index.absurd(
        GroupSupport.Holds(5n,Index.At(4n),
          CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),Candidate.config(b),Candidate.d_sz()),
        Logic.false_true(Equal.sym(Bool,True{},False{},hconc)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Index.absurd(
        GroupSupport.Holds(5n,Index.At(4n),
          CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),Candidate.config(b),Candidate.d_sm()),
        Logic.false_true(Equal.sym(Bool,True{},False{},hconc)))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}:
      Index.absurd(
        GroupSupport.Holds(5n,Index.At(4n),
          CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),Candidate.config(b),
          Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}}}),emp)

def main_concrete_groups(+b: Bool, +gid: Groups.GroupId(Candidate.ast(),Candidate.d_sing())) ->
    GroupSupport.Holds(5n,Index.At(4n),
      CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),
      Candidate.config(b),
      GroupSupport.id_val(Occurrence.At(Candidate.ast()),
        CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),gid)):
  match gid:
    case GroupSupport.GroupId{d,hconc}:
      main_concrete_groups_at(b,d,hconc)

def BaseObligationsFor(+s: Structural.Configuration<5n,Index.At(4n)>) -> Type:
  Semantics.CompleteBankIsModel(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),
    Candidate.attachments(),Index.At(4n),empty_authored,
    Bridge.interpret_ast_code(Candidate.ast(),Candidate.d_sing(),Index.At(4n),s)) &
  (FormulaSatisfaction.At(
     Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()),
     Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
     Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
     Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
     Vertex.Code<Index.At(4n)>,Arrow.Code<Index.At(4n)>,
     Bank.realized_meaning(Candidate.ast(),Candidate.d_sing(),Candidate.attachments(),Index.At(4n),empty_authored),
     Bridge.interpret_ast_code(Candidate.ast(),Candidate.d_sing(),Index.At(4n),s),
     Bank.abstract_formula(Candidate.ast(),Candidate.d_sing(),Candidate.attachments(),opt_explicit_id(),False{})) &
   FormulaSatisfaction.At(
     Bank.RealizedSymbols(Candidate.ast(),Candidate.d_sing()),
     Bank.RealizedVocabVertices(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
     Bank.RealizedVocabEdges(Candidate.ast(),Candidate.d_sing(),Candidate.attachments()),
     Occurrence.At(Candidate.ast()),Groups.GroupMapId(Candidate.ast(),Candidate.d_sing()),
     Vertex.Code<Index.At(4n)>,Arrow.Code<Index.At(4n)>,
     Bank.realized_meaning(Candidate.ast(),Candidate.d_sing(),Candidate.attachments(),Index.At(4n),empty_authored),
     Bridge.interpret_ast_code(Candidate.ast(),Candidate.d_sing(),Index.At(4n),s),
     Bank.abstract_formula(Candidate.ast(),Candidate.d_sing(),Candidate.attachments(),opt_explicit_id(),True{})))

# [proof->req~clafer-compile-realization~1]
def config_bank_and_abstracts(+b: Bool) -> BaseObligationsFor(Candidate.config(b)):
  (Semantics.complete_bank_model_of(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),
     Candidate.attachments(),Index.At(4n),empty_authored,empty_authored_ext(),
     Candidate.config(b),
     InhFixture.main_local_model(b),
     config_authored_holds(b),
     gid => main_bct(b,GroupSupport.id_val(Occurrence.At(Candidate.ast()),
       CompileFamily.family_code(Candidate.ast(),Candidate.d_sing()),gid)),
     gid => main_concrete_groups(b,gid)),
   (Semantics.abstract_of(Candidate.ast(),Candidate.d_sing(),Candidate.attachments(),
      Index.At(4n),empty_authored,Candidate.config(b),
      InhFixture.main_admitted_copies(4n,b),InhFixture.main_abstracts(b))(opt_explicit_id(),False{}),
    Semantics.abstract_of(Candidate.ast(),Candidate.d_sing(),Candidate.attachments(),
      Index.At(4n),empty_authored,Candidate.config(b),
      InhFixture.main_admitted_copies(4n,b),InhFixture.main_abstracts(b))(opt_explicit_id(),True{})))

# [proof->req~clafer-compile-realization~1]
def config_false_field_dsz_rejected(sat: ConfigFieldDSz(False{})) -> Empty:
  InhFixture.main_false_sz_child_absurd(Candidate.o2(),
    Semantics.ast_child_fiber_to_core(Candidate.ast(),Candidate.d_sing(),Index.At(4n),
      Candidate.config(False{}),Candidate.d_sz(),Candidate.o2(),
      Semantics.field_meaning_nonempty_child(Candidate.ast(),Candidate.d_sing(),Index.At(4n),
        Candidate.config(False{}),sz_field_id(),Candidate.o2(),
        InhFixture.singleton_member(Index.At(4n),Candidate.o2()),
        0n,Builtin.Finite{1n},{==},sat)))

# [proof->req~clafer-compile-realization~1]
def config_false_glued_model_rejected(
    hm: Semantics.GluedRealizedIsModel(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),
      Candidate.attachments(),Index.At(4n),empty_authored,
      Bank.descend(Candidate.ast(),Candidate.d_sing(),Index.At(4n),Candidate.config(False{})))) -> Empty:
  InhFixture.main_false_sz_child_absurd(Candidate.o2(),
    Semantics.ast_child_fiber_to_core(Candidate.ast(),Candidate.d_sing(),Index.At(4n),
      Candidate.config(False{}),Candidate.d_sz(),Candidate.o2(),
      Semantics.glued_field_nonempty_child(Candidate.ast(),Candidate.d_sing(),Candidate.hnodup(),
        Candidate.attachments(),Index.At(4n),empty_authored,
        Candidate.config(False{}),sz_field_id(),Candidate.o2(),
        InhFixture.singleton_member(Index.At(4n),Candidate.o2()),
        0n,Builtin.Finite{1n},{==},hm)))

# ============================================================================
# Section 5: Empty-Family (Arity-0) Cover Rejection at l_leaf (Witness 10)
# ============================================================================

def LeafCoverFormulaSat() -> Type:
  FormulaSatisfaction.At(Builtin.Symbol,Arity.vertices,Arity.edges,
    Occurrence.At(Candidate.leaf_ast()),Groups.GroupMapId(Candidate.leaf_ast(),Candidate.l_sing()),
    Vertex.Code<Index.At(2n)>,Arrow.Code<Index.At(2n)>,
    Concrete.Meaning(Index.At(2n)),
    Bridge.interpret_ast_code(Candidate.leaf_ast(),Candidate.l_sing(),Index.At(2n),Candidate.leaf_nonempty_config()),
    Fan.ast_cover_formula(Candidate.leaf_ast(),Candidate.l_sing(),Candidate.l_leaf()))

def leaf_cover_hit_absurd(
    wit: &c: Index.At(2n) ->
      ({EffCore.row_super(2n,Candidate.leaf_core(),c) == Some{Candidate.l_leaf()} : Maybe<&2,Index.At(2n)>} &
       Structural.InHead(2n,Index.At(2n),Candidate.leaf_nonempty_config(),c,Candidate.g1()))) -> Empty:
  match wit:
    case (+c,(hsup,mem)):
      InhFixture.leaf_no_subtype(c,hsup)

# [proof->req~clafer-compile-realization~1]
def leaf_nonempty_cover_rejected(sat: LeafCoverFormulaSat()) -> Empty:
  leaf_cover_hit_absurd(
    Fan.ast_cover_to(Candidate.leaf_ast(),Candidate.l_sing(),Index.At(2n),
      Candidate.leaf_nonempty_config(),Candidate.l_leaf(),sat)(
        Candidate.g1(),InhFixture.singleton_member(Index.At(2n),Candidate.g1())))

# ============================================================================
# Section 6: Single-Site Candidate Mutation Hooks (Witnesses 11–12)
# ============================================================================

def selected_base() -> BaseObligationsFor(Candidate.selected_config()):
  config_bank_and_abstracts(Candidate.include_child())

def verdict_of_bool(b: Bool) -> Nat:
  match b:
    case True{}: 1n
    case False{}: 0n

def selected_verdict() -> Nat:
  verdict_of_bool(Candidate.include_child())
