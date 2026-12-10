import Base
import ./Binding.bend as CompileBinding
import ./Compile.bend as Compile
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../compile_structure/Family.bend as CompileFamily
import ../compile_structure/Labels.bend as CompileLabels
import ../compile_structure/Fixture.bend as StructFixture
import ../syntax/Context.bend as Context
import ../validity/Occurrence.bend as Occurrence
import ../validity/Facts.bend as Facts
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
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# [proof->req~clafer-compile-contract~1]
def output_valid() ->
    &att: CompileInput.Attachments(Source.ast()) ->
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
          code):
  Compile.well_formed(Source.ast(),Source.c0(),Source.input())

# [proof->req~clafer-compile-formulas~1]
def repeated_support_maps() ->
    ({Source.e1() == Source.e6() : Index.At(7n)} -> Empty) &
    {CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e1()) ==
     CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e6()) :
     FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>}:
  (eq => Logic.false_true(Equal.cong(Index.At(7n),Bool,x => Nat.is_eq(Index.value(7n,x),6n),Source.e1(),Source.e6(),eq)),
   {==})

# [proof->req~clafer-compile-formulas~1]
def repeated_support_vertices() ->
    ({Source.v3() == Source.v4() : Index.At(5n)} -> Empty) &
    {CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),Source.v3()) ==
     CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),Source.v4()) :
     Occurrence.At(Source.ast())}:
  (eq => Logic.false_true(Equal.cong(Index.At(5n),Bool,x => Nat.is_eq(Index.value(5n,x),4n),Source.v3(),Source.v4(),eq)),
   {==})

def distinct_constraint_symbols_rejected(
    hs: {Inr{Source.q0()} == Inr{Source.q1()} : Compile.Symbols(Source.ast())}) -> Empty:
  Logic.false_true(Equal.cong(CompileInput.ConstraintId<Source.ast()>,Bool,
    q => Nat.is_eq(StructFixture.constraint_pos(q),1n),Source.q0(),Source.q1(),
    Compile.inr_inj(Builtin.Symbol,CompileInput.ConstraintId<Source.ast()>,Source.q0(),Source.q1(),hs)))

# [proof->req~clafer-compile-formulas~1]
def repeated_constraint_boundaries_distinct_symbols() ->
    {CompileInput.boundary(Source.ast(),Source.q0()) ==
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
       Compile.Symbols(Source.ast())} -> Empty)):
  ({==},
   (eq => Logic.false_true(Equal.cong(CompileInput.ConstraintId<Source.ast()>,Bool,
      q => Nat.is_eq(StructFixture.constraint_pos(q),1n),Source.q0(),Source.q1(),eq)),
    distinct_constraint_symbols_rejected))

# [proof->req~clafer-compile-formulas~1]
def compiled_constraint_present() ->
    BankCode.Member(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),
      FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
      Compile.FormulaId(Source.ast(),Source.c0()),
      Compile.Symbols(Source.ast()),
      Compile.VocabVertices(Source.ast(),Source.attachments()),
      Compile.VocabEdges(Source.ast(),Source.attachments()),
      Compile.formulas_code(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments()),
      Inr{Source.q0()},
      CompileBinding.binding_code(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0())):
  Compile.constraint_declared(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0())

# [proof->req~clafer-compile-formulas~1]
def compiled_inclusion_present() ->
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
          FamOcc.Inclusion{Source.derived(),Source.derived_head_inclusion_slot()}))):
  Compile.inclusion_declared(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),
    Source.derived(),Source.derived_head_inclusion_slot())

def refute_v4_endpoint(+e: Index.At(7n),
    hsrc: {Nat.is_eq(Index.value(5n,Support.map_source(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e)),4n) == False{} : Bool},
    hdst: {Nat.is_eq(Index.value(5n,Support.map_target(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e)),4n) == False{} : Bool}) ->
    (({Support.map_source(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e) == Source.v4() : Index.At(5n)} -> Empty) &
     ({Support.map_target(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e) == Source.v4() : Index.At(5n)} -> Empty)):
  (eq => Logic.false_true(Equal.trans(Bool,False{},
      Nat.is_eq(Index.value(5n,Support.map_source(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e)),4n),True{},
      Equal.sym(Bool,Nat.is_eq(Index.value(5n,Support.map_source(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e)),4n),False{},hsrc),
      Equal.cong(Index.At(5n),Bool,v => Nat.is_eq(Index.value(5n,v),4n),
        Support.map_source(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e),Source.v4(),eq))),
   eq => Logic.false_true(Equal.trans(Bool,False{},
      Nat.is_eq(Index.value(5n,Support.map_target(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e)),4n),True{},
      Equal.sym(Bool,Nat.is_eq(Index.value(5n,Support.map_target(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e)),4n),False{},hdst),
      Equal.cong(Index.At(5n),Bool,v => Nat.is_eq(Index.value(5n,v),4n),
        Support.map_target(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e),Source.v4(),eq))))

def all_edges_avoid_v4(+e: Index.At(7n)) ->
    (({Support.map_source(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e) == Source.v4() : Index.At(5n)} -> Empty) &
     ({Support.map_target(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e) == Source.v4() : Index.At(5n)} -> Empty)):
  match e:
    case Index.ZeroIndex{}: refute_v4_endpoint(Source.e0(),{==},{==})
    case Index.NextIndex{i1}:
      match i1:
        case Index.ZeroIndex{}: refute_v4_endpoint(Source.e1(),{==},{==})
        case Index.NextIndex{i2}:
          match i2:
            case Index.ZeroIndex{}: refute_v4_endpoint(Source.e2(),{==},{==})
            case Index.NextIndex{i3}:
              match i3:
                case Index.ZeroIndex{}: refute_v4_endpoint(Source.e3(),{==},{==})
                case Index.NextIndex{i4}:
                  match i4:
                    case Index.ZeroIndex{}: refute_v4_endpoint(Source.e4(),{==},{==})
                    case Index.NextIndex{i5}:
                      match i5:
                        case Index.ZeroIndex{}: refute_v4_endpoint(Source.e5(),{==},{==})
                        case Index.NextIndex{i6}:
                          match i6:
                            case Index.ZeroIndex{}: refute_v4_endpoint(Source.e6(),{==},{==})
                            case Index.NextIndex{i7}: Index.absurd(
                              ({Support.map_source(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{i7}}}}}}}) == Source.v4() : Index.At(5n)} -> Empty) &
                              ({Support.map_target(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{i7}}}}}}}) == Source.v4() : Index.At(5n)} -> Empty),i7)

# [proof->req~clafer-compile-formulas~1]
def isolated_vertex_retained() ->
    (@+e: Index.At(7n) ->
      (({Support.map_source(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e) == Source.v4() : Index.At(5n)} -> Empty) &
       ({Support.map_target(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),e) == Source.v4() : Index.At(5n)} -> Empty))) &
    {CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),Source.v4()) == Source.basic() :
     Occurrence.At(Source.ast())}:
  (all_edges_avoid_v4,{==})

# [proof->req~clafer-compile-formulas~1]
def binding_context_derived() ->
    {CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),
       Support.context(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()))) ==
     Source.derived() : Occurrence.At(Source.ast())}:
  CompileBinding.binding_context(Source.ast(),Source.hnodup(),Source.attachments(),Source.q0(),{==})

# Candidate laws: both original and mutated isolated-vertex bindings satisfy Graph.Valid!
def candidate_edge_incidence(+keep: Bool, +e: Index.At(7n)) ->
    Graph.EdgeAt(Index.At(5n),Index.At(7n),
      Occurrence.At(Source.ast()),
      FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
      Support.shape(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0())),
      Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),
        CompileFamily.family_code(Source.ast(),Source.c0()),
        CompileFamily.roles_code(Source.ast(),Source.c0())),
      Candidate.candidate_binding_at(keep),e):
  match keep:
    case True{}:
      match e:
        case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e0()),({==},({==},{==})))
        case Index.NextIndex{i1}:
          match i1:
            case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e1()),({==},({==},{==})))
            case Index.NextIndex{i2}:
              match i2:
                case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e2()),({==},({==},{==})))
                case Index.NextIndex{i3}:
                  match i3:
                    case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e3()),({==},({==},{==})))
                    case Index.NextIndex{i4}:
                      match i4:
                        case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e4()),({==},({==},{==})))
                        case Index.NextIndex{i5}:
                          match i5:
                            case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e5()),({==},({==},{==})))
                            case Index.NextIndex{i6}:
                              match i6:
                                case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e6()),({==},({==},{==})))
                                case Index.NextIndex{i7}: Index.absurd(Graph.EdgeAt(Index.At(5n),Index.At(7n),Occurrence.At(Source.ast()),FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,Support.shape(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0())),Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0()),CompileFamily.roles_code(Source.ast(),Source.c0())),Candidate.candidate_binding_at(True{}),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{i7}}}}}}}),i7)
    case False{}:
      match e:
        case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e0()),({==},({==},{==})))
        case Index.NextIndex{i1}:
          match i1:
            case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e1()),({==},({==},{==})))
            case Index.NextIndex{i2}:
              match i2:
                case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e2()),({==},({==},{==})))
                case Index.NextIndex{i3}:
                  match i3:
                    case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e3()),({==},({==},{==})))
                    case Index.NextIndex{i4}:
                      match i4:
                        case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e4()),({==},({==},{==})))
                        case Index.NextIndex{i5}:
                          match i5:
                            case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e5()),({==},({==},{==})))
                            case Index.NextIndex{i6}:
                              match i6:
                                case Index.ZeroIndex{}: (CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),Source.e6()),({==},({==},{==})))
                                case Index.NextIndex{i7}: Index.absurd(Graph.EdgeAt(Index.At(5n),Index.At(7n),Occurrence.At(Source.ast()),FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,Support.shape(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0())),Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0()),CompileFamily.roles_code(Source.ast(),Source.c0())),Candidate.candidate_binding_at(False{}),Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{i7}}}}}}}),i7)

def candidate_binding_valid(+keep: Bool) ->
    Graph.Valid(Index.At(5n),Index.At(7n),
      Occurrence.At(Source.ast()),
      FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>,
      Support.shape(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0())),
      Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),
        CompileFamily.family_code(Source.ast(),Source.c0()),
        CompileFamily.roles_code(Source.ast(),Source.c0())),
      Candidate.candidate_binding_at(keep)):
  (v => (Candidate.candidate_vertex_at(keep,v),{==}),
   e => candidate_edge_incidence(keep,e))

def mutated_isolated_vertex_rejected(
    bad: {Lookup.source_id(Source.ast(),Candidate.candidate_vertex_at(False{},Source.v4())) ==
          Support.class_id(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0()),Source.v4()) :
          Context.DeclId}) -> Empty:
  Logic.false_true(Equal.cong(Context.DeclId,Bool,id => Lookup.id_eq(id,Context.DeclId{2n}),
    Context.DeclId{0n},Context.DeclId{2n},bad))
