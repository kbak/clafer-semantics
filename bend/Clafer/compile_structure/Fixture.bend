import Base
import ./Lookup.bend as Lookup
import ./Input.bend as CompileInput
import ./Family.bend as CompileFamily
import ./Labels.bend as CompileLabels
import ./DecideWF.bend as DecideWF
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../validity/Facts.bend as Facts
import ../shape/Slots.bend as Slots
import ../mcs_origins/Registry.bend as Registry
import ../mcs_family/Family.bend as Family
import ../mcs_family/WellFormed.bend as FamWF
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Expected.bend as Expected
import ../mcs_labels/Naming.bend as Naming
import ../constraint_support/Support.bend as Support
import ../constraint_support/Resolution.bend as SupportRes
import ../constraint_support/Boundary.bend as SupportBound
import ../constraint_support/Source.bend as SupportSource
import ../constraint_support/Fixture.bend as SupportFixture
import ../constraint_typing/Constraint.bend as ConstraintTyping
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

def roles() -> Roles.Code<Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family()>:
  CompileFamily.roles_code(Source.ast(),Source.c0())

def labels() -> Labels.Code<Occurrence.At(Source.ast()),
    FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
    Context.DeclId,
    FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>>:
  CompileLabels.labels_code(Source.ast(),Source.c0())

# [proof->req~clafer-compile-contract~1]
def family_valid() -> FamWF.WellFormed<Occurrence.At(Source.ast()),Source.family()>:
  CompileFamily.family_well_formed(Source.ast(),Source.c0(),Source.ast_valid())

# [proof->req~clafer-compile-structure~1]
# [proof->req~clafer-mcs-disciplines~1]
def naming_valid() -> Naming.Naming<Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Context.DeclId,
    FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
    Source.family(),roles(),labels()>:
  CompileLabels.naming(Source.ast(),Source.c0(),Source.input())

def occ_index(c: Occurrence.At(Source.ast())) -> Nat:
  Index.value(10n,c)

def distinct_occ(+c: Occurrence.At(Source.ast()), +d: Occurrence.At(Source.ast()),
    neq_idx: {Nat.is_eq(occ_index(c),occ_index(d)) == False{} : Bool},
    eq: {c == d : Occurrence.At(Source.ast())}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},Nat.is_eq(occ_index(c),occ_index(d)),True{},
    Equal.sym(Bool,Nat.is_eq(occ_index(c),occ_index(d)),False{},neq_idx),
    Facts.eq_complete(occ_index(c),occ_index(d),
      Equal.cong(Occurrence.At(Source.ast()),Nat,occ_index,c,d,eq),
      Facts.eq_refl(occ_index(c)))))

# [proof->req~clafer-compile-structure~1]
def nested_repeated_names() ->
    Fn.At(Occurrence.At(Source.ast()),Name.Name,
      Expected.heads(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Context.DeclId,
        FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
        Source.family(),roles(),labels()),
      Source.basic(),Name.Name{"same",{==}}) &
    (Fn.At(Occurrence.At(Source.ast()),Name.Name,
       Expected.heads(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Context.DeclId,
         FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
         Source.family(),roles(),labels()),
       Source.nested(),Name.Name{"same",{==}}) &
     (({Source.basic() == Source.nested() : Occurrence.At(Source.ast())} -> Empty) &
      Family.ParentAt(Occurrence.At(Source.ast()),Source.family(),Source.nested(),Some{Source.basic()}))):
  ({==},({==},(eq => distinct_occ(Source.basic(),Source.nested(),{==},eq),{==})))

# [proof->req~clafer-compile-structure~1]
def shared_reference_target() ->
    Family.TargetAt(Occurrence.At(Source.ast()),Source.family(),Source.derived(),Some{Source.basic()}) &
    (Family.TargetAt(Occurrence.At(Source.ast()),Source.family(),Source.abstract_ref(),Some{Source.basic()}) &
     ({Source.derived() == Source.abstract_ref() : Occurrence.At(Source.ast())} -> Empty)):
  ({==},({==},eq => distinct_occ(Source.derived(),Source.abstract_ref(),{==},eq)))

# [proof->req~clafer-compile-structure~1]
def shared_target_distinct_dereferences() ->
    Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
      CompileFamily.shape_target(Occurrence.At(Source.ast()),
        FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
        Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),roles())),
      Source.derived_dref(),Source.basic()) &
    (Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
       CompileFamily.shape_target(Occurrence.At(Source.ast()),
         FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
         Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),roles())),
       Source.abstract_dref(),Source.basic()) &
     ({CompileLabels.map_name_at(Source.ast(),Source.c0(),Source.derived_dref()) ==
       CompileLabels.map_name_at(Source.ast(),Source.c0(),Source.abstract_dref()) : Name.Name} &
      ({Source.derived_dref() == Source.abstract_dref() :
        FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>} -> Empty))):
  ({==},({==},({==},
    same_map => CompileLabels.fresh_maps(Source.ast(),Source.c0(),Source.derived(),Source.abstract_ref(),
      eq => distinct_occ(Source.derived(),Source.abstract_ref(),{==},eq),
      Family.MapBox{Slots.DereferenceMap{Unit{}}},
      Family.MapBox{Slots.DereferenceMap{Unit{}}},
      same_map))))

# [proof->req~clafer-compile-structure~1]
def inheritance_preserved() ->
    Family.SuperAt(Occurrence.At(Source.ast()),Source.family(),Source.derived(),Some{Source.abstract_ref()}):
  {==}

# [proof->req~clafer-compile-group-data~1]
def empty_xor_metadata_preserved() ->
    {Family.group(Occurrence.At(Source.ast()),CompileFamily.row_at(Source.ast(),Source.nested())) ==
      Syntax.GroupMultiplicity{Some{Syntax.Xor{}},Syntax.Xor{}} : Syntax.GroupMultiplicity}:
  {==}

def refute_parent_is_nested(+c: Occurrence.At(Source.ast()),
    hneq: {DecideWF.opt_id_eq(Occurrence.parent(Source.ast(),c),Some{Context.DeclId{9n}}) == False{} : Bool},
    hp: Family.ParentAt(Occurrence.At(Source.ast()),Source.family(),c,Some{Source.nested()})) -> Empty:
  +hid: {Occurrence.parent(Source.ast(),c) == Some{Context.DeclId{9n}} : Maybe<&2,Context.DeclId>} =
    CompileFamily.parent_eq_to_id(Source.ast(),Source.c0(),c,Source.nested(),hp)
  Logic.false_true(Equal.trans(Bool,False{},
    DecideWF.opt_id_eq(Occurrence.parent(Source.ast(),c),Some{Context.DeclId{9n}}),True{},
    Equal.sym(Bool,DecideWF.opt_id_eq(Occurrence.parent(Source.ast(),c),Some{Context.DeclId{9n}}),False{},hneq),
    Equal.cong(Maybe<&2,Context.DeclId>,Bool,
      m => DecideWF.opt_id_eq(m,Some{Context.DeclId{9n}}),
      Occurrence.parent(Source.ast(),c),Some{Context.DeclId{9n}},hid)))

def refute_parent_is_nested_cases(+c: Occurrence.At(Source.ast()),
    hp: Family.ParentAt(Occurrence.At(Source.ast()),Source.family(),c,Some{Source.nested()})) -> Empty:
  match c:
    case Index.ZeroIndex{}: refute_parent_is_nested(Index.ZeroIndex{},{==},hp)
    case Index.NextIndex{i1}:
      match i1:
        case Index.ZeroIndex{}: refute_parent_is_nested(Source.c1(),{==},hp)
        case Index.NextIndex{i2}:
          match i2:
            case Index.ZeroIndex{}: refute_parent_is_nested(Source.c2(),{==},hp)
            case Index.NextIndex{i3}:
              match i3:
                case Index.ZeroIndex{}: refute_parent_is_nested(Source.c3(),{==},hp)
                case Index.NextIndex{i4}:
                  match i4:
                    case Index.ZeroIndex{}: refute_parent_is_nested(Source.c4(),{==},hp)
                    case Index.NextIndex{i5}:
                      match i5:
                        case Index.ZeroIndex{}: refute_parent_is_nested(Source.c5(),{==},hp)
                        case Index.NextIndex{i6}:
                          match i6:
                            case Index.ZeroIndex{}: refute_parent_is_nested(Source.c6(),{==},hp)
                            case Index.NextIndex{i7}:
                              match i7:
                                case Index.ZeroIndex{}: refute_parent_is_nested(Source.c7(),{==},hp)
                                case Index.NextIndex{i8}:
                                  match i8:
                                    case Index.ZeroIndex{}: refute_parent_is_nested(Source.c8(),{==},hp)
                                    case Index.NextIndex{i9}:
                                      match i9:
                                        case Index.ZeroIndex{}: refute_parent_is_nested(Source.c9(),{==},hp)
                                        case Index.NextIndex{i10}: Index.absurd(Empty,i10)

# [proof->req~clafer-compile-group-data~1]
def nested_has_no_direct_children(+dc: CompileFamily.DirectChild<Source.ast(),Source.c0(),Source.nested()>) -> Empty:
  match dc:
    case CompileFamily.DirectChild{c,hp}:
      refute_parent_is_nested_cases(c,hp)

# [proof->req~clafer-compile-group-data~1]
def nested_child_head_incidence() ->
    Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
      CompileFamily.shape_source(Occurrence.At(Source.ast()),
        FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
        Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),roles())),
      CompileFamily.direct_child_head(Source.ast(),Source.c0(),Source.basic(),Source.nested_child()),
      Source.basic()) &
    Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
      CompileFamily.shape_target(Occurrence.At(Source.ast()),
        FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
        Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),roles())),
      CompileFamily.direct_child_head(Source.ast(),Source.c0(),Source.basic(),Source.nested_child()),
      Source.nested()):
  (CompileFamily.direct_child_head_source(Source.ast(),Source.c0(),Source.basic(),Source.nested_child()),
   CompileFamily.direct_child_head_target(Source.ast(),Source.c0(),Source.basic(),Source.nested_child()))

# [proof->req~clafer-compile-group-data~1]
def reference_child_head_not_target() ->
    Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
      CompileFamily.shape_target(Occurrence.At(Source.ast()),
        FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
        Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),roles())),
      CompileFamily.direct_child_head(Source.ast(),Source.c0(),Source.c0(),Source.derived_child()),
      Source.derived()) &
    (Family.TargetAt(Occurrence.At(Source.ast()),Source.family(),Source.derived(),Some{Source.basic()}) &
     ({Source.derived() == Source.basic() : Occurrence.At(Source.ast())} -> Empty)):
  ({==},({==},eq => distinct_occ(Source.derived(),Source.basic(),{==},eq)))

def constraint_pos(q: CompileInput.ConstraintId<Source.ast()>) -> Nat:
  match q:
    case CompileInput.ConstraintId{owner,idx}:
      Index.value(List.length(&2,Context.Constraint,Syntax.constraints(Occurrence.declaration(Source.ast(),owner))),idx)

# [proof->req~clafer-compile-contract~1]
def repeated_constraint_boundaries() ->
    {CompileInput.boundary(Source.ast(),Source.q0()) ==
      CompileInput.boundary(Source.ast(),Source.q1()) : Context.Constraint} &
    ({Source.q0() == Source.q1() : CompileInput.ConstraintId<Source.ast()>} -> Empty):
  ({==},
   eq => Logic.false_true(Equal.cong(CompileInput.ConstraintId<Source.ast()>,Bool,
     q => Nat.is_eq(constraint_pos(q),1n),Source.q0(),Source.q1(),eq)))

# [proof->req~clafer-compile-structure~1]
def primitive_identity() ->
    Family.OriginAt(Occurrence.At(Source.ast()),Source.family(),Source.c1(),Syntax.Primitive{Syntax.IntDomain{}}) &
    (Fn.At(Occurrence.At(Source.ast()),Name.Name,
       Expected.heads(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Context.DeclId,
         FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
         Source.family(),roles(),labels()),
       Source.c1(),Name.Name{"int",{==}}) &
     Family.OriginAt(Occurrence.At(Source.ast()),Source.family(),Source.basic(),Syntax.User{})):
  ({==},({==},{==}))

# Cyclic set<->bag references terminate cleanly and resolve to each other.
# [proof->req~clafer-finite-traversal~1]
def cyclic_references_resolved() ->
    Family.TargetAt(Occurrence.At(Source.ast()),Source.family(),Source.c4(),Some{Source.c5()}) &
    Family.TargetAt(Occurrence.At(Source.ast()),Source.family(),Source.c5(),Some{Source.c4()}):
  ({==},{==})

def zero_scope_occurrences() ->
    Support.AllD(Context.DeclId,id => SupportBound.VertexFor<Source.zero_support(),id>,
      Context.constraint_scope(SupportSource.boundary())):
  Support.PairD{SupportBound.VertexFor{SupportSource.v3(),{==}},
  Support.PairD{SupportBound.VertexFor{SupportSource.v4(),{==}},
  Support.PairD{SupportBound.VertexFor{SupportSource.v2(),{==}},
  Support.PairD{SupportBound.VertexFor{SupportSource.v1(),{==}},
  Support.PairD{SupportBound.VertexFor{SupportSource.v0(),{==}},
  Unit{}}}}}}

# Zero-map Boolean constraint remains accepted by generic Constraint.Input...
# [proof->req~clafer-compile-contract~1]
def zero_generic_input_accepted() ->
    ConstraintTyping.Input<Source.ast(),Source.zero_constraint(),CompileInput.boundary(Source.ast(),Source.q0())>:
  ConstraintTyping.Input{
    Source.ast_valid(),
    SupportRes.Resolved{Source.classes_resolved(),Unit{},Source.integers_resolved()},
    (DecideWF.known_of_bool(Source.ast(),Context.DeclId{7n},{==}),
     (DecideWF.all_known_sound(Source.ast(),Context.constraint_scope(SupportSource.boundary()),{==}),
      (Unit{},Unit{}))),
    SupportBound.Boundary{{==},zero_scope_occurrences(),Unit{}},
    {==},
    ConstraintTyping.domains_nil(Source.zero_support())
  }

# ...while Compile.Input rejects zero-map supports and reserved user/bad root names.
# [proof->req~clafer-compile-contract~1]
def zero_attachment_rejected(+att: CompileInput.Attachment<Source.ast(),SupportSource.boundary()>,
    hzero: {CompileInput.attachment_body(Source.ast(),SupportSource.boundary(),att) == Source.zero_constraint() :
      ConstraintTyping.Constraint}) -> Empty:
  CompileInput.le_one_zero_absurd(
    Support.map_count(ConstraintTyping.constraint_support(
      CompileInput.attachment_body(Source.ast(),SupportSource.boundary(),att))),
    Equal.cong(ConstraintTyping.Constraint,Nat,
      k => Support.map_count(ConstraintTyping.constraint_support(k)),
      CompileInput.attachment_body(Source.ast(),SupportSource.boundary(),att),
      Source.zero_constraint(),hzero),
    CompileInput.attachment_positive_of(Source.ast(),SupportSource.boundary(),att))

# [proof->req~clafer-compile-contract~1]
def reserved_user_ast_rejected(input: CompileInput.Input<Source.reserved_user_ast()>) -> Empty:
  CompileInput.reserved_user_rejected(
    Source.reserved_user_ast(),
    Index.NextIndex{Index.ZeroIndex{}},
    {==},
    (Registry.Primitive{Syntax.IntDomain{}},{==}),
    input)

# [proof->req~clafer-compile-contract~1]
def bad_root_name_rejected(input: CompileInput.Input<Source.bad_root_name_ast()>) -> Empty:
  CompileLabels.true_false(Equal.cong(String,Bool,s => Lookup.str_eq("Root",s),"Root","Sing",
    CompileInput.input_root_name(Source.bad_root_name_ast(),Index.ZeroIndex{},{==},input)))

# Candidate laws: both original and mutated preserve owner & source, only True{} ends at child head.
def candidate_owner_preserved(+keep: Bool) ->
    {FamOcc.owner(Occurrence.At(Source.ast()),Source.family(),Candidate.selected_child_map_at(keep)) ==
      Source.derived() : Occurrence.At(Source.ast())}:
  match keep:
    case True{}: {==}
    case False{}: {==}

def candidate_source_is_root(+keep: Bool) ->
    Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
      CompileFamily.shape_source(Occurrence.At(Source.ast()),
        FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
        Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),roles())),
      Candidate.selected_child_map_at(keep),
      Source.c0()):
  match keep:
    case True{}: {==}
    case False{}: {==}

def selected_map_target_index(m: FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>) -> Nat:
  occ_index(Roles.target_function(
    Occurrence.At(Source.ast()),
    Occurrence.At(Source.ast()),
    CompileFamily.root_at(Source.ast(),Source.c0()),
    c => CompileFamily.row_at(Source.ast(),c),
    c => slot => Canonical.vertex(
      Occurrence.At(Source.ast()),
      CompileFamily.root_at(Source.ast(),Source.c0()),
      x => CompileFamily.row_at(Source.ast(),x),c,slot),
    m))

def mutated_child_map_rejected(
    bad: Fn.At(FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,Occurrence.At(Source.ast()),
      CompileFamily.shape_target(Occurrence.At(Source.ast()),
        FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
        Roles.graph(Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Source.family(),roles())),
      Candidate.selected_child_map_at(False{}),
      Source.derived())) -> Empty:
  distinct_occ(Source.derived(),Source.basic(),{==},bad)
