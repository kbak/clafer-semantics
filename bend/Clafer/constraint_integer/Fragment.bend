import Base
import ../compile_structure/DecideWF.bend as DecideWF
import ../constraint_support/Support.bend as Support
import ../constraint_support/Resolution.bend as Resolution
import ../constraint_support/Widen.bend as Widen
import ../constraint_support/Boundary.bend as Boundary
import ../constraint_typing/Scope.bend as Scope
import ../constraint_typing/Expr.bend as Expr
import ../constraint_typing/Constraint.bend as Constraint
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Forest.bend as Forest
import ../syntax/Resolution.bend as SyntaxResolution
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../validity/Rank.bend as ValRank
import ../validity/WellFormed.bend as WellFormed
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Bounds

# Appendix 6 version-navigation AST fragment, support graph, resolution,
# widening, typed comparison `display.version >= server.version` (accepted Q7
# direction), constraint input witness, and forged-primitive counterexample.
# Matches Clafer/Constraints/IntegerNavigation.lean and
# Clafer/Constraints/IntegerExamples.lean (SoSyM Appendix 6 PDF p.34, D.3-D.4,
# §5.3 and §5.5).

def decl(id: Nat, name: Name.Name, origin: Syntax.Origin, reference: Syntax.Reference,
    super: Maybe<&2,Context.DeclId>, authored_abstract: Bool, is_abstract: Bool) -> Syntax.Declaration:
  Syntax.Declaration{
    Context.DeclId{id},name,origin,reference,super,authored_abstract,is_abstract,
    Syntax.Multiplicity{None{},Defaults.one()},
    Syntax.GroupMultiplicity{None{},Syntax.Numeric{Defaults.unrestricted()}},
    []
  }

def leaf(d: Syntax.Declaration) -> Forest.Tree:
  Forest.Tree{d,Forest.EmptyForest{}}

# ============================================================================
# 1. Resolved declarations and Appendix 6 AST fragment (7 entries)
# ============================================================================

def root_decl() -> Syntax.Declaration:
  decl(0n,Name.Name{"root",{==}},Syntax.SyntheticRoot{},Syntax.BasicReference{},None{},False{},False{})

def int_decl() -> Syntax.Declaration:
  decl(1n,Name.Name{"int",{==}},Syntax.Primitive{Syntax.IntDomain{}},Syntax.BasicReference{},None{},False{},False{})

def comp_decl() -> Syntax.Declaration:
  decl(2n,Name.Name{"comp",{==}},Syntax.User{},Syntax.BasicReference{},None{},True{},True{})

def version_decl() -> Syntax.Declaration:
  decl(3n,Name.Name{"version",{==}},Syntax.User{},Syntax.SetReference{Context.DeclId{1n}},None{},False{},True{})

def ecu_decl() -> Syntax.Declaration:
  decl(4n,Name.Name{"ECU",{==}},Syntax.User{},Syntax.BasicReference{},Some{Context.DeclId{2n}},True{},True{})

def display_decl() -> Syntax.Declaration:
  decl(5n,Name.Name{"display",{==}},Syntax.User{},Syntax.BasicReference{},Some{Context.DeclId{2n}},True{},True{})

def server_decl() -> Syntax.Declaration:
  decl(6n,Name.Name{"server",{==}},Syntax.User{},Syntax.SetReference{Context.DeclId{4n}},None{},False{},True{})

# Preorder entries (Index.At(7n)):
# 0: root(0), 1: int(1), 2: comp(2), 3: version(3), 4: ECU(4), 5: display(5), 6: server(6).
def fragment() -> Traversal.AST:
  Traversal.AST{
    Context.DeclId{0n},
    [Forest.branch(root_decl(),[leaf(int_decl())]),
     Forest.branch(comp_decl(),[leaf(version_decl())]),
     leaf(ecu_decl()),
     Forest.branch(display_decl(),[leaf(server_decl())])]
  }

def ast_pos_root() -> Occurrence.At(fragment()):
  Index.ZeroIndex{}

def ast_pos_int() -> Occurrence.At(fragment()):
  Index.NextIndex{Index.ZeroIndex{}}

def ast_pos_comp() -> Occurrence.At(fragment()):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def ast_pos_version() -> Occurrence.At(fragment()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def ast_pos_ecu() -> Occurrence.At(fragment()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}

def ast_pos_display() -> Occurrence.At(fragment()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}

def ast_pos_server() -> Occurrence.At(fragment()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}

# Inheritance rank table: ECU |-> 1, display |-> 1, all others |-> 0.
def rank_table() -> List<&2,ValRank.Entry>:
  [ValRank.Entry{Context.DeclId{4n},1n},
   ValRank.Entry{Context.DeclId{5n},1n}]

# [proof->req~clafer-version-navigation~1]
def fragment_well_formed() -> WellFormed.WellFormed<fragment()>:
  DecideWF.well_formed_of_check(fragment(),rank_table(),{==})

# Omitted multiplicities on version and server default to 1..1 under their
# unrestricted numeric-group parents (comp and display).
# [proof->req~clafer-version-navigation~1]
def default_multiplicities() ->
    ({Syntax.effective_multiplicity(Syntax.multiplicity(version_decl())) == Defaults.one() : Bounds.Range} &
     {Syntax.effective_multiplicity(Syntax.multiplicity(server_decl())) == Defaults.one() : Bounds.Range}):
  ({==},{==})

# ============================================================================
# 2. Support graph (6 classes, 6 maps), resolution, and widening
# ============================================================================

# 6 support vertices: display(5), ECU(4), comp(2), version(3), server(6), int(1).
def v_display() -> Index.At(6n):
  Index.ZeroIndex{}

def v_ecu() -> Index.At(6n):
  Index.NextIndex{Index.ZeroIndex{}}

def v_comp() -> Index.At(6n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def v_version() -> Index.At(6n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def v_server() -> Index.At(6n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}

def v_int() -> Index.At(6n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}

# 6 support map edges:
# e0: display -> comp (inclusion, owner 5)
# e1: ECU -> comp (inclusion, owner 4)
# e2: comp -> version (head, owner 3)
# e3: version -> int (dereference, owner 3)
# e4: display -> server (head, owner 6)
# e5: server -> ECU (dereference, owner 6)
def e_display_inc() -> Index.At(6n):
  Index.ZeroIndex{}

def e_ecu_inc() -> Index.At(6n):
  Index.NextIndex{Index.ZeroIndex{}}

def e_version_head() -> Index.At(6n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def e_version_dref() -> Index.At(6n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def e_server_head() -> Index.At(6n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}

def e_server_dref() -> Index.At(6n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}

def support_classes() -> List<&2,Support.ClassNode>:
  [Support.ClassNode{Context.DeclId{5n},False{}},
   Support.ClassNode{Context.DeclId{4n},False{}},
   Support.ClassNode{Context.DeclId{2n},False{}},
   Support.ClassNode{Context.DeclId{3n},False{}},
   Support.ClassNode{Context.DeclId{6n},False{}},
   Support.ClassNode{Context.DeclId{1n},True{}}]

def support_maps() -> List<&2,Support.MapRef<6n>>:
  [Support.MapRef{Context.DeclId{5n},Support.InclusionKind{},v_display(),v_comp(),Name.Name{"isA",{==}}},
   Support.MapRef{Context.DeclId{4n},Support.InclusionKind{},v_ecu(),v_comp(),Name.Name{"isA",{==}}},
   Support.MapRef{Context.DeclId{3n},Support.HeadKind{},v_comp(),v_version(),Name.Name{"version",{==}}},
   Support.MapRef{Context.DeclId{3n},Support.DereferenceKind{},v_version(),v_int(),Name.Name{"dref",{==}}},
   Support.MapRef{Context.DeclId{6n},Support.HeadKind{},v_display(),v_server(),Name.Name{"server",{==}}},
   Support.MapRef{Context.DeclId{6n},Support.DereferenceKind{},v_server(),v_ecu(),Name.Name{"dref",{==}}}]

def support() -> Support.Support:
  Support.Support{support_classes(),support_maps(),v_display()}

def support_classes_resolved() ->
    Support.AllD(Support.ClassNode,n => Resolution.KnownAt<fragment(),Support.node_id(n)>,support_classes()):
  Support.PairD{Resolution.KnownAt{ast_pos_display(),{==}},
  Support.PairD{Resolution.KnownAt{ast_pos_ecu(),{==}},
  Support.PairD{Resolution.KnownAt{ast_pos_comp(),{==}},
  Support.PairD{Resolution.KnownAt{ast_pos_version(),{==}},
  Support.PairD{Resolution.KnownAt{ast_pos_server(),{==}},
  Support.PairD{Resolution.KnownAt{ast_pos_int(),{==}},
  Unit{}}}}}}}

def support_maps_resolved() ->
    Support.AllD(Support.MapRef<6n>,r => Resolution.MapRefResolved<fragment(),support(),r>,Support.maps(support())):
  Support.PairD{Resolution.MapRefResolved{ast_pos_display(),{==},Support.PairD{{==},{==}}},
  Support.PairD{Resolution.MapRefResolved{ast_pos_ecu(),{==},Support.PairD{{==},{==}}},
  Support.PairD{Resolution.MapRefResolved{ast_pos_version(),{==},Support.PairD{{==},{==}}},
  Support.PairD{Resolution.MapRefResolved{ast_pos_version(),{==},Support.PairD{{==},{==}}},
  Support.PairD{Resolution.MapRefResolved{ast_pos_server(),{==},Support.PairD{{==},{==}}},
  Support.PairD{Resolution.MapRefResolved{ast_pos_server(),{==},Support.PairD{{==},{==}}},
  Unit{}}}}}}}

def support_integers_resolved() ->
    Support.AllD(Support.ClassNode,n => Resolution.NodeIntegerResolved(fragment(),n),support_classes()):
  Support.PairD{Unit{},
  Support.PairD{Unit{},
  Support.PairD{Unit{},
  Support.PairD{Unit{},
  Support.PairD{Unit{},
  Support.PairD{Resolution.IntOrigin{ast_pos_int(),{==},{==}},
  Unit{}}}}}}}

# [proof->req~clafer-version-navigation~1]
def support_resolved() -> Resolution.Resolved<fragment(),support()>:
  Resolution.Resolved{support_classes_resolved(),support_maps_resolved(),support_integers_resolved()}

def display_widen() -> Widen.Widen<support(),v_display(),v_comp()>:
  Widen.InclusionWiden{e_display_inc(),{==},{==},{==}}

def ecu_widen() -> Widen.Widen<support(),v_ecu(),v_comp()>:
  Widen.InclusionWiden{e_ecu_inc(),{==},{==},{==}}

# ============================================================================
# 3. Typed version-navigation expressions, constraint, boundary, and input
# ============================================================================

# [impl->req~clafer-version-navigation~1]
def version_expr(+ctx: List<&2,Scope.Local<support()>>,
    c: Expr.Expr<support(),ctx,Scope.CollectionTy{Scope.Objects{v_comp()}}>) ->
    Expr.Expr<support(),ctx,Scope.IntegerTy{}>:
  Expr.integer_of_expr(support(),ctx,v_int(),{==},
    Expr.image_expr(support(),ctx,v_version(),v_int(),
      Expr.image_expr(support(),ctx,v_comp(),v_version(),
        c,
        Expr.map_expr(support(),ctx,e_version_head())),
      Expr.map_expr(support(),ctx,e_version_dref())))

def display_version() -> Expr.Expr<support(),[],Scope.IntegerTy{}>:
  version_expr([],
    Expr.widen_objects_expr(support(),[],v_display(),v_comp(),
      display_widen(),
      Expr.this_expr(support(),[])))

def server_version() -> Expr.Expr<support(),[],Scope.IntegerTy{}>:
  version_expr([],
    Expr.widen_objects_expr(support(),[],v_ecu(),v_comp(),
      ecu_widen(),
      Expr.image_expr(support(),[],v_server(),v_ecu(),
        Expr.image_expr(support(),[],v_display(),v_server(),
          Expr.this_expr(support(),[]),
          Expr.map_expr(support(),[],e_server_head())),
        Expr.map_expr(support(),[],e_server_dref()))))

# Accepted Q7 direction: display.version >= server.version, encoded as
# not (display.version < server.version).
def comparison() -> Expr.Expr<support(),[],Scope.BooleanTy{}>:
  Expr.ge_expr(support(),[],display_version(),server_version())

def constraint() -> Constraint.Constraint:
  Constraint.Constraint{support(),[],comparison()}

def boundary() -> Context.Constraint:
  Context.Constraint{67n,Context.DeclId{5n},
    [Context.DeclId{5n},Context.DeclId{4n},Context.DeclId{2n},
     Context.DeclId{3n},Context.DeclId{6n},Context.DeclId{1n}],
    []}

def boundary_scope_known() ->
    (Occurrence.Known(fragment(),Context.DeclId{5n}) &
    (Occurrence.Known(fragment(),Context.DeclId{4n}) &
    (Occurrence.Known(fragment(),Context.DeclId{2n}) &
    (Occurrence.Known(fragment(),Context.DeclId{3n}) &
    (Occurrence.Known(fragment(),Context.DeclId{6n}) &
    (Occurrence.Known(fragment(),Context.DeclId{1n}) & Unit)))))):
  ((ast_pos_display(),{==}),
  ((ast_pos_ecu(),{==}),
  ((ast_pos_comp(),{==}),
  ((ast_pos_version(),{==}),
  ((ast_pos_server(),{==}),
  ((ast_pos_int(),{==}),Unit{}))))))

def boundary_resolved() ->
    SyntaxResolution.Resolved(value => Occurrence.Known(fragment(),value),boundary()):
  ((ast_pos_display(),{==}),(boundary_scope_known(),(Unit{},Unit{})))

def boundary_occurrences() ->
    Support.AllD(Context.DeclId,id => Boundary.VertexFor<support(),id>,Context.constraint_scope(boundary())):
  Support.PairD{Boundary.VertexFor{v_display(),{==}},
  Support.PairD{Boundary.VertexFor{v_ecu(),{==}},
  Support.PairD{Boundary.VertexFor{v_comp(),{==}},
  Support.PairD{Boundary.VertexFor{v_version(),{==}},
  Support.PairD{Boundary.VertexFor{v_server(),{==}},
  Support.PairD{Boundary.VertexFor{v_int(),{==}},
  Unit{}}}}}}}

def boundary_valid() -> Boundary.Boundary<support(),boundary()>:
  Boundary.Boundary{{==},boundary_occurrences(),Unit{}}

# [proof->req~clafer-version-navigation~1]
def constraint_input() -> Constraint.Input<fragment(),constraint(),boundary()>:
  Constraint.Input{
    fragment_well_formed(),
    support_resolved(),
    boundary_resolved(),
    boundary_valid(),
    {==},
    Constraint.domains_nil(support())}

# ============================================================================
# 4. Forged integer annotation counterexample (IntegerExamples.badSupport)
# ============================================================================

# Same 6 classes and 6 maps as support(), except integer=True{} is forged on
# v_version() (index 3, DeclId 3, a User reference class) instead of v_int().
def bad_support_classes() -> List<&2,Support.ClassNode>:
  [Support.ClassNode{Context.DeclId{5n},False{}},
   Support.ClassNode{Context.DeclId{4n},False{}},
   Support.ClassNode{Context.DeclId{2n},False{}},
   Support.ClassNode{Context.DeclId{3n},True{}},
   Support.ClassNode{Context.DeclId{6n},False{}},
   Support.ClassNode{Context.DeclId{1n},False{}}]

def bad_support() -> Support.Support:
  Support.Support{bad_support_classes(),support_maps(),v_display()}

def is_decl_3(id: Context.DeclId) -> Bool:
  Nat.is_eq(Context.decl_value(id),3n)

def is_int_origin(o: Syntax.Origin) -> Bool:
  match o:
    case Syntax.Primitive{Syntax.IntDomain{}}: True{}
    case _: False{}

def reject_int_at_3(+at: Index.At(7n),
    +id_eq: {Occurrence.id(fragment(),at) == Context.DeclId{3n} : Context.DeclId},
    +orig_eq: {Syntax.origin(Occurrence.declaration(fragment(),at)) == Syntax.Primitive{Syntax.IntDomain{}} : Syntax.Origin}) -> Empty:
  match at:
    case Index.ZeroIndex{}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_3,Context.DeclId{0n},Context.DeclId{3n},id_eq))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_3,Context.DeclId{1n},Context.DeclId{3n},id_eq))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_3,Context.DeclId{2n},Context.DeclId{3n},id_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}:
      Logic.false_true(Equal.cong(Syntax.Origin,Bool,is_int_origin,Syntax.User{},Syntax.Primitive{Syntax.IntDomain{}},orig_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_3,Context.DeclId{4n},Context.DeclId{3n},id_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_3,Context.DeclId{5n},Context.DeclId{3n},id_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}:
      Logic.false_true(Equal.cong(Context.DeclId,Bool,is_decl_3,Context.DeclId{6n},Context.DeclId{3n},id_eq))
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{empty}}}}}}}:
      Index.absurd(Empty,empty)

def reject_int_origin_3(cert: Resolution.IntOrigin<fragment(),Context.DeclId{3n}>) -> Empty:
  match cert:
    case Resolution.IntOrigin{at,id_eq,orig_eq}:
      reject_int_at_3(at,id_eq,orig_eq)

# [proof->req~clafer-integer-extraction~1]
def forged_primitive_rejected(+r: Resolution.Resolved<fragment(),bad_support()>) -> Empty:
  reject_int_origin_3(Resolution.integer_resolved(fragment(),bad_support(),v_version(),r,{==}))
