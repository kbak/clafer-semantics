import Base
import ./Lookup.bend as Lookup
import ./Input.bend as CompileInput
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Kinds.bend as Kinds
import ../syntax/Lists.bend as Lists
import ../syntax/Resolution.bend as SyntaxResolution
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../validity/Facts.bend as Facts
import ../validity/Rank.bend as ValRank
import ../validity/WellFormed.bend as WellFormed
import ../validity/Project.bend as Project
import ../shape/Recipe.bend as Recipe
import ../shape/Slots.bend as Slots
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/Rank.bend as FamRank
import ../mcs_family/WellFormed.bend as FamWF
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Bounds

# SoSyM §6.2.4 and Tables 5–7: resolved MCS family, group preservation, direct-child head maps and Family.WellFormed.

def row_at(+ast: Traversal.AST, +c: Occurrence.At(ast)) -> Family.Row<Occurrence.At(ast)>:
  +decl: Syntax.Declaration = Occurrence.declaration(ast,c)
  Family.Row{
    Lookup.resolve_option(ast,Occurrence.parent(ast,c)),
    Lookup.reference(ast,c,Syntax.reference(decl)),
    Lookup.resolve_option(ast,Syntax.super(decl)),
    Syntax.origin(decl),
    Syntax.abstract(decl),
    Syntax.name(decl),
    Syntax.effective_multiplicity(Syntax.multiplicity(decl)),
    Syntax.group(decl)
  }

def root_at(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) -> Occurrence.At(ast):
  Lookup.find_or(Traversal.ast_entries(ast),Traversal.ast_root(ast),root_fallback)

# [impl->req~clafer-compile-group-data~1]
# [impl->req~clafer-compile-structure~1]
def family_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) -> Family.Code<Occurrence.At(ast)>:
  Family.Code{root_at(ast,root_fallback),Fn.Code{c => row_at(ast,c)}}

def family_live(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Family.Live(Occurrence.At(ast),family_code(ast,root_fallback)):
  c => (row_at(ast,c),{==})

# [impl->req~clafer-compile-structure~1]
def roles_code(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast)) ->
    Roles.Code<Occurrence.At(ast),Occurrence.At(ast),family_code(ast,root_fallback)>:
  Canonical.code(Occurrence.At(ast),family_code(ast,root_fallback))

# [proof->req~clafer-compile-group-data~1]
def group_preserved(+ast: Traversal.AST, +c: Occurrence.At(ast)) ->
    {Family.group(Occurrence.At(ast),row_at(ast,c)) == Syntax.group(Occurrence.declaration(ast,c)) : Syntax.GroupMultiplicity}:
  {==}

def second_valid_range(-r1: Bounds.Range, -r2: Bounds.Range,
    pair: Defaults.ValidRange(r1) & Defaults.ValidRange(r2)) -> Defaults.ValidRange(r2):
  match pair:
    case (v1,v2): v2

def first_valid_range(-r1: Bounds.Range, -r2: Bounds.Range,
    pair: Defaults.ValidRange(r1) & Defaults.ValidRange(r2)) -> Defaults.ValidRange(r1):
  match pair:
    case (v1,v2): v1

# [proof->req~clafer-compile-group-data~1]
def group_bounds_valid(+ast: Traversal.AST, valid: WellFormed.WellFormed<ast>, +c: Occurrence.At(ast)) ->
    Defaults.ValidRange(Defaults.group_range(Syntax.effective_group(Family.group(Occurrence.At(ast),row_at(ast,c))))):
  second_valid_range(
    Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,c))),
    Defaults.group_range(Syntax.effective_group(Syntax.group(Occurrence.declaration(ast,c)))),
    Project.valid_bounds(ast,valid)(c))

def parent_eq_to_id(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast), +p: Occurrence.At(ast),
    hp: Family.ParentAt(Occurrence.At(ast),family_code(ast,root_fallback),c,Some{p})) ->
    {Occurrence.parent(ast,c) == Some{Lookup.source_id(ast,p)} : Maybe<&2,Context.DeclId>}:
  Lookup.resolve_option_some_to_id(ast,Occurrence.parent(ast,c),p,hp)

def parent_id_to_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast), +p: Occurrence.At(ast),
    hp: {Occurrence.parent(ast,c) == Some{Lookup.source_id(ast,p)} : Maybe<&2,Context.DeclId>}) ->
    Family.ParentAt(Occurrence.At(ast),family_code(ast,root_fallback),c,Some{p}):
  Lookup.resolve_option_id_to_some(ast,hnodup,Occurrence.parent(ast,c),p,hp)

def super_eq_to_id(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast), +s: Occurrence.At(ast),
    hs: Family.SuperAt(Occurrence.At(ast),family_code(ast,root_fallback),c,Some{s})) ->
    {Syntax.super(Occurrence.declaration(ast,c)) == Some{Lookup.source_id(ast,s)} : Maybe<&2,Context.DeclId>}:
  Lookup.resolve_option_some_to_id(ast,Syntax.super(Occurrence.declaration(ast,c)),s,hs)

def super_id_to_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast), +s: Occurrence.At(ast),
    hs: {Syntax.super(Occurrence.declaration(ast,c)) == Some{Lookup.source_id(ast,s)} : Maybe<&2,Context.DeclId>}) ->
    Family.SuperAt(Occurrence.At(ast),family_code(ast,root_fallback),c,Some{s}):
  Lookup.resolve_option_id_to_some(ast,hnodup,Syntax.super(Occurrence.declaration(ast,c)),s,hs)

def target_id_to_eq(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast), +t: Occurrence.At(ast),
    ht: {Syntax.target(Syntax.reference(Occurrence.declaration(ast,c))) == Some{Lookup.source_id(ast,t)} : Maybe<&2,Context.DeclId>}) ->
    Family.TargetAt(Occurrence.At(ast),family_code(ast,root_fallback),c,Some{t}):
  Lookup.reference_target_id_to_some(ast,hnodup,c,Syntax.reference(Occurrence.declaration(ast,c)),t,ht)

def target_eq_to_id(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +c: Occurrence.At(ast), +t: Occurrence.At(ast),
    target_known: @+id: Context.DeclId ->
      {Syntax.target(Syntax.reference(Occurrence.declaration(ast,c))) == Some{id} : Maybe<&2,Context.DeclId>} ->
      Occurrence.Known(ast,id),
    ht: Family.TargetAt(Occurrence.At(ast),family_code(ast,root_fallback),c,Some{t})) ->
    {Syntax.target(Syntax.reference(Occurrence.declaration(ast,c))) == Some{Lookup.source_id(ast,t)} : Maybe<&2,Context.DeclId>}:
  Lookup.reference_target_some_to_id(ast,c,Syntax.reference(Occurrence.declaration(ast,c)),t,target_known,ht)

def present_option_id(+ast: Traversal.AST, +m: Maybe<&2,Occurrence.At(ast)>) ->
    {FamilyRef.present(Occurrence.At(ast),m) == FamilyRef.present(Context.DeclId,Occurrence.option_id(ast,m)) : Bool}:
  match m:
    case None{}: {==}
    case Some{k}: {==}

# [proof->req~clafer-compile-structure~1]
def shape_preserved(+ast: Traversal.AST,
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +c: Occurrence.At(ast),
    parent_known: @+id: Context.DeclId -> {Occurrence.parent(ast,c) == Some{id} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,id)) ->
    {Family.shape(Occurrence.At(ast),row_at(ast,c)) ==
      Recipe.Code{Syntax.kind(Syntax.reference(Occurrence.declaration(ast,c))),
        FamilyRef.present(Context.DeclId,Occurrence.parent(ast,c)),
        Syntax.name(Occurrence.declaration(ast,c)),
        Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,c)))} : Recipe.Code}:
  +decl: Syntax.Declaration = Occurrence.declaration(ast,c)
  +hk: {FamilyRef.kind(Occurrence.At(ast),Lookup.reference(ast,c,Syntax.reference(decl))) == Syntax.kind(Syntax.reference(decl)) : Syntax.DeclKind} =
    Lookup.reference_kind(ast,c,Syntax.reference(decl))
  +hp_ids: {Occurrence.option_id(ast,Lookup.resolve_option(ast,Occurrence.parent(ast,c))) == Occurrence.parent(ast,c) : Maybe<&2,Context.DeclId>} =
    Lookup.resolve_option_ids(ast,hnodup,Occurrence.parent(ast,c),parent_known)
  +hp: {FamilyRef.present(Occurrence.At(ast),Lookup.resolve_option(ast,Occurrence.parent(ast,c))) ==
    FamilyRef.present(Context.DeclId,Occurrence.parent(ast,c)) : Bool} =
    Equal.trans(Bool,
      FamilyRef.present(Occurrence.At(ast),Lookup.resolve_option(ast,Occurrence.parent(ast,c))),
      FamilyRef.present(Context.DeclId,Occurrence.option_id(ast,Lookup.resolve_option(ast,Occurrence.parent(ast,c)))),
      FamilyRef.present(Context.DeclId,Occurrence.parent(ast,c)),
      present_option_id(ast,Lookup.resolve_option(ast,Occurrence.parent(ast,c))),
      Equal.cong(Maybe<&2,Context.DeclId>,Bool,FamilyRef.present(Context.DeclId),
        Occurrence.option_id(ast,Lookup.resolve_option(ast,Occurrence.parent(ast,c))),Occurrence.parent(ast,c),hp_ids))
  Equal.trans(Recipe.Code,
    Recipe.Code{FamilyRef.kind(Occurrence.At(ast),Lookup.reference(ast,c,Syntax.reference(decl))),
      FamilyRef.present(Occurrence.At(ast),Lookup.resolve_option(ast,Occurrence.parent(ast,c))),
      Syntax.name(decl),Syntax.effective_multiplicity(Syntax.multiplicity(decl))},
    Recipe.Code{Syntax.kind(Syntax.reference(decl)),
      FamilyRef.present(Occurrence.At(ast),Lookup.resolve_option(ast,Occurrence.parent(ast,c))),
      Syntax.name(decl),Syntax.effective_multiplicity(Syntax.multiplicity(decl))},
    Recipe.Code{Syntax.kind(Syntax.reference(decl)),
      FamilyRef.present(Context.DeclId,Occurrence.parent(ast,c)),
      Syntax.name(decl),Syntax.effective_multiplicity(Syntax.multiplicity(decl))},
    Equal.cong(Syntax.DeclKind,Recipe.Code,
      k => Recipe.Code{k,FamilyRef.present(Occurrence.At(ast),Lookup.resolve_option(ast,Occurrence.parent(ast,c))),
        Syntax.name(decl),Syntax.effective_multiplicity(Syntax.multiplicity(decl))},
      FamilyRef.kind(Occurrence.At(ast),Lookup.reference(ast,c,Syntax.reference(decl))),Syntax.kind(Syntax.reference(decl)),hk),
    Equal.cong(Bool,Recipe.Code,
      b => Recipe.Code{Syntax.kind(Syntax.reference(decl)),b,Syntax.name(decl),Syntax.effective_multiplicity(Syntax.multiplicity(decl))},
      FamilyRef.present(Occurrence.At(ast),Lookup.resolve_option(ast,Occurrence.parent(ast,c))),
      FamilyRef.present(Context.DeclId,Occurrence.parent(ast,c)),hp))

# Direct-child inventory and typed head maps (§6.2.2).
# [impl->req~clafer-compile-group-data~1]
type DirectChild<-ast: Traversal.AST, -root_fallback: Occurrence.At(ast), -p: Occurrence.At(ast)> is Data:
  DirectChild{
    +child: Occurrence.At(ast),
    +parent_eq: Family.ParentAt(Occurrence.At(ast),family_code(ast,root_fallback),child,Some{p})
  }

def direct_child_val(-ast: Traversal.AST, -root_fallback: Occurrence.At(ast), -p: Occurrence.At(ast),
    dc: DirectChild<ast,root_fallback,p>) -> Occurrence.At(ast):
  match dc:
    case DirectChild{child,parent_eq}: child

def direct_child_parent(-ast: Traversal.AST, -root_fallback: Occurrence.At(ast), -p: Occurrence.At(ast),
    +dc: DirectChild<ast,root_fallback,p>) ->
    Family.ParentAt(Occurrence.At(ast),family_code(ast,root_fallback),direct_child_val(ast,root_fallback,p,dc),Some{p}):
  match dc:
    case DirectChild{child,parent_eq}: parent_eq

def enabled_of_true(-flag: Bool, h: {flag == True{} : Bool}) -> Slots.Enabled(flag):
  %Equal.sym(Bool,flag,True{},h) : Slots.Enabled(_)
  Unit{}

def head_map_box(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +p: Occurrence.At(ast),
    +c: Occurrence.At(ast),
    hp: Family.ParentAt(Occurrence.At(ast),family_code(ast,root_fallback),c,Some{p})) ->
    Family.Maps(Occurrence.At(ast),family_code(ast,root_fallback),c):
  +hpres: {FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),row_at(ast,c))) == True{} : Bool} =
    Equal.cong(Maybe<&2,Occurrence.At(ast)>,Bool,FamilyRef.present(Occurrence.At(ast)),
      Family.parent(Occurrence.At(ast),row_at(ast,c)),Some{p},hp)
  Family.MapBox{Slots.HeadMap{enabled_of_true(FamilyRef.present(Occurrence.At(ast),Family.parent(Occurrence.At(ast),row_at(ast,c))),hpres)}}

# [impl->req~clafer-compile-group-data~1]
def direct_child_head(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +p: Occurrence.At(ast),
    +dc: DirectChild<ast,root_fallback,p>) ->
    FamOcc.MapId<Occurrence.At(ast),family_code(ast,root_fallback)>:
  match dc:
    case DirectChild{c,hp}:
      +c: Occurrence.At(ast) = c
      FamOcc.Ordinary{c,head_map_box(ast,root_fallback,p,c,hp)}

def direct_child_head_owner(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +p: Occurrence.At(ast),
    +dc: DirectChild<ast,root_fallback,p>) ->
    {FamOcc.owner(Occurrence.At(ast),family_code(ast,root_fallback),direct_child_head(ast,root_fallback,p,dc)) ==
      direct_child_val(ast,root_fallback,p,dc) : Occurrence.At(ast)}:
  match dc:
    case DirectChild{c,hp}: {==}

def shape_source(-V: Data, -E: Data, g: Graph.Shape<V,E>) -> Fn.Code<E,V>:
  match g:
    case Graph.Shape{src,dst}: src

def shape_target(-V: Data, -E: Data, g: Graph.Shape<V,E>) -> Fn.Code<E,V>:
  match g:
    case Graph.Shape{src,dst}: dst

def direct_child_head_source(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +p: Occurrence.At(ast),
    +dc: DirectChild<ast,root_fallback,p>) ->
    Fn.At(FamOcc.MapId<Occurrence.At(ast),family_code(ast,root_fallback)>,Occurrence.At(ast),
      shape_source(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),family_code(ast,root_fallback)>,
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),family_code(ast,root_fallback),roles_code(ast,root_fallback))),
      direct_child_head(ast,root_fallback,p,dc),p):
  match dc:
    case DirectChild{c,hp}:
      +c: Occurrence.At(ast) = c
      +hp: {Lookup.resolve_option(ast,Occurrence.parent(ast,c)) == Some{p} : Maybe<&2,Occurrence.At(ast)>} = hp
      Equal.sym(Occurrence.At(ast),
        FamilyRef.get(Occurrence.At(ast),Lookup.resolve_option(ast,Occurrence.parent(ast,c)),c),p,
        Equal.cong(Maybe<&2,Occurrence.At(ast)>,Occurrence.At(ast),
          m => FamilyRef.get(Occurrence.At(ast),m,c),
          Lookup.resolve_option(ast,Occurrence.parent(ast,c)),Some{p},hp))

def direct_child_head_target(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +p: Occurrence.At(ast),
    +dc: DirectChild<ast,root_fallback,p>) ->
    Fn.At(FamOcc.MapId<Occurrence.At(ast),family_code(ast,root_fallback)>,Occurrence.At(ast),
      shape_target(Occurrence.At(ast),FamOcc.MapId<Occurrence.At(ast),family_code(ast,root_fallback)>,
        Roles.graph(Occurrence.At(ast),Occurrence.At(ast),family_code(ast,root_fallback),roles_code(ast,root_fallback))),
      direct_child_head(ast,root_fallback,p,dc),direct_child_val(ast,root_fallback,p,dc)):
  match dc:
    case DirectChild{c,hp}: {==}

# [proof->req~clafer-compile-group-data~1]
def direct_child_head_injective(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast), +p: Occurrence.At(ast),
    +dc1: DirectChild<ast,root_fallback,p>, +dc2: DirectChild<ast,root_fallback,p>,
    same: {direct_child_head(ast,root_fallback,p,dc1) == direct_child_head(ast,root_fallback,p,dc2) :
      FamOcc.MapId<Occurrence.At(ast),family_code(ast,root_fallback)>}) ->
    {direct_child_val(ast,root_fallback,p,dc1) == direct_child_val(ast,root_fallback,p,dc2) : Occurrence.At(ast)}:
  Equal.trans(Occurrence.At(ast),
    direct_child_val(ast,root_fallback,p,dc1),
    FamOcc.owner(Occurrence.At(ast),family_code(ast,root_fallback),direct_child_head(ast,root_fallback,p,dc1)),
    direct_child_val(ast,root_fallback,p,dc2),
    Equal.sym(Occurrence.At(ast),
      FamOcc.owner(Occurrence.At(ast),family_code(ast,root_fallback),direct_child_head(ast,root_fallback,p,dc1)),
      direct_child_val(ast,root_fallback,p,dc1),
      direct_child_head_owner(ast,root_fallback,p,dc1)),
    Equal.trans(Occurrence.At(ast),
      FamOcc.owner(Occurrence.At(ast),family_code(ast,root_fallback),direct_child_head(ast,root_fallback,p,dc1)),
      FamOcc.owner(Occurrence.At(ast),family_code(ast,root_fallback),direct_child_head(ast,root_fallback,p,dc2)),
      direct_child_val(ast,root_fallback,p,dc2),
      Equal.cong(FamOcc.MapId<Occurrence.At(ast),family_code(ast,root_fallback)>,Occurrence.At(ast),
        FamOcc.owner(Occurrence.At(ast),family_code(ast,root_fallback)),
        direct_child_head(ast,root_fallback,p,dc1),direct_child_head(ast,root_fallback,p,dc2),same),
      direct_child_head_owner(ast,root_fallback,p,dc2)))

# Family.WellFormed helpers.
def mk_root_origin(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +h_root_id: {Lookup.source_id(ast,root_at(ast,root_fallback)) == Traversal.ast_root(ast) : Context.DeclId},
    +c: Occurrence.At(ast),
    pair: ({Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.SyntheticRoot{} : Syntax.Origin} ->
        {Occurrence.id(ast,c) == Traversal.ast_root(ast) : Context.DeclId}) &
      ({Occurrence.id(ast,c) == Traversal.ast_root(ast) : Context.DeclId} ->
        {Syntax.origin(Occurrence.declaration(ast,c)) == Syntax.SyntheticRoot{} : Syntax.Origin})) ->
    ((Family.OriginAt(Occurrence.At(ast),family_code(ast,root_fallback),c,Syntax.SyntheticRoot{}) ->
        {c == root_at(ast,root_fallback) : Occurrence.At(ast)}) &
      ({c == root_at(ast,root_fallback) : Occurrence.At(ast)} ->
        Family.OriginAt(Occurrence.At(ast),family_code(ast,root_fallback),c,Syntax.SyntheticRoot{}))):
  match pair:
    case (to_id,from_id):
      (horig => Lookup.source_id_injective_cert(ast,hnodup,c,root_at(ast,root_fallback),
          Equal.trans(Context.DeclId,Lookup.source_id(ast,c),Traversal.ast_root(ast),
            Lookup.source_id(ast,root_at(ast,root_fallback)),to_id(horig),
            Equal.sym(Context.DeclId,Lookup.source_id(ast,root_at(ast,root_fallback)),Traversal.ast_root(ast),h_root_id))),
       hcr => from_id(Equal.trans(Context.DeclId,Lookup.source_id(ast,c),Lookup.source_id(ast,root_at(ast,root_fallback)),
          Traversal.ast_root(ast),
          Equal.cong(Occurrence.At(ast),Context.DeclId,k => Lookup.source_id(ast,k),c,root_at(ast,root_fallback),hcr),
          h_root_id)))

def mk_root_shape(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    shape: {Occurrence.parent(ast,root_at(ast,root_fallback)) == None{} : Maybe<&2,Context.DeclId>} &
      ({Syntax.reference(Occurrence.declaration(ast,root_at(ast,root_fallback))) == Syntax.BasicReference{} : Syntax.Reference} &
       ({Syntax.super(Occurrence.declaration(ast,root_at(ast,root_fallback))) == None{} : Maybe<&2,Context.DeclId>} &
        {Syntax.abstract(Occurrence.declaration(ast,root_at(ast,root_fallback))) == False{} : Bool}))) ->
    FamWF.RootShape<Occurrence.At(ast),family_code(ast,root_fallback)>:
  match shape:
    case (hp,r1):
      match r1:
        case (hr,r2):
          match r2:
            case (hs,ha):
              +r0: Occurrence.At(ast) = root_at(ast,root_fallback)
              FamWF.RootShape{
                Lookup.resolve_option_of_none(ast,Occurrence.parent(ast,r0),hp),
                Lookup.reference_of_basic(ast,r0,Syntax.reference(Occurrence.declaration(ast,r0)),hr),
                Lookup.resolve_option_of_none(ast,Syntax.super(Occurrence.declaration(ast,r0)),hs),
                ha
              }

def mk_prim_shape(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +h_root_id: {Lookup.source_id(ast,root_at(ast,root_fallback)) == Traversal.ast_root(ast) : Context.DeclId},
    +c: Occurrence.At(ast), +d: Syntax.PrimitiveDomain,
    clause: CompileInput.PrimClauseAt(Traversal.ast_root(ast),Occurrence.entry(ast,c),d)) ->
    FamWF.PrimitiveShape<Occurrence.At(ast),family_code(ast,root_fallback),c>:
  match clause:
    case (hp,r1):
      match r1:
        case (hr,r2):
          match r2:
            case (hs,hn):
              +r0: Occurrence.At(ast) = root_at(ast,root_fallback)
              +hp_r0: {Occurrence.parent(ast,c) == Some{Lookup.source_id(ast,r0)} : Maybe<&2,Context.DeclId>} =
                Equal.trans(Maybe<&2,Context.DeclId>,Occurrence.parent(ast,c),Some{Traversal.ast_root(ast)},
                  Some{Lookup.source_id(ast,r0)},hp,
                  Equal.cong(Context.DeclId,Maybe<&2,Context.DeclId>,x => Some{x},
                    Traversal.ast_root(ast),Lookup.source_id(ast,r0),
                    Equal.sym(Context.DeclId,Lookup.source_id(ast,r0),Traversal.ast_root(ast),h_root_id)))
              FamWF.PrimitiveShape{
                parent_id_to_eq(ast,root_fallback,hnodup,c,r0,hp_r0),
                Lookup.reference_of_basic(ast,c,Syntax.reference(Occurrence.declaration(ast,c)),hr),
                Lookup.resolve_option_of_none(ast,Syntax.super(Occurrence.declaration(ast,c)),hs)
              }

def transport_can_extend(-k1: Syntax.DeclKind, -k2: Syntax.DeclKind, -f1: Syntax.DeclKind, -f2: Syntax.DeclKind,
    e1: {f1 == k1 : Syntax.DeclKind}, e2: {f2 == k2 : Syntax.DeclKind},
    ext: Kinds.CanExtend(k1,k2)) -> Kinds.CanExtend(f1,f2):
  %Equal.sym(Syntax.DeclKind,f1,k1,e1) : Kinds.CanExtend(_,f2)
  %Equal.sym(Syntax.DeclKind,f2,k2,e2) : Kinds.CanExtend(k1,_)
  ext

def mk_super_rank(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    ranked: Facts.Ranked<ast>) ->
    FamRank.Ranked<Occurrence.At(ast),Family.supers(Occurrence.At(ast),family_code(ast,root_fallback))>:
  match ranked:
    case Facts.Ranked{table,super_facts}:
      FamRank.Ranked{
        Fn.Code{c => ValRank.value(table,Lookup.source_id(ast,c))},
        c => (ValRank.value(table,Lookup.source_id(ast,c)),{==}),
        c => s => hs => FamRank.Strict{
          Facts.super_lower(ast,table,c,s,super_facts,super_eq_to_id(ast,root_fallback,c,s,hs))
        }
      }

type CertifiedFamily<-ast: Traversal.AST, -root_fallback: Occurrence.At(ast)> is Type:
  CertifiedFamily{
    +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool},
    +hprim: {CompileInput.prim_shapes_ok(Traversal.ast_root(ast),Traversal.ast_entries(ast)) == True{} : Bool},
    +root_occ: Occurrence.At(ast),
    +root_id_eq: {Occurrence.id(ast,root_occ) == Traversal.ast_root(ast) : Context.DeclId},
    well_formed: FamWF.WellFormed<Occurrence.At(ast),family_code(ast,root_fallback)>,
    constraints_resolved: @+i: Occurrence.At(ast) -> @+j: Occurrence.Constraints(ast,i) ->
      {Context.constraint_context(Occurrence.constraint(ast,i,j)) == Occurrence.id(ast,i) : Context.DeclId} &
      SyntaxResolution.Resolved(value => Occurrence.Known(ast,value),Occurrence.constraint(ast,i,j))
  }

# [proof->req~clafer-compile-contract~1]
def certify_family(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    valid: WellFormed.WellFormed<ast>) -> CertifiedFamily<ast,root_fallback>:
  match valid:
    case WellFormed.WellFormed{unique_ids,root_exists,root_origin,root_shape,parent_exists,parent_depth,parentless_abstract,nested_abstract,primitive_shape,unique_domains,targets_resolved,supers_resolved,inheritance_kind,inheritance_parent,inheritance_rank,valid_bounds,defaults,constraints_resolved}:
      match root_exists:
        case (rw,hrw):
          +rw: Occurrence.At(ast) = rw
          +hrw: {Occurrence.id(ast,rw) == Traversal.ast_root(ast) : Context.DeclId} = hrw
          +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool} =
            Lookup.certify_nodup_ids(Traversal.ast_entries(ast),unique_ids)
          +hprim: {CompileInput.prim_shapes_ok(Traversal.ast_root(ast),Traversal.ast_entries(ast)) == True{} : Bool} =
            CompileInput.certify_prim_shapes(ast,primitive_shape)
          +r0: Occurrence.At(ast) = root_at(ast,root_fallback)
          +h_root_id: {Lookup.source_id(ast,r0) == Traversal.ast_root(ast) : Context.DeclId} =
            Lookup.find_or_known_id(Traversal.ast_entries(ast),Traversal.ast_root(ast),root_fallback,rw,hrw)
          CertifiedFamily{
            hnodup,
            hprim,
            rw,
            hrw,
            FamWF.WellFormed{
              c => mk_root_origin(ast,root_fallback,hnodup,h_root_id,c,root_origin(c)),
              mk_root_shape(ast,root_fallback,root_shape(r0,h_root_id)),
              c => d => horig => mk_prim_shape(ast,root_fallback,hnodup,h_root_id,c,d,
                CompileInput.prim_clause_at(ast,hprim,c,d,horig)),
              c => c2 => d => hc => hc2 =>
                Lookup.source_id_injective_cert(ast,hnodup,c,c2,
                  Equal.cong(Traversal.Located,Context.DeclId,Lookup.entry_id,
                    Occurrence.entry(ast,c),Occurrence.entry(ast,c2),unique_domains(c,c2,d,hc,hc2))),
              c => hp_none => hne_root =>
                parentless_abstract(c,
                  Lookup.resolve_option_to_none(ast,hnodup,Occurrence.parent(ast,c),
                    pid => hpid => parent_exists(c,pid,hpid),hp_none),
                  hid_eq => hne_root(Lookup.source_id_injective_cert(ast,hnodup,c,r0,
                    Equal.trans(Context.DeclId,Lookup.source_id(ast,c),Traversal.ast_root(ast),Lookup.source_id(ast,r0),
                      hid_eq,Equal.sym(Context.DeclId,Lookup.source_id(ast,r0),Traversal.ast_root(ast),h_root_id))))),
              c => p => hp_some => habs =>
                nested_abstract(c,p,parent_eq_to_id(ast,root_fallback,c,p,hp_some),habs),
              c => s => hs_some =>
                transport_can_extend(
                  Syntax.kind(Syntax.reference(Occurrence.declaration(ast,c))),
                  Syntax.kind(Syntax.reference(Occurrence.declaration(ast,s))),
                  FamilyRef.kind(Occurrence.At(ast),Lookup.reference(ast,c,Syntax.reference(Occurrence.declaration(ast,c)))),
                  FamilyRef.kind(Occurrence.At(ast),Lookup.reference(ast,s,Syntax.reference(Occurrence.declaration(ast,s)))),
                  Lookup.reference_kind(ast,c,Syntax.reference(Occurrence.declaration(ast,c))),
                  Lookup.reference_kind(ast,s,Syntax.reference(Occurrence.declaration(ast,s))),
                  inheritance_kind(c,s,super_eq_to_id(ast,root_fallback,c,s,hs_some))),
              c => s => hs_some => hsp_not_none =>
                Equal.cong(Maybe<&2,Context.DeclId>,Maybe<&2,Occurrence.At(ast)>,
                  m => Lookup.resolve_option(ast,m),
                  Occurrence.parent(ast,c),Occurrence.parent(ast,s),
                  inheritance_parent(c,s,super_eq_to_id(ast,root_fallback,c,s,hs_some),
                    hsp_none => hsp_not_none(Lookup.resolve_option_of_none(ast,Occurrence.parent(ast,s),hsp_none)))),
              FamRank.Ranked{
                Fn.Code{c => Occurrence.depth(ast,c)},
                c => (Occurrence.depth(ast,c),{==}),
                c => p => hp => FamRank.Strict{
                  Facts.parent_lower(ast,c,p,parent_depth,parent_eq_to_id(ast,root_fallback,c,p,hp))
                }
              },
              mk_super_rank(ast,root_fallback,inheritance_rank),
              c => Family.ValidBounds{
                first_valid_range(
                  Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,c))),
                  Defaults.group_range(Syntax.effective_group(Syntax.group(Occurrence.declaration(ast,c)))),
                  valid_bounds(c))
              }
            },
            constraints_resolved
          }

def certified_wf(-ast: Traversal.AST, -root_fallback: Occurrence.At(ast),
    cert: CertifiedFamily<ast,root_fallback>) ->
    FamWF.WellFormed<Occurrence.At(ast),family_code(ast,root_fallback)>:
  match cert:
    case CertifiedFamily{hnodup,hprim,rw,hrw,wf,cr}: wf

# [proof->req~clafer-compile-contract~1]
def family_well_formed(+ast: Traversal.AST, +root_fallback: Occurrence.At(ast),
    valid: WellFormed.WellFormed<ast>) ->
    FamWF.WellFormed<Occurrence.At(ast),family_code(ast,root_fallback)>:
  certified_wf(ast,root_fallback,certify_family(ast,root_fallback,valid))
