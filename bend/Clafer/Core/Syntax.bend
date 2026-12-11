import Base
import ../../Common/Logic.bend as Logic
import ../../Common/Nat.bend as NatLib
import ../../Common/List.bend as ListLib
import ../../FormalCD/Diagram.bend as Diagram

# Finite resolved Clafer 2014 syntax, adopted child-default policy,
# AST well-formedness, Compile input prevalidation, and individual Shapes
# (SoSyM §§5.2–5.5, §6.2.2–6.2.4, Figure 16, Table 4, Appendix 3).

# ---------------------------------------------------------------------------
# Generic Maybe / List helpers
# ---------------------------------------------------------------------------

def maybe_is_some(-A: Data, +m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}: False{}
    case Some{_}: True{}

def maybe_is_none(-A: Data, +m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}: True{}
    case Some{_}: False{}

def maybe_nat_eq(+a: Maybe<&2, Nat>, +b: Maybe<&2, Nat>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case None{} Some{_}: False{}
    case Some{_} None{}: False{}
    case Some{x} Some{y}: NatLib.nat_eq(x, y)

# ---------------------------------------------------------------------------
# Kinds, references, group cardinalities, primitive domains, origins
# ---------------------------------------------------------------------------

# [impl->req~clafer-resolved-syntax~1]
type ClaferKind is Data:
  Basic{}
  RefSet{}
  RefBag{}

def kind_eq(+a: ClaferKind, +b: ClaferKind) -> Bool:
  match a b:
    case Basic{} Basic{}: True{}
    case RefSet{} RefSet{}: True{}
    case RefBag{} RefBag{}: True{}
    case _ _: False{}

def kind_is_basic(+k: ClaferKind) -> Bool:
  match k:
    case Basic{}: True{}
    case RefSet{}: False{}
    case RefBag{}: False{}

# SoSyM §5.5: basic cannot specialize reference; bag cannot specialize set.
# [impl->req~clafer-resolved-syntax~1]
def can_extend_bool(+sub: ClaferKind, +sup: ClaferKind) -> Bool:
  match sub sup:
    case Basic{} Basic{}: True{}
    case Basic{} RefSet{}: False{}
    case Basic{} RefBag{}: False{}
    case RefSet{} Basic{}: True{}
    case RefSet{} RefSet{}: True{}
    case RefSet{} RefBag{}: True{}
    case RefBag{} Basic{}: True{}
    case RefBag{} RefSet{}: False{}
    case RefBag{} RefBag{}: True{}

# [proof->req~clafer-resolved-syntax~1]
def can_extend_basic_only_basic(+sup: ClaferKind,
    h: {can_extend_bool(Basic{}, sup) == True{} : Bool}) -> {sup == Basic{} : ClaferKind}:
  match sup:
    case Basic{}: {==}
    case RefSet{}: Logic.false_eq_true_absurd(h, {RefSet{} == Basic{} : ClaferKind})
    case RefBag{}: Logic.false_eq_true_absurd(h, {RefBag{} == Basic{} : ClaferKind})

# [impl->req~clafer-resolved-syntax~1]
type Reference is Data:
  BasicRef{}
  SetRef{+tgt: Nat}
  BagRef{+tgt: Nat}

def ref_kind(+r: Reference) -> ClaferKind:
  match r:
    case BasicRef{}: Basic{}
    case SetRef{_}: RefSet{}
    case BagRef{_}: RefBag{}

def ref_target(+r: Reference) -> Maybe<&2, Nat>:
  match r:
    case BasicRef{}: None{}
    case SetRef{t}: Some{t}
    case BagRef{t}: Some{t}

def ref_is_basic(+r: Reference) -> Bool:
  match r:
    case BasicRef{}: True{}
    case SetRef{_}: False{}
    case BagRef{_}: False{}

# [impl->req~clafer-resolved-syntax~1]
type GroupCard is Data:
  GBounds{+r: NatLib.Range}
  GXor{}
  GOr{}
  GMux{}
  GOpt{}

def group_card_eq(+a: GroupCard, +b: GroupCard) -> Bool:
  match a b:
    case GBounds{r1} GBounds{r2}: NatLib.range_eq(r1, r2)
    case GXor{} GXor{}: True{}
    case GOr{} GOr{}: True{}
    case GMux{} GMux{}: True{}
    case GOpt{} GOpt{}: True{}
    case _ _: False{}

# [impl->req~clafer-resolved-syntax~1]
def group_card_range(+g: GroupCard) -> NatLib.Range:
  match g:
    case GBounds{r}: r
    case GXor{}: NatLib.mandatory()
    case GOr{}: NatLib.Range{1n, NatLib.Unbounded{}}
    case GMux{}: NatLib.optional()
    case GOpt{}: NatLib.unrestricted()

# Adopted evolution of Appendix 3 defaults: every group except numeric 0..*
# makes children optional (0..1); numeric 0..* makes children mandatory (1..1).
# [impl->req~clafer-resolved-syntax~1]
def group_card_child_default(+g: GroupCard) -> NatLib.Range:
  match g:
    case GBounds{NatLib.Range{0n, NatLib.Unbounded{}}}: NatLib.mandatory()
    case GBounds{_}: NatLib.optional()
    case GXor{}: NatLib.optional()
    case GOr{}: NatLib.optional()
    case GMux{}: NatLib.optional()
    case GOpt{}: NatLib.optional()

# Keyword `opt` has the same range as numeric `0..*`, but a distinct child default.
# [proof->req~clafer-resolved-syntax~1]
def opt_child_default_differs() ->
    Logic.And(
      {group_card_range(GOpt{}) == group_card_range(GBounds{NatLib.unrestricted()}) : NatLib.Range},
      {NatLib.range_eq(group_card_child_default(GOpt{}),
         group_card_child_default(GBounds{NatLib.unrestricted()})) == False{} : Bool}):
  ({==}, {==})

# [impl->req~clafer-resolved-syntax~1]
type PrimitiveDomain is Data:
  PInt{}
  PString{}
  PBool{}

def prim_domain_name(+d: PrimitiveDomain) -> String:
  match d:
    case PInt{}: "int"
    case PString{}: "string"
    case PBool{}: "bool"

def prim_domain_eq(+a: PrimitiveDomain, +b: PrimitiveDomain) -> Bool:
  match a b:
    case PInt{} PInt{}: True{}
    case PString{} PString{}: True{}
    case PBool{} PBool{}: True{}
    case _ _: False{}

# Table 8 reserved MCS class names ("Sing", "int", "string", "bool").
# [impl->req~clafer-compile-contract~1]
def predefined_string_bool(+s: String) -> Bool:
  Bool.or(ListLib.str_eq(s, "Sing"),
    Bool.or(ListLib.str_eq(s, "int"),
      Bool.or(ListLib.str_eq(s, "string"), ListLib.str_eq(s, "bool"))))

# [impl->req~clafer-resolved-syntax~1]
type Origin is Data:
  SyntheticRoot{}
  Primitive{+dom: PrimitiveDomain}
  User{}

def origin_eq(+a: Origin, +b: Origin) -> Bool:
  match a b:
    case SyntheticRoot{} SyntheticRoot{}: True{}
    case Primitive{d1} Primitive{d2}: prim_domain_eq(d1, d2)
    case User{} User{}: True{}
    case _ _: False{}

def origin_is_root(+o: Origin) -> Bool:
  match o:
    case SyntheticRoot{}: True{}
    case Primitive{_}: False{}
    case User{}: False{}

def origin_is_user(+o: Origin) -> Bool:
  match o:
    case SyntheticRoot{}: False{}
    case Primitive{_}: False{}
    case User{}: True{}

# ---------------------------------------------------------------------------
# Multiplicities, constraint boundaries, declarations, trees, forests, AST
# ---------------------------------------------------------------------------

# [impl->req~clafer-resolved-syntax~1]
type Multiplicity is Data:
  Multiplicity{+authored: Maybe<&2, NatLib.Range>, +effective: NatLib.Range}

def mult_authored(m: Multiplicity) -> Maybe<&2, NatLib.Range>:
  match m:
    case Multiplicity{a, _}: a

def mult_effective(m: Multiplicity) -> NatLib.Range:
  match m:
    case Multiplicity{_, e}: e

def default_multiplicity() -> Multiplicity:
  Multiplicity{None{}, NatLib.mandatory()}

# Retains keyword provenance when inheriting a group at the resolved boundary.
# [impl->req~clafer-resolved-syntax~1]
type GroupMultiplicity is Data:
  GroupMultiplicity{+authored: Maybe<&2, GroupCard>, +effective: GroupCard}

def group_authored(g: GroupMultiplicity) -> Maybe<&2, GroupCard>:
  match g:
    case GroupMultiplicity{a, _}: a

def group_effective(g: GroupMultiplicity) -> GroupCard:
  match g:
    case GroupMultiplicity{_, e}: e

def group_effective_range(g: GroupMultiplicity) -> NatLib.Range:
  group_card_range(group_effective(g))

def default_group_multiplicity() -> GroupMultiplicity:
  GroupMultiplicity{None{}, GBounds{NatLib.unrestricted()}}

# Resolved constraint boundary seam (SoSyM §6.2.2, Figure 22, Appendix D.2).
# [impl->req~clafer-constraint-boundary~1]
type Binder is Data:
  Binder{+id: Nat, +name: String, +domain_occurrences: List<&2, Nat>}

def binder_id(b: Binder) -> Nat:
  match b:
    case Binder{i, _, _}: i

def binder_name(b: Binder) -> String:
  match b:
    case Binder{_, nm, _}: nm

def binder_domains(b: Binder) -> List<&2, Nat>:
  match b:
    case Binder{_, _, doms}: doms

# [impl->req~clafer-constraint-boundary~1]
type ConstraintBoundary is Data:
  ConstraintBoundary{
    +id: Nat,
    +context: Nat,
    +binders: List<&2, Binder>,
    +classes: List<&2, Nat>,
    +map_count: Nat
  }

def cb_id(c: ConstraintBoundary) -> Nat:
  match c:
    case ConstraintBoundary{i, _, _, _, _}: i

def cb_context(c: ConstraintBoundary) -> Nat:
  match c:
    case ConstraintBoundary{_, ctx, _, _, _}: ctx

def cb_binders(c: ConstraintBoundary) -> List<&2, Binder>:
  match c:
    case ConstraintBoundary{_, _, bs, _, _}: bs

def cb_classes(c: ConstraintBoundary) -> List<&2, Nat>:
  match c:
    case ConstraintBoundary{_, _, _, cs, _}: cs

def cb_map_count(c: ConstraintBoundary) -> Nat:
  match c:
    case ConstraintBoundary{_, _, _, _, mc}: mc

def all_nat_mem(+known: List<&2, Nat>, +xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}: True{}
    case h <> t: Bool.and(ListLib.mem_nat(h, known), all_nat_mem(known, t))

def binder_ids(+bs: List<&2, Binder>) -> List<&2, Nat>:
  match bs:
    case Nil{}: Nil{}
    case b <> t: binder_id(b) <> binder_ids(t)

def all_binders_resolved(+known: List<&2, Nat>, +bs: List<&2, Binder>) -> Bool:
  match bs:
    case Nil{}: True{}
    case b <> t:
      Bool.and(all_nat_mem(known, binder_domains(b)), all_binders_resolved(known, t))

# [impl->req~clafer-constraint-boundary~1]
def constraint_boundary_resolved_bool(+known: List<&2, Nat>, +cb: ConstraintBoundary) -> Bool:
  Bool.and(
    ListLib.mem_nat(cb_context(cb), known),
    Bool.and(
      all_nat_mem(known, cb_classes(cb)),
      Bool.and(
        ListLib.nodup_nat(binder_ids(cb_binders(cb))),
        all_binders_resolved(known, cb_binders(cb)))))

# [proof->req~clafer-constraint-boundary~1]
def constraint_boundary_resolved_context(+known: List<&2, Nat>, +cb: ConstraintBoundary,
    h: {constraint_boundary_resolved_bool(known, cb) == True{} : Bool}) ->
    {ListLib.mem_nat(cb_context(cb), known) == True{} : Bool}:
  Logic.and_left(
    ListLib.mem_nat(cb_context(cb), known),
    Bool.and(
      all_nat_mem(known, cb_classes(cb)),
      Bool.and(
        ListLib.nodup_nat(binder_ids(cb_binders(cb))),
        all_binders_resolved(known, cb_binders(cb)))),
    h)

# [impl->req~clafer-resolved-syntax~1]
type Declaration is Data:
  Declaration{
    +id: Nat,
    +name: String,
    +origin: Origin,
    +reference: Reference,
    +super: Maybe<&2, Nat>,
    +authored_abstract: Bool,
    +is_abstract: Bool,
    +multiplicity: Multiplicity,
    +group: GroupMultiplicity,
    +constraints: List<&2, ConstraintBoundary>
  }

def decl_id(d: Declaration) -> Nat:
  match d:
    case Declaration{i, _, _, _, _, _, _, _, _, _}: i

def decl_name(d: Declaration) -> String:
  match d:
    case Declaration{_, nm, _, _, _, _, _, _, _, _}: nm

def decl_origin(d: Declaration) -> Origin:
  match d:
    case Declaration{_, _, o, _, _, _, _, _, _, _}: o

def decl_reference(d: Declaration) -> Reference:
  match d:
    case Declaration{_, _, _, r, _, _, _, _, _, _}: r

def decl_super(d: Declaration) -> Maybe<&2, Nat>:
  match d:
    case Declaration{_, _, _, _, s, _, _, _, _, _}: s

def decl_authored_abstract(d: Declaration) -> Bool:
  match d:
    case Declaration{_, _, _, _, _, aa, _, _, _, _}: aa

def decl_is_abstract(d: Declaration) -> Bool:
  match d:
    case Declaration{_, _, _, _, _, _, ia, _, _, _}: ia

def decl_multiplicity(d: Declaration) -> Multiplicity:
  match d:
    case Declaration{_, _, _, _, _, _, _, m, _, _}: m

def decl_group(d: Declaration) -> GroupMultiplicity:
  match d:
    case Declaration{_, _, _, _, _, _, _, _, g, _}: g

def decl_constraints(d: Declaration) -> List<&2, ConstraintBoundary>:
  match d:
    case Declaration{_, _, _, _, _, _, _, _, _, cs}: cs

# [impl->req~clafer-resolved-syntax~1]
type Located is Data:
  Located{+decl: Declaration, +parent: Maybe<&2, Nat>, +depth: Nat}

def loc_decl(l: Located) -> Declaration:
  match l:
    case Located{d, _, _}: d

def loc_parent(l: Located) -> Maybe<&2, Nat>:
  match l:
    case Located{_, p, _}: p

def loc_depth(l: Located) -> Nat:
  match l:
    case Located{_, _, dp}: dp

# Structural containment trees/forests; references and supers are never followed.
# [impl->req~clafer-finite-traversal~1]
type Forest is Data:
  FNil{}
  FCons{+head: Tree, +tail: Forest}

# [impl->req~clafer-finite-traversal~1]
type Tree is Data:
  TNode{+decl: Declaration, +children: Forest}

def forest_of_list(+ts: List<&2, Tree>) -> Forest:
  match ts:
    case Nil{}: FNil{}
    case t <> rest: FCons{t, forest_of_list(rest)}

def branch(+d: Declaration, +children: List<&2, Tree>) -> Tree:
  TNode{d, forest_of_list(children)}

# [impl->req~clafer-resolved-syntax~1]
type AST is Data:
  AST{+root: Nat, +trees: List<&2, Tree>}

def ast_root(a: AST) -> Nat:
  match a:
    case AST{r, _}: r

def ast_trees(a: AST) -> List<&2, Tree>:
  match a:
    case AST{_, ts}: ts

# [impl->req~clafer-finite-traversal~1]
def forest_entries(+fs: Forest, +parent: Maybe<&2, Nat>, +depth: Nat) -> List<&2, Located>:
  match fs:
    case FNil{}: Nil{}
    case FCons{TNode{d, cs}, rest}:
      List.append(&2, Located,
        Located{d, parent, depth} <> forest_entries(cs, Some{decl_id(d)}, 1n+depth),
        forest_entries(rest, parent, depth))

def tree_entries(+t: Tree, +parent: Maybe<&2, Nat>, +depth: Nat) -> List<&2, Located>:
  forest_entries(FCons{t, FNil{}}, parent, depth)

# [impl->req~clafer-finite-traversal~1]
def ast_entries(+a: AST) -> List<&2, Located>:
  forest_entries(forest_of_list(ast_trees(a)), None{}, 0n)

# [proof->req~clafer-finite-traversal~1]
def tree_entries_starts_with_node(+d: Declaration, +cs: Forest,
    +parent: Maybe<&2, Nat>, +depth: Nat) ->
    {tree_entries(TNode{d, cs}, parent, depth) ==
     Located{d, parent, depth} <> forest_entries(cs, Some{decl_id(d)}, 1n+depth) :
     List<&2, Located>}:
  Equal.cong(List<&2, Located>, List<&2, Located>,
    rest => Located{d, parent, depth} <> rest,
    List.append(&2, Located, forest_entries(cs, Some{decl_id(d)}, 1n+depth), Nil{}),
    forest_entries(cs, Some{decl_id(d)}, 1n+depth),
    ListLib.append_nil_r(Located, forest_entries(cs, Some{decl_id(d)}, 1n+depth)))

# ---------------------------------------------------------------------------
# Defaulting consistency, AST well-formedness, and Compile input prevalidation
# ---------------------------------------------------------------------------

def expected_group_fallback(+super: Maybe<&2, Declaration>) -> GroupCard:
  match super:
    case None{}: GBounds{NatLib.unrestricted()}
    case Some{s}: group_effective(decl_group(s))

def expected_group(+authored: Maybe<&2, GroupCard>,
    +super: Maybe<&2, Declaration>) -> GroupCard:
  match authored:
    case None{}: expected_group_fallback(super)
    case Some{g}: g

def expected_mult_fallback(+parent: Maybe<&2, Declaration>) -> NatLib.Range:
  match parent:
    case None{}: NatLib.mandatory()
    case Some{p}: group_card_child_default(group_effective(decl_group(p)))

def expected_mult(+authored: Maybe<&2, NatLib.Range>,
    +parent: Maybe<&2, Declaration>) -> NatLib.Range:
  match authored:
    case None{}: expected_mult_fallback(parent)
    case Some{r}: r

def parent_is_abstract(+parent: Maybe<&2, Declaration>) -> Bool:
  match parent:
    case None{}: False{}
    case Some{p}: decl_is_abstract(p)

# Consistency for already defaulted input under the adopted child-default policy.
# [impl->req~clafer-input-wellformedness~1]
def defaults_ok_bool(+d: Declaration,
    +parent: Maybe<&2, Declaration>,
    +super: Maybe<&2, Declaration>) -> Bool:
  Bool.and(
    group_card_eq(
      group_effective(decl_group(d)),
      expected_group(group_authored(decl_group(d)), super)),
    Bool.and(
      NatLib.range_eq(
        mult_effective(decl_multiplicity(d)),
        expected_mult(mult_authored(decl_multiplicity(d)), parent)),
      Logic.bool_eq(
        decl_is_abstract(d),
        Bool.or(decl_authored_abstract(d), parent_is_abstract(parent)))))

def entry_ids(+xs: List<&2, Located>) -> List<&2, Nat>:
  match xs:
    case Nil{}: Nil{}
    case l <> t: decl_id(loc_decl(l)) <> entry_ids(t)

def lookup_step(+hit: Bool, +l: Located, +rest: Maybe<&2, Located>) -> Maybe<&2, Located>:
  match hit:
    case True{}: Some{l}
    case False{}: rest

def lookup_entry(+entries: List<&2, Located>, +id: Nat) -> Maybe<&2, Located>:
  match entries:
    case Nil{}: None{}
    case l <> t: lookup_step(NatLib.nat_eq(decl_id(loc_decl(l)), id), l, lookup_entry(t, id))

def maybe_loc_decl(+ml: Maybe<&2, Located>) -> Maybe<&2, Declaration>:
  match ml:
    case None{}: None{}
    case Some{l}: Some{loc_decl(l)}

def lookup_decl_opt(+entries: List<&2, Located>, +oid: Maybe<&2, Nat>) -> Maybe<&2, Declaration>:
  match oid:
    case None{}: None{}
    case Some{id}: maybe_loc_decl(lookup_entry(entries, id))

def root_shape_ok(+root_id: Nat, +l: Located) -> Bool:
  Logic.imp_bool(
    NatLib.nat_eq(decl_id(loc_decl(l)), root_id),
    Bool.and(
      maybe_is_none(Nat, loc_parent(l)),
      Bool.and(
        ref_is_basic(decl_reference(loc_decl(l))),
        Bool.and(
          maybe_is_none(Nat, decl_super(loc_decl(l))),
          Bool.not(decl_is_abstract(loc_decl(l)))))))

def parent_ok_found(+l: Located, +mpl: Maybe<&2, Located>) -> Bool:
  match mpl:
    case None{}: False{}
    case Some{pl}:
      Bool.and(
        NatLib.is_lt(loc_depth(pl), loc_depth(l)),
        Logic.imp_bool(decl_is_abstract(loc_decl(l)), decl_is_abstract(loc_decl(pl))))

def parent_ok_match(+entries: List<&2, Located>, +l: Located, +mp: Maybe<&2, Nat>) -> Bool:
  match mp:
    case None{}: True{}
    case Some{pid}: parent_ok_found(l, lookup_entry(entries, pid))

def parentless_abstract_ok(+root_id: Nat, +l: Located) -> Bool:
  Logic.imp_bool(
    Bool.and(maybe_is_none(Nat, loc_parent(l)),
      Bool.not(NatLib.nat_eq(decl_id(loc_decl(l)), root_id))),
    decl_is_abstract(loc_decl(l)))

def prim_shape_ok_match(+root_id: Nat, +l: Located, +o: Origin) -> Bool:
  match o:
    case SyntheticRoot{}: True{}
    case User{}: True{}
    case Primitive{dom}:
      Bool.and(
        maybe_nat_eq(loc_parent(l), Some{root_id}),
        Bool.and(
          ref_is_basic(decl_reference(loc_decl(l))),
          Bool.and(
            maybe_is_none(Nat, decl_super(loc_decl(l))),
            ListLib.str_eq(decl_name(loc_decl(l)), prim_domain_name(dom)))))

def target_resolved_ok(+known: List<&2, Nat>, +mt: Maybe<&2, Nat>) -> Bool:
  match mt:
    case None{}: True{}
    case Some{t}: ListLib.mem_nat(t, known)

def super_parent_ok(+lp: Maybe<&2, Nat>, +sp: Maybe<&2, Nat>) -> Bool:
  match sp:
    case None{}: True{}
    case Some{p}: maybe_nat_eq(lp, Some{p})

def super_ok_found(+l: Located, +msl: Maybe<&2, Located>) -> Bool:
  match msl:
    case None{}: False{}
    case Some{sl}:
      Bool.and(
        can_extend_bool(
          ref_kind(decl_reference(loc_decl(l))),
          ref_kind(decl_reference(loc_decl(sl)))),
        super_parent_ok(loc_parent(l), loc_parent(sl)))

def super_ok_match(+entries: List<&2, Located>, +l: Located, +ms: Maybe<&2, Nat>) -> Bool:
  match ms:
    case None{}: True{}
    case Some{sid}: super_ok_found(l, lookup_entry(entries, sid))

def super_next_opt(+ml: Maybe<&2, Located>) -> Maybe<&2, Maybe<&2, Nat>>:
  match ml:
    case None{}: None{}
    case Some{l}: Some{decl_super(loc_decl(l))}

def super_acyclic_from(+entries: List<&2, Located>, +fuel: Nat,
    +state: Maybe<&2, Maybe<&2, Nat>>) -> Bool:
  match fuel:
    case 0n:
      match state:
        case None{}: False{}
        case Some{oid}: maybe_is_none(Nat, oid)
    case 1n+p:
      match state:
        case None{}: False{}
        case Some{None{}}: True{}
        case Some{Some{id}}: super_acyclic_from(entries, p, super_next_opt(lookup_entry(entries, id)))

def domain_match_ok(+id0: Nat, +d0: PrimitiveDomain, +id1: Nat, +o1: Origin) -> Bool:
  match o1:
    case Primitive{d1}: Logic.imp_bool(prim_domain_eq(d0, d1), NatLib.nat_eq(id0, id1))
    case _: True{}

def unique_domain_against(+id0: Nat, +d0: PrimitiveDomain, +xs: List<&2, Located>) -> Bool:
  match xs:
    case Nil{}: True{}
    case l <> t:
      Bool.and(
        domain_match_ok(id0, d0, decl_id(loc_decl(l)), decl_origin(loc_decl(l))),
        unique_domain_against(id0, d0, t))

def unique_domain_for_entry(+all: List<&2, Located>, +id0: Nat, +o0: Origin) -> Bool:
  match o0:
    case Primitive{d0}: unique_domain_against(id0, d0, all)
    case _: True{}

def unique_domains_ok(+all: List<&2, Located>, +xs: List<&2, Located>) -> Bool:
  match xs:
    case Nil{}: True{}
    case l <> t:
      Bool.and(
        unique_domain_for_entry(all, decl_id(loc_decl(l)), decl_origin(loc_decl(l))),
        unique_domains_ok(all, t))

def constraints_resolved_ok(+known: List<&2, Nat>, +ctx_id: Nat,
    +cs: List<&2, ConstraintBoundary>) -> Bool:
  match cs:
    case Nil{}: True{}
    case cb <> t:
      Bool.and(
        Bool.and(
          NatLib.nat_eq(cb_context(cb), ctx_id),
          constraint_boundary_resolved_bool(known, cb)),
        constraints_resolved_ok(known, ctx_id, t))

def entry_wf_ok(+root_id: Nat, +all: List<&2, Located>, +known: List<&2, Nat>,
    +n: Nat, +l: Located) -> Bool:
  +d: Declaration = loc_decl(l)
  +id: Nat = decl_id(d)
  +o: Origin = decl_origin(d)
  +mp: Maybe<&2, Nat> = loc_parent(l)
  +ms: Maybe<&2, Nat> = decl_super(d)
  Bool.and(Logic.bool_eq(origin_is_root(o), NatLib.nat_eq(id, root_id)),
    Bool.and(root_shape_ok(root_id, l),
      Bool.and(parent_ok_match(all, l, mp),
        Bool.and(parentless_abstract_ok(root_id, l),
          Bool.and(prim_shape_ok_match(root_id, l, o),
            Bool.and(target_resolved_ok(known, ref_target(decl_reference(d))),
              Bool.and(super_ok_match(all, l, ms),
                Bool.and(super_acyclic_from(all, n, Some{Some{id}}),
                  Bool.and(NatLib.valid_range_bool(mult_effective(decl_multiplicity(d))),
                    Bool.and(NatLib.valid_range_bool(group_effective_range(decl_group(d))),
                      Bool.and(
                        Logic.imp_bool(origin_is_user(o),
                          defaults_ok_bool(d, lookup_decl_opt(all, mp), lookup_decl_opt(all, ms))),
                        constraints_resolved_ok(known, id, decl_constraints(d)))))))))))))

def all_entries_wf_ok(+root_id: Nat, +all: List<&2, Located>, +known: List<&2, Nat>,
    +n: Nat, +xs: List<&2, Located>) -> Bool:
  match xs:
    case Nil{}: True{}
    case l <> t:
      Bool.and(entry_wf_ok(root_id, all, known, n, l),
        all_entries_wf_ok(root_id, all, known, n, t))

def ast_wf_on(+root_id: Nat, +entries: List<&2, Located>, +known: List<&2, Nat>) -> Bool:
  Bool.and(
    ListLib.nodup_nat(known),
    Bool.and(
      ListLib.mem_nat(root_id, known),
      Bool.and(
        unique_domains_ok(entries, entries),
        all_entries_wf_ok(root_id, entries, known,
          List.length(&2, Located, entries), entries))))

# [impl->req~clafer-input-wellformedness~1]
def ast_well_formed_bool(+a: AST) -> Bool:
  ast_wf_on(ast_root(a), ast_entries(a), entry_ids(ast_entries(a)))

# [proof->req~clafer-input-wellformedness~1]
def ast_well_formed_empty_false(+root_id: Nat) ->
    {ast_well_formed_bool(AST{root_id, Nil{}}) == False{} : Bool}:
  {==}

def positive_supports_ok(+cs: List<&2, ConstraintBoundary>) -> Bool:
  match cs:
    case Nil{}: True{}
    case cb <> t:
      Bool.and(NatLib.is_lt(0n, cb_map_count(cb)), positive_supports_ok(t))

def compile_entry_ok(+l: Located) -> Bool:
  Bool.and(
    Logic.imp_bool(
      origin_is_root(decl_origin(loc_decl(l))),
      ListLib.str_eq(decl_name(loc_decl(l)), "Sing")),
    Bool.and(
      Logic.imp_bool(
        origin_is_user(decl_origin(loc_decl(l))),
        Bool.not(predefined_string_bool(decl_name(loc_decl(l))))),
      positive_supports_ok(decl_constraints(loc_decl(l)))))

def all_compile_entries_ok(+xs: List<&2, Located>) -> Bool:
  match xs:
    case Nil{}: True{}
    case l <> t: Bool.and(compile_entry_ok(l), all_compile_entries_ok(t))

# Prevalidation contract of Clafer.Compile.Input (SoSyM §6.2.4, Table 8).
# [impl->req~clafer-compile-contract~1]
def compile_input_ok_bool(+a: AST) -> Bool:
  Bool.and(ast_well_formed_bool(a), all_compile_entries_ok(ast_entries(a)))

# [proof->req~clafer-compile-contract~1]
def compile_input_implies_ast_wf(+a: AST,
    h: {compile_input_ok_bool(a) == True{} : Bool}) ->
    {ast_well_formed_bool(a) == True{} : Bool}:
  Logic.and_left(ast_well_formed_bool(a), all_compile_entries_ok(ast_entries(a)), h)

# ---------------------------------------------------------------------------
# Individual Clafer Shapes (SoSyM §5.2/Figure 16, §5.3/Table 4)
# ---------------------------------------------------------------------------

# [impl->req~clafer-individual-shapes~1]
type ClassRole is Data:
  HeadRole{}
  SourceRole{}
  TargetRole{}

# [impl->req~clafer-individual-shapes~1]
type MapRole is Data:
  HeadMap{}
  ParentMap{}
  DerefMap{}
  TargetMap{}

# [impl->req~clafer-individual-shapes~1]
type Shape is Data:
  Shape{+kind: ClaferKind, +has_parent: Bool, +name: String, +multiplicity: NatLib.Range}

def shape_eq(+a: Shape, +b: Shape) -> Bool:
  match a b:
    case Shape{ka, pa, na, ma} Shape{kb, pb, nb, mb}:
      Bool.and(kind_eq(ka, kb),
        Bool.and(Logic.bool_eq(pa, pb),
          Bool.and(ListLib.str_eq(na, nb), NatLib.range_eq(ma, mb))))

# [impl->req~clafer-individual-shapes~1]
def class_present(+k: ClaferKind, +p: Bool, +r: ClassRole) -> Bool:
  match r:
    case HeadRole{}: True{}
    case SourceRole{}: p
    case TargetRole{}: Bool.not(kind_is_basic(k))

# [impl->req~clafer-individual-shapes~1]
def map_present(+k: ClaferKind, +p: Bool, +r: MapRole) -> Bool:
  match r:
    case HeadMap{}: p
    case ParentMap{}: p
    case DerefMap{}: Bool.not(kind_is_basic(k))
    case TargetMap{}: Bool.and(p, Bool.not(kind_is_basic(k)))

# [impl->req~clafer-individual-shapes~1]
def role_source(+r: MapRole) -> ClassRole:
  match r:
    case HeadMap{}: SourceRole{}
    case ParentMap{}: HeadRole{}
    case DerefMap{}: HeadRole{}
    case TargetMap{}: SourceRole{}

# [impl->req~clafer-individual-shapes~1]
def role_target(+r: MapRole) -> ClassRole:
  match r:
    case HeadMap{}: HeadRole{}
    case ParentMap{}: SourceRole{}
    case DerefMap{}: TargetRole{}
    case TargetMap{}: TargetRole{}

# Table 4: only a bag reference's composite target map carries Bag mode.
# [impl->req~clafer-individual-shapes~1]
def role_mode(+k: ClaferKind, +r: MapRole) -> Diagram.MapMode:
  match k r:
    case RefBag{} TargetMap{}: Diagram.Bag{}
    case _ _: Diagram.Ordinary{}

# Set references with a parent require the parent/dereference 2-key.
# [impl->req~clafer-individual-shapes~1]
def needs_ref_key(+k: ClaferKind, +p: Bool) -> Bool:
  match k p:
    case RefSet{} True{}: True{}
    case _ _: False{}

# [impl->req~clafer-individual-shapes~1]
def located_shape(+loc: Located) -> Shape:
  Shape{
    ref_kind(decl_reference(loc_decl(loc))),
    maybe_is_some(Nat, loc_parent(loc)),
    decl_name(loc_decl(loc)),
    mult_effective(decl_multiplicity(loc_decl(loc)))
  }

# [proof->req~clafer-individual-shapes~1]
def role_endpoints_present(+k: ClaferKind, +p: Bool, +r: MapRole,
    +h: {map_present(k, p, r) == True{} : Bool}) ->
    Logic.And(
      {class_present(k, p, role_source(r)) == True{} : Bool},
      {class_present(k, p, role_target(r)) == True{} : Bool}):
  match r:
    case HeadMap{}: (h, {==})
    case ParentMap{}: ({==}, h)
    case DerefMap{}: ({==}, h)
    case TargetMap{}:
      (Logic.and_left(p, Bool.not(kind_is_basic(k)), h),
       Logic.and_right(p, Bool.not(kind_is_basic(k)), h))

# [proof->req~clafer-individual-shapes~1]
def root_shape_no_maps(+r: MapRole) ->
    {map_present(Basic{}, False{}, r) == False{} : Bool}:
  match r:
    case HeadMap{}: {==}
    case ParentMap{}: {==}
    case DerefMap{}: {==}
    case TargetMap{}: {==}
