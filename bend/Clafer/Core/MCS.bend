import Base
import ../../Common/Logic.bend as Logic
import ../../Common/Nat.bend as NatLib
import ../../Common/Fin.bend as FinLib
import ../../Common/List.bend as ListLib
import ./Syntax.bend as Syntax

# Multi-Clafer Shapes (MCS) structural data, Table 7/8 disciplines,
# effective core erasure from resolved ASTs, and guarded EffectiveCore
# well-formedness and support checks (SoSyM §§5.3–5.5, §6.2.3–6.2.5,
# Tables 5–8, Appendix 5).

# ---------------------------------------------------------------------------
# Generic Maybe / List-to-Vec helpers
# ---------------------------------------------------------------------------

def maybe_fin_eq(+n: Nat, +a: Maybe<&2, FinLib.At(n)>, +b: Maybe<&2, FinLib.At(n)>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case None{} Some{_}: False{}
    case Some{_} None{}: False{}
    case Some{x} Some{y}: FinLib.fin_eq(n, x, y)

def MaybeIsNone(-A: Data, m: Maybe<&2, A>) -> Data:
  match m:
    case None{}: Unit
    case Some{_}: Empty

def maybe_none_some_empty(-A: Data, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  %h : MaybeIsNone(A, _)
  Unit{}

def maybe_none_some_absurd(-A: Data, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}, -R: Type) -> R:
  Empty.absurd(R, maybe_none_some_empty(A, x, h))

def maybe_get_or(-A: Data, +d: A, m: Maybe<&2, A>) -> A:
  match m:
    case None{}: d
    case Some{x}: x

def maybe_some_inj(-A: Data, +x: A, +y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => maybe_get_or(A, x, m), Some{x}, Some{y}, h)

def list_to_vec(-A: Data, +xs: List<&2, A>) -> FinLib.Vec(A, List.length(&2, A, xs)):
  match xs:
    case Nil{}: FinLib.VNil{}
    case h <> t: FinLib.Cell{h, list_to_vec(A, t)}

# ---------------------------------------------------------------------------
# Resolved references, Family<n>, and EffectiveCore<n>
# ---------------------------------------------------------------------------

# [impl->req~clafer-mcs-metamodel~1]
type ReferenceTo<-n: Nat> is Data:
  RefBasic{}
  RefSetTo{+tgt: FinLib.At(n)}
  RefBagTo{+tgt: FinLib.At(n)}

def ref_to_kind(-n: Nat, +r: ReferenceTo<n>) -> Syntax.ClaferKind:
  match r:
    case RefBasic{}: Syntax.Basic{}
    case RefSetTo{_}: Syntax.RefSet{}
    case RefBagTo{_}: Syntax.RefBag{}

def ref_to_target(-n: Nat, +r: ReferenceTo<n>) -> Maybe<&2, FinLib.At(n)>:
  match r:
    case RefBasic{}: None{}
    case RefSetTo{t}: Some{t}
    case RefBagTo{t}: Some{t}

def ref_to_is_basic(-n: Nat, +r: ReferenceTo<n>) -> Bool:
  match r:
    case RefBasic{}: True{}
    case RefSetTo{_}: False{}
    case RefBagTo{_}: False{}

# Canonical finite MCS structural family over At(n).
# [impl->req~clafer-mcs-metamodel~1]
# [impl->req~clafer-compile-group-data~1]
type Family<-n: Nat> is Data:
  Family{
    +root: FinLib.At(n),
    +parent: FinLib.Vec(Maybe<&2, FinLib.At(n)>, n),
    +reference: FinLib.Vec(ReferenceTo<n>, n),
    +super: FinLib.Vec(Maybe<&2, FinLib.At(n)>, n),
    +origin: FinLib.Vec(Syntax.Origin, n),
    +is_abstract: FinLib.Vec(Bool, n),
    +name: FinLib.Vec(String, n),
    +multiplicity: FinLib.Vec(NatLib.Range, n)
  }

def fam_root(-n: Nat, f: Family<n>) -> FinLib.At(n):
  match f:
    case Family{r, _, _, _, _, _, _, _}: r

def fam_parent(-n: Nat, f: Family<n>) -> FinLib.Vec(Maybe<&2, FinLib.At(n)>, n):
  match f:
    case Family{_, p, _, _, _, _, _, _}: p

def fam_reference(-n: Nat, f: Family<n>) -> FinLib.Vec(ReferenceTo<n>, n):
  match f:
    case Family{_, _, rf, _, _, _, _, _}: rf

def fam_super(-n: Nat, f: Family<n>) -> FinLib.Vec(Maybe<&2, FinLib.At(n)>, n):
  match f:
    case Family{_, _, _, s, _, _, _, _}: s

def fam_origin(-n: Nat, f: Family<n>) -> FinLib.Vec(Syntax.Origin, n):
  match f:
    case Family{_, _, _, _, o, _, _, _}: o

def fam_is_abstract(-n: Nat, f: Family<n>) -> FinLib.Vec(Bool, n):
  match f:
    case Family{_, _, _, _, _, ia, _, _}: ia

def fam_name(-n: Nat, f: Family<n>) -> FinLib.Vec(String, n):
  match f:
    case Family{_, _, _, _, _, _, nm, _}: nm

def fam_multiplicity(-n: Nat, f: Family<n>) -> FinLib.Vec(NatLib.Range, n):
  match f:
    case Family{_, _, _, _, _, _, _, mult}: mult

def parent_of(+n: Nat, +fam: Family<n>, +c: FinLib.At(n)) -> Maybe<&2, FinLib.At(n)>:
  FinLib.get(Maybe<&2, FinLib.At(n)>, n, fam_parent(n, fam), c)

def reference_of(+n: Nat, +fam: Family<n>, +c: FinLib.At(n)) -> ReferenceTo<n>:
  FinLib.get(ReferenceTo<n>, n, fam_reference(n, fam), c)

def super_of(+n: Nat, +fam: Family<n>, +c: FinLib.At(n)) -> Maybe<&2, FinLib.At(n)>:
  FinLib.get(Maybe<&2, FinLib.At(n)>, n, fam_super(n, fam), c)

def origin_of(+n: Nat, +fam: Family<n>, +c: FinLib.At(n)) -> Syntax.Origin:
  FinLib.get(Syntax.Origin, n, fam_origin(n, fam), c)

def is_abstract_of(+n: Nat, +fam: Family<n>, +c: FinLib.At(n)) -> Bool:
  FinLib.get(Bool, n, fam_is_abstract(n, fam), c)

def name_of(+n: Nat, +fam: Family<n>, +c: FinLib.At(n)) -> String:
  FinLib.get(String, n, fam_name(n, fam), c)

def multiplicity_of(+n: Nat, +fam: Family<n>, +c: FinLib.At(n)) -> NatLib.Range:
  FinLib.get(NatLib.Range, n, fam_multiplicity(n, fam), c)

# Effective structural core shared with Clafer/Verification (SoSyM §§5.3–5.5, §6.2.2–6.2.5).
# [impl->req~clafer-effective-core~1]
type EffectiveCore<-n: Nat> is Data:
  EffectiveCore{
    +family: Family<n>,
    +ids: FinLib.Vec(Nat, n),
    +group: FinLib.Vec(NatLib.Range, n)
  }

def core_family(-n: Nat, core: EffectiveCore<n>) -> Family<n>:
  match core:
    case EffectiveCore{fam, _, _}: fam

def core_ids(-n: Nat, core: EffectiveCore<n>) -> FinLib.Vec(Nat, n):
  match core:
    case EffectiveCore{_, ids, _}: ids

def core_group(-n: Nat, core: EffectiveCore<n>) -> FinLib.Vec(NatLib.Range, n):
  match core:
    case EffectiveCore{_, _, grp}: grp

def id_of(+n: Nat, +core: EffectiveCore<n>, +c: FinLib.At(n)) -> Nat:
  FinLib.get(Nat, n, core_ids(n, core), c)

def group_of(+n: Nat, +core: EffectiveCore<n>, +c: FinLib.At(n)) -> NatLib.Range:
  FinLib.get(NatLib.Range, n, core_group(n, core), c)

# ---------------------------------------------------------------------------
# Predefined strings, Family shape, Table 7/8 well-formedness disciplines
# ---------------------------------------------------------------------------

# [impl->req~clafer-mcs-disciplines~1]
def predefined_string_bool(+s: String) -> Bool:
  Syntax.predefined_string_bool(s)

# [proof->req~clafer-mcs-disciplines~1]
def predefined_sing_true() -> {predefined_string_bool("Sing") == True{} : Bool}:
  {==}

# [impl->req~clafer-mcs-metamodel~1]
def family_shape(+n: Nat, +fam: Family<n>, +c: FinLib.At(n)) -> Syntax.Shape:
  Syntax.Shape{
    ref_to_kind(n, reference_of(n, fam, c)),
    Syntax.maybe_is_some(FinLib.At(n), parent_of(n, fam, c)),
    name_of(n, fam, c),
    multiplicity_of(n, fam, c)
  }

def parent_acyclic_from(+n: Nat, +fam: Family<n>, +fuel: Nat,
    +mc: Maybe<&2, FinLib.At(n)>) -> Bool:
  match fuel:
    case 0n: Syntax.maybe_is_none(FinLib.At(n), mc)
    case 1n+p:
      match mc:
        case None{}: True{}
        case Some{c}: parent_acyclic_from(n, fam, p, parent_of(n, fam, c))

def super_acyclic_from(+n: Nat, +fam: Family<n>, +fuel: Nat,
    +mc: Maybe<&2, FinLib.At(n)>) -> Bool:
  match fuel:
    case 0n: Syntax.maybe_is_none(FinLib.At(n), mc)
    case 1n+p:
      match mc:
        case None{}: True{}
        case Some{c}: super_acyclic_from(n, fam, p, super_of(n, fam, c))

def fam_prim_shape_ok(+n: Nat, +fam: Family<n>, +c: FinLib.At(n), +o: Syntax.Origin) -> Bool:
  match o:
    case Syntax.SyntheticRoot{}: True{}
    case Syntax.User{}: True{}
    case Syntax.Primitive{_}:
      Bool.and(
        maybe_fin_eq(n, parent_of(n, fam, c), Some{fam_root(n, fam)}),
        Bool.and(
          ref_to_is_basic(n, reference_of(n, fam, c)),
          Syntax.maybe_is_none(FinLib.At(n), super_of(n, fam, c))))

def fam_nested_abs_ok(+n: Nat, +fam: Family<n>, +c: FinLib.At(n),
    +mp: Maybe<&2, FinLib.At(n)>) -> Bool:
  match mp:
    case None{}: True{}
    case Some{p}: Logic.imp_bool(is_abstract_of(n, fam, c), is_abstract_of(n, fam, p))

def fam_inh_parent_ok(+n: Nat, +pc: Maybe<&2, FinLib.At(n)>, +ps: Maybe<&2, FinLib.At(n)>) -> Bool:
  match ps:
    case None{}: True{}
    case Some{p}: maybe_fin_eq(n, pc, Some{p})

def fam_inh_ok(+n: Nat, +fam: Family<n>, +c: FinLib.At(n),
    +ms: Maybe<&2, FinLib.At(n)>) -> Bool:
  match ms:
    case None{}: True{}
    case Some{s}:
      Bool.and(
        Syntax.can_extend_bool(
          ref_to_kind(n, reference_of(n, fam, c)),
          ref_to_kind(n, reference_of(n, fam, s))),
        fam_inh_parent_ok(n, parent_of(n, fam, c), parent_of(n, fam, s)))

def fam_unique_prim_match(+n: Nat, +c: FinLib.At(n), +d0: Syntax.PrimitiveDomain,
    +c2: FinLib.At(n), +o2: Syntax.Origin) -> Bool:
  match o2:
    case Syntax.Primitive{d2}:
      Logic.imp_bool(Syntax.prim_domain_eq(d0, d2), FinLib.fin_eq(n, c, c2))
    case _: True{}

def fam_unique_prim_over(+n: Nat, +fam: Family<n>, +c: FinLib.At(n), +d0: Syntax.PrimitiveDomain,
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match cs:
        case FinLib.Cell{c2, tl}:
          Bool.and(
            fam_unique_prim_match(n, c, d0, c2, origin_of(n, fam, c2)),
            fam_unique_prim_over(n, fam, c, d0, k, tl))

def fam_unique_prim_at(+n: Nat, +fam: Family<n>, +c: FinLib.At(n), +o: Syntax.Origin) -> Bool:
  match o:
    case Syntax.Primitive{d0}: fam_unique_prim_over(n, fam, c, d0, n, FinLib.indices(n))
    case _: True{}

def fam_decl_wf_ok(+n: Nat, +fam: Family<n>, +c: FinLib.At(n)) -> Bool:
  Bool.and(
    Logic.bool_eq(Syntax.origin_is_root(origin_of(n, fam, c)),
      FinLib.fin_eq(n, c, fam_root(n, fam))),
    Bool.and(
      fam_prim_shape_ok(n, fam, c, origin_of(n, fam, c)),
      Bool.and(
        fam_unique_prim_at(n, fam, c, origin_of(n, fam, c)),
        Bool.and(
          Logic.imp_bool(
            Bool.and(Syntax.maybe_is_none(FinLib.At(n), parent_of(n, fam, c)),
              Bool.not(FinLib.fin_eq(n, c, fam_root(n, fam)))),
            is_abstract_of(n, fam, c)),
          Bool.and(
            fam_nested_abs_ok(n, fam, c, parent_of(n, fam, c)),
            Bool.and(
              fam_inh_ok(n, fam, c, super_of(n, fam, c)),
              Bool.and(
                parent_acyclic_from(n, fam, n, Some{c}),
                Bool.and(
                  super_acyclic_from(n, fam, n, Some{c}),
                  NatLib.valid_range_bool(multiplicity_of(n, fam, c))))))))))

def fam_all_decls_wf(+n: Nat, +fam: Family<n>, +m: Nat,
    +cs: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          Bool.and(fam_decl_wf_ok(n, fam, c), fam_all_decls_wf(n, fam, k, tl))

def fam_root_shape_ok(+n: Nat, +fam: Family<n>) -> Bool:
  Bool.and(
    Syntax.maybe_is_none(FinLib.At(n), parent_of(n, fam, fam_root(n, fam))),
    Bool.and(
      ref_to_is_basic(n, reference_of(n, fam, fam_root(n, fam))),
      Bool.and(
        Syntax.maybe_is_none(FinLib.At(n), super_of(n, fam, fam_root(n, fam))),
        Bool.not(is_abstract_of(n, fam, fam_root(n, fam))))))

# Table 7 Family well-formedness (with accepted parentless-abstract exception).
# [impl->req~clafer-mcs-metamodel~1]
def family_well_formed_bool(+n: Nat, +fam: Family<n>) -> Bool:
  Bool.and(fam_root_shape_ok(n, fam), fam_all_decls_wf(n, fam, n, FinLib.indices(n)))

# [proof->req~clafer-mcs-metamodel~1]
def family_wf_root_is_basic(+n: Nat, +fam: Family<n>,
    h: {family_well_formed_bool(n, fam) == True{} : Bool}) ->
    {ref_to_is_basic(n, reference_of(n, fam, fam_root(n, fam))) == True{} : Bool}:
  +r: FinLib.At(n) = fam_root(n, fam)
  +b_par: Bool = Syntax.maybe_is_none(FinLib.At(n), parent_of(n, fam, r))
  +b_ref: Bool = ref_to_is_basic(n, reference_of(n, fam, r))
  +b_rest: Bool = Bool.and(
    Syntax.maybe_is_none(FinLib.At(n), super_of(n, fam, r)),
    Bool.not(is_abstract_of(n, fam, r)))
  +hr: {fam_root_shape_ok(n, fam) == True{} : Bool} =
    Logic.and_left(fam_root_shape_ok(n, fam), fam_all_decls_wf(n, fam, n, FinLib.indices(n)), h)
  Logic.and_left(b_ref, b_rest, Logic.and_right(b_par, Bool.and(b_ref, b_rest), hr))

def label_decl_ok(+n: Nat, +fam: Family<n>, +c: FinLib.At(n)) -> Bool:
  Bool.and(
    Logic.bool_eq(
      Syntax.origin_is_root(origin_of(n, fam, c)),
      ListLib.str_eq(name_of(n, fam, c), "Sing")),
    Bool.and(
      Logic.bool_eq(
        Syntax.origin_eq(origin_of(n, fam, c), Syntax.Primitive{Syntax.PInt{}}),
        ListLib.str_eq(name_of(n, fam, c), "int")),
      Bool.and(
        Logic.bool_eq(
          Syntax.origin_eq(origin_of(n, fam, c), Syntax.Primitive{Syntax.PString{}}),
          ListLib.str_eq(name_of(n, fam, c), "string")),
        Logic.bool_eq(
          Syntax.origin_eq(origin_of(n, fam, c), Syntax.Primitive{Syntax.PBool{}}),
          ListLib.str_eq(name_of(n, fam, c), "bool")))))

def labels_wf_over(+n: Nat, +fam: Family<n>, +m: Nat,
    +cs: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          Bool.and(label_decl_ok(n, fam, c), labels_wf_over(n, fam, k, tl))

# Table 8 canonical label well-formedness (both directions of each reserved name).
# [impl->req~clafer-mcs-disciplines~1]
def labels_well_formed_bool(+n: Nat, +fam: Family<n>) -> Bool:
  labels_wf_over(n, fam, n, FinLib.indices(n))

# ---------------------------------------------------------------------------
# AST erasure into Family<n> and EffectiveCore<n>
# ---------------------------------------------------------------------------

def ast_len(+a: Syntax.AST) -> Nat:
  List.length(&2, Syntax.Located, Syntax.ast_entries(a))

def ast_locs_vec(+a: Syntax.AST) -> FinLib.Vec(Syntax.Located, ast_len(a)):
  list_to_vec(Syntax.Located, Syntax.ast_entries(a))

def find_id_step(+n: Nat, +hit: Bool, +idx: FinLib.At(n),
    +rest: Maybe<&2, FinLib.At(n)>) -> Maybe<&2, FinLib.At(n)>:
  match hit:
    case True{}: Some{idx}
    case False{}: rest

def find_id_over(+n: Nat, +locs: FinLib.Vec(Syntax.Located, n), +target: Nat,
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m)) -> Maybe<&2, FinLib.At(n)>:
  match m:
    case 0n: None{}
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          find_id_step(n,
            NatLib.nat_eq(Syntax.decl_id(Syntax.loc_decl(FinLib.get(Syntax.Located, n, locs, c))), target),
            c, find_id_over(n, locs, target, k, tl))

def find_id_fin(+n: Nat, +locs: FinLib.Vec(Syntax.Located, n), +target: Nat) -> Maybe<&2, FinLib.At(n)>:
  find_id_over(n, locs, target, n, FinLib.indices(n))

def opt_id_resolves(+n: Nat, +locs: FinLib.Vec(Syntax.Located, n), +oid: Maybe<&2, Nat>) -> Bool:
  match oid:
    case None{}: True{}
    case Some{id}: Syntax.maybe_is_some(FinLib.At(n), find_id_fin(n, locs, id))

def locs_edges_resolve(+n: Nat, +all: FinLib.Vec(Syntax.Located, n),
    +m: Nat, +xs: FinLib.Vec(Syntax.Located, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match xs:
        case FinLib.Cell{l, tl}:
          Bool.and(
            opt_id_resolves(n, all, Syntax.loc_parent(l)),
            Bool.and(
              opt_id_resolves(n, all, Syntax.ref_target(Syntax.decl_reference(Syntax.loc_decl(l)))),
              Bool.and(
                opt_id_resolves(n, all, Syntax.decl_super(Syntax.loc_decl(l))),
                locs_edges_resolve(n, all, k, tl))))

def guard_root(+n: Nat, +ok: Bool, +mroot: Maybe<&2, FinLib.At(n)>) -> Maybe<&2, FinLib.At(n)>:
  match ok:
    case True{}: mroot
    case False{}: None{}

def resolve_ast_root(+n: Nat, +locs: FinLib.Vec(Syntax.Located, n), +root_id: Nat) ->
    Maybe<&2, FinLib.At(n)>:
  guard_root(n, locs_edges_resolve(n, locs, n, locs), find_id_fin(n, locs, root_id))

def resolve_or(+n: Nat, +locs: FinLib.Vec(Syntax.Located, n), +id: Nat,
    +fallback: FinLib.At(n)) -> FinLib.At(n):
  maybe_get_or(FinLib.At(n), fallback, find_id_fin(n, locs, id))

def erase_opt_id(+n: Nat, +root: FinLib.At(n), +all: FinLib.Vec(Syntax.Located, n),
    +oid: Maybe<&2, Nat>) -> Maybe<&2, FinLib.At(n)>:
  match oid:
    case None{}: None{}
    case Some{id}: Some{resolve_or(n, all, id, root)}

def erase_ref(+n: Nat, +root: FinLib.At(n), +all: FinLib.Vec(Syntax.Located, n),
    +r: Syntax.Reference) -> ReferenceTo<n>:
  match r:
    case Syntax.BasicRef{}: RefBasic{}
    case Syntax.SetRef{t}: RefSetTo{resolve_or(n, all, t, root)}
    case Syntax.BagRef{t}: RefBagTo{resolve_or(n, all, t, root)}

def build_parents(+n: Nat, +root: FinLib.At(n), +all: FinLib.Vec(Syntax.Located, n),
    +m: Nat, +xs: FinLib.Vec(Syntax.Located, m)) -> FinLib.Vec(Maybe<&2, FinLib.At(n)>, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match xs:
        case FinLib.Cell{l, tl}:
          FinLib.Cell{erase_opt_id(n, root, all, Syntax.loc_parent(l)),
            build_parents(n, root, all, k, tl)}

def build_refs(+n: Nat, +root: FinLib.At(n), +all: FinLib.Vec(Syntax.Located, n),
    +m: Nat, +xs: FinLib.Vec(Syntax.Located, m)) -> FinLib.Vec(ReferenceTo<n>, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match xs:
        case FinLib.Cell{l, tl}:
          FinLib.Cell{erase_ref(n, root, all, Syntax.decl_reference(Syntax.loc_decl(l))),
            build_refs(n, root, all, k, tl)}

def build_supers(+n: Nat, +root: FinLib.At(n), +all: FinLib.Vec(Syntax.Located, n),
    +m: Nat, +xs: FinLib.Vec(Syntax.Located, m)) -> FinLib.Vec(Maybe<&2, FinLib.At(n)>, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match xs:
        case FinLib.Cell{l, tl}:
          FinLib.Cell{erase_opt_id(n, root, all, Syntax.decl_super(Syntax.loc_decl(l))),
            build_supers(n, root, all, k, tl)}

def build_origins(+m: Nat, +xs: FinLib.Vec(Syntax.Located, m)) -> FinLib.Vec(Syntax.Origin, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match xs:
        case FinLib.Cell{l, tl}:
          FinLib.Cell{Syntax.decl_origin(Syntax.loc_decl(l)), build_origins(k, tl)}

def build_abstracts(+m: Nat, +xs: FinLib.Vec(Syntax.Located, m)) -> FinLib.Vec(Bool, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match xs:
        case FinLib.Cell{l, tl}:
          FinLib.Cell{Syntax.decl_is_abstract(Syntax.loc_decl(l)), build_abstracts(k, tl)}

def build_names(+m: Nat, +xs: FinLib.Vec(Syntax.Located, m)) -> FinLib.Vec(String, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match xs:
        case FinLib.Cell{l, tl}:
          FinLib.Cell{Syntax.decl_name(Syntax.loc_decl(l)), build_names(k, tl)}

def build_mults(+m: Nat, +xs: FinLib.Vec(Syntax.Located, m)) -> FinLib.Vec(NatLib.Range, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match xs:
        case FinLib.Cell{l, tl}:
          FinLib.Cell{Syntax.mult_effective(Syntax.decl_multiplicity(Syntax.loc_decl(l))),
            build_mults(k, tl)}

def build_ids(+m: Nat, +xs: FinLib.Vec(Syntax.Located, m)) -> FinLib.Vec(Nat, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match xs:
        case FinLib.Cell{l, tl}:
          FinLib.Cell{Syntax.decl_id(Syntax.loc_decl(l)), build_ids(k, tl)}

def build_groups(+m: Nat, +xs: FinLib.Vec(Syntax.Located, m)) -> FinLib.Vec(NatLib.Range, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+k:
      match xs:
        case FinLib.Cell{l, tl}:
          FinLib.Cell{Syntax.group_effective_range(Syntax.decl_group(Syntax.loc_decl(l))),
            build_groups(k, tl)}

# [impl->req~clafer-compile-structure~1]
def build_family(+n: Nat, +root: FinLib.At(n), +locs: FinLib.Vec(Syntax.Located, n)) -> Family<n>:
  Family{
    root,
    build_parents(n, root, locs, n, locs),
    build_refs(n, root, locs, n, locs),
    build_supers(n, root, locs, n, locs),
    build_origins(n, locs),
    build_abstracts(n, locs),
    build_names(n, locs),
    build_mults(n, locs)
  }

def erase_family_from(+n: Nat, +locs: FinLib.Vec(Syntax.Located, n),
    +mroot: Maybe<&2, FinLib.At(n)>) -> Maybe<&2, Family<n>>:
  match mroot:
    case None{}: None{}
    case Some{root}: Some{build_family(n, root, locs)}

# [impl->req~clafer-compile-structure~1]
def erase_ast_family(+a: Syntax.AST) -> Maybe<&2, Family<ast_len(a)>>:
  erase_family_from(ast_len(a), ast_locs_vec(a),
    resolve_ast_root(ast_len(a), ast_locs_vec(a), Syntax.ast_root(a)))

def erase_core_from(+n: Nat, +locs: FinLib.Vec(Syntax.Located, n),
    +mfam: Maybe<&2, Family<n>>) -> Maybe<&2, EffectiveCore<n>>:
  match mfam:
    case None{}: None{}
    case Some{fam}:
      Some{EffectiveCore{fam, build_ids(n, locs), build_groups(n, locs)}}

# [impl->req~clafer-effective-core~1]
def erase_core(+a: Syntax.AST) -> Maybe<&2, EffectiveCore<ast_len(a)>>:
  erase_core_from(ast_len(a), ast_locs_vec(a), erase_ast_family(a))

# ---------------------------------------------------------------------------
# Proof: erase_preserves_shape (and group-range preservation)
# ---------------------------------------------------------------------------

def erase_ref_preserves_kind(+n: Nat, +root: FinLib.At(n),
    +all: FinLib.Vec(Syntax.Located, n), +r: Syntax.Reference) ->
    {ref_to_kind(n, erase_ref(n, root, all, r)) == Syntax.ref_kind(r) : Syntax.ClaferKind}:
  match r:
    case Syntax.BasicRef{}: {==}
    case Syntax.SetRef{_}: {==}
    case Syntax.BagRef{_}: {==}

def erase_opt_preserves_is_some(+n: Nat, +root: FinLib.At(n),
    +all: FinLib.Vec(Syntax.Located, n), +oid: Maybe<&2, Nat>) ->
    {Syntax.maybe_is_some(FinLib.At(n), erase_opt_id(n, root, all, oid)) ==
     Syntax.maybe_is_some(Nat, oid) : Bool}:
  match oid:
    case None{}: {==}
    case Some{_}: {==}

def get_build_parents(+n: Nat, +root: FinLib.At(n), +all: FinLib.Vec(Syntax.Located, n),
    +m: Nat, +xs: FinLib.Vec(Syntax.Located, m), +i: FinLib.At(m)) ->
    {FinLib.get(Maybe<&2, FinLib.At(n)>, m, build_parents(n, root, all, m, xs), i) ==
     erase_opt_id(n, root, all, Syntax.loc_parent(FinLib.get(Syntax.Located, m, xs, i))) :
     Maybe<&2, FinLib.At(n)>}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(Maybe<&2, FinLib.At(n)>, 0n, build_parents(n, root, all, 0n, xs), i) ==
         erase_opt_id(n, root, all, Syntax.loc_parent(FinLib.get(Syntax.Located, 0n, xs, i))) :
         Maybe<&2, FinLib.At(n)>}, i)
    case 1n+k:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_build_parents(n, root, all, k, tl, j)

def get_build_refs(+n: Nat, +root: FinLib.At(n), +all: FinLib.Vec(Syntax.Located, n),
    +m: Nat, +xs: FinLib.Vec(Syntax.Located, m), +i: FinLib.At(m)) ->
    {FinLib.get(ReferenceTo<n>, m, build_refs(n, root, all, m, xs), i) ==
     erase_ref(n, root, all, Syntax.decl_reference(Syntax.loc_decl(FinLib.get(Syntax.Located, m, xs, i)))) :
     ReferenceTo<n>}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(ReferenceTo<n>, 0n, build_refs(n, root, all, 0n, xs), i) ==
         erase_ref(n, root, all, Syntax.decl_reference(Syntax.loc_decl(FinLib.get(Syntax.Located, 0n, xs, i)))) :
         ReferenceTo<n>}, i)
    case 1n+k:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_build_refs(n, root, all, k, tl, j)

def get_build_names(+m: Nat, +xs: FinLib.Vec(Syntax.Located, m), +i: FinLib.At(m)) ->
    {FinLib.get(String, m, build_names(m, xs), i) ==
     Syntax.decl_name(Syntax.loc_decl(FinLib.get(Syntax.Located, m, xs, i))) : String}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(String, 0n, build_names(0n, xs), i) ==
         Syntax.decl_name(Syntax.loc_decl(FinLib.get(Syntax.Located, 0n, xs, i))) : String}, i)
    case 1n+k:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_build_names(k, tl, j)

def get_build_mults(+m: Nat, +xs: FinLib.Vec(Syntax.Located, m), +i: FinLib.At(m)) ->
    {FinLib.get(NatLib.Range, m, build_mults(m, xs), i) ==
     Syntax.mult_effective(Syntax.decl_multiplicity(Syntax.loc_decl(FinLib.get(Syntax.Located, m, xs, i)))) :
     NatLib.Range}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(NatLib.Range, 0n, build_mults(0n, xs), i) ==
         Syntax.mult_effective(Syntax.decl_multiplicity(Syntax.loc_decl(FinLib.get(Syntax.Located, 0n, xs, i)))) :
         NatLib.Range}, i)
    case 1n+k:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_build_mults(k, tl, j)

def get_build_groups(+m: Nat, +xs: FinLib.Vec(Syntax.Located, m), +i: FinLib.At(m)) ->
    {FinLib.get(NatLib.Range, m, build_groups(m, xs), i) ==
     Syntax.group_effective_range(Syntax.decl_group(Syntax.loc_decl(FinLib.get(Syntax.Located, m, xs, i)))) :
     NatLib.Range}:
  match m:
    case 0n:
      Empty.absurd(
        {FinLib.get(NatLib.Range, 0n, build_groups(0n, xs), i) ==
         Syntax.group_effective_range(Syntax.decl_group(Syntax.loc_decl(FinLib.get(Syntax.Located, 0n, xs, i)))) :
         NatLib.Range}, i)
    case 1n+k:
      match xs:
        case FinLib.Cell{_, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: get_build_groups(k, tl, j)

def shape_congr(+k1: Syntax.ClaferKind, +k2: Syntax.ClaferKind,
    +p1: Bool, +p2: Bool, +n1: String, +n2: String,
    +m1: NatLib.Range, +m2: NatLib.Range,
    ek: {k1 == k2 : Syntax.ClaferKind}, ep: {p1 == p2 : Bool},
    en: {n1 == n2 : String}, em: {m1 == m2 : NatLib.Range}) ->
    {Syntax.Shape{k1, p1, n1, m1} == Syntax.Shape{k2, p2, n2, m2} : Syntax.Shape}:
  Equal.trans(Syntax.Shape,
    Syntax.Shape{k1, p1, n1, m1}, Syntax.Shape{k2, p1, n1, m1}, Syntax.Shape{k2, p2, n2, m2},
    Equal.cong(Syntax.ClaferKind, Syntax.Shape, k => Syntax.Shape{k, p1, n1, m1}, k1, k2, ek),
    Equal.trans(Syntax.Shape,
      Syntax.Shape{k2, p1, n1, m1}, Syntax.Shape{k2, p2, n1, m1}, Syntax.Shape{k2, p2, n2, m2},
      Equal.cong(Bool, Syntax.Shape, p => Syntax.Shape{k2, p, n1, m1}, p1, p2, ep),
      Equal.trans(Syntax.Shape,
        Syntax.Shape{k2, p2, n1, m1}, Syntax.Shape{k2, p2, n2, m1}, Syntax.Shape{k2, p2, n2, m2},
        Equal.cong(String, Syntax.Shape, nm => Syntax.Shape{k2, p2, nm, m1}, n1, n2, en),
        Equal.cong(NatLib.Range, Syntax.Shape, mr => Syntax.Shape{k2, p2, n2, mr}, m1, m2, em))))

def build_family_preserves_shape(+n: Nat, +root: FinLib.At(n),
    +locs: FinLib.Vec(Syntax.Located, n), +c: FinLib.At(n)) ->
    {family_shape(n, build_family(n, root, locs), c) ==
     Syntax.located_shape(FinLib.get(Syntax.Located, n, locs, c)) : Syntax.Shape}:
  +fam: Family<n> = build_family(n, root, locs)
  +loc: Syntax.Located = FinLib.get(Syntax.Located, n, locs, c)
  +d: Syntax.Declaration = Syntax.loc_decl(loc)
  +r: Syntax.Reference = Syntax.decl_reference(d)
  +lp: Maybe<&2, Nat> = Syntax.loc_parent(loc)
  +ek: {ref_to_kind(n, reference_of(n, fam, c)) == Syntax.ref_kind(r) : Syntax.ClaferKind} =
    Equal.trans(Syntax.ClaferKind,
      ref_to_kind(n, reference_of(n, fam, c)),
      ref_to_kind(n, erase_ref(n, root, locs, r)), Syntax.ref_kind(r),
      Equal.cong(ReferenceTo<n>, Syntax.ClaferKind, x => ref_to_kind(n, x),
        reference_of(n, fam, c), erase_ref(n, root, locs, r),
        get_build_refs(n, root, locs, n, locs, c)),
      erase_ref_preserves_kind(n, root, locs, r))
  +ep: {Syntax.maybe_is_some(FinLib.At(n), parent_of(n, fam, c)) ==
        Syntax.maybe_is_some(Nat, lp) : Bool} =
    Equal.trans(Bool,
      Syntax.maybe_is_some(FinLib.At(n), parent_of(n, fam, c)),
      Syntax.maybe_is_some(FinLib.At(n), erase_opt_id(n, root, locs, lp)),
      Syntax.maybe_is_some(Nat, lp),
      Equal.cong(Maybe<&2, FinLib.At(n)>, Bool, mp => Syntax.maybe_is_some(FinLib.At(n), mp),
        parent_of(n, fam, c), erase_opt_id(n, root, locs, lp),
        get_build_parents(n, root, locs, n, locs, c)),
      erase_opt_preserves_is_some(n, root, locs, lp))
  shape_congr(
    ref_to_kind(n, reference_of(n, fam, c)), Syntax.ref_kind(r),
    Syntax.maybe_is_some(FinLib.At(n), parent_of(n, fam, c)), Syntax.maybe_is_some(Nat, lp),
    name_of(n, fam, c), Syntax.decl_name(d),
    multiplicity_of(n, fam, c), Syntax.mult_effective(Syntax.decl_multiplicity(d)),
    ek, ep, get_build_names(n, locs, c), get_build_mults(n, locs, c))

def erase_preserves_shape_from(+n: Nat, +locs: FinLib.Vec(Syntax.Located, n),
    +mroot: Maybe<&2, FinLib.At(n)>, +fam: Family<n>,
    +heq: {erase_family_from(n, locs, mroot) == Some{fam} : Maybe<&2, Family<n>>},
    +c: FinLib.At(n)) ->
    {family_shape(n, fam, c) ==
     Syntax.located_shape(FinLib.get(Syntax.Located, n, locs, c)) : Syntax.Shape}:
  match mroot:
    case None{}:
      maybe_none_some_absurd(Family<n>, fam, heq,
        {family_shape(n, fam, c) ==
         Syntax.located_shape(FinLib.get(Syntax.Located, n, locs, c)) : Syntax.Shape})
    case Some{root}:
      +ef: {build_family(n, root, locs) == fam : Family<n>} =
        maybe_some_inj(Family<n>, build_family(n, root, locs), fam, heq)
      %ef : {family_shape(n, _, c) ==
             Syntax.located_shape(FinLib.get(Syntax.Located, n, locs, c)) : Syntax.Shape}
      build_family_preserves_shape(n, root, locs, c)

# [proof->req~clafer-compile-structure~1]
# [proof->req~clafer-effective-core~1]
def erase_preserves_shape(+a: Syntax.AST,
    +fam: Family<ast_len(a)>,
    +heq: {erase_ast_family(a) == Some{fam} : Maybe<&2, Family<ast_len(a)>>},
    +c: FinLib.At(ast_len(a))) ->
    {family_shape(ast_len(a), fam, c) ==
     Syntax.located_shape(FinLib.get(Syntax.Located, ast_len(a), ast_locs_vec(a), c)) :
     Syntax.Shape}:
  erase_preserves_shape_from(ast_len(a), ast_locs_vec(a),
    resolve_ast_root(ast_len(a), ast_locs_vec(a), Syntax.ast_root(a)), fam, heq, c)

def erase_core_group_from(+n: Nat, +locs: FinLib.Vec(Syntax.Located, n),
    +mfam: Maybe<&2, Family<n>>, +core: EffectiveCore<n>,
    +heq: {erase_core_from(n, locs, mfam) == Some{core} : Maybe<&2, EffectiveCore<n>>},
    +c: FinLib.At(n)) ->
    {group_of(n, core, c) ==
     Syntax.group_effective_range(Syntax.decl_group(Syntax.loc_decl(FinLib.get(Syntax.Located, n, locs, c)))) :
     NatLib.Range}:
  match mfam:
    case None{}:
      maybe_none_some_absurd(EffectiveCore<n>, core, heq,
        {group_of(n, core, c) ==
         Syntax.group_effective_range(Syntax.decl_group(Syntax.loc_decl(FinLib.get(Syntax.Located, n, locs, c)))) :
         NatLib.Range})
    case Some{fam}:
      +ec: {EffectiveCore{fam, build_ids(n, locs), build_groups(n, locs)} == core : EffectiveCore<n>} =
        maybe_some_inj(EffectiveCore<n>,
          EffectiveCore{fam, build_ids(n, locs), build_groups(n, locs)}, core, heq)
      %ec : {group_of(n, _, c) ==
             Syntax.group_effective_range(Syntax.decl_group(Syntax.loc_decl(FinLib.get(Syntax.Located, n, locs, c)))) :
             NatLib.Range}
      get_build_groups(n, locs, c)

# [proof->req~clafer-compile-group-data~1]
def erase_core_preserves_group_range(+a: Syntax.AST,
    +core: EffectiveCore<ast_len(a)>,
    +heq: {erase_core(a) == Some{core} : Maybe<&2, EffectiveCore<ast_len(a)>>},
    +c: FinLib.At(ast_len(a))) ->
    {group_of(ast_len(a), core, c) ==
     Syntax.group_effective_range(Syntax.decl_group(Syntax.loc_decl(FinLib.get(Syntax.Located, ast_len(a), ast_locs_vec(a), c)))) :
     NatLib.Range}:
  erase_core_group_from(ast_len(a), ast_locs_vec(a), erase_ast_family(a), core, heq, c)

# ---------------------------------------------------------------------------
# Guarded EffectiveCore well-formedness and V1 support checks
# ---------------------------------------------------------------------------

def vec_mem_nat(+m: Nat, +x: Nat, +xs: FinLib.Vec(Nat, m)) -> Bool:
  match m:
    case 0n: False{}
    case 1n+k:
      match xs:
        case FinLib.Cell{hd, tl}: Bool.or(NatLib.nat_eq(x, hd), vec_mem_nat(k, x, tl))

def vec_nodup_nat(+m: Nat, +xs: FinLib.Vec(Nat, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match xs:
        case FinLib.Cell{hd, tl}:
          Bool.and(Bool.not(vec_mem_nat(k, hd, tl)), vec_nodup_nat(k, tl))

def valid_groups_over(+n: Nat, +core: EffectiveCore<n>, +m: Nat,
    +cs: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          Bool.and(NatLib.valid_range_bool(group_of(n, core, c)),
            valid_groups_over(n, core, k, tl))

# [impl->req~clafer-effective-core~1]
def core_well_formed_bool(+n: Nat, +core: EffectiveCore<n>) -> Bool:
  Bool.and(
    family_well_formed_bool(n, core_family(n, core)),
    Bool.and(
      vec_nodup_nat(n, core_ids(n, core)),
      valid_groups_over(n, core, n, FinLib.indices(n))))

def super_reaches_steps(+n: Nat, +fam: Family<n>, +steps: Nat,
    +mp: Maybe<&2, FinLib.At(n)>, +target: FinLib.At(n)) -> Bool:
  match steps:
    case 0n:
      match mp:
        case None{}: False{}
        case Some{p}: FinLib.fin_eq(n, p, target)
    case 1n+k:
      match mp:
        case None{}: False{}
        case Some{p}:
          Bool.or(FinLib.fin_eq(n, p, target),
            super_reaches_steps(n, fam, k, super_of(n, fam, p), target))

def strict_super_reaches_bool(+n: Nat, +fam: Family<n>,
    +c: FinLib.At(n), +d: FinLib.At(n)) -> Bool:
  super_reaches_steps(n, fam, n, super_of(n, fam, c), d)

def no_child_of_over(+n: Nat, +fam: Family<n>, +d: FinLib.At(n),
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          Bool.and(Bool.not(maybe_fin_eq(n, parent_of(n, fam, c), Some{d})),
            no_child_of_over(n, fam, d, k, tl))

def has_child_of_over(+n: Nat, +fam: Family<n>, +d: FinLib.At(n),
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: False{}
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          Bool.or(maybe_fin_eq(n, parent_of(n, fam, c), Some{d}),
            has_child_of_over(n, fam, d, k, tl))

def no_concrete_desc_over(+n: Nat, +fam: Family<n>, +d: FinLib.At(n),
    +m: Nat, +cs: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match cs:
        case FinLib.Cell{c, tl}:
          Bool.and(
            Logic.imp_bool(Bool.not(is_abstract_of(n, fam, c)),
              Bool.not(strict_super_reaches_bool(n, fam, c, d))),
            no_concrete_desc_over(n, fam, d, k, tl))

def supp_super_ok(+n: Nat, +fam: Family<n>, +d: FinLib.At(n),
    +ms: Maybe<&2, FinLib.At(n)>) -> Bool:
  match ms:
    case None{}: True{}
    case Some{s}:
      Bool.and(is_abstract_of(n, fam, s), ref_to_is_basic(n, reference_of(n, fam, d)))

def supp_target_ok(+n: Nat, +fam: Family<n>, +mt: Maybe<&2, FinLib.At(n)>) -> Bool:
  match mt:
    case None{}: True{}
    case Some{t}: Syntax.origin_is_user(origin_of(n, fam, t))

def core_decl_supported_ok(+n: Nat, +core: EffectiveCore<n>, +d: FinLib.At(n)) -> Bool:
  +fam: Family<n> = core_family(n, core)
  Bool.and(
    Bool.or(Syntax.origin_is_root(origin_of(n, fam, d)),
      Syntax.origin_is_user(origin_of(n, fam, d))),
    Bool.and(
      Logic.imp_bool(
        is_abstract_of(n, fam, d),
        Bool.and(
          Syntax.maybe_is_none(FinLib.At(n), parent_of(n, fam, d)),
          Bool.and(
            ref_to_is_basic(n, reference_of(n, fam, d)),
            Bool.and(
              no_child_of_over(n, fam, d, n, FinLib.indices(n)),
              Bool.and(
                NatLib.range_eq(group_of(n, core, d), NatLib.unrestricted()),
                Bool.or(
                  NatLib.range_eq(multiplicity_of(n, fam, d), NatLib.unrestricted()),
                  Bool.and(
                    NatLib.range_eq(multiplicity_of(n, fam, d), NatLib.exact_range(0n)),
                    no_concrete_desc_over(n, fam, d, n, FinLib.indices(n))))))))),
      Bool.and(
        supp_super_ok(n, fam, d, super_of(n, fam, d)),
        Bool.and(
          supp_target_ok(n, fam, ref_to_target(n, reference_of(n, fam, d))),
          Logic.imp_bool(
            NatLib.is_lt(0n, NatLib.range_lo(group_of(n, core, d))),
            has_child_of_over(n, fam, d, n, FinLib.indices(n)))))))

def core_supported_over(+n: Nat, +core: EffectiveCore<n>, +m: Nat,
    +cs: FinLib.Vec(FinLib.At(n), m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+k:
      match cs:
        case FinLib.Cell{d, tl}:
          Bool.and(core_decl_supported_ok(n, core, d), core_supported_over(n, core, k, tl))

# Guarded V1 support condition matching Clafer.Semantics.EffectiveCore.Supported.
# [impl->req~clafer-effective-core~1]
def core_supported_bool(+n: Nat, +core: EffectiveCore<n>) -> Bool:
  core_supported_over(n, core, n, FinLib.indices(n))
