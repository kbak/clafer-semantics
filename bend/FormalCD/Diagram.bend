import Base
import ../Common/Logic.bend as Logic
import ../Common/Nat.bend as NatLib
import ../Common/Fin.bend as FinLib
import ../Common/List.bend as ListLib
import ../DPGraph/Graph.bend as Graph
import ../DPGraph/Predicates.bend as Predicates

# Finite FormalCD diagrams, compatible signature extensions, naming/default
# well-formedness (soundness & completeness), name-preserving CD morphisms,
# and contravariant model reduct (SoSyM §6.1.1–3, B.4–B.5).

# ---------------------------------------------------------------------------
# Predefined kinds, map modes, reserved names, and extended predicate symbols
# ---------------------------------------------------------------------------

# [impl->req~formalcd-structure~1]
type PredefinedKind is Data:
  Singleton{}
  Primitive{}

# [impl->req~formalcd-structure~1]
type MapMode is Data:
  Ordinary{}
  Bag{}
  Inclusion{}

# [impl->req~formalcd-signature-extension~1]
type ExtSym<-E: Data> is Data:
  BuiltIn{+sym: Predicates.PredSym}
  Extra{+sym: E}

def predef_kind_eq(+a: PredefinedKind, +b: PredefinedKind) -> Bool:
  match a b:
    case Singleton{} Singleton{}: True{}
    case Singleton{} Primitive{}: False{}
    case Primitive{} Singleton{}: False{}
    case Primitive{} Primitive{}: True{}

def predef_kind_eq_refl(+a: PredefinedKind) -> {predef_kind_eq(a, a) == True{} : Bool}:
  match a:
    case Singleton{}: {==}
    case Primitive{}: {==}

def predef_kind_eq_sound(+a: PredefinedKind, +b: PredefinedKind,
    h: {predef_kind_eq(a, b) == True{} : Bool}) -> {a == b : PredefinedKind}:
  match a b:
    case Singleton{} Singleton{}: {==}
    case Singleton{} Primitive{}: Logic.false_eq_true_absurd(h, {Singleton{} == Primitive{} : PredefinedKind})
    case Primitive{} Singleton{}: Logic.false_eq_true_absurd(h, {Primitive{} == Singleton{} : PredefinedKind})
    case Primitive{} Primitive{}: {==}

def maybe_predef_eq(+a: Maybe<&2, PredefinedKind>, +b: Maybe<&2, PredefinedKind>) -> Bool:
  match a b:
    case None{} None{}: True{}
    case None{} Some{_}: False{}
    case Some{_} None{}: False{}
    case Some{ka} Some{kb}: predef_kind_eq(ka, kb)

def maybe_predef_eq_refl(+a: Maybe<&2, PredefinedKind>) ->
    {maybe_predef_eq(a, a) == True{} : Bool}:
  match a:
    case None{}: {==}
    case Some{k}: predef_kind_eq_refl(k)

def maybe_predef_eq_sound(+a: Maybe<&2, PredefinedKind>, +b: Maybe<&2, PredefinedKind>,
    h: {maybe_predef_eq(a, b) == True{} : Bool}) -> {a == b : Maybe<&2, PredefinedKind>}:
  match a b:
    case None{} None{}: {==}
    case None{} Some{kb}: Logic.false_eq_true_absurd(h, {None{} == Some{kb} : Maybe<&2, PredefinedKind>})
    case Some{ka} None{}: Logic.false_eq_true_absurd(h, {Some{ka} == None{} : Maybe<&2, PredefinedKind>})
    case Some{ka} Some{kb}:
      Equal.cong(PredefinedKind, Maybe<&2, PredefinedKind>, k => Some{k},
        ka, kb, predef_kind_eq_sound(ka, kb, h))

def maybe_predef_eq_complete(+a: Maybe<&2, PredefinedKind>, +b: Maybe<&2, PredefinedKind>,
    h: {a == b : Maybe<&2, PredefinedKind>}) -> {maybe_predef_eq(a, b) == True{} : Bool}:
  %h : {maybe_predef_eq(a, _) == True{} : Bool}
  maybe_predef_eq_refl(a)

def map_mode_eq(+a: MapMode, +b: MapMode) -> Bool:
  match a b:
    case Ordinary{} Ordinary{}: True{}
    case Bag{} Bag{}: True{}
    case Inclusion{} Inclusion{}: True{}
    case _ _: False{}

def map_mode_eq_refl(+a: MapMode) -> {map_mode_eq(a, a) == True{} : Bool}:
  match a:
    case Ordinary{}: {==}
    case Bag{}: {==}
    case Inclusion{}: {==}

def map_mode_eq_sound(+a: MapMode, +b: MapMode,
    h: {map_mode_eq(a, b) == True{} : Bool}) -> {a == b : MapMode}:
  match a b:
    case Ordinary{} Ordinary{}: {==}
    case Ordinary{} Bag{}: Logic.false_eq_true_absurd(h, {Ordinary{} == Bag{} : MapMode})
    case Ordinary{} Inclusion{}: Logic.false_eq_true_absurd(h, {Ordinary{} == Inclusion{} : MapMode})
    case Bag{} Ordinary{}: Logic.false_eq_true_absurd(h, {Bag{} == Ordinary{} : MapMode})
    case Bag{} Bag{}: {==}
    case Bag{} Inclusion{}: Logic.false_eq_true_absurd(h, {Bag{} == Inclusion{} : MapMode})
    case Inclusion{} Ordinary{}: Logic.false_eq_true_absurd(h, {Inclusion{} == Ordinary{} : MapMode})
    case Inclusion{} Bag{}: Logic.false_eq_true_absurd(h, {Inclusion{} == Bag{} : MapMode})
    case Inclusion{} Inclusion{}: {==}

def map_mode_eq_complete(+a: MapMode, +b: MapMode,
    h: {a == b : MapMode}) -> {map_mode_eq(a, b) == True{} : Bool}:
  %h : {map_mode_eq(a, _) == True{} : Bool}
  map_mode_eq_refl(a)

# Canonical reserved predefined class names (SoSyM §6.1.1–3, Figure 21b–c).
# [impl->req~formalcd-naming~1]
def reserved_names() -> List<&2, String>:
  ["*", "SING", "Int", "String", "Bool"]

# [impl->req~formalcd-naming~1]
def valid_predefined_name(+k: PredefinedKind, +s: String) -> Bool:
  match k:
    case Singleton{}:
      Bool.or(ListLib.str_eq(s, "*"), ListLib.str_eq(s, "SING"))
    case Primitive{}:
      Bool.or(ListLib.str_eq(s, "Int"),
        Bool.or(ListLib.str_eq(s, "String"), ListLib.str_eq(s, "Bool")))

# Two predefined entries conflict when both realize the singleton kind or
# both realize the same primitive predefined name.
# [impl->req~formalcd-naming~1]
def predef_conflict(+pi: Maybe<&2, PredefinedKind>, +ni: String,
    +pj: Maybe<&2, PredefinedKind>, +nj: String) -> Bool:
  match pi pj:
    case Some{Singleton{}} Some{Singleton{}}: True{}
    case Some{Primitive{}} Some{Primitive{}}: ListLib.str_eq(ni, nj)
    case _ _: False{}

# ---------------------------------------------------------------------------
# Unary arrow bindings and effective default formulas (SoSyM §6.1.1–3)
# ---------------------------------------------------------------------------

# [impl->req~formalcd-declarations~1]
def arrow_binding(+nv: Nat, +ne: Nat, +g: Graph.Graph<nv, ne>,
    +e: FinLib.At(ne)) -> Graph.GraphMap<2n, 1n, nv, ne>:
  Graph.GraphMap{
    FinLib.Cell{Graph.edge_src(nv, ne, g, e),
      FinLib.Cell{Graph.edge_tgt(nv, ne, g, e), FinLib.VNil{}}},
    FinLib.Cell{e, FinLib.VNil{}}
  }

# [impl->req~formalcd-declarations~1]
def builtin_unary_formula(-E: Data, +nv: Nat, +ne: Nat,
    +sym: Predicates.PredSym, +g: Graph.Graph<nv, ne>,
    +e: FinLib.At(ne)) -> Graph.Formula<ExtSym<E>, nv, ne>:
  Graph.Formula{BuiltIn{sym}, 2n, 1n, arrow_binding(nv, ne, g, e)}

# [impl->req~formalcd-declarations~1]
def inclusion_formula(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>, +e: FinLib.At(ne)) -> Graph.Formula<ExtSym<E>, nv, ne>:
  builtin_unary_formula(E, nv, ne, Predicates.Inclusion{}, g, e)

# [impl->req~formalcd-declarations~1]
def set_valued_formula(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>, +e: FinLib.At(ne)) -> Graph.Formula<ExtSym<E>, nv, ne>:
  builtin_unary_formula(E, nv, ne, Predicates.SetValued{}, g, e)

# [proof->req~formalcd-declarations~1]
def arrow_binding_comp(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +g1: Graph.Graph<nv1, ne1>, +g2: Graph.Graph<nv2, ne2>,
    +f: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +hf: {Graph.is_hom_bool(nv1, ne1, nv2, ne2, g1, g2, f) == True{} : Bool},
    +e: FinLib.At(ne1)) ->
    {Graph.comp_map(2n, 1n, nv1, ne1, nv2, ne2, arrow_binding(nv1, ne1, g1, e), f) ==
     arrow_binding(nv2, ne2, g2, Graph.apply_map(nv1, ne1, nv2, ne2, f, e)) :
     Graph.GraphMap<2n, 1n, nv2, ne2>}:
  match g1 g2 f:
    case Graph.Graph{s1, t1} Graph.Graph{s2, t2} Graph.GraphMap{fo, fm}:
      +es: {FinLib.get(FinLib.At(nv2), nv1, fo, FinLib.get(FinLib.At(nv1), ne1, s1, e)) ==
            FinLib.get(FinLib.At(nv2), ne2, s2, FinLib.get(FinLib.At(ne2), ne1, fm, e)) : FinLib.At(nv2)} =
        Graph.is_hom_edges_src(nv1, ne1, nv2, ne2, s1, t1, s2, t2, fo, fm, hf, e)
      +et: {FinLib.get(FinLib.At(nv2), nv1, fo, FinLib.get(FinLib.At(nv1), ne1, t1, e)) ==
            FinLib.get(FinLib.At(nv2), ne2, t2, FinLib.get(FinLib.At(ne2), ne1, fm, e)) : FinLib.At(nv2)} =
        Graph.is_hom_edges_tgt(nv1, ne1, nv2, ne2, s1, t1, s2, t2, fo, fm, hf, e)
      +v1: FinLib.Vec(FinLib.At(nv2), 1n) =
        FinLib.Cell{FinLib.get(FinLib.At(nv2), nv1, fo, FinLib.get(FinLib.At(nv1), ne1, t1, e)), FinLib.VNil{}}
      +v2: FinLib.Vec(FinLib.At(nv2), 1n) =
        FinLib.Cell{FinLib.get(FinLib.At(nv2), ne2, t2, FinLib.get(FinLib.At(ne2), ne1, fm, e)), FinLib.VNil{}}
      +ev: {v1 == v2 : FinLib.Vec(FinLib.At(nv2), 1n)} =
        Equal.cong(FinLib.At(nv2), FinLib.Vec(FinLib.At(nv2), 1n), x => FinLib.Cell{x, FinLib.VNil{}},
          FinLib.get(FinLib.At(nv2), nv1, fo, FinLib.get(FinLib.At(nv1), ne1, t1, e)),
          FinLib.get(FinLib.At(nv2), ne2, t2, FinLib.get(FinLib.At(ne2), ne1, fm, e)), et)
      Graph.graph_map_congr(2n, 1n, nv2, ne2,
        FinLib.Cell{FinLib.get(FinLib.At(nv2), nv1, fo, FinLib.get(FinLib.At(nv1), ne1, s1, e)), v1},
        FinLib.Cell{FinLib.get(FinLib.At(nv2), ne2, s2, FinLib.get(FinLib.At(ne2), ne1, fm, e)), v2},
        FinLib.Cell{FinLib.get(FinLib.At(ne2), ne1, fm, e), FinLib.VNil{}},
        FinLib.Cell{FinLib.get(FinLib.At(ne2), ne1, fm, e), FinLib.VNil{}},
        FinLib.cell_congr(FinLib.At(nv2), FinLib.Vec(FinLib.At(nv2), 1n),
          FinLib.get(FinLib.At(nv2), nv1, fo, FinLib.get(FinLib.At(nv1), ne1, s1, e)),
          FinLib.get(FinLib.At(nv2), ne2, s2, FinLib.get(FinLib.At(ne2), ne1, fm, e)),
          v1, v2, es, ev),
        {==})

# [proof->req~formalcd-declarations~1]
def inclusion_formula_translate(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +g1: Graph.Graph<nv1, ne1>, +g2: Graph.Graph<nv2, ne2>,
    +f: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +hf: {Graph.is_hom_bool(nv1, ne1, nv2, ne2, g1, g2, f) == True{} : Bool},
    +e: FinLib.At(ne1)) ->
    {Graph.translate(ExtSym<E>, nv1, ne1, nv2, ne2, inclusion_formula(E, nv1, ne1, g1, e), f) ==
     inclusion_formula(E, nv2, ne2, g2, Graph.apply_map(nv1, ne1, nv2, ne2, f, e)) :
     Graph.Formula<ExtSym<E>, nv2, ne2>}:
  Equal.cong(Graph.GraphMap<2n, 1n, nv2, ne2>, Graph.Formula<ExtSym<E>, nv2, ne2>,
    b => Graph.Formula{BuiltIn{Predicates.Inclusion{}}, 2n, 1n, b},
    Graph.comp_map(2n, 1n, nv1, ne1, nv2, ne2, arrow_binding(nv1, ne1, g1, e), f),
    arrow_binding(nv2, ne2, g2, Graph.apply_map(nv1, ne1, nv2, ne2, f, e)),
    arrow_binding_comp(nv1, ne1, nv2, ne2, g1, g2, f, hf, e))

# [proof->req~formalcd-declarations~1]
def set_valued_formula_translate(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +g1: Graph.Graph<nv1, ne1>, +g2: Graph.Graph<nv2, ne2>,
    +f: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +hf: {Graph.is_hom_bool(nv1, ne1, nv2, ne2, g1, g2, f) == True{} : Bool},
    +e: FinLib.At(ne1)) ->
    {Graph.translate(ExtSym<E>, nv1, ne1, nv2, ne2, set_valued_formula(E, nv1, ne1, g1, e), f) ==
     set_valued_formula(E, nv2, ne2, g2, Graph.apply_map(nv1, ne1, nv2, ne2, f, e)) :
     Graph.Formula<ExtSym<E>, nv2, ne2>}:
  Equal.cong(Graph.GraphMap<2n, 1n, nv2, ne2>, Graph.Formula<ExtSym<E>, nv2, ne2>,
    b => Graph.Formula{BuiltIn{Predicates.SetValued{}}, 2n, 1n, b},
    Graph.comp_map(2n, 1n, nv1, ne1, nv2, ne2, arrow_binding(nv1, ne1, g1, e), f),
    arrow_binding(nv2, ne2, g2, Graph.apply_map(nv1, ne1, nv2, ne2, f, e)),
    arrow_binding_comp(nv1, ne1, nv2, ne2, g1, g2, f, hf, e))

# ---------------------------------------------------------------------------
# Compatible signature extension and restrict_extend (SoSyM B.4–B.5)
# ---------------------------------------------------------------------------

# [impl->req~formalcd-signature-extension~1]
def embed_formula(-E: Data, -nv: Nat, -ne: Nat,
    phi: Graph.Formula<Predicates.PredSym, nv, ne>) -> Graph.Formula<ExtSym<E>, nv, ne>:
  match phi:
    case Graph.Formula{sym, anv, ane, b}:
      Graph.Formula{BuiltIn{sym}, anv, ane, b}

# [proof->req~formalcd-signature-extension~1]
def embed_formula_translate(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +phi: Graph.Formula<Predicates.PredSym, nv1, ne1>,
    +f: Graph.GraphMap<nv1, ne1, nv2, ne2>) ->
    {embed_formula(E, nv2, ne2, Graph.translate(Predicates.PredSym, nv1, ne1, nv2, ne2, phi, f)) ==
     Graph.translate(ExtSym<E>, nv1, ne1, nv2, ne2, embed_formula(E, nv1, ne1, phi), f) :
     Graph.Formula<ExtSym<E>, nv2, ne2>}:
  match phi:
    case Graph.Formula{_, _, _, _}: {==}

def unembed_formula(-E: Data, -nv: Nat, -ne: Nat,
    +fallback: Graph.Formula<Predicates.PredSym, nv, ne>,
    +phi: Graph.Formula<ExtSym<E>, nv, ne>) -> Graph.Formula<Predicates.PredSym, nv, ne>:
  match phi:
    case Graph.Formula{BuiltIn{p}, anv, ane, b}: Graph.Formula{p, anv, ane, b}
    case Graph.Formula{Extra{_}, _, _, _}: fallback

# [proof->req~formalcd-signature-extension~1]
def embed_formula_inj(-E: Data, -nv: Nat, -ne: Nat,
    +p1: Graph.Formula<Predicates.PredSym, nv, ne>,
    +p2: Graph.Formula<Predicates.PredSym, nv, ne>,
    h: {embed_formula(E, nv, ne, p1) == embed_formula(E, nv, ne, p2) : Graph.Formula<ExtSym<E>, nv, ne>}) ->
    {p1 == p2 : Graph.Formula<Predicates.PredSym, nv, ne>}:
  match p1 p2:
    case Graph.Formula{s1, av1, ae1, b1} Graph.Formula{s2, av2, ae2, b2}:
      Equal.cong(Graph.Formula<ExtSym<E>, nv, ne>, Graph.Formula<Predicates.PredSym, nv, ne>,
        x => unembed_formula(E, nv, ne, Graph.Formula{s1, av1, ae1, b1}, x),
        Graph.Formula{BuiltIn{s1}, av1, ae1, b1},
        Graph.Formula{BuiltIn{s2}, av2, ae2, b2}, h)

def extend_meaning_apply(-E: Data, -om_nv: Nat, -om_ne: Nat,
    fi: Graph.Formula<Predicates.PredSym, om_nv, om_ne> -> Bool,
    fj: Graph.Formula<E, om_nv, om_ne> -> Bool,
    phi: Graph.Formula<ExtSym<E>, om_nv, om_ne>) -> Bool:
  match phi:
    case Graph.Formula{BuiltIn{p}, anv, ane, b}: fi(Graph.Formula{p, anv, ane, b})
    case Graph.Formula{Extra{e}, anv, ane, b}: fj(Graph.Formula{e, anv, ane, b})

# [impl->req~formalcd-signature-extension~1]
def extend_interp(-E: Data, -om_nv: Nat, -om_ne: Nat,
    I: Graph.Interpretation<Predicates.PredSym, om_nv, om_ne>,
    J: Graph.Interpretation<E, om_nv, om_ne>) ->
    Graph.Interpretation<ExtSym<E>, om_nv, om_ne>:
  match I J:
    case Graph.Interpretation{fi} Graph.Interpretation{fj}:
      Graph.Interpretation{phi => extend_meaning_apply(E, om_nv, om_ne, fi, fj, phi)}

# [impl->req~formalcd-signature-extension~1]
def restrict_interp(-E: Data, -om_nv: Nat, -om_ne: Nat,
    K: Graph.Interpretation<ExtSym<E>, om_nv, om_ne>) ->
    Graph.Interpretation<Predicates.PredSym, om_nv, om_ne>:
  match K:
    case Graph.Interpretation{fk}:
      Graph.Interpretation{phi => fk(embed_formula(E, om_nv, om_ne, phi))}

# Built-in interpretations are invariant under ExtSym signature extension.
# [proof->req~formalcd-signature-extension~1]
def restrict_extend(-E: Data, -om_nv: Nat, -om_ne: Nat,
    I: Graph.Interpretation<Predicates.PredSym, om_nv, om_ne>,
    J: Graph.Interpretation<E, om_nv, om_ne>,
    +phi: Graph.Formula<Predicates.PredSym, om_nv, om_ne>) ->
    {Graph.interp_eval(Predicates.PredSym, om_nv, om_ne,
       restrict_interp(E, om_nv, om_ne, extend_interp(E, om_nv, om_ne, I, J)), phi) ==
     Graph.interp_eval(Predicates.PredSym, om_nv, om_ne, I, phi) : Bool}:
  match I J phi:
    case Graph.Interpretation{fi} Graph.Interpretation{fj} Graph.Formula{p, anv, ane, b}:
      {==}

# ---------------------------------------------------------------------------
# RawCD, decidable built-in unary membership, and Data-kinded WellFormed
# ---------------------------------------------------------------------------

# [impl->req~formalcd-structure~1]
type RawCD<-E: Data, -nv: Nat, -ne: Nat> is Data:
  RawCD{
    +dp: Graph.DPGraph<ExtSym<E>, nv, ne>,
    +class_names: FinLib.Vec(String, nv),
    +map_names: FinLib.Vec(String, ne),
    +predefined: FinLib.Vec(Maybe<&2, PredefinedKind>, nv),
    +modes: FinLib.Vec(MapMode, ne)
  }

def raw_dp(-E: Data, -nv: Nat, -ne: Nat, r: RawCD<E, nv, ne>) -> Graph.DPGraph<ExtSym<E>, nv, ne>:
  match r:
    case RawCD{dp, _, _, _, _}: dp

def raw_class_names(-E: Data, -nv: Nat, -ne: Nat, r: RawCD<E, nv, ne>) -> FinLib.Vec(String, nv):
  match r:
    case RawCD{_, cn, _, _, _}: cn

def raw_map_names(-E: Data, -nv: Nat, -ne: Nat, r: RawCD<E, nv, ne>) -> FinLib.Vec(String, ne):
  match r:
    case RawCD{_, _, mn, _, _}: mn

def raw_predefined(-E: Data, -nv: Nat, -ne: Nat, r: RawCD<E, nv, ne>) ->
    FinLib.Vec(Maybe<&2, PredefinedKind>, nv):
  match r:
    case RawCD{_, _, _, pr, _}: pr

def raw_modes(-E: Data, -nv: Nat, -ne: Nat, r: RawCD<E, nv, ne>) -> FinLib.Vec(MapMode, ne):
  match r:
    case RawCD{_, _, _, _, md}: md

# Decidable membership of built-in Inclusion / SetValued unary formulas
# polymorphic over any extra symbol type E.
type DefaultKind is Data:
  DInclusion{}
  DSetValued{}

def default_sym(dk: DefaultKind) -> Predicates.PredSym:
  match dk:
    case DInclusion{}: Predicates.Inclusion{}
    case DSetValued{}: Predicates.SetValued{}

def is_default_sym(+dk: DefaultKind, +p: Predicates.PredSym) -> Bool:
  match dk p:
    case DInclusion{} Predicates.Inclusion{}: True{}
    case DSetValued{} Predicates.SetValued{}: True{}
    case _ _: False{}

def is_default_sym_refl(+dk: DefaultKind) -> {is_default_sym(dk, default_sym(dk)) == True{} : Bool}:
  match dk:
    case DInclusion{}: {==}
    case DSetValued{}: {==}

def is_inclusion_sym_sound(+p: Predicates.PredSym,
    h: {is_default_sym(DInclusion{}, p) == True{} : Bool}) ->
    {Predicates.Inclusion{} == p : Predicates.PredSym}:
  match p:
    case Predicates.Inclusion{}: {==}
    case Predicates.Inverse{}: Logic.false_eq_true_absurd(h, {Predicates.Inclusion{} == Predicates.Inverse{} : Predicates.PredSym})
    case Predicates.Commutation{}: Logic.false_eq_true_absurd(h, {Predicates.Inclusion{} == Predicates.Commutation{} : Predicates.PredSym})
    case Predicates.KeyPred{k}: Logic.false_eq_true_absurd(h, {Predicates.Inclusion{} == Predicates.KeyPred{k} : Predicates.PredSym})
    case Predicates.Cover{k}: Logic.false_eq_true_absurd(h, {Predicates.Inclusion{} == Predicates.Cover{k} : Predicates.PredSym})
    case Predicates.Disjoint{k}: Logic.false_eq_true_absurd(h, {Predicates.Inclusion{} == Predicates.Disjoint{k} : Predicates.PredSym})
    case Predicates.SetValued{}: Logic.false_eq_true_absurd(h, {Predicates.Inclusion{} == Predicates.SetValued{} : Predicates.PredSym})
    case Predicates.Total{}: Logic.false_eq_true_absurd(h, {Predicates.Inclusion{} == Predicates.Total{} : Predicates.PredSym})
    case Predicates.SingleValued{}: Logic.false_eq_true_absurd(h, {Predicates.Inclusion{} == Predicates.SingleValued{} : Predicates.PredSym})
    case Predicates.TargetMult{r}: Logic.false_eq_true_absurd(h, {Predicates.Inclusion{} == Predicates.TargetMult{r} : Predicates.PredSym})
    case Predicates.SourceMult{r}: Logic.false_eq_true_absurd(h, {Predicates.Inclusion{} == Predicates.SourceMult{r} : Predicates.PredSym})

def is_set_valued_sym_sound(+p: Predicates.PredSym,
    h: {is_default_sym(DSetValued{}, p) == True{} : Bool}) ->
    {Predicates.SetValued{} == p : Predicates.PredSym}:
  match p:
    case Predicates.SetValued{}: {==}
    case Predicates.Inverse{}: Logic.false_eq_true_absurd(h, {Predicates.SetValued{} == Predicates.Inverse{} : Predicates.PredSym})
    case Predicates.Commutation{}: Logic.false_eq_true_absurd(h, {Predicates.SetValued{} == Predicates.Commutation{} : Predicates.PredSym})
    case Predicates.KeyPred{k}: Logic.false_eq_true_absurd(h, {Predicates.SetValued{} == Predicates.KeyPred{k} : Predicates.PredSym})
    case Predicates.Cover{k}: Logic.false_eq_true_absurd(h, {Predicates.SetValued{} == Predicates.Cover{k} : Predicates.PredSym})
    case Predicates.Disjoint{k}: Logic.false_eq_true_absurd(h, {Predicates.SetValued{} == Predicates.Disjoint{k} : Predicates.PredSym})
    case Predicates.Total{}: Logic.false_eq_true_absurd(h, {Predicates.SetValued{} == Predicates.Total{} : Predicates.PredSym})
    case Predicates.SingleValued{}: Logic.false_eq_true_absurd(h, {Predicates.SetValued{} == Predicates.SingleValued{} : Predicates.PredSym})
    case Predicates.Inclusion{}: Logic.false_eq_true_absurd(h, {Predicates.SetValued{} == Predicates.Inclusion{} : Predicates.PredSym})
    case Predicates.TargetMult{r}: Logic.false_eq_true_absurd(h, {Predicates.SetValued{} == Predicates.TargetMult{r} : Predicates.PredSym})
    case Predicates.SourceMult{r}: Logic.false_eq_true_absurd(h, {Predicates.SetValued{} == Predicates.SourceMult{r} : Predicates.PredSym})

def is_default_sym_sound(+dk: DefaultKind, +p: Predicates.PredSym,
    h: {is_default_sym(dk, p) == True{} : Bool}) ->
    {default_sym(dk) == p : Predicates.PredSym}:
  match dk:
    case DInclusion{}: is_inclusion_sym_sound(p, h)
    case DSetValued{}: is_set_valued_sym_sound(p, h)

def eq_default_formula_bool(-E: Data, +nv: Nat, +ne: Nat,
    +dk: DefaultKind, +b: Graph.GraphMap<2n, 1n, nv, ne>,
    +phi: Graph.Formula<ExtSym<E>, nv, ne>) -> Bool:
  match phi:
    case Graph.Formula{Extra{_}, _, _, _}: False{}
    case Graph.Formula{BuiltIn{p}, anv, ane, pb}:
      match anv:
        case 0n: False{}
        case 1n+v1:
          match v1:
            case 0n: False{}
            case 1n+v2:
              match v2:
                case 0n:
                  match ane:
                    case 0n: False{}
                    case 1n+e1:
                      match e1:
                        case 0n:
                          Bool.and(is_default_sym(dk, p),
                            Graph.graph_map_eq(2n, 1n, nv, ne, b, pb))
                        case 1n+_: False{}
                case 1n+_: False{}

def eq_default_formula_refl(-E: Data, +nv: Nat, +ne: Nat,
    +dk: DefaultKind, +b: Graph.GraphMap<2n, 1n, nv, ne>) ->
    {eq_default_formula_bool(E, nv, ne, dk, b,
       Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b}) == True{} : Bool}:
  Logic.and_join(is_default_sym(dk, default_sym(dk)), Graph.graph_map_eq(2n, 1n, nv, ne, b, b),
    is_default_sym_refl(dk), Graph.graph_map_eq_refl(2n, 1n, nv, ne, b))

def formula_unary_congr(-E: Data, -nv: Nat, -ne: Nat,
    +p1: Predicates.PredSym, +p2: Predicates.PredSym,
    +b1: Graph.GraphMap<2n, 1n, nv, ne>, +b2: Graph.GraphMap<2n, 1n, nv, ne>,
    ep: {p1 == p2 : Predicates.PredSym},
    eb: {b1 == b2 : Graph.GraphMap<2n, 1n, nv, ne>}) ->
    {Graph.Formula{BuiltIn{p1}, 2n, 1n, b1} ==
     Graph.Formula{BuiltIn{p2}, 2n, 1n, b2} : Graph.Formula<ExtSym<E>, nv, ne>}:
  %ep : {Graph.Formula{BuiltIn{p1}, 2n, 1n, b1} == Graph.Formula{BuiltIn{_}, 2n, 1n, b2} : Graph.Formula<ExtSym<E>, nv, ne>}
  %eb : {Graph.Formula{BuiltIn{p1}, 2n, 1n, b1} == Graph.Formula{BuiltIn{p1}, 2n, 1n, _} : Graph.Formula<ExtSym<E>, nv, ne>}
  {==}

def eq_default_formula_sound(-E: Data, +nv: Nat, +ne: Nat,
    +dk: DefaultKind, +b: Graph.GraphMap<2n, 1n, nv, ne>,
    +phi: Graph.Formula<ExtSym<E>, nv, ne>,
    +h: {eq_default_formula_bool(E, nv, ne, dk, b, phi) == True{} : Bool}) ->
    {Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b} == phi : Graph.Formula<ExtSym<E>, nv, ne>}:
  match phi:
    case Graph.Formula{Extra{ex}, anv, ane, pb}:
      Logic.false_eq_true_absurd(h,
        {Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b} == Graph.Formula{Extra{ex}, anv, ane, pb} :
         Graph.Formula<ExtSym<E>, nv, ne>})
    case Graph.Formula{BuiltIn{p}, anv, ane, pb}:
      match anv:
        case 0n:
          Logic.false_eq_true_absurd(h,
            {Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b} == Graph.Formula{BuiltIn{p}, 0n, ane, pb} :
             Graph.Formula<ExtSym<E>, nv, ne>})
        case 1n+v1:
          match v1:
            case 0n:
              Logic.false_eq_true_absurd(h,
                {Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b} == Graph.Formula{BuiltIn{p}, 1n, ane, pb} :
                 Graph.Formula<ExtSym<E>, nv, ne>})
            case 1n+v2:
              match v2:
                case 0n:
                  match ane:
                    case 0n:
                      Logic.false_eq_true_absurd(h,
                        {Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b} == Graph.Formula{BuiltIn{p}, 2n, 0n, pb} :
                         Graph.Formula<ExtSym<E>, nv, ne>})
                    case 1n+e1:
                      match e1:
                        case 0n:
                          formula_unary_congr(E, nv, ne, default_sym(dk), p, b, pb,
                            is_default_sym_sound(dk, p,
                              Logic.and_left(is_default_sym(dk, p), Graph.graph_map_eq(2n, 1n, nv, ne, b, pb), h)),
                            Graph.graph_map_eq_sound(2n, 1n, nv, ne, b, pb,
                              Logic.and_right(is_default_sym(dk, p), Graph.graph_map_eq(2n, 1n, nv, ne, b, pb), h)))
                        case 1n+e2:
                          Logic.false_eq_true_absurd(h,
                            {Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b} == Graph.Formula{BuiltIn{p}, 2n, 2n+e2, pb} :
                             Graph.Formula<ExtSym<E>, nv, ne>})
                case 1n+v3:
                  Logic.false_eq_true_absurd(h,
                    {Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b} == Graph.Formula{BuiltIn{p}, 3n+v3, ane, pb} :
                     Graph.Formula<ExtSym<E>, nv, ne>})

def eq_default_formula_complete(-E: Data, +nv: Nat, +ne: Nat,
    +dk: DefaultKind, +b: Graph.GraphMap<2n, 1n, nv, ne>,
    +phi: Graph.Formula<ExtSym<E>, nv, ne>,
    h: {Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b} == phi : Graph.Formula<ExtSym<E>, nv, ne>}) ->
    {eq_default_formula_bool(E, nv, ne, dk, b, phi) == True{} : Bool}:
  %h : {eq_default_formula_bool(E, nv, ne, dk, b, _) == True{} : Bool}
  eq_default_formula_refl(E, nv, ne, dk, b)

def mem_default_bool(-E: Data, +nv: Nat, +ne: Nat,
    +dk: DefaultKind, +b: Graph.GraphMap<2n, 1n, nv, ne>,
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>) -> Bool:
  match decls:
    case Nil{}: False{}
    case h <> t:
      Bool.or(eq_default_formula_bool(E, nv, ne, dk, b, h),
        mem_default_bool(E, nv, ne, dk, b, t))

def mem_inclusion_bool(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>, +e: FinLib.At(ne),
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>) -> Bool:
  mem_default_bool(E, nv, ne, DInclusion{}, arrow_binding(nv, ne, g, e), decls)

def mem_set_valued_bool(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>, +e: FinLib.At(ne),
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>) -> Bool:
  mem_default_bool(E, nv, ne, DSetValued{}, arrow_binding(nv, ne, g, e), decls)

def mem_default_sound_step(-E: Data, +nv: Nat, +ne: Nat,
    +dk: DefaultKind, +b: Graph.GraphMap<2n, 1n, nv, ne>,
    +hd: Graph.Formula<ExtSym<E>, nv, ne>,
    +tl: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>,
    s: Logic.OrData(
         {eq_default_formula_bool(E, nv, ne, dk, b, hd) == True{} : Bool},
         {mem_default_bool(E, nv, ne, dk, b, tl) == True{} : Bool}),
    ih: {mem_default_bool(E, nv, ne, dk, b, tl) == True{} : Bool} ->
        Graph.MemFormula(ExtSym<E>, nv, ne, Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b}, tl)) ->
    Graph.MemFormula(ExtSym<E>, nv, ne, Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b}, hd <> tl):
  match s:
    case Inl{eh}: Inl{eq_default_formula_sound(E, nv, ne, dk, b, hd, eh)}
    case Inr{et}: Inr{ih(et)}

def mem_default_sound(-E: Data, +nv: Nat, +ne: Nat,
    +dk: DefaultKind, +b: Graph.GraphMap<2n, 1n, nv, ne>,
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>,
    +h: {mem_default_bool(E, nv, ne, dk, b, decls) == True{} : Bool}) ->
    Graph.MemFormula(ExtSym<E>, nv, ne, Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b}, decls):
  match decls:
    case Nil{}:
      Logic.false_eq_true_absurd(h,
        Graph.MemFormula(ExtSym<E>, nv, ne, Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b}, Nil{}))
    case hd <> tl:
      mem_default_sound_step(E, nv, ne, dk, b, hd, tl,
        Logic.or_split(eq_default_formula_bool(E, nv, ne, dk, b, hd),
          mem_default_bool(E, nv, ne, dk, b, tl), h),
        et => mem_default_sound(E, nv, ne, dk, b, tl, et))

def mem_default_complete(-E: Data, +nv: Nat, +ne: Nat,
    +dk: DefaultKind, +b: Graph.GraphMap<2n, 1n, nv, ne>,
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>,
    +m: Graph.MemFormula(ExtSym<E>, nv, ne, Graph.Formula{BuiltIn{default_sym(dk)}, 2n, 1n, b}, decls)) ->
    {mem_default_bool(E, nv, ne, dk, b, decls) == True{} : Bool}:
  match decls:
    case Nil{}:
      Empty.absurd({mem_default_bool(E, nv, ne, dk, b, Nil{}) == True{} : Bool}, m)
    case hd <> tl:
      match m:
        case Inl{eq}:
          Logic.or_left_true(eq_default_formula_bool(E, nv, ne, dk, b, hd),
            mem_default_bool(E, nv, ne, dk, b, tl),
            eq_default_formula_complete(E, nv, ne, dk, b, hd, eq))
        case Inr{mt}:
          Logic.or_right_true(eq_default_formula_bool(E, nv, ne, dk, b, hd),
            mem_default_bool(E, nv, ne, dk, b, tl),
            mem_default_complete(E, nv, ne, dk, b, tl, mt))

# ---------------------------------------------------------------------------
# Class naming, unique predefined realizations, edge defaults, and WellFormed
# ---------------------------------------------------------------------------

def class_name_valid_bool(+cn: String, +pr: Maybe<&2, PredefinedKind>) -> Bool:
  match pr:
    case None{}: Bool.not(ListLib.mem_str(cn, reserved_names()))
    case Some{k}: valid_predefined_name(k, cn)

# [impl->req~formalcd-naming~1]
def ClassNameValid(+cn: String, +pr: Maybe<&2, PredefinedKind>) -> Data:
  match pr:
    case None{}: {ListLib.mem_str(cn, reserved_names()) == False{} : Bool}
    case Some{k}: {valid_predefined_name(k, cn) == True{} : Bool}

def class_name_valid_sound(+cn: String, +pr: Maybe<&2, PredefinedKind>,
    h: {class_name_valid_bool(cn, pr) == True{} : Bool}) -> ClassNameValid(cn, pr):
  match pr:
    case None{}: Logic.not_true_to_false(ListLib.mem_str(cn, reserved_names()), h)
    case Some{_}: h

def class_name_valid_complete(+cn: String, +pr: Maybe<&2, PredefinedKind>,
    w: ClassNameValid(cn, pr)) -> {class_name_valid_bool(cn, pr) == True{} : Bool}:
  match pr:
    case None{}:
      %Equal.sym(Bool, ListLib.mem_str(cn, reserved_names()), False{}, w) : {Bool.not(_) == True{} : Bool}
      {==}
    case Some{_}: w

def class_names_valid_bool(+nv: Nat, +cnames: FinLib.Vec(String, nv),
    +predefs: FinLib.Vec(Maybe<&2, PredefinedKind>, nv)) -> Bool:
  match nv:
    case 0n: True{}
    case 1n+p:
      match cnames predefs:
        case FinLib.Cell{cn, tcn} FinLib.Cell{pr, tpr}:
          Bool.and(class_name_valid_bool(cn, pr), class_names_valid_bool(p, tcn, tpr))

# [impl->req~formalcd-naming~1]
def ClassNamesValid(+nv: Nat, +cnames: FinLib.Vec(String, nv),
    +predefs: FinLib.Vec(Maybe<&2, PredefinedKind>, nv)) -> Data:
  match nv:
    case 0n: Unit
    case 1n+p:
      match cnames predefs:
        case FinLib.Cell{cn, tcn} FinLib.Cell{pr, tpr}:
          Logic.And(ClassNameValid(cn, pr), ClassNamesValid(p, tcn, tpr))

def class_names_valid_sound(+nv: Nat, +cnames: FinLib.Vec(String, nv),
    +predefs: FinLib.Vec(Maybe<&2, PredefinedKind>, nv),
    +h: {class_names_valid_bool(nv, cnames, predefs) == True{} : Bool}) ->
    ClassNamesValid(nv, cnames, predefs):
  match nv:
    case 0n: Unit{}
    case 1n+p:
      match cnames predefs:
        case FinLib.Cell{cn, tcn} FinLib.Cell{pr, tpr}:
          (class_name_valid_sound(cn, pr,
             Logic.and_left(class_name_valid_bool(cn, pr), class_names_valid_bool(p, tcn, tpr), h)),
           class_names_valid_sound(p, tcn, tpr,
             Logic.and_right(class_name_valid_bool(cn, pr), class_names_valid_bool(p, tcn, tpr), h)))

def class_names_valid_complete(+nv: Nat, +cnames: FinLib.Vec(String, nv),
    +predefs: FinLib.Vec(Maybe<&2, PredefinedKind>, nv),
    +w: ClassNamesValid(nv, cnames, predefs)) ->
    {class_names_valid_bool(nv, cnames, predefs) == True{} : Bool}:
  match nv:
    case 0n: {==}
    case 1n+p:
      match cnames predefs w:
        case FinLib.Cell{cn, tcn} FinLib.Cell{pr, tpr} Tuple{wh, wt}:
          Logic.and_join(class_name_valid_bool(cn, pr), class_names_valid_bool(p, tcn, tpr),
            class_name_valid_complete(cn, pr, wh),
            class_names_valid_complete(p, tcn, tpr, wt))

def class_name_valid_at(+nv: Nat, +cnames: FinLib.Vec(String, nv),
    +predefs: FinLib.Vec(Maybe<&2, PredefinedKind>, nv),
    +w: ClassNamesValid(nv, cnames, predefs), +i: FinLib.At(nv)) ->
    ClassNameValid(FinLib.get(String, nv, cnames, i),
      FinLib.get(Maybe<&2, PredefinedKind>, nv, predefs, i)):
  match nv:
    case 0n:
      Empty.absurd(
        ClassNameValid(FinLib.get(String, 0n, cnames, i),
          FinLib.get(Maybe<&2, PredefinedKind>, 0n, predefs, i)), i)
    case 1n+p:
      match cnames predefs w:
        case FinLib.Cell{cn, tcn} FinLib.Cell{pr, tpr} Tuple{wh, wt}:
          match i:
            case FinLib.ZeroIndex{}: wh
            case FinLib.NextIndex{j}: class_name_valid_at(p, tcn, tpr, wt, j)

# Pairwise uniqueness of predefined realizations across distinct vertices.
def no_conflict_with_bool(+m: Nat, +p0: Maybe<&2, PredefinedKind>, +n0: String,
    +cnames: FinLib.Vec(String, m), +predefs: FinLib.Vec(Maybe<&2, PredefinedKind>, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match cnames predefs:
        case FinLib.Cell{nj, tcn} FinLib.Cell{pj, tpr}:
          Bool.and(Bool.not(predef_conflict(p0, n0, pj, nj)),
            no_conflict_with_bool(p, p0, n0, tcn, tpr))

def NoConflictWith(+m: Nat, +p0: Maybe<&2, PredefinedKind>, +n0: String,
    +cnames: FinLib.Vec(String, m), +predefs: FinLib.Vec(Maybe<&2, PredefinedKind>, m)) -> Data:
  match m:
    case 0n: Unit
    case 1n+p:
      match cnames predefs:
        case FinLib.Cell{nj, tcn} FinLib.Cell{pj, tpr}:
          Logic.And({predef_conflict(p0, n0, pj, nj) == False{} : Bool},
            NoConflictWith(p, p0, n0, tcn, tpr))

def no_conflict_with_sound(+m: Nat, +p0: Maybe<&2, PredefinedKind>, +n0: String,
    +cnames: FinLib.Vec(String, m), +predefs: FinLib.Vec(Maybe<&2, PredefinedKind>, m),
    +h: {no_conflict_with_bool(m, p0, n0, cnames, predefs) == True{} : Bool}) ->
    NoConflictWith(m, p0, n0, cnames, predefs):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match cnames predefs:
        case FinLib.Cell{nj, tcn} FinLib.Cell{pj, tpr}:
          (Logic.not_true_to_false(predef_conflict(p0, n0, pj, nj),
             Logic.and_left(Bool.not(predef_conflict(p0, n0, pj, nj)),
               no_conflict_with_bool(p, p0, n0, tcn, tpr), h)),
           no_conflict_with_sound(p, p0, n0, tcn, tpr,
             Logic.and_right(Bool.not(predef_conflict(p0, n0, pj, nj)),
               no_conflict_with_bool(p, p0, n0, tcn, tpr), h)))

def no_conflict_with_complete(+m: Nat, +p0: Maybe<&2, PredefinedKind>, +n0: String,
    +cnames: FinLib.Vec(String, m), +predefs: FinLib.Vec(Maybe<&2, PredefinedKind>, m),
    +w: NoConflictWith(m, p0, n0, cnames, predefs)) ->
    {no_conflict_with_bool(m, p0, n0, cnames, predefs) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match cnames predefs w:
        case FinLib.Cell{nj, tcn} FinLib.Cell{pj, tpr} Tuple{wh, wt}:
          Logic.and_join(Bool.not(predef_conflict(p0, n0, pj, nj)),
            no_conflict_with_bool(p, p0, n0, tcn, tpr),
            Equal.cong(Bool, Bool, Bool.not, predef_conflict(p0, n0, pj, nj), False{}, wh),
            no_conflict_with_complete(p, p0, n0, tcn, tpr, wt))

def unique_predefined_bool(+nv: Nat, +cnames: FinLib.Vec(String, nv),
    +predefs: FinLib.Vec(Maybe<&2, PredefinedKind>, nv)) -> Bool:
  match nv:
    case 0n: True{}
    case 1n+p:
      match cnames predefs:
        case FinLib.Cell{ni, tcn} FinLib.Cell{pi, tpr}:
          Bool.and(no_conflict_with_bool(p, pi, ni, tcn, tpr),
            unique_predefined_bool(p, tcn, tpr))

# [impl->req~formalcd-naming~1]
def UniquePredefined(+nv: Nat, +cnames: FinLib.Vec(String, nv),
    +predefs: FinLib.Vec(Maybe<&2, PredefinedKind>, nv)) -> Data:
  match nv:
    case 0n: Unit
    case 1n+p:
      match cnames predefs:
        case FinLib.Cell{ni, tcn} FinLib.Cell{pi, tpr}:
          Logic.And(NoConflictWith(p, pi, ni, tcn, tpr), UniquePredefined(p, tcn, tpr))

def unique_predefined_sound(+nv: Nat, +cnames: FinLib.Vec(String, nv),
    +predefs: FinLib.Vec(Maybe<&2, PredefinedKind>, nv),
    +h: {unique_predefined_bool(nv, cnames, predefs) == True{} : Bool}) ->
    UniquePredefined(nv, cnames, predefs):
  match nv:
    case 0n: Unit{}
    case 1n+p:
      match cnames predefs:
        case FinLib.Cell{ni, tcn} FinLib.Cell{pi, tpr}:
          (no_conflict_with_sound(p, pi, ni, tcn, tpr,
             Logic.and_left(no_conflict_with_bool(p, pi, ni, tcn, tpr),
               unique_predefined_bool(p, tcn, tpr), h)),
           unique_predefined_sound(p, tcn, tpr,
             Logic.and_right(no_conflict_with_bool(p, pi, ni, tcn, tpr),
               unique_predefined_bool(p, tcn, tpr), h)))

def unique_predefined_complete(+nv: Nat, +cnames: FinLib.Vec(String, nv),
    +predefs: FinLib.Vec(Maybe<&2, PredefinedKind>, nv),
    +w: UniquePredefined(nv, cnames, predefs)) ->
    {unique_predefined_bool(nv, cnames, predefs) == True{} : Bool}:
  match nv:
    case 0n: {==}
    case 1n+p:
      match cnames predefs w:
        case FinLib.Cell{ni, tcn} FinLib.Cell{pi, tpr} Tuple{wh, wt}:
          Logic.and_join(no_conflict_with_bool(p, pi, ni, tcn, tpr),
            unique_predefined_bool(p, tcn, tpr),
            no_conflict_with_complete(p, pi, ni, tcn, tpr, wh),
            unique_predefined_complete(p, tcn, tpr, wt))

# Edge naming ("isA" on inclusions) and effective defaults (Inclusion / Ordinary; Bag exempt).
def edge_valid_bool(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>,
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>,
    +mname: String, +mode: MapMode, +e: FinLib.At(ne)) -> Bool:
  match mode:
    case Ordinary{}: mem_set_valued_bool(E, nv, ne, g, e, decls)
    case Bag{}: True{}
    case Inclusion{}:
      Bool.and(ListLib.str_eq(mname, "isA"), mem_inclusion_bool(E, nv, ne, g, e, decls))

# [impl->req~formalcd-declarations~1]
def EdgeValid(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>,
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>,
    +mname: String, +mode: MapMode, +e: FinLib.At(ne)) -> Data:
  match mode:
    case Ordinary{}:
      Graph.MemFormula(ExtSym<E>, nv, ne, set_valued_formula(E, nv, ne, g, e), decls)
    case Bag{}: Unit
    case Inclusion{}:
      Logic.And(
        {mname == "isA" : String},
        Graph.MemFormula(ExtSym<E>, nv, ne, inclusion_formula(E, nv, ne, g, e), decls))

def edge_valid_sound(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>,
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>,
    +mname: String, +mode: MapMode, +e: FinLib.At(ne),
    +h: {edge_valid_bool(E, nv, ne, g, decls, mname, mode, e) == True{} : Bool}) ->
    EdgeValid(E, nv, ne, g, decls, mname, mode, e):
  match mode:
    case Ordinary{}:
      mem_default_sound(E, nv, ne, DSetValued{}, arrow_binding(nv, ne, g, e), decls, h)
    case Bag{}: Unit{}
    case Inclusion{}:
      (ListLib.str_eq_sound(mname, "isA",
         Logic.and_left(ListLib.str_eq(mname, "isA"), mem_inclusion_bool(E, nv, ne, g, e, decls), h)),
       mem_default_sound(E, nv, ne, DInclusion{}, arrow_binding(nv, ne, g, e), decls,
         Logic.and_right(ListLib.str_eq(mname, "isA"), mem_inclusion_bool(E, nv, ne, g, e, decls), h)))

def edge_valid_complete(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>,
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>,
    +mname: String, +mode: MapMode, +e: FinLib.At(ne),
    +w: EdgeValid(E, nv, ne, g, decls, mname, mode, e)) ->
    {edge_valid_bool(E, nv, ne, g, decls, mname, mode, e) == True{} : Bool}:
  match mode:
    case Ordinary{}:
      mem_default_complete(E, nv, ne, DSetValued{}, arrow_binding(nv, ne, g, e), decls, w)
    case Bag{}: {==}
    case Inclusion{}:
      match w:
        case (hn, hm):
          Logic.and_join(ListLib.str_eq(mname, "isA"), mem_inclusion_bool(E, nv, ne, g, e, decls),
            ListLib.str_eq_complete(mname, "isA", hn),
            mem_default_complete(E, nv, ne, DInclusion{}, arrow_binding(nv, ne, g, e), decls, hm))

def all_edges_valid_bool(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>,
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>,
    +m: Nat, +es: FinLib.Vec(FinLib.At(ne), m),
    +mnames: FinLib.Vec(String, m), +modes: FinLib.Vec(MapMode, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match es mnames modes:
        case FinLib.Cell{e, tes} FinLib.Cell{mn, tmn} FinLib.Cell{md, tmd}:
          Bool.and(edge_valid_bool(E, nv, ne, g, decls, mn, md, e),
            all_edges_valid_bool(E, nv, ne, g, decls, p, tes, tmn, tmd))

# [impl->req~formalcd-declarations~1]
def AllEdgesValid(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>,
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>,
    +m: Nat, +es: FinLib.Vec(FinLib.At(ne), m),
    +mnames: FinLib.Vec(String, m), +modes: FinLib.Vec(MapMode, m)) -> Data:
  match m:
    case 0n: Unit
    case 1n+p:
      match es mnames modes:
        case FinLib.Cell{e, tes} FinLib.Cell{mn, tmn} FinLib.Cell{md, tmd}:
          Logic.And(EdgeValid(E, nv, ne, g, decls, mn, md, e),
            AllEdgesValid(E, nv, ne, g, decls, p, tes, tmn, tmd))

def all_edges_valid_sound(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>,
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>,
    +m: Nat, +es: FinLib.Vec(FinLib.At(ne), m),
    +mnames: FinLib.Vec(String, m), +modes: FinLib.Vec(MapMode, m),
    +h: {all_edges_valid_bool(E, nv, ne, g, decls, m, es, mnames, modes) == True{} : Bool}) ->
    AllEdgesValid(E, nv, ne, g, decls, m, es, mnames, modes):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match es mnames modes:
        case FinLib.Cell{e, tes} FinLib.Cell{mn, tmn} FinLib.Cell{md, tmd}:
          (edge_valid_sound(E, nv, ne, g, decls, mn, md, e,
             Logic.and_left(edge_valid_bool(E, nv, ne, g, decls, mn, md, e),
               all_edges_valid_bool(E, nv, ne, g, decls, p, tes, tmn, tmd), h)),
           all_edges_valid_sound(E, nv, ne, g, decls, p, tes, tmn, tmd,
             Logic.and_right(edge_valid_bool(E, nv, ne, g, decls, mn, md, e),
               all_edges_valid_bool(E, nv, ne, g, decls, p, tes, tmn, tmd), h)))

def all_edges_valid_complete(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>,
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>,
    +m: Nat, +es: FinLib.Vec(FinLib.At(ne), m),
    +mnames: FinLib.Vec(String, m), +modes: FinLib.Vec(MapMode, m),
    +w: AllEdgesValid(E, nv, ne, g, decls, m, es, mnames, modes)) ->
    {all_edges_valid_bool(E, nv, ne, g, decls, m, es, mnames, modes) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match es mnames modes w:
        case FinLib.Cell{e, tes} FinLib.Cell{mn, tmn} FinLib.Cell{md, tmd} Tuple{wh, wt}:
          Logic.and_join(edge_valid_bool(E, nv, ne, g, decls, mn, md, e),
            all_edges_valid_bool(E, nv, ne, g, decls, p, tes, tmn, tmd),
            edge_valid_complete(E, nv, ne, g, decls, mn, md, e, wh),
            all_edges_valid_complete(E, nv, ne, g, decls, p, tes, tmn, tmd, wt))

def all_edges_valid_at(-E: Data, +nv: Nat, +ne: Nat,
    +g: Graph.Graph<nv, ne>,
    +decls: List<&2, Graph.Formula<ExtSym<E>, nv, ne>>,
    +m: Nat, +es: FinLib.Vec(FinLib.At(ne), m),
    +mnames: FinLib.Vec(String, m), +modes: FinLib.Vec(MapMode, m),
    +w: AllEdgesValid(E, nv, ne, g, decls, m, es, mnames, modes),
    +i: FinLib.At(m)) ->
    EdgeValid(E, nv, ne, g, decls,
      FinLib.get(String, m, mnames, i),
      FinLib.get(MapMode, m, modes, i),
      FinLib.get(FinLib.At(ne), m, es, i)):
  match m:
    case 0n:
      Empty.absurd(
        EdgeValid(E, nv, ne, g, decls,
          FinLib.get(String, 0n, mnames, i),
          FinLib.get(MapMode, 0n, modes, i),
          FinLib.get(FinLib.At(ne), 0n, es, i)), i)
    case 1n+p:
      match es mnames modes w:
        case FinLib.Cell{e, tes} FinLib.Cell{mn, tmn} FinLib.Cell{md, tmd} Tuple{wh, wt}:
          match i:
            case FinLib.ZeroIndex{}: wh
            case FinLib.NextIndex{j}: all_edges_valid_at(E, nv, ne, g, decls, p, tes, tmn, tmd, wt, j)

# [impl->req~formalcd-structure~1]
# [impl->req~formalcd-naming~1]
# [impl->req~formalcd-declarations~1]
def well_formed_bool(-E: Data, +nv: Nat, +ne: Nat, +raw: RawCD<E, nv, ne>) -> Bool:
  match raw:
    case RawCD{Graph.DPGraph{carrier, decls}, cnames, mnames, predefs, modes}:
      Bool.and(
        class_names_valid_bool(nv, cnames, predefs),
        Bool.and(
          unique_predefined_bool(nv, cnames, predefs),
          all_edges_valid_bool(E, nv, ne, carrier, decls, ne, FinLib.indices(ne), mnames, modes)))

# [impl->req~formalcd-structure~1]
# [impl->req~formalcd-naming~1]
# [impl->req~formalcd-declarations~1]
type WellFormed<-E: Data, -nv: Nat, -ne: Nat, -raw: RawCD<E, nv, ne>> is Data:
  WellFormed{
    +class_names_ok: ClassNamesValid(nv, raw_class_names(E, nv, ne, raw), raw_predefined(E, nv, ne, raw)),
    +unique_predef_ok: UniquePredefined(nv, raw_class_names(E, nv, ne, raw), raw_predefined(E, nv, ne, raw)),
    +edges_ok: AllEdgesValid(E, nv, ne,
        Graph.dp_carrier(ExtSym<E>, nv, ne, raw_dp(E, nv, ne, raw)),
        Graph.dp_decls(ExtSym<E>, nv, ne, raw_dp(E, nv, ne, raw)),
        ne, FinLib.indices(ne),
        raw_map_names(E, nv, ne, raw),
        raw_modes(E, nv, ne, raw))
  }

# [proof->req~formalcd-structure~1]
# [proof->req~formalcd-naming~1]
# [proof->req~formalcd-declarations~1]
def well_formed_sound(-E: Data, +nv: Nat, +ne: Nat, +raw: RawCD<E, nv, ne>,
    +h: {well_formed_bool(E, nv, ne, raw) == True{} : Bool}) ->
    WellFormed<E, nv, ne, raw>:
  match raw:
    case RawCD{Graph.DPGraph{carrier, decls}, cnames, mnames, predefs, modes}:
      +b1: Bool = class_names_valid_bool(nv, cnames, predefs)
      +b2: Bool = unique_predefined_bool(nv, cnames, predefs)
      +b3: Bool = all_edges_valid_bool(E, nv, ne, carrier, decls, ne, FinLib.indices(ne), mnames, modes)
      +h23: {Bool.and(b2, b3) == True{} : Bool} = Logic.and_right(b1, Bool.and(b2, b3), h)
      WellFormed{
        class_names_valid_sound(nv, cnames, predefs, Logic.and_left(b1, Bool.and(b2, b3), h)),
        unique_predefined_sound(nv, cnames, predefs, Logic.and_left(b2, b3, h23)),
        all_edges_valid_sound(E, nv, ne, carrier, decls, ne, FinLib.indices(ne), mnames, modes,
          Logic.and_right(b2, b3, h23))
      }

# [proof->req~formalcd-structure~1]
# [proof->req~formalcd-naming~1]
# [proof->req~formalcd-declarations~1]
def well_formed_complete(-E: Data, +nv: Nat, +ne: Nat, +raw: RawCD<E, nv, ne>,
    +wf: WellFormed<E, nv, ne, raw>) ->
    {well_formed_bool(E, nv, ne, raw) == True{} : Bool}:
  match raw wf:
    case RawCD{Graph.DPGraph{carrier, decls}, cnames, mnames, predefs, modes} WellFormed{hc, hu, he}:
      Logic.and_join(
        class_names_valid_bool(nv, cnames, predefs),
        Bool.and(unique_predefined_bool(nv, cnames, predefs),
          all_edges_valid_bool(E, nv, ne, carrier, decls, ne, FinLib.indices(ne), mnames, modes)),
        class_names_valid_complete(nv, cnames, predefs, hc),
        Logic.and_join(
          unique_predefined_bool(nv, cnames, predefs),
          all_edges_valid_bool(E, nv, ne, carrier, decls, ne, FinLib.indices(ne), mnames, modes),
          unique_predefined_complete(nv, cnames, predefs, hu),
          all_edges_valid_complete(E, nv, ne, carrier, decls, ne, FinLib.indices(ne), mnames, modes, he)))

# [impl->req~formalcd-structure~1]
type CD<-E: Data, -nv: Nat, -ne: Nat> is Data:
  CD{+raw: RawCD<E, nv, ne>, +wf: WellFormed<E, nv, ne, raw>}

def cd_raw(-E: Data, -nv: Nat, -ne: Nat, c: CD<E, nv, ne>) -> RawCD<E, nv, ne>:
  match c:
    case CD{r, _}: r

def cd_wf(-E: Data, -nv: Nat, -ne: Nat, c: CD<E, nv, ne>) ->
    WellFormed<E, nv, ne, cd_raw(E, nv, ne, c)>:
  match c:
    case CD{_, w}: w

def cd_dp(-E: Data, -nv: Nat, -ne: Nat, c: CD<E, nv, ne>) -> Graph.DPGraph<ExtSym<E>, nv, ne>:
  raw_dp(E, nv, ne, cd_raw(E, nv, ne, c))

# ---------------------------------------------------------------------------
# Name- and mode-preserving CD morphisms and contravariant model reduct
# ---------------------------------------------------------------------------

def vec_pullback_map_next(-A: Data, +m: Nat, +p: Nat,
    +idx: FinLib.Vec(FinLib.At(p), m), +hd: A, +tl: FinLib.Vec(A, p)) ->
    {Predicates.vec_pullback(A, m, 1n+p, FinLib.vec_map_next(p, m, idx), FinLib.Cell{hd, tl}) ==
     Predicates.vec_pullback(A, m, p, idx, tl) : FinLib.Vec(A, m)}:
  match m:
    case 0n: {==}
    case 1n+q:
      match idx:
        case FinLib.Cell{i, rest}:
          Equal.cong(FinLib.Vec(A, q), FinLib.Vec(A, 1n+q),
            t => FinLib.Cell{FinLib.get(A, p, tl, i), t},
            Predicates.vec_pullback(A, q, 1n+p, FinLib.vec_map_next(p, q, rest), FinLib.Cell{hd, tl}),
            Predicates.vec_pullback(A, q, p, rest, tl),
            vec_pullback_map_next(A, q, p, rest, hd, tl))

def vec_pullback_indices(-A: Data, +n: Nat, +xs: FinLib.Vec(A, n)) ->
    {Predicates.vec_pullback(A, n, n, FinLib.indices(n), xs) == xs : FinLib.Vec(A, n)}:
  match n:
    case 0n:
      match xs:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}:
          Equal.cong(FinLib.Vec(A, p), FinLib.Vec(A, 1n+p), t => FinLib.Cell{hd, t},
            Predicates.vec_pullback(A, p, 1n+p, FinLib.vec_map_next(p, p, FinLib.indices(p)), FinLib.Cell{hd, tl}),
            tl,
            Equal.trans(FinLib.Vec(A, p),
              Predicates.vec_pullback(A, p, 1n+p, FinLib.vec_map_next(p, p, FinLib.indices(p)), FinLib.Cell{hd, tl}),
              Predicates.vec_pullback(A, p, p, FinLib.indices(p), tl),
              tl,
              vec_pullback_map_next(A, p, p, FinLib.indices(p), hd, tl),
              vec_pullback_indices(A, p, tl)))

def preserves_vertex_meta_go(+nv1: Nat, +nv2: Nat,
    +cn1: FinLib.Vec(String, nv1), +pr1: FinLib.Vec(Maybe<&2, PredefinedKind>, nv1),
    +cn2: FinLib.Vec(String, nv2), +pr2: FinLib.Vec(Maybe<&2, PredefinedKind>, nv2),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1)) -> Bool:
  match nv1:
    case 0n: True{}
    case 1n+p:
      match cn1 pr1 fo:
        case FinLib.Cell{c1, tcn1} FinLib.Cell{p1, tpr1} FinLib.Cell{v2, tfo}:
          Bool.and(
            Bool.and(
              ListLib.str_eq(FinLib.get(String, nv2, cn2, v2), c1),
              maybe_predef_eq(FinLib.get(Maybe<&2, PredefinedKind>, nv2, pr2, v2), p1)),
            preserves_vertex_meta_go(p, nv2, tcn1, tpr1, cn2, pr2, tfo))

def preserves_edge_meta_go(+ne1: Nat, +ne2: Nat,
    +mn1: FinLib.Vec(String, ne1), +md1: FinLib.Vec(MapMode, ne1),
    +mn2: FinLib.Vec(String, ne2), +md2: FinLib.Vec(MapMode, ne2),
    +fm: FinLib.Vec(FinLib.At(ne2), ne1)) -> Bool:
  match ne1:
    case 0n: True{}
    case 1n+p:
      match mn1 md1 fm:
        case FinLib.Cell{m1, tmn1} FinLib.Cell{d1, tmd1} FinLib.Cell{e2, tfm}:
          Bool.and(
            Bool.and(
              ListLib.str_eq(FinLib.get(String, ne2, mn2, e2), m1),
              map_mode_eq(FinLib.get(MapMode, ne2, md2, e2), d1)),
            preserves_edge_meta_go(p, ne2, tmn1, tmd1, mn2, md2, tfm))

# [impl->req~formalcd-morphisms~1]
def preserves_meta_bool(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +r1: RawCD<E, nv1, ne1>, +r2: RawCD<E, nv2, ne2>,
    +gm: Graph.GraphMap<nv1, ne1, nv2, ne2>) -> Bool:
  match r1 r2 gm:
    case RawCD{_, cn1, mn1, pr1, md1} RawCD{_, cn2, mn2, pr2, md2} Graph.GraphMap{fo, fm}:
      Bool.and(
        preserves_vertex_meta_go(nv1, nv2, cn1, pr1, cn2, pr2, fo),
        preserves_edge_meta_go(ne1, ne2, mn1, md1, mn2, md2, fm))

def vertex_meta_cn_at(+nv1: Nat, +nv2: Nat,
    +cn1: FinLib.Vec(String, nv1), +pr1: FinLib.Vec(Maybe<&2, PredefinedKind>, nv1),
    +cn2: FinLib.Vec(String, nv2), +pr2: FinLib.Vec(Maybe<&2, PredefinedKind>, nv2),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1),
    +h: {preserves_vertex_meta_go(nv1, nv2, cn1, pr1, cn2, pr2, fo) == True{} : Bool},
    +v: FinLib.At(nv1)) ->
    {FinLib.get(String, nv2, cn2, FinLib.get(FinLib.At(nv2), nv1, fo, v)) ==
     FinLib.get(String, nv1, cn1, v) : String}:
  match nv1:
    case 0n:
      Empty.absurd(
        {FinLib.get(String, nv2, cn2, FinLib.get(FinLib.At(nv2), 0n, fo, v)) ==
         FinLib.get(String, 0n, cn1, v) : String}, v)
    case 1n+p:
      match cn1 pr1 fo:
        case FinLib.Cell{c1, tcn1} FinLib.Cell{p1, tpr1} FinLib.Cell{v2, tfo}:
          match v:
            case FinLib.ZeroIndex{}:
              +b1: Bool = ListLib.str_eq(FinLib.get(String, nv2, cn2, v2), c1)
              +b2: Bool = maybe_predef_eq(FinLib.get(Maybe<&2, PredefinedKind>, nv2, pr2, v2), p1)
              +br: Bool = preserves_vertex_meta_go(p, nv2, tcn1, tpr1, cn2, pr2, tfo)
              ListLib.str_eq_sound(FinLib.get(String, nv2, cn2, v2), c1,
                Logic.and_left(b1, b2, Logic.and_left(Bool.and(b1, b2), br, h)))
            case FinLib.NextIndex{vp}:
              +b1: Bool = ListLib.str_eq(FinLib.get(String, nv2, cn2, v2), c1)
              +b2: Bool = maybe_predef_eq(FinLib.get(Maybe<&2, PredefinedKind>, nv2, pr2, v2), p1)
              +br: Bool = preserves_vertex_meta_go(p, nv2, tcn1, tpr1, cn2, pr2, tfo)
              vertex_meta_cn_at(p, nv2, tcn1, tpr1, cn2, pr2, tfo,
                Logic.and_right(Bool.and(b1, b2), br, h), vp)

def vertex_meta_pr_at(+nv1: Nat, +nv2: Nat,
    +cn1: FinLib.Vec(String, nv1), +pr1: FinLib.Vec(Maybe<&2, PredefinedKind>, nv1),
    +cn2: FinLib.Vec(String, nv2), +pr2: FinLib.Vec(Maybe<&2, PredefinedKind>, nv2),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1),
    +h: {preserves_vertex_meta_go(nv1, nv2, cn1, pr1, cn2, pr2, fo) == True{} : Bool},
    +v: FinLib.At(nv1)) ->
    {FinLib.get(Maybe<&2, PredefinedKind>, nv2, pr2, FinLib.get(FinLib.At(nv2), nv1, fo, v)) ==
     FinLib.get(Maybe<&2, PredefinedKind>, nv1, pr1, v) : Maybe<&2, PredefinedKind>}:
  match nv1:
    case 0n:
      Empty.absurd(
        {FinLib.get(Maybe<&2, PredefinedKind>, nv2, pr2, FinLib.get(FinLib.At(nv2), 0n, fo, v)) ==
         FinLib.get(Maybe<&2, PredefinedKind>, 0n, pr1, v) : Maybe<&2, PredefinedKind>}, v)
    case 1n+p:
      match cn1 pr1 fo:
        case FinLib.Cell{c1, tcn1} FinLib.Cell{p1, tpr1} FinLib.Cell{v2, tfo}:
          match v:
            case FinLib.ZeroIndex{}:
              +b1: Bool = ListLib.str_eq(FinLib.get(String, nv2, cn2, v2), c1)
              +b2: Bool = maybe_predef_eq(FinLib.get(Maybe<&2, PredefinedKind>, nv2, pr2, v2), p1)
              +br: Bool = preserves_vertex_meta_go(p, nv2, tcn1, tpr1, cn2, pr2, tfo)
              maybe_predef_eq_sound(FinLib.get(Maybe<&2, PredefinedKind>, nv2, pr2, v2), p1,
                Logic.and_right(b1, b2, Logic.and_left(Bool.and(b1, b2), br, h)))
            case FinLib.NextIndex{vp}:
              +b1: Bool = ListLib.str_eq(FinLib.get(String, nv2, cn2, v2), c1)
              +b2: Bool = maybe_predef_eq(FinLib.get(Maybe<&2, PredefinedKind>, nv2, pr2, v2), p1)
              +br: Bool = preserves_vertex_meta_go(p, nv2, tcn1, tpr1, cn2, pr2, tfo)
              vertex_meta_pr_at(p, nv2, tcn1, tpr1, cn2, pr2, tfo,
                Logic.and_right(Bool.and(b1, b2), br, h), vp)

def edge_meta_mn_at(+ne1: Nat, +ne2: Nat,
    +mn1: FinLib.Vec(String, ne1), +md1: FinLib.Vec(MapMode, ne1),
    +mn2: FinLib.Vec(String, ne2), +md2: FinLib.Vec(MapMode, ne2),
    +fm: FinLib.Vec(FinLib.At(ne2), ne1),
    +h: {preserves_edge_meta_go(ne1, ne2, mn1, md1, mn2, md2, fm) == True{} : Bool},
    +e: FinLib.At(ne1)) ->
    {FinLib.get(String, ne2, mn2, FinLib.get(FinLib.At(ne2), ne1, fm, e)) ==
     FinLib.get(String, ne1, mn1, e) : String}:
  match ne1:
    case 0n:
      Empty.absurd(
        {FinLib.get(String, ne2, mn2, FinLib.get(FinLib.At(ne2), 0n, fm, e)) ==
         FinLib.get(String, 0n, mn1, e) : String}, e)
    case 1n+p:
      match mn1 md1 fm:
        case FinLib.Cell{m1, tmn1} FinLib.Cell{d1, tmd1} FinLib.Cell{e2, tfm}:
          match e:
            case FinLib.ZeroIndex{}:
              +b1: Bool = ListLib.str_eq(FinLib.get(String, ne2, mn2, e2), m1)
              +b2: Bool = map_mode_eq(FinLib.get(MapMode, ne2, md2, e2), d1)
              +br: Bool = preserves_edge_meta_go(p, ne2, tmn1, tmd1, mn2, md2, tfm)
              ListLib.str_eq_sound(FinLib.get(String, ne2, mn2, e2), m1,
                Logic.and_left(b1, b2, Logic.and_left(Bool.and(b1, b2), br, h)))
            case FinLib.NextIndex{ep}:
              +b1: Bool = ListLib.str_eq(FinLib.get(String, ne2, mn2, e2), m1)
              +b2: Bool = map_mode_eq(FinLib.get(MapMode, ne2, md2, e2), d1)
              +br: Bool = preserves_edge_meta_go(p, ne2, tmn1, tmd1, mn2, md2, tfm)
              edge_meta_mn_at(p, ne2, tmn1, tmd1, mn2, md2, tfm,
                Logic.and_right(Bool.and(b1, b2), br, h), ep)

def edge_meta_md_at(+ne1: Nat, +ne2: Nat,
    +mn1: FinLib.Vec(String, ne1), +md1: FinLib.Vec(MapMode, ne1),
    +mn2: FinLib.Vec(String, ne2), +md2: FinLib.Vec(MapMode, ne2),
    +fm: FinLib.Vec(FinLib.At(ne2), ne1),
    +h: {preserves_edge_meta_go(ne1, ne2, mn1, md1, mn2, md2, fm) == True{} : Bool},
    +e: FinLib.At(ne1)) ->
    {FinLib.get(MapMode, ne2, md2, FinLib.get(FinLib.At(ne2), ne1, fm, e)) ==
     FinLib.get(MapMode, ne1, md1, e) : MapMode}:
  match ne1:
    case 0n:
      Empty.absurd(
        {FinLib.get(MapMode, ne2, md2, FinLib.get(FinLib.At(ne2), 0n, fm, e)) ==
         FinLib.get(MapMode, 0n, md1, e) : MapMode}, e)
    case 1n+p:
      match mn1 md1 fm:
        case FinLib.Cell{m1, tmn1} FinLib.Cell{d1, tmd1} FinLib.Cell{e2, tfm}:
          match e:
            case FinLib.ZeroIndex{}:
              +b1: Bool = ListLib.str_eq(FinLib.get(String, ne2, mn2, e2), m1)
              +b2: Bool = map_mode_eq(FinLib.get(MapMode, ne2, md2, e2), d1)
              +br: Bool = preserves_edge_meta_go(p, ne2, tmn1, tmd1, mn2, md2, tfm)
              map_mode_eq_sound(FinLib.get(MapMode, ne2, md2, e2), d1,
                Logic.and_right(b1, b2, Logic.and_left(Bool.and(b1, b2), br, h)))
            case FinLib.NextIndex{ep}:
              +b1: Bool = ListLib.str_eq(FinLib.get(String, ne2, mn2, e2), m1)
              +b2: Bool = map_mode_eq(FinLib.get(MapMode, ne2, md2, e2), d1)
              +br: Bool = preserves_edge_meta_go(p, ne2, tmn1, tmd1, mn2, md2, tfm)
              edge_meta_md_at(p, ne2, tmn1, tmd1, mn2, md2, tfm,
                Logic.and_right(Bool.and(b1, b2), br, h), ep)

def preserves_vertex_meta_of_eq(+m: Nat, +nv: Nat,
    +cn_cur: FinLib.Vec(String, m), +pr_cur: FinLib.Vec(Maybe<&2, PredefinedKind>, m),
    +cn_full: FinLib.Vec(String, nv), +pr_full: FinLib.Vec(Maybe<&2, PredefinedKind>, nv),
    +fo: FinLib.Vec(FinLib.At(nv), m),
    +hcn: FinLib.VecEq(String, m, Predicates.vec_pullback(String, m, nv, fo, cn_full), cn_cur),
    +hpr: FinLib.VecEq(Maybe<&2, PredefinedKind>, m,
      Predicates.vec_pullback(Maybe<&2, PredefinedKind>, m, nv, fo, pr_full), pr_cur)) ->
    {preserves_vertex_meta_go(m, nv, cn_cur, pr_cur, cn_full, pr_full, fo) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match cn_cur pr_cur fo hcn hpr:
        case FinLib.Cell{c1, tcn1} FinLib.Cell{p1, tpr1} FinLib.Cell{v2, tfo} FinLib.Cell{ec, tec} FinLib.Cell{ep, tep}:
          +b1: Bool = ListLib.str_eq(FinLib.get(String, nv, cn_full, v2), c1)
          +b2: Bool = maybe_predef_eq(FinLib.get(Maybe<&2, PredefinedKind>, nv, pr_full, v2), p1)
          Logic.and_join(Bool.and(b1, b2),
            preserves_vertex_meta_go(p, nv, tcn1, tpr1, cn_full, pr_full, tfo),
            Logic.and_join(b1, b2,
              ListLib.str_eq_complete(FinLib.get(String, nv, cn_full, v2), c1, ec),
              maybe_predef_eq_complete(FinLib.get(Maybe<&2, PredefinedKind>, nv, pr_full, v2), p1, ep)),
            preserves_vertex_meta_of_eq(p, nv, tcn1, tpr1, cn_full, pr_full, tfo, tec, tep))

def preserves_edge_meta_of_eq(+m: Nat, +ne: Nat,
    +mn_cur: FinLib.Vec(String, m), +md_cur: FinLib.Vec(MapMode, m),
    +mn_full: FinLib.Vec(String, ne), +md_full: FinLib.Vec(MapMode, ne),
    +fm: FinLib.Vec(FinLib.At(ne), m),
    +hmn: FinLib.VecEq(String, m, Predicates.vec_pullback(String, m, ne, fm, mn_full), mn_cur),
    +hmd: FinLib.VecEq(MapMode, m, Predicates.vec_pullback(MapMode, m, ne, fm, md_full), md_cur)) ->
    {preserves_edge_meta_go(m, ne, mn_cur, md_cur, mn_full, md_full, fm) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match mn_cur md_cur fm hmn hmd:
        case FinLib.Cell{m1, tmn1} FinLib.Cell{d1, tmd1} FinLib.Cell{e2, tfm} FinLib.Cell{em, tem} FinLib.Cell{ed, ted}:
          +b1: Bool = ListLib.str_eq(FinLib.get(String, ne, mn_full, e2), m1)
          +b2: Bool = map_mode_eq(FinLib.get(MapMode, ne, md_full, e2), d1)
          Logic.and_join(Bool.and(b1, b2),
            preserves_edge_meta_go(p, ne, tmn1, tmd1, mn_full, md_full, tfm),
            Logic.and_join(b1, b2,
              ListLib.str_eq_complete(FinLib.get(String, ne, mn_full, e2), m1, em),
              map_mode_eq_complete(FinLib.get(MapMode, ne, md_full, e2), d1, ed)),
            preserves_edge_meta_of_eq(p, ne, tmn1, tmd1, mn_full, md_full, tfm, tem, ted))

def preserves_meta_id(-E: Data, +nv: Nat, +ne: Nat, +r: RawCD<E, nv, ne>) ->
    {preserves_meta_bool(E, nv, ne, nv, ne, r, r, Graph.id_map(nv, ne)) == True{} : Bool}:
  match r:
    case RawCD{_, cn, mn, pr, md}:
      Logic.and_join(
        preserves_vertex_meta_go(nv, nv, cn, pr, cn, pr, FinLib.indices(nv)),
        preserves_edge_meta_go(ne, ne, mn, md, mn, md, FinLib.indices(ne)),
        preserves_vertex_meta_of_eq(nv, nv, cn, pr, cn, pr, FinLib.indices(nv),
          FinLib.vec_eq_of_eq(String, nv,
            Predicates.vec_pullback(String, nv, nv, FinLib.indices(nv), cn), cn,
            vec_pullback_indices(String, nv, cn)),
          FinLib.vec_eq_of_eq(Maybe<&2, PredefinedKind>, nv,
            Predicates.vec_pullback(Maybe<&2, PredefinedKind>, nv, nv, FinLib.indices(nv), pr), pr,
            vec_pullback_indices(Maybe<&2, PredefinedKind>, nv, pr))),
        preserves_edge_meta_of_eq(ne, ne, mn, md, mn, md, FinLib.indices(ne),
          FinLib.vec_eq_of_eq(String, ne,
            Predicates.vec_pullback(String, ne, ne, FinLib.indices(ne), mn), mn,
            vec_pullback_indices(String, ne, mn)),
          FinLib.vec_eq_of_eq(MapMode, ne,
            Predicates.vec_pullback(MapMode, ne, ne, FinLib.indices(ne), md), md,
            vec_pullback_indices(MapMode, ne, md))))

def preserves_vertex_meta_comp(+nv1: Nat, +nv2: Nat, +nv3: Nat,
    +cn1: FinLib.Vec(String, nv1), +pr1: FinLib.Vec(Maybe<&2, PredefinedKind>, nv1),
    +cn2: FinLib.Vec(String, nv2), +pr2: FinLib.Vec(Maybe<&2, PredefinedKind>, nv2),
    +cn3: FinLib.Vec(String, nv3), +pr3: FinLib.Vec(Maybe<&2, PredefinedKind>, nv3),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1), +go: FinLib.Vec(FinLib.At(nv3), nv2),
    +hf: {preserves_vertex_meta_go(nv1, nv2, cn1, pr1, cn2, pr2, fo) == True{} : Bool},
    +hg: {preserves_vertex_meta_go(nv2, nv3, cn2, pr2, cn3, pr3, go) == True{} : Bool}) ->
    {preserves_vertex_meta_go(nv1, nv3, cn1, pr1, cn3, pr3, Graph.vec_comp(nv1, nv2, nv3, fo, go)) == True{} : Bool}:
  match nv1:
    case 0n: {==}
    case 1n+p:
      match cn1 pr1 fo:
        case FinLib.Cell{c1, tcn1} FinLib.Cell{p1, tpr1} FinLib.Cell{v2, tfo}:
          +b1: Bool = ListLib.str_eq(FinLib.get(String, nv2, cn2, v2), c1)
          +b2: Bool = maybe_predef_eq(FinLib.get(Maybe<&2, PredefinedKind>, nv2, pr2, v2), p1)
          +br: Bool = preserves_vertex_meta_go(p, nv2, tcn1, tpr1, cn2, pr2, tfo)
          +hh: {Bool.and(b1, b2) == True{} : Bool} = Logic.and_left(Bool.and(b1, b2), br, hf)
          +v3: FinLib.At(nv3) = FinLib.get(FinLib.At(nv3), nv2, go, v2)
          +ec: {FinLib.get(String, nv3, cn3, v3) == c1 : String} =
            Equal.trans(String, FinLib.get(String, nv3, cn3, v3), FinLib.get(String, nv2, cn2, v2), c1,
              vertex_meta_cn_at(nv2, nv3, cn2, pr2, cn3, pr3, go, hg, v2),
              ListLib.str_eq_sound(FinLib.get(String, nv2, cn2, v2), c1, Logic.and_left(b1, b2, hh)))
          +ep: {FinLib.get(Maybe<&2, PredefinedKind>, nv3, pr3, v3) == p1 : Maybe<&2, PredefinedKind>} =
            Equal.trans(Maybe<&2, PredefinedKind>,
              FinLib.get(Maybe<&2, PredefinedKind>, nv3, pr3, v3),
              FinLib.get(Maybe<&2, PredefinedKind>, nv2, pr2, v2), p1,
              vertex_meta_pr_at(nv2, nv3, cn2, pr2, cn3, pr3, go, hg, v2),
              maybe_predef_eq_sound(FinLib.get(Maybe<&2, PredefinedKind>, nv2, pr2, v2), p1,
                Logic.and_right(b1, b2, hh)))
          +d1: Bool = ListLib.str_eq(FinLib.get(String, nv3, cn3, v3), c1)
          +d2: Bool = maybe_predef_eq(FinLib.get(Maybe<&2, PredefinedKind>, nv3, pr3, v3), p1)
          Logic.and_join(Bool.and(d1, d2),
            preserves_vertex_meta_go(p, nv3, tcn1, tpr1, cn3, pr3, Graph.vec_comp(p, nv2, nv3, tfo, go)),
            Logic.and_join(d1, d2,
              ListLib.str_eq_complete(FinLib.get(String, nv3, cn3, v3), c1, ec),
              maybe_predef_eq_complete(FinLib.get(Maybe<&2, PredefinedKind>, nv3, pr3, v3), p1, ep)),
            preserves_vertex_meta_comp(p, nv2, nv3, tcn1, tpr1, cn2, pr2, cn3, pr3, tfo, go,
              Logic.and_right(Bool.and(b1, b2), br, hf), hg))

def preserves_edge_meta_comp(+ne1: Nat, +ne2: Nat, +ne3: Nat,
    +mn1: FinLib.Vec(String, ne1), +md1: FinLib.Vec(MapMode, ne1),
    +mn2: FinLib.Vec(String, ne2), +md2: FinLib.Vec(MapMode, ne2),
    +mn3: FinLib.Vec(String, ne3), +md3: FinLib.Vec(MapMode, ne3),
    +fm: FinLib.Vec(FinLib.At(ne2), ne1), +gm: FinLib.Vec(FinLib.At(ne3), ne2),
    +hf: {preserves_edge_meta_go(ne1, ne2, mn1, md1, mn2, md2, fm) == True{} : Bool},
    +hg: {preserves_edge_meta_go(ne2, ne3, mn2, md2, mn3, md3, gm) == True{} : Bool}) ->
    {preserves_edge_meta_go(ne1, ne3, mn1, md1, mn3, md3, Graph.vec_comp(ne1, ne2, ne3, fm, gm)) == True{} : Bool}:
  match ne1:
    case 0n: {==}
    case 1n+p:
      match mn1 md1 fm:
        case FinLib.Cell{m1, tmn1} FinLib.Cell{d1, tmd1} FinLib.Cell{e2, tfm}:
          +b1: Bool = ListLib.str_eq(FinLib.get(String, ne2, mn2, e2), m1)
          +b2: Bool = map_mode_eq(FinLib.get(MapMode, ne2, md2, e2), d1)
          +br: Bool = preserves_edge_meta_go(p, ne2, tmn1, tmd1, mn2, md2, tfm)
          +hh: {Bool.and(b1, b2) == True{} : Bool} = Logic.and_left(Bool.and(b1, b2), br, hf)
          +e3: FinLib.At(ne3) = FinLib.get(FinLib.At(ne3), ne2, gm, e2)
          +em: {FinLib.get(String, ne3, mn3, e3) == m1 : String} =
            Equal.trans(String, FinLib.get(String, ne3, mn3, e3), FinLib.get(String, ne2, mn2, e2), m1,
              edge_meta_mn_at(ne2, ne3, mn2, md2, mn3, md3, gm, hg, e2),
              ListLib.str_eq_sound(FinLib.get(String, ne2, mn2, e2), m1, Logic.and_left(b1, b2, hh)))
          +ed: {FinLib.get(MapMode, ne3, md3, e3) == d1 : MapMode} =
            Equal.trans(MapMode, FinLib.get(MapMode, ne3, md3, e3), FinLib.get(MapMode, ne2, md2, e2), d1,
              edge_meta_md_at(ne2, ne3, mn2, md2, mn3, md3, gm, hg, e2),
              map_mode_eq_sound(FinLib.get(MapMode, ne2, md2, e2), d1, Logic.and_right(b1, b2, hh)))
          +c1: Bool = ListLib.str_eq(FinLib.get(String, ne3, mn3, e3), m1)
          +c2: Bool = map_mode_eq(FinLib.get(MapMode, ne3, md3, e3), d1)
          Logic.and_join(Bool.and(c1, c2),
            preserves_edge_meta_go(p, ne3, tmn1, tmd1, mn3, md3, Graph.vec_comp(p, ne2, ne3, tfm, gm)),
            Logic.and_join(c1, c2,
              ListLib.str_eq_complete(FinLib.get(String, ne3, mn3, e3), m1, em),
              map_mode_eq_complete(FinLib.get(MapMode, ne3, md3, e3), d1, ed)),
            preserves_edge_meta_comp(p, ne2, ne3, tmn1, tmd1, mn2, md2, mn3, md3, tfm, gm,
              Logic.and_right(Bool.and(b1, b2), br, hf), hg))

def preserves_meta_comp(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat, +nv3: Nat, +ne3: Nat,
    +r1: RawCD<E, nv1, ne1>, +r2: RawCD<E, nv2, ne2>, +r3: RawCD<E, nv3, ne3>,
    +f: Graph.GraphMap<nv1, ne1, nv2, ne2>, +g: Graph.GraphMap<nv2, ne2, nv3, ne3>,
    +hf: {preserves_meta_bool(E, nv1, ne1, nv2, ne2, r1, r2, f) == True{} : Bool},
    +hg: {preserves_meta_bool(E, nv2, ne2, nv3, ne3, r2, r3, g) == True{} : Bool}) ->
    {preserves_meta_bool(E, nv1, ne1, nv3, ne3, r1, r3,
       Graph.comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, g)) == True{} : Bool}:
  match r1 r2 r3 f g:
    case RawCD{_, cn1, mn1, pr1, md1} RawCD{_, cn2, mn2, pr2, md2} RawCD{_, cn3, mn3, pr3, md3} Graph.GraphMap{fo, fm} Graph.GraphMap{go, gm}:
      +fv: Bool = preserves_vertex_meta_go(nv1, nv2, cn1, pr1, cn2, pr2, fo)
      +fe: Bool = preserves_edge_meta_go(ne1, ne2, mn1, md1, mn2, md2, fm)
      +gv: Bool = preserves_vertex_meta_go(nv2, nv3, cn2, pr2, cn3, pr3, go)
      +ge: Bool = preserves_edge_meta_go(ne2, ne3, mn2, md2, mn3, md3, gm)
      Logic.and_join(
        preserves_vertex_meta_go(nv1, nv3, cn1, pr1, cn3, pr3, Graph.vec_comp(nv1, nv2, nv3, fo, go)),
        preserves_edge_meta_go(ne1, ne3, mn1, md1, mn3, md3, Graph.vec_comp(ne1, ne2, ne3, fm, gm)),
        preserves_vertex_meta_comp(nv1, nv2, nv3, cn1, pr1, cn2, pr2, cn3, pr3, fo, go,
          Logic.and_left(fv, fe, hf), Logic.and_left(gv, ge, hg)),
        preserves_edge_meta_comp(ne1, ne2, ne3, mn1, md1, mn2, md2, mn3, md3, fm, gm,
          Logic.and_right(fv, fe, hf), Logic.and_right(gv, ge, hg)))

# [impl->req~formalcd-morphisms~1]
type CDHom<-E: Data, -nv1: Nat, -ne1: Nat, -nv2: Nat, -ne2: Nat,
    -c1: CD<E, nv1, ne1>, -c2: CD<E, nv2, ne2>> is Data:
  CDHom{
    +dp_hom: Graph.Hom<ExtSym<E>, nv1, ne1, nv2, ne2,
        cd_dp(E, nv1, ne1, c1), cd_dp(E, nv2, ne2, c2)>,
    +meta_ok: {preserves_meta_bool(E, nv1, ne1, nv2, ne2,
        cd_raw(E, nv1, ne1, c1), cd_raw(E, nv2, ne2, c2),
        Graph.hom_gmap(ExtSym<E>, nv1, ne1, nv2, ne2,
          cd_dp(E, nv1, ne1, c1), cd_dp(E, nv2, ne2, c2), dp_hom)) == True{} : Bool}
  }

def cd_hom_dp(-E: Data, -nv1: Nat, -ne1: Nat, -nv2: Nat, -ne2: Nat,
    -c1: CD<E, nv1, ne1>, -c2: CD<E, nv2, ne2>,
    f: CDHom<E, nv1, ne1, nv2, ne2, c1, c2>) ->
    Graph.Hom<ExtSym<E>, nv1, ne1, nv2, ne2, cd_dp(E, nv1, ne1, c1), cd_dp(E, nv2, ne2, c2)>:
  match f:
    case CDHom{d, _}: d

# [impl->req~formalcd-morphisms~1]
def id_cd_hom(-E: Data, +nv: Nat, +ne: Nat, +c: CD<E, nv, ne>) ->
    CDHom<E, nv, ne, nv, ne, c, c>:
  match c:
    case CD{RawCD{Graph.DPGraph{carrier, decls}, cn, mn, pr, md}, wf}:
      CDHom{
        Graph.id_hom(ExtSym<E>, nv, ne, Graph.DPGraph{carrier, decls}),
        preserves_meta_id(E, nv, ne, RawCD{Graph.DPGraph{carrier, decls}, cn, mn, pr, md})
      }

# [impl->req~formalcd-morphisms~1]
def comp_cd_hom(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat, +nv3: Nat, +ne3: Nat,
    +c1: CD<E, nv1, ne1>, +c2: CD<E, nv2, ne2>, +c3: CD<E, nv3, ne3>,
    +f: CDHom<E, nv1, ne1, nv2, ne2, c1, c2>,
    +j: CDHom<E, nv2, ne2, nv3, ne3, c2, c3>) ->
    CDHom<E, nv1, ne1, nv3, ne3, c1, c3>:
  match c1 c2 c3 f j:
    case CD{RawCD{Graph.DPGraph{g1, d1}, cn1, mn1, pr1, md1}, _} CD{RawCD{Graph.DPGraph{g2, d2}, cn2, mn2, pr2, md2}, _} CD{RawCD{Graph.DPGraph{g3, d3}, cn3, mn3, pr3, md3}, _} CDHom{Graph.Hom{fm, fh, fp}, fmeta} CDHom{Graph.Hom{jm, jh, jp}, jmeta}:
      CDHom{
        Graph.comp_hom(ExtSym<E>, nv1, ne1, nv2, ne2, nv3, ne3,
          Graph.DPGraph{g1, d1}, Graph.DPGraph{g2, d2}, Graph.DPGraph{g3, d3},
          Graph.Hom{fm, fh, fp}, Graph.Hom{jm, jh, jp}),
        preserves_meta_comp(E, nv1, ne1, nv2, ne2, nv3, ne3,
          RawCD{Graph.DPGraph{g1, d1}, cn1, mn1, pr1, md1},
          RawCD{Graph.DPGraph{g2, d2}, cn2, mn2, pr2, md2},
          RawCD{Graph.DPGraph{g3, d3}, cn3, mn3, pr3, md3},
          fm, jm, fmeta, jmeta)
      }

def cd_hom_ext_go(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +c1: CD<E, nv1, ne1>, +c2: CD<E, nv2, ne2>,
    +d1: Graph.Hom<ExtSym<E>, nv1, ne1, nv2, ne2, cd_dp(E, nv1, ne1, c1), cd_dp(E, nv2, ne2, c2)>,
    +d2: Graph.Hom<ExtSym<E>, nv1, ne1, nv2, ne2, cd_dp(E, nv1, ne1, c1), cd_dp(E, nv2, ne2, c2)>,
    +m1: {preserves_meta_bool(E, nv1, ne1, nv2, ne2, cd_raw(E, nv1, ne1, c1), cd_raw(E, nv2, ne2, c2),
            Graph.hom_gmap(ExtSym<E>, nv1, ne1, nv2, ne2, cd_dp(E, nv1, ne1, c1), cd_dp(E, nv2, ne2, c2), d1)) == True{} : Bool},
    ed: {d1 == d2 : Graph.Hom<ExtSym<E>, nv1, ne1, nv2, ne2, cd_dp(E, nv1, ne1, c1), cd_dp(E, nv2, ne2, c2)>}) ->
    @+m2: {preserves_meta_bool(E, nv1, ne1, nv2, ne2, cd_raw(E, nv1, ne1, c1), cd_raw(E, nv2, ne2, c2),
            Graph.hom_gmap(ExtSym<E>, nv1, ne1, nv2, ne2, cd_dp(E, nv1, ne1, c1), cd_dp(E, nv2, ne2, c2), d2)) == True{} : Bool} ->
    {CDHom{d1, m1} == CDHom{d2, m2} : CDHom<E, nv1, ne1, nv2, ne2, c1, c2>}:
  %ed :
    @+m2: {preserves_meta_bool(E, nv1, ne1, nv2, ne2, cd_raw(E, nv1, ne1, c1), cd_raw(E, nv2, ne2, c2),
            Graph.hom_gmap(ExtSym<E>, nv1, ne1, nv2, ne2, cd_dp(E, nv1, ne1, c1), cd_dp(E, nv2, ne2, c2), _)) == True{} : Bool} ->
    {CDHom{d1, m1} == CDHom{_, m2} : CDHom<E, nv1, ne1, nv2, ne2, c1, c2>}
  +m2 =>
    Equal.cong(
      {preserves_meta_bool(E, nv1, ne1, nv2, ne2, cd_raw(E, nv1, ne1, c1), cd_raw(E, nv2, ne2, c2),
        Graph.hom_gmap(ExtSym<E>, nv1, ne1, nv2, ne2, cd_dp(E, nv1, ne1, c1), cd_dp(E, nv2, ne2, c2), d1)) == True{} : Bool},
      CDHom<E, nv1, ne1, nv2, ne2, c1, c2>,
      m => CDHom{d1, m}, m1, m2,
      Graph.true_unique_erased(
        preserves_meta_bool(E, nv1, ne1, nv2, ne2, cd_raw(E, nv1, ne1, c1), cd_raw(E, nv2, ne2, c2),
          Graph.hom_gmap(ExtSym<E>, nv1, ne1, nv2, ne2, cd_dp(E, nv1, ne1, c1), cd_dp(E, nv2, ne2, c2), d1)),
        m1, m2))

# [proof->req~formalcd-morphisms~1]
def cd_hom_ext(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +c1: CD<E, nv1, ne1>, +c2: CD<E, nv2, ne2>,
    +f1: CDHom<E, nv1, ne1, nv2, ne2, c1, c2>,
    +f2: CDHom<E, nv1, ne1, nv2, ne2, c1, c2>,
    ed: {cd_hom_dp(E, nv1, ne1, nv2, ne2, c1, c2, f1) ==
         cd_hom_dp(E, nv1, ne1, nv2, ne2, c1, c2, f2) :
         Graph.Hom<ExtSym<E>, nv1, ne1, nv2, ne2, cd_dp(E, nv1, ne1, c1), cd_dp(E, nv2, ne2, c2)>}) ->
    {f1 == f2 : CDHom<E, nv1, ne1, nv2, ne2, c1, c2>}:
  match f1 f2:
    case CDHom{d1, m1} CDHom{d2, m2}:
      cd_hom_ext_go(E, nv1, ne1, nv2, ne2, c1, c2, d1, d2, m1, ed)(m2)

# [proof->req~formalcd-morphisms~1]
def cd_hom_comp_assoc(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +nv3: Nat, +ne3: Nat, +nv4: Nat, +ne4: Nat,
    +c1: CD<E, nv1, ne1>, +c2: CD<E, nv2, ne2>,
    +c3: CD<E, nv3, ne3>, +c4: CD<E, nv4, ne4>,
    +f: CDHom<E, nv1, ne1, nv2, ne2, c1, c2>,
    +j: CDHom<E, nv2, ne2, nv3, ne3, c2, c3>,
    +m: CDHom<E, nv3, ne3, nv4, ne4, c3, c4>) ->
    {comp_cd_hom(E, nv1, ne1, nv3, ne3, nv4, ne4, c1, c3, c4,
       comp_cd_hom(E, nv1, ne1, nv2, ne2, nv3, ne3, c1, c2, c3, f, j), m) ==
     comp_cd_hom(E, nv1, ne1, nv2, ne2, nv4, ne4, c1, c2, c4,
       f, comp_cd_hom(E, nv2, ne2, nv3, ne3, nv4, ne4, c2, c3, c4, j, m)) :
     CDHom<E, nv1, ne1, nv4, ne4, c1, c4>}:
  match c1 c2 c3 c4 f j m:
    case CD{RawCD{Graph.DPGraph{g1, d1}, cn1, mn1, pr1, md1}, w1} CD{RawCD{Graph.DPGraph{g2, d2}, cn2, mn2, pr2, md2}, w2} CD{RawCD{Graph.DPGraph{g3, d3}, cn3, mn3, pr3, md3}, w3} CD{RawCD{Graph.DPGraph{g4, d4}, cn4, mn4, pr4, md4}, w4} CDHom{Graph.Hom{fm, fh, fp}, fmeta} CDHom{Graph.Hom{jm, jh, jp}, jmeta} CDHom{Graph.Hom{mm, mh, mp}, mmeta}:
      +cd1: CD<E, nv1, ne1> = CD{RawCD{Graph.DPGraph{g1, d1}, cn1, mn1, pr1, md1}, w1}
      +cd2: CD<E, nv2, ne2> = CD{RawCD{Graph.DPGraph{g2, d2}, cn2, mn2, pr2, md2}, w2}
      +cd3: CD<E, nv3, ne3> = CD{RawCD{Graph.DPGraph{g3, d3}, cn3, mn3, pr3, md3}, w3}
      +cd4: CD<E, nv4, ne4> = CD{RawCD{Graph.DPGraph{g4, d4}, cn4, mn4, pr4, md4}, w4}
      +cf: CDHom<E, nv1, ne1, nv2, ne2, cd1, cd2> = CDHom{Graph.Hom{fm, fh, fp}, fmeta}
      +cj: CDHom<E, nv2, ne2, nv3, ne3, cd2, cd3> = CDHom{Graph.Hom{jm, jh, jp}, jmeta}
      +cm: CDHom<E, nv3, ne3, nv4, ne4, cd3, cd4> = CDHom{Graph.Hom{mm, mh, mp}, mmeta}
      cd_hom_ext(E, nv1, ne1, nv4, ne4, cd1, cd4,
        comp_cd_hom(E, nv1, ne1, nv3, ne3, nv4, ne4, cd1, cd3, cd4,
          comp_cd_hom(E, nv1, ne1, nv2, ne2, nv3, ne3, cd1, cd2, cd3, cf, cj), cm),
        comp_cd_hom(E, nv1, ne1, nv2, ne2, nv4, ne4, cd1, cd2, cd4,
          cf, comp_cd_hom(E, nv2, ne2, nv3, ne3, nv4, ne4, cd2, cd3, cd4, cj, cm)),
        Graph.hom_comp_assoc(ExtSym<E>, nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4,
          Graph.DPGraph{g1, d1}, Graph.DPGraph{g2, d2}, Graph.DPGraph{g3, d3}, Graph.DPGraph{g4, d4},
          Graph.Hom{fm, fh, fp}, Graph.Hom{jm, jh, jp}, Graph.Hom{mm, mh, mp}))

# Contravariant model reduct along a CDHom, reusing DPGraph.reduct (SoSyM B.5).
# [impl->req~formalcd-morphisms~1]
# [impl->req~formalcd-signature-extension~1]
def cd_reduct(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +om_nv: Nat, +om_ne: Nat,
    -I: Graph.Interpretation<ExtSym<E>, om_nv, om_ne>,
    +c1: CD<E, nv1, ne1>, +c2: CD<E, nv2, ne2>,
    +om: Graph.Graph<om_nv, om_ne>,
    +f: CDHom<E, nv1, ne1, nv2, ne2, c1, c2>,
    +m: Graph.Model<ExtSym<E>, nv2, ne2, om_nv, om_ne, I, cd_dp(E, nv2, ne2, c2), om>) ->
    Graph.Model<ExtSym<E>, nv1, ne1, om_nv, om_ne, I, cd_dp(E, nv1, ne1, c1), om>:
  Graph.reduct(ExtSym<E>, nv1, ne1, nv2, ne2, om_nv, om_ne, I,
    cd_dp(E, nv1, ne1, c1), cd_dp(E, nv2, ne2, c2), om,
    cd_hom_dp(E, nv1, ne1, nv2, ne2, c1, c2, f), m)

# [proof->req~formalcd-morphisms~1]
# [proof->req~formalcd-signature-extension~1]
def cd_reduct_id(-E: Data, +nv: Nat, +ne: Nat, +om_nv: Nat, +om_ne: Nat,
    -I: Graph.Interpretation<ExtSym<E>, om_nv, om_ne>,
    +c: CD<E, nv, ne>, +om: Graph.Graph<om_nv, om_ne>,
    +m: Graph.Model<ExtSym<E>, nv, ne, om_nv, om_ne, I, cd_dp(E, nv, ne, c), om>) ->
    {cd_reduct(E, nv, ne, nv, ne, om_nv, om_ne, I, c, c, om, id_cd_hom(E, nv, ne, c), m) == m :
     Graph.Model<ExtSym<E>, nv, ne, om_nv, om_ne, I, cd_dp(E, nv, ne, c), om>}:
  match c:
    case CD{RawCD{Graph.DPGraph{g, d}, _, _, _, _}, _}:
      Graph.reduct_id(ExtSym<E>, nv, ne, om_nv, om_ne, I, Graph.DPGraph{g, d}, om, m)

# [proof->req~formalcd-morphisms~1]
# [proof->req~formalcd-signature-extension~1]
def cd_reduct_comp(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat, +nv3: Nat, +ne3: Nat,
    +om_nv: Nat, +om_ne: Nat,
    -I: Graph.Interpretation<ExtSym<E>, om_nv, om_ne>,
    +c1: CD<E, nv1, ne1>, +c2: CD<E, nv2, ne2>, +c3: CD<E, nv3, ne3>,
    +om: Graph.Graph<om_nv, om_ne>,
    +f: CDHom<E, nv1, ne1, nv2, ne2, c1, c2>,
    +j: CDHom<E, nv2, ne2, nv3, ne3, c2, c3>,
    +m: Graph.Model<ExtSym<E>, nv3, ne3, om_nv, om_ne, I, cd_dp(E, nv3, ne3, c3), om>) ->
    {cd_reduct(E, nv1, ne1, nv3, ne3, om_nv, om_ne, I, c1, c3, om,
       comp_cd_hom(E, nv1, ne1, nv2, ne2, nv3, ne3, c1, c2, c3, f, j), m) ==
     cd_reduct(E, nv1, ne1, nv2, ne2, om_nv, om_ne, I, c1, c2, om,
       f, cd_reduct(E, nv2, ne2, nv3, ne3, om_nv, om_ne, I, c2, c3, om, j, m)) :
     Graph.Model<ExtSym<E>, nv1, ne1, om_nv, om_ne, I, cd_dp(E, nv1, ne1, c1), om>}:
  match c1 c2 c3 f j:
    case CD{RawCD{Graph.DPGraph{g1, d1}, _, _, _, _}, _} CD{RawCD{Graph.DPGraph{g2, d2}, _, _, _, _}, _} CD{RawCD{Graph.DPGraph{g3, d3}, _, _, _, _}, _} CDHom{Graph.Hom{fm, fh, fp}, _} CDHom{Graph.Hom{jm, jh, jp}, _}:
      Graph.reduct_comp(ExtSym<E>, nv1, ne1, nv2, ne2, nv3, ne3, om_nv, om_ne, I,
        Graph.DPGraph{g1, d1}, Graph.DPGraph{g2, d2}, Graph.DPGraph{g3, d3}, om,
        Graph.Hom{fm, fh, fp}, Graph.Hom{jm, jh, jp}, m)
