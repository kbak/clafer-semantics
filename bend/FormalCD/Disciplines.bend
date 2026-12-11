import Base
import ../Common/Logic.bend as Logic
import ../Common/Nat.bend as NatLib
import ../Common/Fin.bend as FinLib
import ../Common/List.bend as ListLib
import ../DPGraph/Graph.bend as Graph
import ../DPGraph/Span.bend as Span
import ../DPGraph/Predicates.bend as Predicates
import ./Diagram.bend as Diagram

# FormalCD naming discipline, arity/full-binding Candidate correspondence,
# zero-arrow/total-args boundary, Figure 21c metamodel (11 nodes, 13 arrows,
# 30 declarations), and referent-graph metadata/default descent
# (SoSyM §6.1.3, §6.2.5, Figure 21c, B.4 Definition 8).

# ---------------------------------------------------------------------------
# 1. Naming discipline (nd): NameState, name_discipline_bool, NameDiscipline
# ---------------------------------------------------------------------------

def is_some_predef(+p: Maybe<&2, Diagram.PredefinedKind>) -> Bool:
  match p:
    case None{}: False{}
    case Some{_}: True{}

def is_singleton_predef(+p: Maybe<&2, Diagram.PredefinedKind>) -> Bool:
  match p:
    case None{}: False{}
    case Some{Diagram.Singleton{}}: True{}
    case Some{Diagram.Primitive{}}: False{}

def is_primitive_predef(+p: Maybe<&2, Diagram.PredefinedKind>) -> Bool:
  match p:
    case None{}: False{}
    case Some{Diagram.Singleton{}}: False{}
    case Some{Diagram.Primitive{}}: True{}

# [impl->req~formalcd-metamodel-disciplines~1]
type NameState<-nu: Nat> is Data:
  NameState{
    +class_ext: FinLib.Vec(Bool, nu),
    +predef_ext: FinLib.Vec(Bool, nu),
    +sing_ext: FinLib.Vec(Bool, nu),
    +dom_ext: FinLib.Vec(Bool, nu),
    +incl_ext: FinLib.Vec(Bool, nu),
    +names: FinLib.Vec(String, nu),
    +predefs: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, nu)
  }

def ns_class_ext(-nu: Nat, ns: NameState<nu>) -> FinLib.Vec(Bool, nu):
  match ns:
    case NameState{cls, _, _, _, _, _, _}: cls

def ns_predef_ext(-nu: Nat, ns: NameState<nu>) -> FinLib.Vec(Bool, nu):
  match ns:
    case NameState{_, pre, _, _, _, _, _}: pre

def ns_sing_ext(-nu: Nat, ns: NameState<nu>) -> FinLib.Vec(Bool, nu):
  match ns:
    case NameState{_, _, sng, _, _, _, _}: sng

def ns_dom_ext(-nu: Nat, ns: NameState<nu>) -> FinLib.Vec(Bool, nu):
  match ns:
    case NameState{_, _, _, dom, _, _, _}: dom

def ns_incl_ext(-nu: Nat, ns: NameState<nu>) -> FinLib.Vec(Bool, nu):
  match ns:
    case NameState{_, _, _, _, inc, _, _}: inc

def ns_names(-nu: Nat, ns: NameState<nu>) -> FinLib.Vec(String, nu):
  match ns:
    case NameState{_, _, _, _, _, nms, _}: nms

def ns_predefs(-nu: Nat, ns: NameState<nu>) -> FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, nu):
  match ns:
    case NameState{_, _, _, _, _, _, prs}: prs

def nd_slot_ok_bool(+in_cls: Bool, +in_predef: Bool, +in_sing: Bool,
    +in_dom: Bool, +in_incl: Bool, +nm: String,
    +pr: Maybe<&2, Diagram.PredefinedKind>) -> Bool:
  Bool.and(
    Logic.imp_bool(in_cls, Diagram.class_name_valid_bool(nm, pr)),
    Bool.and(
      Logic.bool_eq(in_predef, Bool.and(in_cls, is_some_predef(pr))),
      Bool.and(
        Logic.bool_eq(in_sing, Bool.and(in_cls, is_singleton_predef(pr))),
        Bool.and(
          Logic.bool_eq(in_dom, Bool.and(in_cls, is_primitive_predef(pr))),
          Logic.imp_bool(in_incl, ListLib.str_eq(nm, "isA"))))))

def nd_slots_ok_bool(+m: Nat,
    +cls: FinLib.Vec(Bool, m), +pre: FinLib.Vec(Bool, m),
    +sng: FinLib.Vec(Bool, m), +dom: FinLib.Vec(Bool, m),
    +inc: FinLib.Vec(Bool, m), +nms: FinLib.Vec(String, m),
    +prs: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match cls pre sng dom inc nms prs:
        case FinLib.Cell{c, tc} FinLib.Cell{pr, tpr} FinLib.Cell{s, ts} FinLib.Cell{d, td} FinLib.Cell{i, ti} FinLib.Cell{n, tn} FinLib.Cell{k, tk}:
          Bool.and(nd_slot_ok_bool(c, pr, s, d, i, n, k),
            nd_slots_ok_bool(p, tc, tpr, ts, td, ti, tn, tk))

def nd_no_conflict_with_bool(+m: Nat, +c0: Bool, +p0: Maybe<&2, Diagram.PredefinedKind>, +n0: String,
    +cls: FinLib.Vec(Bool, m), +nms: FinLib.Vec(String, m),
    +prs: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match cls nms prs:
        case FinLib.Cell{cj, tc} FinLib.Cell{nj, tn} FinLib.Cell{pj, tp}:
          Bool.and(
            Logic.imp_bool(Bool.and(c0, cj), Bool.not(Diagram.predef_conflict(p0, n0, pj, nj))),
            nd_no_conflict_with_bool(p, c0, p0, n0, tc, tn, tp))

def nd_unique_predef_bool(+m: Nat, +cls: FinLib.Vec(Bool, m),
    +nms: FinLib.Vec(String, m),
    +prs: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match cls nms prs:
        case FinLib.Cell{ci, tc} FinLib.Cell{ni, tn} FinLib.Cell{pi, tp}:
          Bool.and(
            nd_no_conflict_with_bool(p, ci, pi, ni, tc, tn, tp),
            nd_unique_predef_bool(p, tc, tn, tp))

# [impl->req~formalcd-metamodel-disciplines~1]
def name_discipline_bool(+nu: Nat, +ns: NameState<nu>) -> Bool:
  match ns:
    case NameState{cls, pre, sng, dom, inc, nms, prs}:
      Bool.and(
        nd_slots_ok_bool(nu, cls, pre, sng, dom, inc, nms, prs),
        nd_unique_predef_bool(nu, cls, nms, prs))

# Data-kinded NameDiscipline proposition with soundness and completeness.
# [impl->req~formalcd-metamodel-disciplines~1]
type NameDiscipline<-nu: Nat, -ns: NameState<nu>> is Data:
  NameDiscipline{
    +nd_ok: {name_discipline_bool(nu, ns) == True{} : Bool}
  }

# [proof->req~formalcd-metamodel-disciplines~1]
def name_discipline_sound(+nu: Nat, +ns: NameState<nu>,
    +h: {name_discipline_bool(nu, ns) == True{} : Bool}) -> NameDiscipline<nu, ns>:
  NameDiscipline{h}

# [proof->req~formalcd-metamodel-disciplines~1]
def name_discipline_complete(+nu: Nat, +ns: NameState<nu>,
    +nd: NameDiscipline<nu, ns>) -> {name_discipline_bool(nu, ns) == True{} : Bool}:
  match nd:
    case NameDiscipline{h}: h

def nd_slot_at(+m: Nat,
    +cls: FinLib.Vec(Bool, m), +pre: FinLib.Vec(Bool, m),
    +sng: FinLib.Vec(Bool, m), +dom: FinLib.Vec(Bool, m),
    +inc: FinLib.Vec(Bool, m), +nms: FinLib.Vec(String, m),
    +prs: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, m),
    +h: {nd_slots_ok_bool(m, cls, pre, sng, dom, inc, nms, prs) == True{} : Bool},
    +idx: FinLib.At(m)) ->
    {nd_slot_ok_bool(
       FinLib.get(Bool, m, cls, idx), FinLib.get(Bool, m, pre, idx),
       FinLib.get(Bool, m, sng, idx), FinLib.get(Bool, m, dom, idx),
       FinLib.get(Bool, m, inc, idx), FinLib.get(String, m, nms, idx),
       FinLib.get(Maybe<&2, Diagram.PredefinedKind>, m, prs, idx)) == True{} : Bool}:
  match m:
    case 0n:
      Empty.absurd(
        {nd_slot_ok_bool(
           FinLib.get(Bool, 0n, cls, idx), FinLib.get(Bool, 0n, pre, idx),
           FinLib.get(Bool, 0n, sng, idx), FinLib.get(Bool, 0n, dom, idx),
           FinLib.get(Bool, 0n, inc, idx), FinLib.get(String, 0n, nms, idx),
           FinLib.get(Maybe<&2, Diagram.PredefinedKind>, 0n, prs, idx)) == True{} : Bool}, idx)
    case 1n+p:
      match cls pre sng dom inc nms prs:
        case FinLib.Cell{c, tc} FinLib.Cell{pr, tpr} FinLib.Cell{s, ts} FinLib.Cell{d, td} FinLib.Cell{i, ti} FinLib.Cell{n, tn} FinLib.Cell{k, tk}:
          match idx:
            case FinLib.ZeroIndex{}:
              Logic.and_left(nd_slot_ok_bool(c, pr, s, d, i, n, k),
                nd_slots_ok_bool(p, tc, tpr, ts, td, ti, tn, tk), h)
            case FinLib.NextIndex{j}:
              nd_slot_at(p, tc, tpr, ts, td, ti, tn, tk,
                Logic.and_right(nd_slot_ok_bool(c, pr, s, d, i, n, k),
                  nd_slots_ok_bool(p, tc, tpr, ts, td, ti, tn, tk), h), j)

# [proof->req~formalcd-metamodel-disciplines~1]
def name_discipline_incl_name(+nu: Nat, +ns: NameState<nu>,
    +nd: NameDiscipline<nu, ns>, +idx: FinLib.At(nu),
    +hinc: {FinLib.get(Bool, nu, ns_incl_ext(nu, ns), idx) == True{} : Bool}) ->
    {FinLib.get(String, nu, ns_names(nu, ns), idx) == "isA" : String}:
  match ns nd:
    case NameState{cls, pre, sng, dom, inc, nms, prs} NameDiscipline{h}:
      +hslots: {nd_slots_ok_bool(nu, cls, pre, sng, dom, inc, nms, prs) == True{} : Bool} =
        Logic.and_left(nd_slots_ok_bool(nu, cls, pre, sng, dom, inc, nms, prs),
          nd_unique_predef_bool(nu, cls, nms, prs), h)
      +c: Bool = FinLib.get(Bool, nu, cls, idx)
      +pr: Bool = FinLib.get(Bool, nu, pre, idx)
      +s: Bool = FinLib.get(Bool, nu, sng, idx)
      +d: Bool = FinLib.get(Bool, nu, dom, idx)
      +i: Bool = FinLib.get(Bool, nu, inc, idx)
      +nm: String = FinLib.get(String, nu, nms, idx)
      +k: Maybe<&2, Diagram.PredefinedKind> = FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nu, prs, idx)
      +hs: {nd_slot_ok_bool(c, pr, s, d, i, nm, k) == True{} : Bool} =
        nd_slot_at(nu, cls, pre, sng, dom, inc, nms, prs, hslots, idx)
      +b1: Bool = Logic.imp_bool(c, Diagram.class_name_valid_bool(nm, k))
      +b2: Bool = Logic.bool_eq(pr, Bool.and(c, is_some_predef(k)))
      +b3: Bool = Logic.bool_eq(s, Bool.and(c, is_singleton_predef(k)))
      +b4: Bool = Logic.bool_eq(d, Bool.and(c, is_primitive_predef(k)))
      +b5: Bool = Logic.imp_bool(i, ListLib.str_eq(nm, "isA"))
      +r1: {Bool.and(b2, Bool.and(b3, Bool.and(b4, b5))) == True{} : Bool} =
        Logic.and_right(b1, Bool.and(b2, Bool.and(b3, Bool.and(b4, b5))), hs)
      +r2: {Bool.and(b3, Bool.and(b4, b5)) == True{} : Bool} =
        Logic.and_right(b2, Bool.and(b3, Bool.and(b4, b5)), r1)
      +r3: {Bool.and(b4, b5) == True{} : Bool} =
        Logic.and_right(b3, Bool.and(b4, b5), r2)
      +r4: {b5 == True{} : Bool} = Logic.and_right(b4, b5, r3)
      ListLib.str_eq_sound(nm, "isA", Logic.imp_sound(i, ListLib.str_eq(nm, "isA"), r4, hinc))

# [proof->req~formalcd-metamodel-disciplines~1]
def name_discipline_class_valid(+nu: Nat, +ns: NameState<nu>,
    +nd: NameDiscipline<nu, ns>, +idx: FinLib.At(nu),
    +hcls: {FinLib.get(Bool, nu, ns_class_ext(nu, ns), idx) == True{} : Bool}) ->
    Diagram.ClassNameValid(
      FinLib.get(String, nu, ns_names(nu, ns), idx),
      FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nu, ns_predefs(nu, ns), idx)):
  match ns nd:
    case NameState{cls, pre, sng, dom, inc, nms, prs} NameDiscipline{h}:
      +hslots: {nd_slots_ok_bool(nu, cls, pre, sng, dom, inc, nms, prs) == True{} : Bool} =
        Logic.and_left(nd_slots_ok_bool(nu, cls, pre, sng, dom, inc, nms, prs),
          nd_unique_predef_bool(nu, cls, nms, prs), h)
      +c: Bool = FinLib.get(Bool, nu, cls, idx)
      +pr: Bool = FinLib.get(Bool, nu, pre, idx)
      +s: Bool = FinLib.get(Bool, nu, sng, idx)
      +d: Bool = FinLib.get(Bool, nu, dom, idx)
      +i: Bool = FinLib.get(Bool, nu, inc, idx)
      +nm: String = FinLib.get(String, nu, nms, idx)
      +k: Maybe<&2, Diagram.PredefinedKind> = FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nu, prs, idx)
      +hs: {nd_slot_ok_bool(c, pr, s, d, i, nm, k) == True{} : Bool} =
        nd_slot_at(nu, cls, pre, sng, dom, inc, nms, prs, hslots, idx)
      +b1: Bool = Logic.imp_bool(c, Diagram.class_name_valid_bool(nm, k))
      +b2: Bool = Logic.bool_eq(pr, Bool.and(c, is_some_predef(k)))
      +b3: Bool = Logic.bool_eq(s, Bool.and(c, is_singleton_predef(k)))
      +b4: Bool = Logic.bool_eq(d, Bool.and(c, is_primitive_predef(k)))
      +b5: Bool = Logic.imp_bool(i, ListLib.str_eq(nm, "isA"))
      +himp: {b1 == True{} : Bool} =
        Logic.and_left(b1, Bool.and(b2, Bool.and(b3, Bool.and(b4, b5))), hs)
      Diagram.class_name_valid_sound(nm, k,
        Logic.imp_sound(c, Diagram.class_name_valid_bool(nm, k), himp, hcls))

# ---------------------------------------------------------------------------
# 2. Arity & full-binding discipline: Candidate, roundtrip, zero_arrow_not_total
# ---------------------------------------------------------------------------

# [impl->req~formalcd-formula-identity~1]
type ArrowOcc<-nv: Nat, -ne: Nat> is Data:
  ArrowOcc{+src: FinLib.At(nv), +tgt: FinLib.At(nv), +edge: FinLib.At(ne)}

def arrow_occ_congr(-nv: Nat, -ne: Nat,
    +s1: FinLib.At(nv), +s2: FinLib.At(nv),
    +t1: FinLib.At(nv), +t2: FinLib.At(nv),
    +e: FinLib.At(ne),
    es: {s1 == s2 : FinLib.At(nv)}, et: {t1 == t2 : FinLib.At(nv)}) ->
    {ArrowOcc{s1, t1, e} == ArrowOcc{s2, t2, e} : ArrowOcc<nv, ne>}:
  %es : {ArrowOcc{s1, t1, e} == ArrowOcc{_, t2, e} : ArrowOcc<nv, ne>}
  %et : {ArrowOcc{s1, t1, e} == ArrowOcc{s1, _, e} : ArrowOcc<nv, ne>}
  {==}

# Full raw binding candidate retaining all vertex images (including isolated
# arity vertices) and all indexed arrow occurrences (including repeats).
# [impl->req~formalcd-formula-identity~1]
type Candidate<-S: Data, -nv: Nat, -ne: Nat> is Data:
  Candidate{
    +sym: S,
    +anv: Nat,
    +ane: Nat,
    +vertices: FinLib.Vec(FinLib.At(nv), anv),
    +args: FinLib.Vec(ArrowOcc<nv, ne>, ane)
  }

def cand_ane(-S: Data, -nv: Nat, -ne: Nat, c: Candidate<S, nv, ne>) -> Nat:
  match c:
    case Candidate{_, _, ane, _, _}: ane

def edges_to_occs(+nv: Nat, +ne: Nat, +g: Graph.Graph<nv, ne>,
    +m: Nat, +es: FinLib.Vec(FinLib.At(ne), m)) -> FinLib.Vec(ArrowOcc<nv, ne>, m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match es:
        case FinLib.Cell{e, tes}:
          FinLib.Cell{
            ArrowOcc{Graph.edge_src(nv, ne, g, e), Graph.edge_tgt(nv, ne, g, e), e},
            edges_to_occs(nv, ne, g, p, tes)}

def occs_to_edges(+nv: Nat, +ne: Nat,
    +m: Nat, +occs: FinLib.Vec(ArrowOcc<nv, ne>, m)) -> FinLib.Vec(FinLib.At(ne), m):
  match m:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match occs:
        case FinLib.Cell{ArrowOcc{_, _, e}, rest}:
          FinLib.Cell{e, occs_to_edges(nv, ne, p, rest)}

# [impl->req~formalcd-formula-identity~1]
def of_formula(-S: Data, +nv: Nat, +ne: Nat, +g: Graph.Graph<nv, ne>,
    +phi: Graph.Formula<S, nv, ne>) -> Candidate<S, nv, ne>:
  match phi:
    case Graph.Formula{sym, anv, ane, Graph.GraphMap{vs, es}}:
      Candidate{sym, anv, ane, vs, edges_to_occs(nv, ne, g, ane, es)}

# [impl->req~formalcd-formula-identity~1]
def to_formula(-S: Data, +nv: Nat, +ne: Nat,
    +c: Candidate<S, nv, ne>) -> Graph.Formula<S, nv, ne>:
  match c:
    case Candidate{sym, anv, ane, vs, occs}:
      Graph.Formula{sym, anv, ane, Graph.GraphMap{vs, occs_to_edges(nv, ne, ane, occs)}}

def occs_endpoints_ok_bool(+nv: Nat, +ne: Nat, +g: Graph.Graph<nv, ne>,
    +m: Nat, +occs: FinLib.Vec(ArrowOcc<nv, ne>, m)) -> Bool:
  match m:
    case 0n: True{}
    case 1n+p:
      match occs:
        case FinLib.Cell{ArrowOcc{s, t, e}, rest}:
          Bool.and(
            Bool.and(
              FinLib.fin_eq(nv, Graph.edge_src(nv, ne, g, e), s),
              FinLib.fin_eq(nv, Graph.edge_tgt(nv, ne, g, e), t)),
            occs_endpoints_ok_bool(nv, ne, g, p, rest))

# [impl->req~formalcd-metamodel-disciplines~1]
def candidate_valid_bool(-S: Data, +nv: Nat, +ne: Nat, +g: Graph.Graph<nv, ne>,
    +c: Candidate<S, nv, ne>) -> Bool:
  match c:
    case Candidate{_, _, ane, _, occs}:
      occs_endpoints_ok_bool(nv, ne, g, ane, occs)

# Full arity-graph incidence validation for a candidate binding against arity ag.
# [impl->req~formalcd-metamodel-disciplines~1]
def candidate_arity_valid_bool(+nv: Nat, +ne: Nat, +anv: Nat, +ane: Nat,
    +ag: Graph.Graph<anv, ane>, +g: Graph.Graph<nv, ne>,
    +vs: FinLib.Vec(FinLib.At(nv), anv),
    +occs: FinLib.Vec(ArrowOcc<nv, ne>, ane)) -> Bool:
  Bool.and(
    occs_endpoints_ok_bool(nv, ne, g, ane, occs),
    Graph.is_hom_bool(anv, ane, nv, ne, ag, g,
      Graph.GraphMap{vs, occs_to_edges(nv, ne, ane, occs)}))

def occs_to_edges_of_edges(+nv: Nat, +ne: Nat, +g: Graph.Graph<nv, ne>,
    +m: Nat, +es: FinLib.Vec(FinLib.At(ne), m)) ->
    {occs_to_edges(nv, ne, m, edges_to_occs(nv, ne, g, m, es)) == es :
     FinLib.Vec(FinLib.At(ne), m)}:
  match m:
    case 0n:
      match es:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match es:
        case FinLib.Cell{e, tes}:
          Equal.cong(FinLib.Vec(FinLib.At(ne), p), FinLib.Vec(FinLib.At(ne), 1n+p),
            t => FinLib.Cell{e, t},
            occs_to_edges(nv, ne, p, edges_to_occs(nv, ne, g, p, tes)), tes,
            occs_to_edges_of_edges(nv, ne, g, p, tes))

# Roundtrip 1: to_formula(of_formula(phi)) == phi (retaining isolated vertices
# and repeated/ordered arrow occurrences).
# [proof->req~formalcd-formula-identity~1]
def to_of_formula(-S: Data, +nv: Nat, +ne: Nat, +g: Graph.Graph<nv, ne>,
    +phi: Graph.Formula<S, nv, ne>) ->
    {to_formula(S, nv, ne, of_formula(S, nv, ne, g, phi)) == phi :
     Graph.Formula<S, nv, ne>}:
  match phi:
    case Graph.Formula{sym, anv, ane, Graph.GraphMap{vs, es}}:
      Equal.cong(FinLib.Vec(FinLib.At(ne), ane), Graph.Formula<S, nv, ne>,
        m => Graph.Formula{sym, anv, ane, Graph.GraphMap{vs, m}},
        occs_to_edges(nv, ne, ane, edges_to_occs(nv, ne, g, ane, es)), es,
        occs_to_edges_of_edges(nv, ne, g, ane, es))

def edges_to_occs_of_occs(+nv: Nat, +ne: Nat, +g: Graph.Graph<nv, ne>,
    +m: Nat, +occs: FinLib.Vec(ArrowOcc<nv, ne>, m),
    +hv: {occs_endpoints_ok_bool(nv, ne, g, m, occs) == True{} : Bool}) ->
    {edges_to_occs(nv, ne, g, m, occs_to_edges(nv, ne, m, occs)) == occs :
     FinLib.Vec(ArrowOcc<nv, ne>, m)}:
  match m:
    case 0n:
      match occs:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match occs:
        case FinLib.Cell{ArrowOcc{s, t, e}, rest}:
          +b1: Bool = FinLib.fin_eq(nv, Graph.edge_src(nv, ne, g, e), s)
          +b2: Bool = FinLib.fin_eq(nv, Graph.edge_tgt(nv, ne, g, e), t)
          +br: Bool = occs_endpoints_ok_bool(nv, ne, g, p, rest)
          +hh: {Bool.and(b1, b2) == True{} : Bool} = Logic.and_left(Bool.and(b1, b2), br, hv)
          FinLib.cell_congr(ArrowOcc<nv, ne>, FinLib.Vec(ArrowOcc<nv, ne>, p),
            ArrowOcc{Graph.edge_src(nv, ne, g, e), Graph.edge_tgt(nv, ne, g, e), e},
            ArrowOcc{s, t, e},
            edges_to_occs(nv, ne, g, p, occs_to_edges(nv, ne, p, rest)),
            rest,
            arrow_occ_congr(nv, ne,
              Graph.edge_src(nv, ne, g, e), s,
              Graph.edge_tgt(nv, ne, g, e), t, e,
              FinLib.fin_eq_sound(nv, Graph.edge_src(nv, ne, g, e), s, Logic.and_left(b1, b2, hh)),
              FinLib.fin_eq_sound(nv, Graph.edge_tgt(nv, ne, g, e), t, Logic.and_right(b1, b2, hh))),
            edges_to_occs_of_occs(nv, ne, g, p, rest, Logic.and_right(Bool.and(b1, b2), br, hv)))

# Roundtrip 2: of_formula(to_formula(c)) == c for every incidence-valid Candidate.
# [proof->req~formalcd-formula-identity~1]
def of_to_formula(-S: Data, +nv: Nat, +ne: Nat, +g: Graph.Graph<nv, ne>,
    +c: Candidate<S, nv, ne>,
    +hv: {candidate_valid_bool(S, nv, ne, g, c) == True{} : Bool}) ->
    {of_formula(S, nv, ne, g, to_formula(S, nv, ne, c)) == c :
     Candidate<S, nv, ne>}:
  match c:
    case Candidate{sym, anv, ane, vs, occs}:
      Equal.cong(FinLib.Vec(ArrowOcc<nv, ne>, ane), Candidate<S, nv, ne>,
        os => Candidate{sym, anv, ane, vs, os},
        edges_to_occs(nv, ne, g, ane, occs_to_edges(nv, ne, ane, occs)), occs,
        edges_to_occs_of_occs(nv, ne, g, ane, occs, hv))

def occs_of_edges_valid(+nv: Nat, +ne: Nat, +g: Graph.Graph<nv, ne>,
    +m: Nat, +es: FinLib.Vec(FinLib.At(ne), m)) ->
    {occs_endpoints_ok_bool(nv, ne, g, m, edges_to_occs(nv, ne, g, m, es)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match es:
        case FinLib.Cell{e, tes}:
          +b1: Bool = FinLib.fin_eq(nv, Graph.edge_src(nv, ne, g, e), Graph.edge_src(nv, ne, g, e))
          +b2: Bool = FinLib.fin_eq(nv, Graph.edge_tgt(nv, ne, g, e), Graph.edge_tgt(nv, ne, g, e))
          Logic.and_join(Bool.and(b1, b2),
            occs_endpoints_ok_bool(nv, ne, g, p, edges_to_occs(nv, ne, g, p, tes)),
            Logic.and_join(b1, b2,
              FinLib.fin_eq_refl(nv, Graph.edge_src(nv, ne, g, e)),
              FinLib.fin_eq_refl(nv, Graph.edge_tgt(nv, ne, g, e))),
            occs_of_edges_valid(nv, ne, g, p, tes))

# [proof->req~formalcd-formula-identity~1]
def of_formula_valid(-S: Data, +nv: Nat, +ne: Nat, +g: Graph.Graph<nv, ne>,
    +phi: Graph.Formula<S, nv, ne>) ->
    {candidate_valid_bool(S, nv, ne, g, of_formula(S, nv, ne, g, phi)) == True{} : Bool}:
  match phi:
    case Graph.Formula{_, _, ane, Graph.GraphMap{_, es}}:
      occs_of_edges_valid(nv, ne, g, ane, es)

# [proof->req~formalcd-formula-identity~1]
def of_formula_inj(-S: Data, +nv: Nat, +ne: Nat, +g: Graph.Graph<nv, ne>,
    +p1: Graph.Formula<S, nv, ne>, +p2: Graph.Formula<S, nv, ne>,
    h: {of_formula(S, nv, ne, g, p1) == of_formula(S, nv, ne, g, p2) : Candidate<S, nv, ne>}) ->
    {p1 == p2 : Graph.Formula<S, nv, ne>}:
  Equal.trans(Graph.Formula<S, nv, ne>, p1,
    to_formula(S, nv, ne, of_formula(S, nv, ne, g, p1)), p2,
    Equal.sym(Graph.Formula<S, nv, ne>,
      to_formula(S, nv, ne, of_formula(S, nv, ne, g, p1)), p1,
      to_of_formula(S, nv, ne, g, p1)),
    Equal.trans(Graph.Formula<S, nv, ne>,
      to_formula(S, nv, ne, of_formula(S, nv, ne, g, p1)),
      to_formula(S, nv, ne, of_formula(S, nv, ne, g, p2)), p2,
      Equal.cong(Candidate<S, nv, ne>, Graph.Formula<S, nv, ne>,
        c => to_formula(S, nv, ne, c),
        of_formula(S, nv, ne, g, p1), of_formula(S, nv, ne, g, p2), h),
      to_of_formula(S, nv, ne, g, p2)))

# Zero-arrow arity / total-args boundary (SoSyM §6.1.3 / Figure 21c):
# Any realized formula object whose args fiber has 0 links refutes total(args).
def zero_arrow_not_total_go(+nu: Nat, +formula_ext: FinLib.Vec(Bool, nu),
    +args_sp: Span.Span(nu, nu), +f: FinLib.At(nu),
    +hf: {FinLib.get(Bool, nu, formula_ext, f) == True{} : Bool},
    +hzero: {Span.out_count(nu, nu, args_sp, f) == 0n : Nat},
    +b: Bool, hb: {Predicates.total_bool(nu, formula_ext, args_sp) == b : Bool}) ->
    {Predicates.total_bool(nu, formula_ext, args_sp) == False{} : Bool}:
  match b:
    case False{}: hb
    case True{}:
      +hle: NatLib.Le(1n, Span.out_count(nu, nu, args_sp, f)) =
        Predicates.total_over_at(nu, formula_ext, args_sp, nu, FinLib.indices(nu), f,
          Span.vec_mem_indices(nu, f), hb, hf)
      +hfalse: {False{} == True{} : Bool} =
        Equal.trans(Bool, False{}, NatLib.is_le(1n, Span.out_count(nu, nu, args_sp, f)), True{},
          Equal.sym(Bool, NatLib.is_le(1n, Span.out_count(nu, nu, args_sp, f)), False{},
            Equal.cong(Nat, Bool, k => NatLib.is_le(1n, k),
              Span.out_count(nu, nu, args_sp, f), 0n, hzero)),
          hle)
      Logic.false_eq_true_absurd(hfalse,
        {Predicates.total_bool(nu, formula_ext, args_sp) == False{} : Bool})

# [proof->req~formalcd-metamodel-disciplines~1]
def zero_arrow_not_total(+nu: Nat, +formula_ext: FinLib.Vec(Bool, nu),
    +args_sp: Span.Span(nu, nu), +f: FinLib.At(nu),
    +hf: {FinLib.get(Bool, nu, formula_ext, f) == True{} : Bool},
    +hzero: {Span.out_count(nu, nu, args_sp, f) == 0n : Nat}) ->
    {Predicates.total_bool(nu, formula_ext, args_sp) == False{} : Bool}:
  zero_arrow_not_total_go(nu, formula_ext, args_sp, f, hf, hzero,
    Predicates.total_bool(nu, formula_ext, args_sp), {==})

# ---------------------------------------------------------------------------
# 3. Figure 21c metamodel (11 nodes, 13 arrows, 30 declarations)
# ---------------------------------------------------------------------------

# [impl->req~formalcd-metamodel-shape~1]
type MetaExtra is Data:
  Nd{}
  Ad{}

def fin_at(+k: Nat, +rem: Nat) -> FinLib.At(1n+Nat.add(k, rem)):
  match k:
    case 0n: FinLib.ZeroIndex{}
    case 1n+p: FinLib.NextIndex{fin_at(p, rem)}

# 11 metamodel nodes (FinLib.At(11n)):
# 0:Classifier, 1:Class, 2:Map, 3:Incl, 4:Predef, 5:SING, 6:Dom,
# 7:String, 8:PredefStr, 9:Formula, 10:Signature
def m_classifier() -> FinLib.At(11n): fin_at(0n, 10n)
def m_class() -> FinLib.At(11n): fin_at(1n, 9n)
def m_map() -> FinLib.At(11n): fin_at(2n, 8n)
def m_incl() -> FinLib.At(11n): fin_at(3n, 7n)
def m_predef() -> FinLib.At(11n): fin_at(4n, 6n)
def m_sing() -> FinLib.At(11n): fin_at(5n, 5n)
def m_dom() -> FinLib.At(11n): fin_at(6n, 4n)
def m_string() -> FinLib.At(11n): fin_at(7n, 3n)
def m_predef_str() -> FinLib.At(11n): fin_at(8n, 2n)
def m_formula() -> FinLib.At(11n): fin_at(9n, 1n)
def m_signature() -> FinLib.At(11n): fin_at(10n, 0n)

# 13 metamodel arrows (FinLib.At(13n)):
# 0:predefStrIn, 1:classIn, 2:mapIn, 3:predefIn, 4:singIn, 5:domIn, 6:inclIn,
# 7:name, 8:predefName, 9:so, 10:ta, 11:args, 12:pred
def e_predef_str_in() -> FinLib.At(13n): fin_at(0n, 12n)
def e_class_in() -> FinLib.At(13n): fin_at(1n, 11n)
def e_map_in() -> FinLib.At(13n): fin_at(2n, 10n)
def e_predef_in() -> FinLib.At(13n): fin_at(3n, 9n)
def e_sing_in() -> FinLib.At(13n): fin_at(4n, 8n)
def e_dom_in() -> FinLib.At(13n): fin_at(5n, 7n)
def e_incl_in() -> FinLib.At(13n): fin_at(6n, 6n)
def e_name() -> FinLib.At(13n): fin_at(7n, 5n)
def e_predef_name() -> FinLib.At(13n): fin_at(8n, 4n)
def e_so() -> FinLib.At(13n): fin_at(9n, 3n)
def e_ta() -> FinLib.At(13n): fin_at(10n, 2n)
def e_args() -> FinLib.At(13n): fin_at(11n, 1n)
def e_pred() -> FinLib.At(13n): fin_at(12n, 0n)

# [impl->req~formalcd-metamodel-shape~1]
def metamodel_graph() -> Graph.Graph<11n, 13n>:
  Graph.Graph{
    FinLib.Cell{m_predef_str(),
      FinLib.Cell{m_class(),
        FinLib.Cell{m_map(),
          FinLib.Cell{m_predef(),
            FinLib.Cell{m_sing(),
              FinLib.Cell{m_dom(),
                FinLib.Cell{m_incl(),
                  FinLib.Cell{m_classifier(),
                    FinLib.Cell{m_predef(),
                      FinLib.Cell{m_map(),
                        FinLib.Cell{m_map(),
                          FinLib.Cell{m_formula(),
                            FinLib.Cell{m_formula(), FinLib.VNil{}}}}}}}}}}}}}},
    FinLib.Cell{m_string(),
      FinLib.Cell{m_classifier(),
        FinLib.Cell{m_classifier(),
          FinLib.Cell{m_class(),
            FinLib.Cell{m_predef(),
              FinLib.Cell{m_predef(),
                FinLib.Cell{m_map(),
                  FinLib.Cell{m_string(),
                    FinLib.Cell{m_predef_str(),
                      FinLib.Cell{m_class(),
                        FinLib.Cell{m_class(),
                          FinLib.Cell{m_map(),
                            FinLib.Cell{m_signature(), FinLib.VNil{}}}}}}}}}}}}}}
  }

def meta_classifiers_binding() -> Graph.GraphMap<3n, 2n, 11n, 13n>:
  Graph.GraphMap{
    FinLib.Cell{m_classifier(), FinLib.Cell{m_class(), FinLib.Cell{m_map(), FinLib.VNil{}}}},
    FinLib.Cell{e_class_in(), FinLib.Cell{e_map_in(), FinLib.VNil{}}}
  }

def meta_predefs_binding() -> Graph.GraphMap<3n, 2n, 11n, 13n>:
  Graph.GraphMap{
    FinLib.Cell{m_predef(), FinLib.Cell{m_sing(), FinLib.Cell{m_dom(), FinLib.VNil{}}}},
    FinLib.Cell{e_sing_in(), FinLib.Cell{e_dom_in(), FinLib.VNil{}}}
  }

def meta_key_binding() -> Graph.GraphMap<3n, 2n, 11n, 13n>:
  Graph.GraphMap{
    FinLib.Cell{m_formula(), FinLib.Cell{m_map(), FinLib.Cell{m_signature(), FinLib.VNil{}}}},
    FinLib.Cell{e_args(), FinLib.Cell{e_pred(), FinLib.VNil{}}}
  }

def meta_nd_binding() -> Graph.GraphMap<9n, 9n, 11n, 13n>:
  Graph.GraphMap{
    FinLib.Cell{m_classifier(), FinLib.Cell{m_class(), FinLib.Cell{m_map(),
      FinLib.Cell{m_incl(), FinLib.Cell{m_predef(), FinLib.Cell{m_sing(),
        FinLib.Cell{m_dom(), FinLib.Cell{m_string(), FinLib.Cell{m_predef_str(), FinLib.VNil{}}}}}}}}}},
    FinLib.Cell{e_predef_str_in(), FinLib.Cell{e_class_in(), FinLib.Cell{e_map_in(),
      FinLib.Cell{e_predef_in(), FinLib.Cell{e_sing_in(), FinLib.Cell{e_dom_in(),
        FinLib.Cell{e_incl_in(), FinLib.Cell{e_name(), FinLib.Cell{e_predef_name(), FinLib.VNil{}}}}}}}}}}
  }

def meta_ad_binding() -> Graph.GraphMap<4n, 4n, 11n, 13n>:
  Graph.GraphMap{
    FinLib.Cell{m_formula(), FinLib.Cell{m_signature(),
      FinLib.Cell{m_map(), FinLib.Cell{m_class(), FinLib.VNil{}}}}},
    FinLib.Cell{e_so(), FinLib.Cell{e_ta(),
      FinLib.Cell{e_args(), FinLib.Cell{e_pred(), FinLib.VNil{}}}}}
  }

def meta_unary(+sym: Predicates.PredSym, +e: FinLib.At(13n)) ->
    Graph.Formula<Diagram.ExtSym<MetaExtra>, 11n, 13n>:
  Diagram.builtin_unary_formula(MetaExtra, 11n, 13n, sym, metamodel_graph(), e)

# Exact 30 declarations of Figure 21c (7 inclusions, 5 ordinary SetValued defaults,
# 6 Total including args, 5 SingleValued, 4 Cover/Disjoint, Key(args,pred), nd, ad).
# [impl->req~formalcd-metamodel-shape~1]
# [impl->req~formalcd-bounded-self-description~1]
def metamodel_decls() -> List<&2, Graph.Formula<Diagram.ExtSym<MetaExtra>, 11n, 13n>>:
  [
    Diagram.inclusion_formula(MetaExtra, 11n, 13n, metamodel_graph(), e_predef_str_in()),
    Diagram.inclusion_formula(MetaExtra, 11n, 13n, metamodel_graph(), e_class_in()),
    Diagram.inclusion_formula(MetaExtra, 11n, 13n, metamodel_graph(), e_map_in()),
    Diagram.inclusion_formula(MetaExtra, 11n, 13n, metamodel_graph(), e_predef_in()),
    Diagram.inclusion_formula(MetaExtra, 11n, 13n, metamodel_graph(), e_sing_in()),
    Diagram.inclusion_formula(MetaExtra, 11n, 13n, metamodel_graph(), e_dom_in()),
    Diagram.inclusion_formula(MetaExtra, 11n, 13n, metamodel_graph(), e_incl_in()),
    Diagram.set_valued_formula(MetaExtra, 11n, 13n, metamodel_graph(), e_name()),
    Diagram.set_valued_formula(MetaExtra, 11n, 13n, metamodel_graph(), e_predef_name()),
    Diagram.set_valued_formula(MetaExtra, 11n, 13n, metamodel_graph(), e_so()),
    Diagram.set_valued_formula(MetaExtra, 11n, 13n, metamodel_graph(), e_ta()),
    Diagram.set_valued_formula(MetaExtra, 11n, 13n, metamodel_graph(), e_pred()),
    meta_unary(Predicates.Total{}, e_name()),
    meta_unary(Predicates.SingleValued{}, e_name()),
    meta_unary(Predicates.Total{}, e_predef_name()),
    meta_unary(Predicates.SingleValued{}, e_predef_name()),
    meta_unary(Predicates.Total{}, e_so()),
    meta_unary(Predicates.SingleValued{}, e_so()),
    meta_unary(Predicates.Total{}, e_ta()),
    meta_unary(Predicates.SingleValued{}, e_ta()),
    meta_unary(Predicates.Total{}, e_args()),
    meta_unary(Predicates.Total{}, e_pred()),
    meta_unary(Predicates.SingleValued{}, e_pred()),
    Graph.Formula{Diagram.BuiltIn{Predicates.Cover{2n}}, 3n, 2n, meta_classifiers_binding()},
    Graph.Formula{Diagram.BuiltIn{Predicates.Disjoint{2n}}, 3n, 2n, meta_classifiers_binding()},
    Graph.Formula{Diagram.BuiltIn{Predicates.Cover{2n}}, 3n, 2n, meta_predefs_binding()},
    Graph.Formula{Diagram.BuiltIn{Predicates.Disjoint{2n}}, 3n, 2n, meta_predefs_binding()},
    Graph.Formula{Diagram.BuiltIn{Predicates.KeyPred{2n}}, 3n, 2n, meta_key_binding()},
    Graph.Formula{Diagram.Extra{Nd{}}, 9n, 9n, meta_nd_binding()},
    Graph.Formula{Diagram.Extra{Ad{}}, 4n, 4n, meta_ad_binding()}
  ]

# [impl->req~formalcd-metamodel-shape~1]
# [impl->req~formalcd-bounded-self-description~1]
def metamodel_raw() -> Diagram.RawCD<MetaExtra, 11n, 13n>:
  Diagram.RawCD{
    Graph.DPGraph{metamodel_graph(), metamodel_decls()},
    FinLib.Cell{"Classifier",
      FinLib.Cell{"Class",
        FinLib.Cell{"Map",
          FinLib.Cell{"Incl",
            FinLib.Cell{"Predef",
              FinLib.Cell{"SING",
                FinLib.Cell{"Dom",
                  FinLib.Cell{"String",
                    FinLib.Cell{"PredefStr",
                      FinLib.Cell{"Formula",
                        FinLib.Cell{"Signature", FinLib.VNil{}}}}}}}}}}}},
    FinLib.Cell{"isA",
      FinLib.Cell{"isA",
        FinLib.Cell{"isA",
          FinLib.Cell{"isA",
            FinLib.Cell{"isA",
              FinLib.Cell{"isA",
                FinLib.Cell{"isA",
                  FinLib.Cell{"name",
                    FinLib.Cell{"name",
                      FinLib.Cell{"so",
                        FinLib.Cell{"ta",
                          FinLib.Cell{"args",
                            FinLib.Cell{"pred", FinLib.VNil{}}}}}}}}}}}}}},
    FinLib.Cell{None{},
      FinLib.Cell{None{},
        FinLib.Cell{None{},
          FinLib.Cell{None{},
            FinLib.Cell{None{},
              FinLib.Cell{Some{Diagram.Singleton{}},
                FinLib.Cell{None{},
                  FinLib.Cell{Some{Diagram.Primitive{}},
                    FinLib.Cell{None{},
                      FinLib.Cell{None{},
                        FinLib.Cell{None{}, FinLib.VNil{}}}}}}}}}}}},
    FinLib.Cell{Diagram.Inclusion{},
      FinLib.Cell{Diagram.Inclusion{},
        FinLib.Cell{Diagram.Inclusion{},
          FinLib.Cell{Diagram.Inclusion{},
            FinLib.Cell{Diagram.Inclusion{},
              FinLib.Cell{Diagram.Inclusion{},
                FinLib.Cell{Diagram.Inclusion{},
                  FinLib.Cell{Diagram.Ordinary{},
                    FinLib.Cell{Diagram.Ordinary{},
                      FinLib.Cell{Diagram.Ordinary{},
                        FinLib.Cell{Diagram.Ordinary{},
                          FinLib.Cell{Diagram.Bag{},
                            FinLib.Cell{Diagram.Ordinary{}, FinLib.VNil{}}}}}}}}}}}}}}
  }

# [proof->req~formalcd-metamodel-shape~1]
# [proof->req~formalcd-bounded-self-description~1]
def metamodel_well_formed_bool() ->
    {Diagram.well_formed_bool(MetaExtra, 11n, 13n, metamodel_raw()) == True{} : Bool}:
  {==}

# [proof->req~formalcd-metamodel-shape~1]
# [proof->req~formalcd-bounded-self-description~1]
def metamodel_well_formed() -> Diagram.WellFormed<MetaExtra, 11n, 13n, metamodel_raw()>:
  Diagram.well_formed_sound(MetaExtra, 11n, 13n, metamodel_raw(), metamodel_well_formed_bool())

# [impl->req~formalcd-metamodel-shape~1]
# [impl->req~formalcd-bounded-self-description~1]
def metamodel_cd() -> Diagram.CD<MetaExtra, 11n, 13n>:
  Diagram.CD{metamodel_raw(), metamodel_well_formed()}

# [proof->req~formalcd-metamodel-shape~1]
def metamodel_thirty_decls() ->
    {List.length(&2, Graph.Formula<Diagram.ExtSym<MetaExtra>, 11n, 13n>, metamodel_decls()) == 30n : Nat}:
  {==}

# [proof->req~formalcd-metamodel-shape~1]
def metamodel_args_is_bag() ->
    {FinLib.get(Diagram.MapMode, 13n,
       Diagram.raw_modes(MetaExtra, 11n, 13n, metamodel_raw()), e_args()) == Diagram.Bag{} : Diagram.MapMode}:
  {==}

# [proof->req~formalcd-metamodel-shape~1]
def metamodel_args_no_set_valued() ->
    {Diagram.mem_set_valued_bool(MetaExtra, 11n, 13n, metamodel_graph(), e_args(), metamodel_decls()) == False{} : Bool}:
  {==}

# [proof->req~formalcd-metamodel-shape~1]
def metamodel_args_has_total() ->
    Graph.MemFormula(Diagram.ExtSym<MetaExtra>, 11n, 13n,
      meta_unary(Predicates.Total{}, e_args()), metamodel_decls()):
  Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inr{Inl{{==}}}}}}}}}}}}}}}}}}}}}}

# [proof->req~formalcd-metamodel-shape~1]
def metamodel_sing_is_singleton() ->
    {FinLib.get(Maybe<&2, Diagram.PredefinedKind>, 11n,
       Diagram.raw_predefined(MetaExtra, 11n, 13n, metamodel_raw()), m_sing()) ==
     Some{Diagram.Singleton{}} : Maybe<&2, Diagram.PredefinedKind>}:
  {==}

# ---------------------------------------------------------------------------
# 4. Referent descent (SoSyM §6.1.1–3, §6.2.5): ReferentCompatible -> descend_well_formed
# ---------------------------------------------------------------------------

# [impl->req~formalcd-referent-descent~1]
def descend_carrier(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +g1: Graph.Graph<nv1, ne1>,
    +ref_map: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +rep_e: FinLib.Vec(FinLib.At(ne1), ne2)) -> Graph.Graph<nv2, ne2>:
  match g1 ref_map:
    case Graph.Graph{s1, t1} Graph.GraphMap{fo, _}:
      Graph.Graph{
        Graph.vec_comp(ne2, nv1, nv2, Predicates.vec_pullback(FinLib.At(nv1), ne2, ne1, rep_e, s1), fo),
        Graph.vec_comp(ne2, nv1, nv2, Predicates.vec_pullback(FinLib.At(nv1), ne2, ne1, rep_e, t1), fo)
      }

# Exact referent-descended RawCD (preserves exact translated declaration image; inserts no defaults).
# [impl->req~formalcd-referent-descent~1]
def descend_raw(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +orig: Diagram.RawCD<E, nv1, ne1>,
    +ref_map: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +rep_v: FinLib.Vec(FinLib.At(nv1), nv2),
    +rep_e: FinLib.Vec(FinLib.At(ne1), ne2)) -> Diagram.RawCD<E, nv2, ne2>:
  match orig:
    case Diagram.RawCD{Graph.DPGraph{g1, d1}, cn1, mn1, pr1, md1}:
      Diagram.RawCD{
        Graph.DPGraph{
          descend_carrier(nv1, ne1, nv2, ne2, g1, ref_map, rep_e),
          Graph.translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2, d1, ref_map)
        },
        Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1),
        Predicates.vec_pullback(String, ne2, ne1, rep_e, mn1),
        Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1),
        Predicates.vec_pullback(Diagram.MapMode, ne2, ne1, rep_e, md1)
      }

# Referent-level predefined uniqueness on origin occurrences:
# conflicting predefined realizations must map to the same vertex referent.
def ref_unique_row(+nv1: Nat, +nv2: Nat,
    +cn1: FinLib.Vec(String, nv1), +pr1: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, nv1),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1), +v1: FinLib.At(nv1),
    +m2: Nat, +v2s: FinLib.Vec(FinLib.At(nv1), m2)) -> Bool:
  match m2:
    case 0n: True{}
    case 1n+p:
      match v2s:
        case FinLib.Cell{v2, tl}:
          Bool.and(
            Logic.imp_bool(
              Diagram.predef_conflict(
                FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v1),
                FinLib.get(String, nv1, cn1, v1),
                FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v2),
                FinLib.get(String, nv1, cn1, v2)),
              FinLib.fin_eq(nv2,
                FinLib.get(FinLib.At(nv2), nv1, fo, v1),
                FinLib.get(FinLib.At(nv2), nv1, fo, v2))),
            ref_unique_row(nv1, nv2, cn1, pr1, fo, v1, p, tl))

def ref_unique_over(+nv1: Nat, +nv2: Nat,
    +cn1: FinLib.Vec(String, nv1), +pr1: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, nv1),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1),
    +m1: Nat, +v1s: FinLib.Vec(FinLib.At(nv1), m1)) -> Bool:
  match m1:
    case 0n: True{}
    case 1n+p:
      match v1s:
        case FinLib.Cell{v1, tl}:
          Bool.and(
            ref_unique_row(nv1, nv2, cn1, pr1, fo, v1, nv1, FinLib.indices(nv1)),
            ref_unique_over(nv1, nv2, cn1, pr1, fo, p, tl))

# [impl->req~formalcd-referent-descent~1]
def ref_unique_predef_bool(+nv1: Nat, +nv2: Nat,
    +cn1: FinLib.Vec(String, nv1), +pr1: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, nv1),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1)) -> Bool:
  ref_unique_over(nv1, nv2, cn1, pr1, fo, nv1, FinLib.indices(nv1))

# [impl->req~formalcd-referent-descent~1]
type ReferentCompatible<-E: Data, -nv1: Nat, -ne1: Nat, -nv2: Nat, -ne2: Nat,
    -orig: Diagram.RawCD<E, nv1, ne1>,
    -ref_map: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    -rep_v: FinLib.Vec(FinLib.At(nv1), nv2),
    -rep_e: FinLib.Vec(FinLib.At(ne1), ne2)> is Data:
  ReferentCompatible{
    +rep_v_sec: {Graph.vec_fin_eq(nv2, nv2,
        Graph.vec_comp(nv2, nv1, nv2, rep_v, Graph.map_obj(nv1, ne1, nv2, ne2, ref_map)),
        FinLib.indices(nv2)) == True{} : Bool},
    +rep_e_sec: {Graph.vec_fin_eq(ne2, ne2,
        Graph.vec_comp(ne2, ne1, ne2, rep_e, Graph.map_arr(nv1, ne1, nv2, ne2, ref_map)),
        FinLib.indices(ne2)) == True{} : Bool},
    +incidence_ok: {Graph.is_hom_bool(nv1, ne1, nv2, ne2,
        Graph.dp_carrier(Diagram.ExtSym<E>, nv1, ne1, Diagram.raw_dp(E, nv1, ne1, orig)),
        descend_carrier(nv1, ne1, nv2, ne2,
          Graph.dp_carrier(Diagram.ExtSym<E>, nv1, ne1, Diagram.raw_dp(E, nv1, ne1, orig)),
          ref_map, rep_e),
        ref_map) == True{} : Bool},
    +meta_fiber_ok: {Diagram.preserves_meta_bool(E, nv1, ne1, nv2, ne2,
        orig, descend_raw(E, nv1, ne1, nv2, ne2, orig, ref_map, rep_v, rep_e), ref_map) == True{} : Bool},
    +orig_names_ok: {Diagram.class_names_valid_bool(nv1,
        Diagram.raw_class_names(E, nv1, ne1, orig),
        Diagram.raw_predefined(E, nv1, ne1, orig)) == True{} : Bool},
    +ref_unique_ok: {ref_unique_predef_bool(nv1, nv2,
        Diagram.raw_class_names(E, nv1, ne1, orig),
        Diagram.raw_predefined(E, nv1, ne1, orig),
        Graph.map_obj(nv1, ne1, nv2, ne2, ref_map)) == True{} : Bool},
    +orig_defaults_ok: {Diagram.all_edges_valid_bool(E, nv1, ne1,
        Graph.dp_carrier(Diagram.ExtSym<E>, nv1, ne1, Diagram.raw_dp(E, nv1, ne1, orig)),
        Graph.dp_decls(Diagram.ExtSym<E>, nv1, ne1, Diagram.raw_dp(E, nv1, ne1, orig)),
        ne1, FinLib.indices(ne1),
        Diagram.raw_map_names(E, nv1, ne1, orig),
        Diagram.raw_modes(E, nv1, ne1, orig)) == True{} : Bool}
  }

# --- Descent proof helpers ---

def pullback_class_names_valid(+m: Nat, +nv1: Nat,
    +rep: FinLib.Vec(FinLib.At(nv1), m),
    +cn1: FinLib.Vec(String, nv1),
    +pr1: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, nv1),
    +hc: Diagram.ClassNamesValid(nv1, cn1, pr1)) ->
    Diagram.ClassNamesValid(m,
      Predicates.vec_pullback(String, m, nv1, rep, cn1),
      Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, m, nv1, rep, pr1)):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match rep:
        case FinLib.Cell{v, trep}:
          (Diagram.class_name_valid_at(nv1, cn1, pr1, hc, v),
           pullback_class_names_valid(p, nv1, trep, cn1, pr1, hc))

def ref_unique_row_at(+nv1: Nat, +nv2: Nat,
    +cn1: FinLib.Vec(String, nv1), +pr1: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, nv1),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1), +v1: FinLib.At(nv1),
    +m2: Nat, +v2s: FinLib.Vec(FinLib.At(nv1), m2), +v2: FinLib.At(nv1),
    hmem: {Span.vec_mem_fin(nv1, m2, v2, v2s) == True{} : Bool},
    +hrow: {ref_unique_row(nv1, nv2, cn1, pr1, fo, v1, m2, v2s) == True{} : Bool}) ->
    {Logic.imp_bool(
       Diagram.predef_conflict(
         FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v1),
         FinLib.get(String, nv1, cn1, v1),
         FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v2),
         FinLib.get(String, nv1, cn1, v2)),
       FinLib.fin_eq(nv2,
         FinLib.get(FinLib.At(nv2), nv1, fo, v1),
         FinLib.get(FinLib.At(nv2), nv1, fo, v2))) == True{} : Bool}:
  match m2:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {Logic.imp_bool(
           Diagram.predef_conflict(
             FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v1),
             FinLib.get(String, nv1, cn1, v1),
             FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v2),
             FinLib.get(String, nv1, cn1, v2)),
           FinLib.fin_eq(nv2,
             FinLib.get(FinLib.At(nv2), nv1, fo, v1),
             FinLib.get(FinLib.At(nv2), nv1, fo, v2))) == True{} : Bool})
    case 1n+p:
      match v2s:
        case FinLib.Cell{hd, tl}:
          +bhead: Bool = Logic.imp_bool(
            Diagram.predef_conflict(
              FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v1),
              FinLib.get(String, nv1, cn1, v1),
              FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, hd),
              FinLib.get(String, nv1, cn1, hd)),
            FinLib.fin_eq(nv2,
              FinLib.get(FinLib.At(nv2), nv1, fo, v1),
              FinLib.get(FinLib.At(nv2), nv1, fo, hd)))
          Span.or_split_use(FinLib.fin_eq(nv1, v2, hd), Span.vec_mem_fin(nv1, p, v2, tl),
            {Logic.imp_bool(
               Diagram.predef_conflict(
                 FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v1),
                 FinLib.get(String, nv1, cn1, v1),
                 FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v2),
                 FinLib.get(String, nv1, cn1, v2)),
               FinLib.fin_eq(nv2,
                 FinLib.get(FinLib.At(nv2), nv1, fo, v1),
                 FinLib.get(FinLib.At(nv2), nv1, fo, v2))) == True{} : Bool},
            hmem,
            eh =>
              +ev: {v2 == hd : FinLib.At(nv1)} = FinLib.fin_eq_sound(nv1, v2, hd, eh)
              %Equal.sym(FinLib.At(nv1), v2, hd, ev) :
                {Logic.imp_bool(
                   Diagram.predef_conflict(
                     FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v1),
                     FinLib.get(String, nv1, cn1, v1),
                     FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, _),
                     FinLib.get(String, nv1, cn1, _)),
                   FinLib.fin_eq(nv2,
                     FinLib.get(FinLib.At(nv2), nv1, fo, v1),
                     FinLib.get(FinLib.At(nv2), nv1, fo, _))) == True{} : Bool}
              Logic.and_left(bhead, ref_unique_row(nv1, nv2, cn1, pr1, fo, v1, p, tl), hrow),
            et =>
              ref_unique_row_at(nv1, nv2, cn1, pr1, fo, v1, p, tl, v2, et,
                Logic.and_right(bhead, ref_unique_row(nv1, nv2, cn1, pr1, fo, v1, p, tl), hrow)))

def ref_unique_over_at(+nv1: Nat, +nv2: Nat,
    +cn1: FinLib.Vec(String, nv1), +pr1: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, nv1),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1),
    +m1: Nat, +v1s: FinLib.Vec(FinLib.At(nv1), m1), +v1: FinLib.At(nv1), +v2: FinLib.At(nv1),
    hmem: {Span.vec_mem_fin(nv1, m1, v1, v1s) == True{} : Bool},
    +hover: {ref_unique_over(nv1, nv2, cn1, pr1, fo, m1, v1s) == True{} : Bool}) ->
    {Logic.imp_bool(
       Diagram.predef_conflict(
         FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v1),
         FinLib.get(String, nv1, cn1, v1),
         FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v2),
         FinLib.get(String, nv1, cn1, v2)),
       FinLib.fin_eq(nv2,
         FinLib.get(FinLib.At(nv2), nv1, fo, v1),
         FinLib.get(FinLib.At(nv2), nv1, fo, v2))) == True{} : Bool}:
  match m1:
    case 0n:
      Logic.false_eq_true_absurd(hmem,
        {Logic.imp_bool(
           Diagram.predef_conflict(
             FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v1),
             FinLib.get(String, nv1, cn1, v1),
             FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v2),
             FinLib.get(String, nv1, cn1, v2)),
           FinLib.fin_eq(nv2,
             FinLib.get(FinLib.At(nv2), nv1, fo, v1),
             FinLib.get(FinLib.At(nv2), nv1, fo, v2))) == True{} : Bool})
    case 1n+p:
      match v1s:
        case FinLib.Cell{hd, tl}:
          Span.or_split_use(FinLib.fin_eq(nv1, v1, hd), Span.vec_mem_fin(nv1, p, v1, tl),
            {Logic.imp_bool(
               Diagram.predef_conflict(
                 FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v1),
                 FinLib.get(String, nv1, cn1, v1),
                 FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v2),
                 FinLib.get(String, nv1, cn1, v2)),
               FinLib.fin_eq(nv2,
                 FinLib.get(FinLib.At(nv2), nv1, fo, v1),
                 FinLib.get(FinLib.At(nv2), nv1, fo, v2))) == True{} : Bool},
            hmem,
            eh =>
              +ev: {v1 == hd : FinLib.At(nv1)} = FinLib.fin_eq_sound(nv1, v1, hd, eh)
              %Equal.sym(FinLib.At(nv1), v1, hd, ev) :
                {Logic.imp_bool(
                   Diagram.predef_conflict(
                     FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, _),
                     FinLib.get(String, nv1, cn1, _),
                     FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v2),
                     FinLib.get(String, nv1, cn1, v2)),
                   FinLib.fin_eq(nv2,
                     FinLib.get(FinLib.At(nv2), nv1, fo, _),
                     FinLib.get(FinLib.At(nv2), nv1, fo, v2))) == True{} : Bool}
              ref_unique_row_at(nv1, nv2, cn1, pr1, fo, hd, nv1, FinLib.indices(nv1), v2,
                Span.vec_mem_indices(nv1, v2),
                Logic.and_left(
                  ref_unique_row(nv1, nv2, cn1, pr1, fo, hd, nv1, FinLib.indices(nv1)),
                  ref_unique_over(nv1, nv2, cn1, pr1, fo, p, tl), hover)),
            et =>
              ref_unique_over_at(nv1, nv2, cn1, pr1, fo, p, tl, v1, v2, et,
                Logic.and_right(
                  ref_unique_row(nv1, nv2, cn1, pr1, fo, hd, nv1, FinLib.indices(nv1)),
                  ref_unique_over(nv1, nv2, cn1, pr1, fo, p, tl), hover)))

def imp_false_to_false(+a: Bool, h: {Logic.imp_bool(a, False{}) == True{} : Bool}) ->
    {a == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: Logic.false_eq_true_absurd(h, {True{} == False{} : Bool})

def sec_at(+n1: Nat, +n2: Nat,
    +rep: FinLib.Vec(FinLib.At(n1), n2),
    +f: FinLib.Vec(FinLib.At(n2), n1),
    +hsec: {Graph.vec_fin_eq(n2, n2, Graph.vec_comp(n2, n1, n2, rep, f), FinLib.indices(n2)) == True{} : Bool},
    +u: FinLib.At(n2)) ->
    {FinLib.get(FinLib.At(n2), n1, f, FinLib.get(FinLib.At(n1), n2, rep, u)) == u : FinLib.At(n2)}:
  +heq: {Graph.vec_comp(n2, n1, n2, rep, f) == FinLib.indices(n2) : FinLib.Vec(FinLib.At(n2), n2)} =
    Graph.vec_fin_eq_sound(n2, n2, Graph.vec_comp(n2, n1, n2, rep, f), FinLib.indices(n2), hsec)
  Equal.trans(FinLib.At(n2),
    FinLib.get(FinLib.At(n2), n1, f, FinLib.get(FinLib.At(n1), n2, rep, u)),
    FinLib.get(FinLib.At(n2), n2, Graph.vec_comp(n2, n1, n2, rep, f), u),
    u,
    Equal.sym(FinLib.At(n2),
      FinLib.get(FinLib.At(n2), n2, Graph.vec_comp(n2, n1, n2, rep, f), u),
      FinLib.get(FinLib.At(n2), n1, f, FinLib.get(FinLib.At(n1), n2, rep, u)),
      Graph.vec_comp_get(n2, n1, n2, rep, f, u)),
    Equal.trans(FinLib.At(n2),
      FinLib.get(FinLib.At(n2), n2, Graph.vec_comp(n2, n1, n2, rep, f), u),
      FinLib.get(FinLib.At(n2), n2, FinLib.indices(n2), u),
      u,
      Equal.cong(FinLib.Vec(FinLib.At(n2), n2), FinLib.At(n2),
        xs => FinLib.get(FinLib.At(n2), n2, xs, u),
        Graph.vec_comp(n2, n1, n2, rep, f), FinLib.indices(n2), heq),
      Graph.get_indices(n2, u)))

def nodup_map_next(+n: Nat, +m: Nat, +xs: FinLib.Vec(FinLib.At(n), m),
    +h: {Predicates.vec_nodup_fin(n, m, xs) == True{} : Bool}) ->
    {Predicates.vec_nodup_fin(1n+n, m, FinLib.vec_map_next(n, m, xs)) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{hd, tl}:
          +h1: {Bool.not(Span.vec_mem_fin(n, p, hd, tl)) == True{} : Bool} =
            Logic.and_left(Bool.not(Span.vec_mem_fin(n, p, hd, tl)),
              Predicates.vec_nodup_fin(n, p, tl), h)
          +h2: {Predicates.vec_nodup_fin(n, p, tl) == True{} : Bool} =
            Logic.and_right(Bool.not(Span.vec_mem_fin(n, p, hd, tl)),
              Predicates.vec_nodup_fin(n, p, tl), h)
          Logic.and_join(
            Bool.not(Span.vec_mem_fin(1n+n, p, FinLib.NextIndex{hd}, FinLib.vec_map_next(n, p, tl))),
            Predicates.vec_nodup_fin(1n+n, p, FinLib.vec_map_next(n, p, tl)),
            Equal.trans(Bool,
              Bool.not(Span.vec_mem_fin(1n+n, p, FinLib.NextIndex{hd}, FinLib.vec_map_next(n, p, tl))),
              Bool.not(Span.vec_mem_fin(n, p, hd, tl)), True{},
              Equal.cong(Bool, Bool, Bool.not,
                Span.vec_mem_fin(1n+n, p, FinLib.NextIndex{hd}, FinLib.vec_map_next(n, p, tl)),
                Span.vec_mem_fin(n, p, hd, tl),
                Predicates.mem_map_next_eq(n, p, hd, tl)), h1),
            nodup_map_next(n, p, tl, h2))

def indices_nodup(+n: Nat) -> {Predicates.vec_nodup_fin(n, n, FinLib.indices(n)) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      Logic.and_join(
        Bool.not(Span.vec_mem_fin(1n+p, p, FinLib.ZeroIndex{}, FinLib.vec_map_next(p, p, FinLib.indices(p)))),
        Predicates.vec_nodup_fin(1n+p, p, FinLib.vec_map_next(p, p, FinLib.indices(p))),
        Equal.cong(Bool, Bool, Bool.not,
          Span.vec_mem_fin(1n+p, p, FinLib.ZeroIndex{}, FinLib.vec_map_next(p, p, FinLib.indices(p))),
          False{}, Predicates.zero_not_in_map_next(p, p, FinLib.indices(p))),
        nodup_map_next(p, p, FinLib.indices(p), indices_nodup(p)))

def descend_no_conflict_pair(+nv1: Nat, +nv2: Nat,
    +cn1: FinLib.Vec(String, nv1), +pr1: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, nv1),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1), +rep_v: FinLib.Vec(FinLib.At(nv1), nv2),
    +hsec: {Graph.vec_fin_eq(nv2, nv2, Graph.vec_comp(nv2, nv1, nv2, rep_v, fo), FinLib.indices(nv2)) == True{} : Bool},
    +hu: {ref_unique_predef_bool(nv1, nv2, cn1, pr1, fo) == True{} : Bool},
    +u0: FinLib.At(nv2), +uj: FinLib.At(nv2),
    hneq: {FinLib.fin_eq(nv2, u0, uj) == False{} : Bool}) ->
    {Diagram.predef_conflict(
       FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, FinLib.get(FinLib.At(nv1), nv2, rep_v, u0)),
       FinLib.get(String, nv1, cn1, FinLib.get(FinLib.At(nv1), nv2, rep_v, u0)),
       FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, FinLib.get(FinLib.At(nv1), nv2, rep_v, uj)),
       FinLib.get(String, nv1, cn1, FinLib.get(FinLib.At(nv1), nv2, rep_v, uj))) == False{} : Bool}:
  +v0: FinLib.At(nv1) = FinLib.get(FinLib.At(nv1), nv2, rep_v, u0)
  +vj: FinLib.At(nv1) = FinLib.get(FinLib.At(nv1), nv2, rep_v, uj)
  +himp: {Logic.imp_bool(
            Diagram.predef_conflict(
              FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v0),
              FinLib.get(String, nv1, cn1, v0),
              FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, vj),
              FinLib.get(String, nv1, cn1, vj)),
            FinLib.fin_eq(nv2,
              FinLib.get(FinLib.At(nv2), nv1, fo, v0),
              FinLib.get(FinLib.At(nv2), nv1, fo, vj))) == True{} : Bool} =
    ref_unique_over_at(nv1, nv2, cn1, pr1, fo, nv1, FinLib.indices(nv1), v0, vj,
      Span.vec_mem_indices(nv1, v0), hu)
  +eq0: {FinLib.get(FinLib.At(nv2), nv1, fo, v0) == u0 : FinLib.At(nv2)} =
    sec_at(nv1, nv2, rep_v, fo, hsec, u0)
  +eqj: {FinLib.get(FinLib.At(nv2), nv1, fo, vj) == uj : FinLib.At(nv2)} =
    sec_at(nv1, nv2, rep_v, fo, hsec, uj)
  +hfeq: {FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, fo, v0),
            FinLib.get(FinLib.At(nv2), nv1, fo, vj)) == False{} : Bool} =
    Equal.trans(Bool,
      FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, fo, v0), FinLib.get(FinLib.At(nv2), nv1, fo, vj)),
      FinLib.fin_eq(nv2, u0, uj), False{},
      Equal.trans(Bool,
        FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, fo, v0), FinLib.get(FinLib.At(nv2), nv1, fo, vj)),
        FinLib.fin_eq(nv2, u0, FinLib.get(FinLib.At(nv2), nv1, fo, vj)),
        FinLib.fin_eq(nv2, u0, uj),
        Equal.cong(FinLib.At(nv2), Bool, x => FinLib.fin_eq(nv2, x, FinLib.get(FinLib.At(nv2), nv1, fo, vj)),
          FinLib.get(FinLib.At(nv2), nv1, fo, v0), u0, eq0),
        Equal.cong(FinLib.At(nv2), Bool, y => FinLib.fin_eq(nv2, u0, y),
          FinLib.get(FinLib.At(nv2), nv1, fo, vj), uj, eqj)),
      hneq)
  +himp_f: {Logic.imp_bool(
              Diagram.predef_conflict(
                FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v0),
                FinLib.get(String, nv1, cn1, v0),
                FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, vj),
                FinLib.get(String, nv1, cn1, vj)),
              False{}) == True{} : Bool} =
    Equal.trans(Bool,
      Logic.imp_bool(
        Diagram.predef_conflict(
          FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v0),
          FinLib.get(String, nv1, cn1, v0),
          FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, vj),
          FinLib.get(String, nv1, cn1, vj)),
        False{}),
      Logic.imp_bool(
        Diagram.predef_conflict(
          FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v0),
          FinLib.get(String, nv1, cn1, v0),
          FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, vj),
          FinLib.get(String, nv1, cn1, vj)),
        FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, fo, v0), FinLib.get(FinLib.At(nv2), nv1, fo, vj))),
      True{},
      Equal.sym(Bool,
        Logic.imp_bool(
          Diagram.predef_conflict(
            FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v0),
            FinLib.get(String, nv1, cn1, v0),
            FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, vj),
            FinLib.get(String, nv1, cn1, vj)),
          FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, fo, v0), FinLib.get(FinLib.At(nv2), nv1, fo, vj))),
        Logic.imp_bool(
          Diagram.predef_conflict(
            FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v0),
            FinLib.get(String, nv1, cn1, v0),
            FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, vj),
            FinLib.get(String, nv1, cn1, vj)),
          False{}),
        Equal.cong(Bool, Bool,
          b => Logic.imp_bool(
                 Diagram.predef_conflict(
                   FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v0),
                   FinLib.get(String, nv1, cn1, v0),
                   FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, vj),
                   FinLib.get(String, nv1, cn1, vj)), b),
          FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, fo, v0), FinLib.get(FinLib.At(nv2), nv1, fo, vj)),
          False{}, hfeq)),
      himp)
  imp_false_to_false(
    Diagram.predef_conflict(
      FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, v0),
      FinLib.get(String, nv1, cn1, v0),
      FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, vj),
      FinLib.get(String, nv1, cn1, vj)),
    himp_f)

def descend_no_conflict_with(+nv1: Nat, +nv2: Nat,
    +cn1: FinLib.Vec(String, nv1), +pr1: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, nv1),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1), +rep_v: FinLib.Vec(FinLib.At(nv1), nv2),
    +hsec: {Graph.vec_fin_eq(nv2, nv2, Graph.vec_comp(nv2, nv1, nv2, rep_v, fo), FinLib.indices(nv2)) == True{} : Bool},
    +hu: {ref_unique_predef_bool(nv1, nv2, cn1, pr1, fo) == True{} : Bool},
    +u0: FinLib.At(nv2),
    +m: Nat, +us: FinLib.Vec(FinLib.At(nv2), m),
    +hnm: {Span.vec_mem_fin(nv2, m, u0, us) == False{} : Bool}) ->
    Diagram.NoConflictWith(m,
      FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv2,
        Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1), u0),
      FinLib.get(String, nv2, Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1), u0),
      Predicates.vec_pullback(String, m, nv2, us,
        Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1)),
      Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, m, nv2, us,
        Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1))):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match us:
        case FinLib.Cell{uj, tus}:
          +hneq: {FinLib.fin_eq(nv2, u0, uj) == False{} : Bool} =
            Predicates.bool_or_false_left(FinLib.fin_eq(nv2, u0, uj),
              Span.vec_mem_fin(nv2, p, u0, tus), hnm)
          +hrest: {Span.vec_mem_fin(nv2, p, u0, tus) == False{} : Bool} =
            Predicates.bool_or_false_right(FinLib.fin_eq(nv2, u0, uj),
              Span.vec_mem_fin(nv2, p, u0, tus), hnm)
          +ep0: {FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv2,
                   Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1), u0) ==
                 FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, FinLib.get(FinLib.At(nv1), nv2, rep_v, u0)) :
                 Maybe<&2, Diagram.PredefinedKind>} =
            Predicates.vec_pullback_get(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1, u0)
          +en0: {FinLib.get(String, nv2, Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1), u0) ==
                 FinLib.get(String, nv1, cn1, FinLib.get(FinLib.At(nv1), nv2, rep_v, u0)) : String} =
            Predicates.vec_pullback_get(String, nv2, nv1, rep_v, cn1, u0)
          +epj: {FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv2,
                   Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1), uj) ==
                 FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, FinLib.get(FinLib.At(nv1), nv2, rep_v, uj)) :
                 Maybe<&2, Diagram.PredefinedKind>} =
            Predicates.vec_pullback_get(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1, uj)
          +enj: {FinLib.get(String, nv2, Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1), uj) ==
                 FinLib.get(String, nv1, cn1, FinLib.get(FinLib.At(nv1), nv2, rep_v, uj)) : String} =
            Predicates.vec_pullback_get(String, nv2, nv1, rep_v, cn1, uj)
          +hhead: {Diagram.predef_conflict(
                     FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv2,
                       Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1), u0),
                     FinLib.get(String, nv2, Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1), u0),
                     FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv2,
                       Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1), uj),
                     FinLib.get(String, nv2, Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1), uj)) == False{} : Bool} =
            %Equal.sym(Maybe<&2, Diagram.PredefinedKind>,
               FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv2,
                 Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1), u0),
               FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, FinLib.get(FinLib.At(nv1), nv2, rep_v, u0)), ep0) :
              {Diagram.predef_conflict(_,
                 FinLib.get(String, nv2, Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1), u0),
                 FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv2,
                   Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1), uj),
                 FinLib.get(String, nv2, Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1), uj)) == False{} : Bool}
            %Equal.sym(String,
               FinLib.get(String, nv2, Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1), u0),
               FinLib.get(String, nv1, cn1, FinLib.get(FinLib.At(nv1), nv2, rep_v, u0)), en0) :
              {Diagram.predef_conflict(
                 FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, FinLib.get(FinLib.At(nv1), nv2, rep_v, u0)), _,
                 FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv2,
                   Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1), uj),
                 FinLib.get(String, nv2, Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1), uj)) == False{} : Bool}
            %Equal.sym(Maybe<&2, Diagram.PredefinedKind>,
               FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv2,
                 Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1), uj),
               FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, FinLib.get(FinLib.At(nv1), nv2, rep_v, uj)), epj) :
              {Diagram.predef_conflict(
                 FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, FinLib.get(FinLib.At(nv1), nv2, rep_v, u0)),
                 FinLib.get(String, nv1, cn1, FinLib.get(FinLib.At(nv1), nv2, rep_v, u0)), _,
                 FinLib.get(String, nv2, Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1), uj)) == False{} : Bool}
            %Equal.sym(String,
               FinLib.get(String, nv2, Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1), uj),
               FinLib.get(String, nv1, cn1, FinLib.get(FinLib.At(nv1), nv2, rep_v, uj)), enj) :
              {Diagram.predef_conflict(
                 FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, FinLib.get(FinLib.At(nv1), nv2, rep_v, u0)),
                 FinLib.get(String, nv1, cn1, FinLib.get(FinLib.At(nv1), nv2, rep_v, u0)),
                 FinLib.get(Maybe<&2, Diagram.PredefinedKind>, nv1, pr1, FinLib.get(FinLib.At(nv1), nv2, rep_v, uj)), _) == False{} : Bool}
            descend_no_conflict_pair(nv1, nv2, cn1, pr1, fo, rep_v, hsec, hu, u0, uj, hneq)
          (hhead,
           descend_no_conflict_with(nv1, nv2, cn1, pr1, fo, rep_v, hsec, hu, u0, p, tus, hrest))

def descend_unique_over(+nv1: Nat, +nv2: Nat,
    +cn1: FinLib.Vec(String, nv1), +pr1: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, nv1),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1), +rep_v: FinLib.Vec(FinLib.At(nv1), nv2),
    +hsec: {Graph.vec_fin_eq(nv2, nv2, Graph.vec_comp(nv2, nv1, nv2, rep_v, fo), FinLib.indices(nv2)) == True{} : Bool},
    +hu: {ref_unique_predef_bool(nv1, nv2, cn1, pr1, fo) == True{} : Bool},
    +m: Nat, +us: FinLib.Vec(FinLib.At(nv2), m),
    +hnd: {Predicates.vec_nodup_fin(nv2, m, us) == True{} : Bool}) ->
    Diagram.UniquePredefined(m,
      Predicates.vec_pullback(String, m, nv2, us,
        Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1)),
      Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, m, nv2, us,
        Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1))):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match us:
        case FinLib.Cell{u0, tus}:
          +hnm: {Span.vec_mem_fin(nv2, p, u0, tus) == False{} : Bool} =
            Logic.not_true_to_false(Span.vec_mem_fin(nv2, p, u0, tus),
              Logic.and_left(Bool.not(Span.vec_mem_fin(nv2, p, u0, tus)),
                Predicates.vec_nodup_fin(nv2, p, tus), hnd))
          +htl: {Predicates.vec_nodup_fin(nv2, p, tus) == True{} : Bool} =
            Logic.and_right(Bool.not(Span.vec_mem_fin(nv2, p, u0, tus)),
              Predicates.vec_nodup_fin(nv2, p, tus), hnd)
          (descend_no_conflict_with(nv1, nv2, cn1, pr1, fo, rep_v, hsec, hu, u0, p, tus, hnm),
           descend_unique_over(nv1, nv2, cn1, pr1, fo, rep_v, hsec, hu, p, tus, htl))

def descend_unique_predefined(+nv1: Nat, +nv2: Nat,
    +cn1: FinLib.Vec(String, nv1), +pr1: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, nv1),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1), +rep_v: FinLib.Vec(FinLib.At(nv1), nv2),
    +hsec: {Graph.vec_fin_eq(nv2, nv2, Graph.vec_comp(nv2, nv1, nv2, rep_v, fo), FinLib.indices(nv2)) == True{} : Bool},
    +hu: {ref_unique_predef_bool(nv1, nv2, cn1, pr1, fo) == True{} : Bool}) ->
    Diagram.UniquePredefined(nv2,
      Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1),
      Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1)):
  +cn2: FinLib.Vec(String, nv2) = Predicates.vec_pullback(String, nv2, nv1, rep_v, cn1)
  +pr2: FinLib.Vec(Maybe<&2, Diagram.PredefinedKind>, nv2) =
    Predicates.vec_pullback(Maybe<&2, Diagram.PredefinedKind>, nv2, nv1, rep_v, pr1)
  %Diagram.vec_pullback_indices(String, nv2, cn2) :
    Diagram.UniquePredefined(nv2, _, pr2)
  %Diagram.vec_pullback_indices(Maybe<&2, Diagram.PredefinedKind>, nv2, pr2) :
    Diagram.UniquePredefined(nv2, Predicates.vec_pullback(String, nv2, nv2, FinLib.indices(nv2), cn2), _)
  descend_unique_over(nv1, nv2, cn1, pr1, fo, rep_v, hsec, hu,
    nv2, FinLib.indices(nv2), indices_nodup(nv2))

# Formula membership lifts along translate_list.
def mem_translate_list(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +phi: Graph.Formula<S, nv1, ne1>,
    +decls: List<&2, Graph.Formula<S, nv1, ne1>>,
    +f: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +m: Graph.MemFormula(S, nv1, ne1, phi, decls)) ->
    Graph.MemFormula(S, nv2, ne2,
      Graph.translate(S, nv1, ne1, nv2, ne2, phi, f),
      Graph.translate_list(S, nv1, ne1, nv2, ne2, decls, f)):
  match decls:
    case Nil{}:
      Empty.absurd(
        Graph.MemFormula(S, nv2, ne2, Graph.translate(S, nv1, ne1, nv2, ne2, phi, f), Nil{}), m)
    case h <> t:
      match m:
        case Inl{eq}:
          Inl{Equal.cong(Graph.Formula<S, nv1, ne1>, Graph.Formula<S, nv2, ne2>,
            x => Graph.translate(S, nv1, ne1, nv2, ne2, x, f), phi, h, eq)}
        case Inr{mt}:
          Inr{mem_translate_list(S, nv1, ne1, nv2, ne2, phi, t, f, mt)}

def descend_edge_valid_mode(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +g1: Graph.Graph<nv1, ne1>, +g2: Graph.Graph<nv2, ne2>,
    +d1: List<&2, Graph.Formula<Diagram.ExtSym<E>, nv1, ne1>>,
    +ref_map: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +hf: {Graph.is_hom_bool(nv1, ne1, nv2, ne2, g1, g2, ref_map) == True{} : Bool},
    +mn: String, +md: Diagram.MapMode,
    +e: FinLib.At(ne1), +a: FinLib.At(ne2),
    ea: {Graph.apply_map(nv1, ne1, nv2, ne2, ref_map, e) == a : FinLib.At(ne2)},
    +he: Diagram.EdgeValid(E, nv1, ne1, g1, d1, mn, md, e)) ->
    Diagram.EdgeValid(E, nv2, ne2, g2,
      Graph.translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2, d1, ref_map), mn, md, a):
  match md:
    case Diagram.Bag{}: Unit{}
    case Diagram.Ordinary{}:
      +mt: Graph.MemFormula(Diagram.ExtSym<E>, nv2, ne2,
             Graph.translate(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2,
               Diagram.set_valued_formula(E, nv1, ne1, g1, e), ref_map),
             Graph.translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2, d1, ref_map)) =
        mem_translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2,
          Diagram.set_valued_formula(E, nv1, ne1, g1, e), d1, ref_map, he)
      +ef: {Diagram.set_valued_formula(E, nv2, ne2, g2, a) ==
            Graph.translate(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2,
              Diagram.set_valued_formula(E, nv1, ne1, g1, e), ref_map) :
            Graph.Formula<Diagram.ExtSym<E>, nv2, ne2>} =
        Equal.sym(Graph.Formula<Diagram.ExtSym<E>, nv2, ne2>,
          Graph.translate(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2,
            Diagram.set_valued_formula(E, nv1, ne1, g1, e), ref_map),
          Diagram.set_valued_formula(E, nv2, ne2, g2, a),
          Equal.trans(Graph.Formula<Diagram.ExtSym<E>, nv2, ne2>,
            Graph.translate(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2,
              Diagram.set_valued_formula(E, nv1, ne1, g1, e), ref_map),
            Diagram.set_valued_formula(E, nv2, ne2, g2, Graph.apply_map(nv1, ne1, nv2, ne2, ref_map, e)),
            Diagram.set_valued_formula(E, nv2, ne2, g2, a),
            Diagram.set_valued_formula_translate(E, nv1, ne1, nv2, ne2, g1, g2, ref_map, hf, e),
            Equal.cong(FinLib.At(ne2), Graph.Formula<Diagram.ExtSym<E>, nv2, ne2>,
              x => Diagram.set_valued_formula(E, nv2, ne2, g2, x),
              Graph.apply_map(nv1, ne1, nv2, ne2, ref_map, e), a, ea)))
      Graph.mem_rewrite(Diagram.ExtSym<E>, nv2, ne2,
        Diagram.set_valued_formula(E, nv2, ne2, g2, a),
        Graph.translate(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2,
          Diagram.set_valued_formula(E, nv1, ne1, g1, e), ref_map),
        Graph.translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2, d1, ref_map), ef, mt)
    case Diagram.Inclusion{}:
      match he:
        case (hn, hm):
          +mt: Graph.MemFormula(Diagram.ExtSym<E>, nv2, ne2,
                 Graph.translate(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2,
                   Diagram.inclusion_formula(E, nv1, ne1, g1, e), ref_map),
                 Graph.translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2, d1, ref_map)) =
            mem_translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2,
              Diagram.inclusion_formula(E, nv1, ne1, g1, e), d1, ref_map, hm)
          +ef: {Diagram.inclusion_formula(E, nv2, ne2, g2, a) ==
                Graph.translate(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2,
                  Diagram.inclusion_formula(E, nv1, ne1, g1, e), ref_map) :
                Graph.Formula<Diagram.ExtSym<E>, nv2, ne2>} =
            Equal.sym(Graph.Formula<Diagram.ExtSym<E>, nv2, ne2>,
              Graph.translate(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2,
                Diagram.inclusion_formula(E, nv1, ne1, g1, e), ref_map),
              Diagram.inclusion_formula(E, nv2, ne2, g2, a),
              Equal.trans(Graph.Formula<Diagram.ExtSym<E>, nv2, ne2>,
                Graph.translate(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2,
                  Diagram.inclusion_formula(E, nv1, ne1, g1, e), ref_map),
                Diagram.inclusion_formula(E, nv2, ne2, g2, Graph.apply_map(nv1, ne1, nv2, ne2, ref_map, e)),
                Diagram.inclusion_formula(E, nv2, ne2, g2, a),
                Diagram.inclusion_formula_translate(E, nv1, ne1, nv2, ne2, g1, g2, ref_map, hf, e),
                Equal.cong(FinLib.At(ne2), Graph.Formula<Diagram.ExtSym<E>, nv2, ne2>,
                  x => Diagram.inclusion_formula(E, nv2, ne2, g2, x),
                  Graph.apply_map(nv1, ne1, nv2, ne2, ref_map, e), a, ea)))
          (hn,
           Graph.mem_rewrite(Diagram.ExtSym<E>, nv2, ne2,
             Diagram.inclusion_formula(E, nv2, ne2, g2, a),
             Graph.translate(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2,
               Diagram.inclusion_formula(E, nv1, ne1, g1, e), ref_map),
             Graph.translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2, d1, ref_map), ef, mt))

def descend_edge_at(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +g1: Graph.Graph<nv1, ne1>, +g2: Graph.Graph<nv2, ne2>,
    +d1: List<&2, Graph.Formula<Diagram.ExtSym<E>, nv1, ne1>>,
    +mn1: FinLib.Vec(String, ne1), +md1: FinLib.Vec(Diagram.MapMode, ne1),
    +ref_map: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +rep_e: FinLib.Vec(FinLib.At(ne1), ne2),
    +hsec: {Graph.vec_fin_eq(ne2, ne2,
              Graph.vec_comp(ne2, ne1, ne2, rep_e, Graph.map_arr(nv1, ne1, nv2, ne2, ref_map)),
              FinLib.indices(ne2)) == True{} : Bool},
    +hf: {Graph.is_hom_bool(nv1, ne1, nv2, ne2, g1, g2, ref_map) == True{} : Bool},
    +hedges: Diagram.AllEdgesValid(E, nv1, ne1, g1, d1, ne1, FinLib.indices(ne1), mn1, md1),
    +a: FinLib.At(ne2)) ->
    Diagram.EdgeValid(E, nv2, ne2, g2,
      Graph.translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2, d1, ref_map),
      FinLib.get(String, ne2, Predicates.vec_pullback(String, ne2, ne1, rep_e, mn1), a),
      FinLib.get(Diagram.MapMode, ne2, Predicates.vec_pullback(Diagram.MapMode, ne2, ne1, rep_e, md1), a),
      a):
  +e: FinLib.At(ne1) = FinLib.get(FinLib.At(ne1), ne2, rep_e, a)
  +he_idx: Diagram.EdgeValid(E, nv1, ne1, g1, d1,
             FinLib.get(String, ne1, mn1, e), FinLib.get(Diagram.MapMode, ne1, md1, e),
             FinLib.get(FinLib.At(ne1), ne1, FinLib.indices(ne1), e)) =
    Diagram.all_edges_valid_at(E, nv1, ne1, g1, d1, ne1, FinLib.indices(ne1), mn1, md1, hedges, e)
  +he: Diagram.EdgeValid(E, nv1, ne1, g1, d1,
         FinLib.get(String, ne1, mn1, e), FinLib.get(Diagram.MapMode, ne1, md1, e), e) =
    %Graph.get_indices(ne1, e) :
      Diagram.EdgeValid(E, nv1, ne1, g1, d1,
        FinLib.get(String, ne1, mn1, e), FinLib.get(Diagram.MapMode, ne1, md1, e), _)
    he_idx
  +ea: {Graph.apply_map(nv1, ne1, nv2, ne2, ref_map, e) == a : FinLib.At(ne2)} =
    sec_at(ne1, ne2, rep_e, Graph.map_arr(nv1, ne1, nv2, ne2, ref_map), hsec, a)
  %Equal.sym(String,
     FinLib.get(String, ne2, Predicates.vec_pullback(String, ne2, ne1, rep_e, mn1), a),
     FinLib.get(String, ne1, mn1, e),
     Predicates.vec_pullback_get(String, ne2, ne1, rep_e, mn1, a)) :
    Diagram.EdgeValid(E, nv2, ne2, g2,
      Graph.translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2, d1, ref_map), _,
      FinLib.get(Diagram.MapMode, ne2, Predicates.vec_pullback(Diagram.MapMode, ne2, ne1, rep_e, md1), a), a)
  %Equal.sym(Diagram.MapMode,
     FinLib.get(Diagram.MapMode, ne2, Predicates.vec_pullback(Diagram.MapMode, ne2, ne1, rep_e, md1), a),
     FinLib.get(Diagram.MapMode, ne1, md1, e),
     Predicates.vec_pullback_get(Diagram.MapMode, ne2, ne1, rep_e, md1, a)) :
    Diagram.EdgeValid(E, nv2, ne2, g2,
      Graph.translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2, d1, ref_map),
      FinLib.get(String, ne1, mn1, e), _, a)
  descend_edge_valid_mode(E, nv1, ne1, nv2, ne2, g1, g2, d1, ref_map, hf,
    FinLib.get(String, ne1, mn1, e), FinLib.get(Diagram.MapMode, ne1, md1, e), e, a, ea, he)

def descend_edges_over(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +g1: Graph.Graph<nv1, ne1>, +g2: Graph.Graph<nv2, ne2>,
    +d1: List<&2, Graph.Formula<Diagram.ExtSym<E>, nv1, ne1>>,
    +mn1: FinLib.Vec(String, ne1), +md1: FinLib.Vec(Diagram.MapMode, ne1),
    +ref_map: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +rep_e: FinLib.Vec(FinLib.At(ne1), ne2),
    +hsec: {Graph.vec_fin_eq(ne2, ne2,
              Graph.vec_comp(ne2, ne1, ne2, rep_e, Graph.map_arr(nv1, ne1, nv2, ne2, ref_map)),
              FinLib.indices(ne2)) == True{} : Bool},
    +hf: {Graph.is_hom_bool(nv1, ne1, nv2, ne2, g1, g2, ref_map) == True{} : Bool},
    +hedges: Diagram.AllEdgesValid(E, nv1, ne1, g1, d1, ne1, FinLib.indices(ne1), mn1, md1),
    +m: Nat, +as: FinLib.Vec(FinLib.At(ne2), m)) ->
    Diagram.AllEdgesValid(E, nv2, ne2, g2,
      Graph.translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2, d1, ref_map),
      m, as,
      Predicates.vec_pullback(String, m, ne2, as, Predicates.vec_pullback(String, ne2, ne1, rep_e, mn1)),
      Predicates.vec_pullback(Diagram.MapMode, m, ne2, as, Predicates.vec_pullback(Diagram.MapMode, ne2, ne1, rep_e, md1))):
  match m:
    case 0n: Unit{}
    case 1n+p:
      match as:
        case FinLib.Cell{a, tas}:
          (descend_edge_at(E, nv1, ne1, nv2, ne2, g1, g2, d1, mn1, md1, ref_map, rep_e, hsec, hf, hedges, a),
           descend_edges_over(E, nv1, ne1, nv2, ne2, g1, g2, d1, mn1, md1, ref_map, rep_e, hsec, hf, hedges, p, tas))

def descend_all_edges_valid(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +g1: Graph.Graph<nv1, ne1>, +g2: Graph.Graph<nv2, ne2>,
    +d1: List<&2, Graph.Formula<Diagram.ExtSym<E>, nv1, ne1>>,
    +mn1: FinLib.Vec(String, ne1), +md1: FinLib.Vec(Diagram.MapMode, ne1),
    +ref_map: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +rep_e: FinLib.Vec(FinLib.At(ne1), ne2),
    +hsec: {Graph.vec_fin_eq(ne2, ne2,
              Graph.vec_comp(ne2, ne1, ne2, rep_e, Graph.map_arr(nv1, ne1, nv2, ne2, ref_map)),
              FinLib.indices(ne2)) == True{} : Bool},
    +hf: {Graph.is_hom_bool(nv1, ne1, nv2, ne2, g1, g2, ref_map) == True{} : Bool},
    +hedges: Diagram.AllEdgesValid(E, nv1, ne1, g1, d1, ne1, FinLib.indices(ne1), mn1, md1)) ->
    Diagram.AllEdgesValid(E, nv2, ne2, g2,
      Graph.translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2, d1, ref_map),
      ne2, FinLib.indices(ne2),
      Predicates.vec_pullback(String, ne2, ne1, rep_e, mn1),
      Predicates.vec_pullback(Diagram.MapMode, ne2, ne1, rep_e, md1)):
  +mn2: FinLib.Vec(String, ne2) = Predicates.vec_pullback(String, ne2, ne1, rep_e, mn1)
  +md2: FinLib.Vec(Diagram.MapMode, ne2) = Predicates.vec_pullback(Diagram.MapMode, ne2, ne1, rep_e, md1)
  %Diagram.vec_pullback_indices(String, ne2, mn2) :
    Diagram.AllEdgesValid(E, nv2, ne2, g2,
      Graph.translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2, d1, ref_map),
      ne2, FinLib.indices(ne2), _, md2)
  %Diagram.vec_pullback_indices(Diagram.MapMode, ne2, md2) :
    Diagram.AllEdgesValid(E, nv2, ne2, g2,
      Graph.translate_list(Diagram.ExtSym<E>, nv1, ne1, nv2, ne2, d1, ref_map),
      ne2, FinLib.indices(ne2), Predicates.vec_pullback(String, ne2, ne2, FinLib.indices(ne2), mn2), _)
  descend_edges_over(E, nv1, ne1, nv2, ne2, g1, g2, d1, mn1, md1, ref_map, rep_e, hsec, hf, hedges,
    ne2, FinLib.indices(ne2))

# Main referent-descent theorem: compatible incidence, fiber-constant metadata,
# referent-level predefined uniqueness, and complete source defaults yield a
# well-formed descended FormalCD without inserting synthetic defaults.
# [proof->req~formalcd-referent-descent~1]
def descend_well_formed(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +orig: Diagram.RawCD<E, nv1, ne1>,
    +ref_map: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +rep_v: FinLib.Vec(FinLib.At(nv1), nv2),
    +rep_e: FinLib.Vec(FinLib.At(ne1), ne2),
    +compat: ReferentCompatible<E, nv1, ne1, nv2, ne2, orig, ref_map, rep_v, rep_e>) ->
    Diagram.WellFormed<E, nv2, ne2, descend_raw(E, nv1, ne1, nv2, ne2, orig, ref_map, rep_v, rep_e)>:
  match orig ref_map compat:
    case Diagram.RawCD{Graph.DPGraph{g1, d1}, cn1, mn1, pr1, md1} Graph.GraphMap{fo, fm} ReferentCompatible{hvsec, hesec, hinc, _, hcn, hru, hdef}:
      Diagram.WellFormed{
        pullback_class_names_valid(nv2, nv1, rep_v, cn1, pr1,
          Diagram.class_names_valid_sound(nv1, cn1, pr1, hcn)),
        descend_unique_predefined(nv1, nv2, cn1, pr1, fo, rep_v, hvsec, hru),
        descend_all_edges_valid(E, nv1, ne1, nv2, ne2, g1,
          descend_carrier(nv1, ne1, nv2, ne2, g1, Graph.GraphMap{fo, fm}, rep_e),
          d1, mn1, md1, Graph.GraphMap{fo, fm}, rep_e, hesec, hinc,
          Diagram.all_edges_valid_sound(E, nv1, ne1, g1, d1, ne1, FinLib.indices(ne1), mn1, md1, hdef))
      }

# [impl->req~formalcd-referent-descent~1]
def descend_cd(-E: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +orig: Diagram.RawCD<E, nv1, ne1>,
    +ref_map: Graph.GraphMap<nv1, ne1, nv2, ne2>,
    +rep_v: FinLib.Vec(FinLib.At(nv1), nv2),
    +rep_e: FinLib.Vec(FinLib.At(ne1), ne2),
    +compat: ReferentCompatible<E, nv1, ne1, nv2, ne2, orig, ref_map, rep_v, rep_e>) ->
    Diagram.CD<E, nv2, ne2>:
  Diagram.CD{
    descend_raw(E, nv1, ne1, nv2, ne2, orig, ref_map, rep_v, rep_e),
    descend_well_formed(E, nv1, ne1, nv2, ne2, orig, ref_map, rep_v, rep_e, compat)
  }
