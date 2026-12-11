import Base
import ../Common/Logic.bend as Logic
import ../Common/Int.bend as IntLib
import ../Common/Fin.bend as FinLib
import ../Common/List.bend as ListLib
import ../DPGraph/Graph.bend as Graph
import ../DPGraph/Span.bend as Span
import ../DPGraph/Predicates.bend as Predicates
import ./Diagram.bend as Diagram
import ./Disciplines.bend as Disciplines
import ./IntegerVC.bend as IntegerVC
import ./Telematics.bend as Telematics
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison

# V2-03 FormalCD semantic laws (19 laws matching bend/check.py::FORMALCD_SPEC.laws).

# [proof->req~formalcd-structure~1]
# [proof->req~formalcd-naming~1]
# [proof->req~formalcd-declarations~1]
law well_formed_sound:
  for -E: Data
  for +nv: Nat
  for +ne: Nat
  for +raw: Diagram.RawCD<E, nv, ne>
  for +h: {Diagram.well_formed_bool(E, nv, ne, raw) == True{} : Bool}
  Diagram.WellFormed<E, nv, ne, raw>

# [proof->req~formalcd-structure~1]
# [proof->req~formalcd-naming~1]
# [proof->req~formalcd-declarations~1]
law well_formed_complete:
  for -E: Data
  for +nv: Nat
  for +ne: Nat
  for +raw: Diagram.RawCD<E, nv, ne>
  for +wf: Diagram.WellFormed<E, nv, ne, raw>
  {Diagram.well_formed_bool(E, nv, ne, raw) == True{} : Bool}

# [proof->req~formalcd-signature-extension~1]
law restrict_extend:
  for -E: Data
  for -om_nv: Nat
  for -om_ne: Nat
  for I: Graph.Interpretation<Predicates.PredSym, om_nv, om_ne>
  for J: Graph.Interpretation<E, om_nv, om_ne>
  for +phi: Graph.Formula<Predicates.PredSym, om_nv, om_ne>
  {Graph.interp_eval(Predicates.PredSym, om_nv, om_ne,
     Diagram.restrict_interp(E, om_nv, om_ne,
       Diagram.extend_interp(E, om_nv, om_ne, I, J)), phi) ==
   Graph.interp_eval(Predicates.PredSym, om_nv, om_ne, I, phi) : Bool}

# [proof->req~formalcd-morphisms~1]
law cd_hom_comp_assoc:
  for -E: Data
  for +nv1: Nat
  for +ne1: Nat
  for +nv2: Nat
  for +ne2: Nat
  for +nv3: Nat
  for +ne3: Nat
  for +nv4: Nat
  for +ne4: Nat
  for +c1: Diagram.CD<E, nv1, ne1>
  for +c2: Diagram.CD<E, nv2, ne2>
  for +c3: Diagram.CD<E, nv3, ne3>
  for +c4: Diagram.CD<E, nv4, ne4>
  for +f: Diagram.CDHom<E, nv1, ne1, nv2, ne2, c1, c2>
  for +j: Diagram.CDHom<E, nv2, ne2, nv3, ne3, c2, c3>
  for +m: Diagram.CDHom<E, nv3, ne3, nv4, ne4, c3, c4>
  {Diagram.comp_cd_hom(E, nv1, ne1, nv3, ne3, nv4, ne4, c1, c3, c4,
     Diagram.comp_cd_hom(E, nv1, ne1, nv2, ne2, nv3, ne3, c1, c2, c3, f, j), m) ==
   Diagram.comp_cd_hom(E, nv1, ne1, nv2, ne2, nv4, ne4, c1, c2, c4,
     f, Diagram.comp_cd_hom(E, nv2, ne2, nv3, ne3, nv4, ne4, c2, c3, c4, j, m)) :
   Diagram.CDHom<E, nv1, ne1, nv4, ne4, c1, c4>}

# [proof->req~formalcd-morphisms~1]
# [proof->req~formalcd-signature-extension~1]
law cd_reduct_id:
  for -E: Data
  for +nv: Nat
  for +ne: Nat
  for +om_nv: Nat
  for +om_ne: Nat
  for -I: Graph.Interpretation<Diagram.ExtSym<E>, om_nv, om_ne>
  for +c: Diagram.CD<E, nv, ne>
  for +om: Graph.Graph<om_nv, om_ne>
  for +m: Graph.Model<Diagram.ExtSym<E>, nv, ne, om_nv, om_ne, I, Diagram.cd_dp(E, nv, ne, c), om>
  {Diagram.cd_reduct(E, nv, ne, nv, ne, om_nv, om_ne, I, c, c, om, Diagram.id_cd_hom(E, nv, ne, c), m) == m :
   Graph.Model<Diagram.ExtSym<E>, nv, ne, om_nv, om_ne, I, Diagram.cd_dp(E, nv, ne, c), om>}

# [proof->req~formalcd-morphisms~1]
# [proof->req~formalcd-signature-extension~1]
law cd_reduct_comp:
  for -E: Data
  for +nv1: Nat
  for +ne1: Nat
  for +nv2: Nat
  for +ne2: Nat
  for +nv3: Nat
  for +ne3: Nat
  for +om_nv: Nat
  for +om_ne: Nat
  for -I: Graph.Interpretation<Diagram.ExtSym<E>, om_nv, om_ne>
  for +c1: Diagram.CD<E, nv1, ne1>
  for +c2: Diagram.CD<E, nv2, ne2>
  for +c3: Diagram.CD<E, nv3, ne3>
  for +om: Graph.Graph<om_nv, om_ne>
  for +f: Diagram.CDHom<E, nv1, ne1, nv2, ne2, c1, c2>
  for +j: Diagram.CDHom<E, nv2, ne2, nv3, ne3, c2, c3>
  for +m: Graph.Model<Diagram.ExtSym<E>, nv3, ne3, om_nv, om_ne, I, Diagram.cd_dp(E, nv3, ne3, c3), om>
  {Diagram.cd_reduct(E, nv1, ne1, nv3, ne3, om_nv, om_ne, I, c1, c3, om,
     Diagram.comp_cd_hom(E, nv1, ne1, nv2, ne2, nv3, ne3, c1, c2, c3, f, j), m) ==
   Diagram.cd_reduct(E, nv1, ne1, nv2, ne2, om_nv, om_ne, I, c1, c2, om,
     f, Diagram.cd_reduct(E, nv2, ne2, nv3, ne3, om_nv, om_ne, I, c2, c3, om, j, m)) :
   Graph.Model<Diagram.ExtSym<E>, nv1, ne1, om_nv, om_ne, I, Diagram.cd_dp(E, nv1, ne1, c1), om>}

# [proof->req~formalcd-formula-identity~1]
law to_of_formula:
  for -S: Data
  for +nv: Nat
  for +ne: Nat
  for +g: Graph.Graph<nv, ne>
  for +phi: Graph.Formula<S, nv, ne>
  {Disciplines.to_formula(S, nv, ne, Disciplines.of_formula(S, nv, ne, g, phi)) == phi :
   Graph.Formula<S, nv, ne>}

# [proof->req~formalcd-metamodel-disciplines~1]
law zero_arrow_not_total:
  for +nu: Nat
  for +formula_ext: FinLib.Vec(Bool, nu)
  for +args_sp: Span.Span(nu, nu)
  for +f: FinLib.At(nu)
  for +hf: {FinLib.get(Bool, nu, formula_ext, f) == True{} : Bool}
  for +hzero: {Span.out_count(nu, nu, args_sp, f) == 0n : Nat}
  {Predicates.total_bool(nu, formula_ext, args_sp) == False{} : Bool}

# [proof->req~formalcd-referent-descent~1]
law descend_well_formed:
  for -E: Data
  for +nv1: Nat
  for +ne1: Nat
  for +nv2: Nat
  for +ne2: Nat
  for +orig: Diagram.RawCD<E, nv1, ne1>
  for +ref_map: Graph.GraphMap<nv1, ne1, nv2, ne2>
  for +rep_v: FinLib.Vec(FinLib.At(nv1), nv2)
  for +rep_e: FinLib.Vec(FinLib.At(ne1), ne2)
  for +compat: Disciplines.ReferentCompatible<E, nv1, ne1, nv2, ne2, orig, ref_map, rep_v, rep_e>
  Diagram.WellFormed<E, nv2, ne2, Disciplines.descend_raw(E, nv1, ne1, nv2, ne2, orig, ref_map, rep_v, rep_e)>

# [proof->req~formalcd-integer-realization~1]
law decode_encode:
  for -n: Nat
  for +z: IntLib.Integer
  {IntegerVC.decode(n, IntegerVC.encode(n, z)) == Some{z} : Maybe<&2, IntLib.Integer>}

# [proof->req~formalcd-integer-realization~1]
law extract_encoded:
  for +n: Nat
  for +z: IntLib.Integer
  {IntegerVC.extract(n, [IntegerVC.encode(n, z)]) == Some{z} : Maybe<&2, IntLib.Integer>}

# [proof->req~formalcd-integer-realization~1]
law extract_empty:
  for +n: Nat
  {IntegerVC.extract(n, Nil{}) == None{} : Maybe<&2, IntLib.Integer>}

# [proof->req~formalcd-integer-realization~1]
law extract_multiple:
  for +n: Nat
  for +xs: List<&2, IntegerVC.AmbientObj<n>>
  for +x: IntegerVC.AmbientObj<n>
  for +y: IntegerVC.AmbientObj<n>
  for +hx: {IntegerVC.mem_ambient(n, x, xs) == True{} : Bool}
  for +hy: {IntegerVC.mem_ambient(n, y, xs) == True{} : Bool}
  for +hne: {IntegerVC.ambient_eq(n, x, y) == False{} : Bool}
  {IntegerVC.extract(n, xs) == None{} : Maybe<&2, IntLib.Integer>}

# [proof->req~formalcd-integer-realization~1]
law extract_wrong_domain:
  for +n: Nat
  for +x: IntegerVC.AmbientObj<n>
  for +hnd: {IntegerVC.is_int_domain(n, x) == False{} : Bool}
  {IntegerVC.extract(n, [x]) == None{} : Maybe<&2, IntLib.Integer>}

# [proof->req~formalcd-vc-semantics~1]
law guarded_vc_vacuous_unserved:
  for +nu: Nat
  for +op: IntegerVC.CmpOp
  for +disp_ext: FinLib.Vec(Bool, nu)
  for +ver_sp: Span.Span(nu, nu)
  for +int_r: IntegerVC.FinIntReal<nu>
  {IntegerVC.guarded_vc_bool(nu, op, disp_ext, Nil{}, ver_sp, int_r) == True{} : Bool}

# [proof->req~formalcd-figure21-example~1]
law telematics_well_formed:
  Diagram.WellFormed<Telematics.VCSym, 4n, 5n, Telematics.telematics_raw()>

# [proof->req~formalcd-figure21-example~1]
law telematics_twelve_declarations:
  Logic.And(
    {List.length(&2, Graph.Formula<Diagram.ExtSym<Telematics.VCSym>, 4n, 5n>,
       Graph.dp_decls(Diagram.ExtSym<Telematics.VCSym>, 4n, 5n,
         Diagram.raw_dp(Telematics.VCSym, 4n, 5n, Telematics.telematics_raw()))) == 12n : Nat},
    {ListLib.nodup_nat(Telematics.telematics_decl_codes()) == True{} : Bool})

# [proof->req~formalcd-vc-semantics~1]
# [proof->req~formalcd-vc-witnesses~1]
# [utest->req~clafer-finite-checker~1]
# [utest->req~clafer-checker-witnesses~1]
law telematics_vc_q7_direction:
  {Candidate.check_telematics_model(True{}, IntLib.of_nat(2n), IntLib.of_nat(3n)) == True{} : Bool}

# [itest->req~clafer-finite-checker~1]
# [itest->req~clafer-checker-witnesses~1]
law observations:
  {Comparison.main() ==
   [1n, 0n, 0n, 0n, 0n, 0n, 0n, 1n, 1n, 1n, 0n, 1n, 1n, 1n, 1n, 1n, 0n, 1n, 1n, 1n] :
   List<&2, Nat>}
