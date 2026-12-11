import Base
import ./LAWS.bend as Laws
import ./Diagram.bend as Diagram
import ./Disciplines.bend as Disciplines
import ./IntegerVC.bend as IntegerVC
import ./Telematics.bend as Telematics

def Laws.well_formed_sound(E, nv, ne, raw, h):
  Diagram.well_formed_sound(E, nv, ne, raw, h)

def Laws.well_formed_complete(E, nv, ne, raw, wf):
  Diagram.well_formed_complete(E, nv, ne, raw, wf)

def Laws.restrict_extend(E, om_nv, om_ne, I, J, phi):
  Diagram.restrict_extend(E, om_nv, om_ne, I, J, phi)

def Laws.cd_hom_comp_assoc(E, nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4, c1, c2, c3, c4, f, j, m):
  Diagram.cd_hom_comp_assoc(E, nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4, c1, c2, c3, c4, f, j, m)

def Laws.cd_reduct_id(E, nv, ne, om_nv, om_ne, I, c, om, m):
  Diagram.cd_reduct_id(E, nv, ne, om_nv, om_ne, I, c, om, m)

def Laws.cd_reduct_comp(E, nv1, ne1, nv2, ne2, nv3, ne3, om_nv, om_ne, I, c1, c2, c3, om, f, j, m):
  Diagram.cd_reduct_comp(E, nv1, ne1, nv2, ne2, nv3, ne3, om_nv, om_ne, I, c1, c2, c3, om, f, j, m)

def Laws.to_of_formula(S, nv, ne, g, phi):
  Disciplines.to_of_formula(S, nv, ne, g, phi)

def Laws.zero_arrow_not_total(nu, formula_ext, args_sp, f, hf, hzero):
  Disciplines.zero_arrow_not_total(nu, formula_ext, args_sp, f, hf, hzero)

def Laws.descend_well_formed(E, nv1, ne1, nv2, ne2, orig, ref_map, rep_v, rep_e, compat):
  Disciplines.descend_well_formed(E, nv1, ne1, nv2, ne2, orig, ref_map, rep_v, rep_e, compat)

def Laws.decode_encode(n, z):
  IntegerVC.decode_encode(n, z)

def Laws.extract_encoded(n, z):
  IntegerVC.extract_encoded(n, z)

def Laws.extract_empty(n):
  IntegerVC.extract_empty(n)

def Laws.extract_multiple(n, xs, x, y, hx, hy, hne):
  IntegerVC.extract_multiple(n, xs, x, y, hx, hy, hne)

def Laws.extract_wrong_domain(n, x, hnd):
  IntegerVC.extract_wrong_domain(n, x, hnd)

def Laws.guarded_vc_vacuous_unserved(nu, op, disp_ext, ver_sp, int_r):
  IntegerVC.guarded_vc_vacuous_unserved(nu, op, disp_ext, ver_sp, int_r)

def Laws.telematics_well_formed():
  Telematics.telematics_well_formed()

def Laws.telematics_twelve_declarations():
  Telematics.telematics_twelve_declarations()

def Laws.telematics_vc_q7_direction():
  {==}

def Laws.observations():
  {==}
