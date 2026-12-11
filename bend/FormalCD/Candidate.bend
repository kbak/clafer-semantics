import Base
import ../Common/Int.bend as IntLib
import ./Telematics.bend as Telematics

# Pure executable candidate module (zero proofs) for the V2-03 FormalCD gate.
# Single-site mutation toggle: when False{}, VC switches from the accepted Q7
# direction (server.version <= display.version) to the rejected reversed-prose
# direction (display.version <= server.version, SoSyM PDF p.18).
# [impl->req~formalcd-vc-semantics~1]
def vc_q7_direction() -> Bool:
  True{}

def dispatch_vc(mode: Bool, +served: Bool,
    +ecu_ver: IntLib.Integer, +disp_ver: IntLib.Integer) -> Bool:
  match mode:
    case True{}: Telematics.telematics_vc_q7(served, ecu_ver, disp_ver)
    case False{}: Telematics.telematics_vc_reversed(served, ecu_ver, disp_ver)

# [impl->req~formalcd-vc-semantics~1]
def check_telematics_vc(+served: Bool,
    +ecu_ver: IntLib.Integer, +disp_ver: IntLib.Integer) -> Bool:
  dispatch_vc(vc_q7_direction(), served, ecu_ver, disp_ver)

# Whole Figure 21b model check: all 11 built-in declarations plus selected VC direction.
# [impl->req~formalcd-vc-witnesses~1]
def check_telematics_model(+served: Bool,
    +ecu_ver: IntLib.Integer, +disp_ver: IntLib.Integer) -> Bool:
  Bool.and(
    Telematics.telematics_eleven_builtins_hold(served, ecu_ver, disp_ver),
    check_telematics_vc(served, ecu_ver, disp_ver))
