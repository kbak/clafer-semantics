import Base
import ../../../Common/Int.bend as IntLib
import ./GuardedSafety.bend as GS

# Concrete witnesses matching Clafer/Behavioral/KInductionExamples.lean Section 11 (#433).
# Fields: AdsState{mrm_active, braking, parent_alive, p_flag, q_flag, speed}.

def st_15() -> GS.AdsState:
  GS.AdsState{True{}, True{}, True{}, True{}, True{}, Some{IntLib.of_nat(15n)}}

def st_14() -> GS.AdsState:
  GS.AdsState{True{}, True{}, True{}, True{}, True{}, Some{IntLib.of_nat(14n)}}

def st_20() -> GS.AdsState:
  GS.AdsState{True{}, True{}, True{}, True{}, True{}, Some{IntLib.of_nat(20n)}}

def st_9() -> GS.AdsState:
  GS.AdsState{True{}, True{}, True{}, True{}, True{}, Some{IntLib.of_nat(9n)}}

def st_12() -> GS.AdsState:
  GS.AdsState{True{}, True{}, True{}, True{}, True{}, Some{IntLib.of_nat(12n)}}

def st_absent_quiet() -> GS.AdsState:
  GS.AdsState{False{}, False{}, True{}, False{}, False{}, None{}}

def st_parent_dead() -> GS.AdsState:
  GS.AdsState{True{}, True{}, False{}, True{}, True{}, Some{IntLib.of_nat(10n)}}

def st_parent_alive_p_only() -> GS.AdsState:
  GS.AdsState{True{}, False{}, True{}, True{}, False{}, Some{IntLib.of_nat(12n)}}

def form_neg_next_p() -> GS.OSForm:
  GS.OSNot{GS.OSNext{GS.SLPAtom{}}}

def form_next_p_imp_q() -> GS.OSForm:
  GS.OSImp{GS.OSNext{GS.SLPAtom{}}, GS.OSNext{GS.SLQAtom{}}}

def form_next_undef_imp() -> GS.OSForm:
  GS.OSImp{GS.OSNext{GS.SLUndef{}}, GS.OSNext{GS.SLUndef{}}}

# Real 2-element universal quantifier `{15, 8}` + nested `let` (`s = speed`, `lim = 10`) + `ite`
# matching `adsNestedAllLetIte` in `Clafer/Behavioral/KInductionExamples.lean`.
def form_nested_all_let_ite() -> GS.OSForm:
  GS.OSQuant{
    GS.QAll{},
    [Some{IntLib.of_nat(15n)}, Some{IntLib.of_nat(8n)}],
    GS.OSLetSpeed{
      GS.OSLetLimit{IntLib.of_nat(10n),
        GS.OSIte{
          GS.OSLocal{GS.SLVarLtVar{0n, 2n}},
          GS.OSNext{GS.SLSpeedLtVar{1n}},
          GS.OSNext{GS.SLNot{GS.SLVarLtSpeed{0n}}}}}}}
