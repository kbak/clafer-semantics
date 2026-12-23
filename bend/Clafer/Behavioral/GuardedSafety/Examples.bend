import Base
import ../../../Common/Int.bend as IntLib
import ./GuardedSafety.bend as GS

# Concrete witnesses matching Clafer/Behavioral/KInductionExamples.lean (#433).

def st_parent_alive() -> GS.AdsState:
  GS.AdsState{True{}, True{}, True{}, IntLib.of_nat(15n)}

def st_parent_dead() -> GS.AdsState:
  GS.AdsState{False{}, False{}, False{}, IntLib.of_nat(10n)}

def st_only_ego() -> GS.AdsState:
  GS.AdsState{False{}, True{}, False{}, IntLib.of_nat(12n)}

def st_decel_next() -> GS.AdsState:
  GS.AdsState{True{}, True{}, True{}, IntLib.of_nat(12n)}

def st_bad_accel() -> GS.AdsState:
  GS.AdsState{True{}, True{}, True{}, IntLib.of_nat(20n)}

def form_neg_next_p() -> GS.OSForm:
  GS.OSNot{GS.OSNext{GS.SLPAtom{}}}

def form_next_p_imp_q() -> GS.OSForm:
  GS.OSImp{GS.OSNext{GS.SLPAtom{}}, GS.OSNext{GS.SLQAtom{}}}

def form_next_undef_imp() -> GS.OSForm:
  GS.OSImp{GS.OSNext{GS.SLUndef{}}, GS.OSNext{GS.SLUndef{}}}

def form_nested_all_let_ite() -> GS.OSForm:
  GS.OSAllSingle{
    GS.OSLetSpeed{
      GS.OSLetLimit{IntLib.of_nat(10n),
        GS.OSIte{
          GS.OSLocal{GS.SLVarGtVar{1n, 0n}},
          GS.OSNext{GS.SLSpeedLtVar{1n}},
          GS.OSNext{GS.SLSpeedLeVar{0n}}}}}}

def form_undef_guard() -> GS.OSForm:
  GS.OSLetSpeed{GS.OSImp{GS.OSLocal{GS.SLUndef{}}, GS.OSNext{GS.SLPAtom{}}}}
