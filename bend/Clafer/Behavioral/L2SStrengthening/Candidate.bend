import Base
import ./L2SStrengthening.bend as LS

# Single-site mutation target for `l2s` strengthening lemma admission (#440 / #218 item 4):
# every strengthening lemma admitted into `l2sSystemStrengthened` for `SimpleStepObs`
# k-induction MUST be both a fair-run invariant AND respect the observational quotient `obs`.
# Flipping `require_obs_respecting_lemma` to `False{}` admits `HiddenInvLemma{}`, breaking
# `FairObsCongruence` (`Laws.candidate_admits_only_congruent_lemmas`) and flipping obs[4]
# from 0 to 1.

# [impl->req~behavioral-k-induction~1]
def require_obs_respecting_lemma() -> Bool:
  True{}

def obs_gate(+req: Bool, +lem: LS.LemmaKind) -> Bool:
  match req:
    case True{}: LS.lemma_respects_hid_obs(lem)
    case False{}: True{}

# [impl->req~behavioral-k-induction~1]
def admit_lemma(+lem: LS.LemmaKind) -> Bool:
  Bool.and(LS.lemma_is_invariant(lem), obs_gate(require_obs_respecting_lemma(), lem))

def check_hidden_inv_admitted() -> Bool:
  admit_lemma(LS.HiddenInvLemma{})

def check_non_inv_admitted() -> Bool:
  admit_lemma(LS.NonInvLemma{})
