"""Explicit build choices; the default import protocol remains compiler_profile."""
import compiler_profile
import candidate_profile
import legacy_profile
import release060_profile
import candidate060_profile
import release061_profile

STRUCTURAL_060 = (release060_profile, candidate060_profile)
STRUCTURAL_06X = (release061_profile, *STRUCTURAL_060)
IMPORT_PROFILES = (compiler_profile, *STRUCTURAL_06X)
PROFILES = {p.NAME: p for p in (*IMPORT_PROFILES, candidate_profile, legacy_profile)}


def select(name):
    try:
        return PROFILES[name]
    except KeyError:
        raise ValueError(f"Unknown compiler build profile: {name}") from None
