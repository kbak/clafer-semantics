"""Exact identity of the default structural compiler revision.

The immutable 0.5.8 release replaces the previously qualified prerelease. The
candidate selector remains an alias; this module selects the default importer and bounded comparison.
"""
from candidate_profile import (
    VERSION, PIN, ARCHIVE, SOURCE_TREE, EXPORTER, RESOLVER, GHC_VERSION,
    STACK_VERSION, STACK_LOCK, PACKAGES, IG_PIN, IG_ARCHIVE, METADATA_PROBE,
)

# [impl->req~clafer-compiler-capture~1]
# [impl->req~clafer-resolved-import~1]
NAME = "0.5.8"
GENERATION = "clafer-generation/2"
EXPORT_SCHEMA = "generic-aeson-0.5.8/1"
CAPTURE_ENV = "CLAFER_CAPTURE"
