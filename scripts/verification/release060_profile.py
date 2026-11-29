"""Tagged 0.6.0 compiler and claferIG for explicit structural capture and replay."""

# Both tagged source trees are identical to the qualified candidate trees.
from candidate060_profile import (
    VERSION, SOURCE_TREE, EXPORTER, GENERATION, EXPORT_SCHEMA, RESOLVER,
    GHC_VERSION, STACK_VERSION, STACK_LOCK, PACKAGES, METADATA_PROBE,
)

# [impl->req~clafer-compiler-capture~1]
NAME = "0.6.0"
PIN = "6ca00eae77186514f344f2317b45441d37b5b069"
ARCHIVE = "6f584d42570b2c2c6eba829e22056b1e97ecca1110344f41233d31b05dfd588a"
IG_PIN = "c2e677bcab3c7ef2d4bcb0eb55de3c934e564112"
IG_ARCHIVE = "dcff84b39f0c7d129d2aad8ee13d1d092a1c9f38741ed4bcfbe16caaf6eb4294"
CAPTURE_ENV = "CLAFER_060_RELEASE_CAPTURE"
