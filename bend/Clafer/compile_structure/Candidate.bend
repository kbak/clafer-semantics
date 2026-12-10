import Base
import ./Family.bend as CompileFamily
import ./Source.bend as Source
import ../validity/Occurrence.bend as Occurrence
import ../mcs_family/Occurrence.bend as FamOcc

# Single mutation site: when set to False{}, the direct-child map selected for
# the reference child `derived` under `root` uses `derived`'s target map
# (`root -> basic`) instead of `derived`'s own head map (`root -> derived`).
# Both maps are valid ordinary maps in `family()`, share owner `derived` and
# share source `root`, isolating the §6.2.2 invariant that every direct-child
# selection ends at the child's own head rather than its dereference target.
def preserve_child_head_target() -> Bool:
  True{}

def selected_child_map_at(keep: Bool) -> FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>:
  match keep:
    case True{}: CompileFamily.direct_child_head(Source.ast(),Source.c0(),Source.c0(),Source.derived_child())
    case False{}: Source.derived_target_map()

def selected_child_map() -> FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>:
  selected_child_map_at(preserve_child_head_target())
