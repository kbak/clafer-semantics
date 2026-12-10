import Base
import ./Support.bend as Support
import ./Source.bend as Source
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index

# Single mutation site: when set to False{}, inclusion map e3 (owned by derived,
# DeclId 7) points to vertex 0 (Sing, DeclId 0) instead of vertex 2 (RefType,
# DeclId 6). The mutated support remains a well-formed 5-vertex/7-map DP-graph
# shape, isolating AST super-edge resolution from raw graph incidence.
def preserve_inclusion_target() -> Bool:
  True{}

def inclusion_target_at(keep: Bool) -> Index.At(5n):
  match keep:
    case True{}: Source.v2()
    case False{}: Source.v0()

def support_at(keep: Bool) -> Support.Support:
  Support.Support{Source.support_classes(),Source.maps_with_incl_target(inclusion_target_at(keep)),Source.v1()}

def support() -> Support.Support:
  support_at(preserve_inclusion_target())

# [proof->req~clafer-core-support~1]
def shape_valid_at(+keep: Bool) ->
    Graph.ShapeValid(Support.Vertex(support_at(keep)),Support.Edge(support_at(keep)),Support.shape(support_at(keep))):
  Support.shape_valid(support_at(keep))
