import Base
import ./Binding.bend as CompileBinding
import ./Source.bend as Source
import ../compile_structure/Family.bend as CompileFamily
import ../validity/Occurrence.bend as Occurrence
import ../mcs_family/Occurrence.bend as FamOcc
import ../constraint_support/Support.bend as Support
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index

# Single mutation site: when set to False{}, the isolated support vertex v4
# (DeclId 2 = basic, occurrence c2) in q0()'s support is mapped to root (c0)
# instead of basic (c2), while keeping v0..v3 and all 7 arrows e0..e6 intact.
# Because v4 is isolated, full graph-map validity (arrow incidence) and the
# literal argument bag remain valid in the mutant, isolating full-support
# vertex resolution on isolated vertices (`binding_vertices`).
def preserve_isolated_vertex() -> Bool:
  True{}

def is_v4(+v: Index.At(5n)) -> Bool:
  Nat.is_eq(Index.value(5n,v),4n)

def vertex_choice(+keep: Bool, +is_four: Bool, +v: Index.At(5n)) -> Occurrence.At(Source.ast()):
  match keep:
    case True{}: CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),v)
    case False{}:
      match is_four:
        case True{}: Source.c0()
        case False{}: CompileBinding.vertex(Source.ast(),Source.attachments(),Source.q0(),v)

def candidate_vertex_at(+keep: Bool, +v: Index.At(5n)) -> Occurrence.At(Source.ast()):
  vertex_choice(keep,is_v4(v),v)

def candidate_vertex(+v: Index.At(5n)) -> Occurrence.At(Source.ast()):
  candidate_vertex_at(preserve_isolated_vertex(),v)

def candidate_binding_at(+keep: Bool) ->
    Graph.Code<Support.Vertex(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0())),
      Support.Edge(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0())),
      Occurrence.At(Source.ast()),
      FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>>:
  Graph.Code{
    Fn.Code{v => candidate_vertex_at(keep,v)},
    Fn.Code{e => CompileBinding.bound_arrow(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.q0(),e)}
  }

def candidate_binding() ->
    Graph.Code<Support.Vertex(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0())),
      Support.Edge(CompileBinding.support_at(Source.ast(),Source.attachments(),Source.q0())),
      Occurrence.At(Source.ast()),
      FamOcc.MapId<Occurrence.At(Source.ast()),CompileFamily.family_code(Source.ast(),Source.c0())>>:
  candidate_binding_at(preserve_isolated_vertex())
