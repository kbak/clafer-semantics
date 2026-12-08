import DPGraph.BendMorphism
import DPGraph.Examples
import Lean

private def vertexTag : DPGraph.Examples.Vertex → Nat
  | .source => 0
  | .target => 1
  | .isolated => 2

private def arrowTag : Bool → Nat
  | false => 0
  | true => 1

private def finiteObservations : List Nat :=
  let f := DPGraph.Examples.collapseHom.toPrefunctor
  let g := f.comp DPGraph.Examples.swapHom.toPrefunctor
  [vertexTag (f.obj .source), vertexTag (f.obj .target), vertexTag (f.obj .isolated),
   arrowTag (f.map DPGraph.Examples.firstArrow),
   arrowTag (f.map DPGraph.Examples.secondArrow),
   arrowTag (g.map DPGraph.Examples.firstArrow),
   arrowTag (g.map DPGraph.Examples.secondArrow)]

-- [itest->req~dpgraph-examples~1]
def main : IO Unit :=
  IO.println (Lean.Json.mkObj [
    ("infinite", Lean.toJson DPGraph.BendMorphism.Fixture.observations),
    ("finite", Lean.toJson finiteObservations)]).compress
