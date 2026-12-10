import Base
import ./Bank.bend as LocalBank
import ./Source.bend as Source
import ../mcs_family/Occurrence.bend as Occurrence
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# Single mutation site: when set to False{}, leg 1 of SetFeature's key(2)
# formula binds to ParentMap instead of DereferenceMap. Because ParentMap and
# DereferenceMap are parallel maps (SetFeature -> Root), the mutated formula
# remains 100% Graph.Valid / Formula.Valid, isolating role-identity fidelity.
def preserve_deref_role() -> Bool:
  True{}

def leg1_at(keep: Bool) -> Occurrence.MapId<Source.Owner,Source.family()>:
  match keep:
    case True{}: Source.set_deref_map()
    case False{}: Source.set_parent_map()

def leg1_map() -> Occurrence.MapId<Source.Owner,Source.family()>:
  leg1_at(preserve_deref_role())

def key_vertex(v: Arity.Fan<Index.At(2n)>) -> Source.Owner:
  match v:
    case Arity.Center{}: Source.SetFeature{}
    case Arity.Member{Index.ZeroIndex{}}: Source.Root{}
    case Arity.Member{Index.NextIndex{Index.ZeroIndex{}}}: Source.Root{}
    case Arity.Member{Index.NextIndex{Index.NextIndex{empty}}}: Index.absurd(Source.Owner,empty)

def key_edge_at(keep: Bool, i: Index.At(2n)) -> Occurrence.MapId<Source.Owner,Source.family()>:
  match i:
    case Index.ZeroIndex{}: Source.set_parent_map()
    case Index.NextIndex{Index.ZeroIndex{}}: leg1_at(keep)
    case Index.NextIndex{Index.NextIndex{empty}}: Index.absurd(Occurrence.MapId<Source.Owner,Source.family()>,empty)

def key_binding_at(keep: Bool) -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>>:
  Graph.Code{Fn.Code{key_vertex},Fn.Code{key_edge_at(keep)}}

def key_formula_at(keep: Bool) -> Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>>:
  Formula.Formula{Builtin.KeyFamily{2n},key_binding_at(keep)}

def key_formula() -> Formula.Code<Builtin.Symbol,Arity.vertices,Arity.edges,Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>>:
  key_formula_at(preserve_deref_role())

def key_vertex_at(+v: Arity.Fan<Index.At(2n)>) -> Fn.RealizationAt(Arity.Fan<Index.At(2n)>,Source.Owner,Fn.Code{key_vertex},v):
  match v:
    case Arity.Center{}: (Source.SetFeature{},{==})
    case Arity.Member{Index.ZeroIndex{}}: (Source.Root{},{==})
    case Arity.Member{Index.NextIndex{Index.ZeroIndex{}}}: (Source.Root{},{==})
    case Arity.Member{Index.NextIndex{Index.NextIndex{empty}}}:
      Index.absurd(Fn.RealizationAt(Arity.Fan<Index.At(2n)>,Source.Owner,Fn.Code{key_vertex},v),empty)

def key_edge_valid(+keep: Bool, +i: Index.At(2n)) ->
    Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
      Arity.fan_out(2n),LocalBank.graph(Source.Owner,Source.family()),key_binding_at(keep),i):
  match keep:
    case True{}:
      match i:
        case Index.ZeroIndex{}: (Source.set_parent_map(),({==},({==},{==})))
        case Index.NextIndex{Index.ZeroIndex{}}: (Source.set_deref_map(),({==},({==},{==})))
        case Index.NextIndex{Index.NextIndex{empty}}:
          Index.absurd(Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
            Arity.fan_out(2n),LocalBank.graph(Source.Owner,Source.family()),key_binding_at(True{}),i),empty)
    case False{}:
      match i:
        case Index.ZeroIndex{}: (Source.set_parent_map(),({==},({==},{==})))
        case Index.NextIndex{Index.ZeroIndex{}}: (Source.set_parent_map(),({==},({==},{==})))
        case Index.NextIndex{Index.NextIndex{empty}}:
          Index.absurd(Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,
            Arity.fan_out(2n),LocalBank.graph(Source.Owner,Source.family()),key_binding_at(False{}),i),empty)

# [proof->req~clafer-compile-formulas~1]
def key_valid(+keep: Bool) ->
    Formula.Valid(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,
      Source.Owner,Occurrence.MapId<Source.Owner,Source.family()>,LocalBank.graph(Source.Owner,Source.family()),key_formula_at(keep)):
  (key_vertex_at,key_edge_valid(keep))
