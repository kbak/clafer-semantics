import Base
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

def is_parent(edge: Shape.Edge) -> Bool:
  match edge:
    case Shape.ClassIn{}: False{}
    case Shape.MapIn{}: False{}
    case Shape.InclIn{}: False{}
    case Shape.PredefStrIn{}: False{}
    case Shape.Label{}: False{}
    case Shape.So{}: False{}
    case Shape.Ta{}: False{}
    case Shape.Args{}: False{}
    case Shape.Pred{}: False{}
    case Shape.HeadClass{}: False{}
    case Shape.SourceClass{}: False{}
    case Shape.TargetClass{}: False{}
    case Shape.HeadMap{}: False{}
    case Shape.ParentMap{}: True{}
    case Shape.DrefMap{}: False{}
    case Shape.TargetMap{}: False{}
    case Shape.SuperS{}: False{}
    case Shape.SuperH{}: False{}
    case Shape.SuperT{}: False{}
    case Shape.Formulas{}: False{}

def is_args(edge: Shape.Edge) -> Bool:
  match edge:
    case Shape.ClassIn{}: False{}
    case Shape.MapIn{}: False{}
    case Shape.InclIn{}: False{}
    case Shape.PredefStrIn{}: False{}
    case Shape.Label{}: False{}
    case Shape.So{}: False{}
    case Shape.Ta{}: False{}
    case Shape.Args{}: True{}
    case Shape.Pred{}: False{}
    case Shape.HeadClass{}: False{}
    case Shape.SourceClass{}: False{}
    case Shape.TargetClass{}: False{}
    case Shape.HeadMap{}: False{}
    case Shape.ParentMap{}: False{}
    case Shape.DrefMap{}: False{}
    case Shape.TargetMap{}: False{}
    case Shape.SuperS{}: False{}
    case Shape.SuperH{}: False{}
    case Shape.SuperT{}: False{}
    case Shape.Formulas{}: False{}

def lower(range: Builtin.Range) -> Nat:
  match range:
    case Builtin.Range{low,up}: low

def set_args(p: Meta.Symbol(), b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>) -> Fn.Code<Unit,Bool>:
  match p:
    case Inl{q}:
      match q:
        case Builtin.Inverse{}: Fn.Code{x => False{}}
        case Builtin.Commutation{}: Fn.Code{x => False{}}
        case Builtin.KeyFamily{n}: Fn.Code{x => False{}}
        case Builtin.Cover{n}: Fn.Code{x => False{}}
        case Builtin.Disjoint{n}: Fn.Code{x => False{}}
        case Builtin.SetValued{}:
          match b:
            case Graph.Code{v,Fn.Code{e}}: Fn.Code{x => is_args(e(Unit{}))}
        case Builtin.Total{}: Fn.Code{x => False{}}
        case Builtin.SingleValued{}: Fn.Code{x => False{}}
        case Builtin.Inclusion{}: Fn.Code{x => False{}}
        case Builtin.TargetMultiplicity{range}: Fn.Code{x => False{}}
        case Builtin.SourceMultiplicity{range}: Fn.Code{x => False{}}
    case Inr{q}: Fn.Code{x => False{}}

def set_args_observe(f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>) -> Fn.Code<Unit,Bool>:
  match f:
    case Formula.Formula{p,b}: set_args(p,b)

def set_args_same(+p: Meta.Symbol(), +b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>, +c: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>,
             same: Graph.Same(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge,b,c)) -> Fn.Same(Unit,Bool,set_args(p,b),set_args(p,c)):
  match p:
    case Inl{q}:
      match q:
        case Builtin.Inverse{}: x => {==}
        case Builtin.Commutation{}: x => {==}
        case Builtin.KeyFamily{n}: x => {==}
        case Builtin.Cover{n}: x => {==}
        case Builtin.Disjoint{n}: x => {==}
        case Builtin.SetValued{}:
          match b c:
            case Graph.Code{bv,Fn.Code{be}} Graph.Code{cv,Fn.Code{ce}}:
              match same:
                case (vertices,edges): x => Equal.cong(Shape.Edge,Bool,is_args,be(Unit{}),ce(Unit{}),edges(Unit{}))
        case Builtin.Total{}: x => {==}
        case Builtin.SingleValued{}: x => {==}
        case Builtin.Inclusion{}: x => {==}
        case Builtin.TargetMultiplicity{range}: x => {==}
        case Builtin.SourceMultiplicity{range}: x => {==}
    case Inr{q}: x => {==}

def set_args_path(+p: Meta.Symbol(), +q: Meta.Symbol(), +eq: {p == q : Meta.Symbol()}, +b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>) ->
    @+c: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(q),Extension.edges(Meta.Discipline,Meta.extra_edges)(q),Shape.Node,Shape.Edge> ->
      Graph.Same(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(q),Extension.edges(Meta.Discipline,Meta.extra_edges)(q),Shape.Node,Shape.Edge,Formula.cast(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,p,q,eq,b),c) ->
      Fn.Same(Unit,Bool,set_args(p,b),set_args(q,c)):
  %h@eq : @+c: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(_),Extension.edges(Meta.Discipline,Meta.extra_edges)(_),Shape.Node,Shape.Edge> ->
      Graph.Same(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(_),Extension.edges(Meta.Discipline,Meta.extra_edges)(_),Shape.Node,Shape.Edge,Formula.cast(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,p,_,h,b),c) ->
      Fn.Same(Unit,Bool,set_args(p,b),set_args(_,c))
  c => same => set_args_same(p,b,c,same)

# Formula equality transports the complete binding; no uniqueness of paths is used.
# [proof->req~clafer-mcs-metamodel~1]
def set_args_respects(+f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, +g: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,f,g)) -> Fn.Same(Unit,Bool,set_args_observe(f),set_args_observe(g)):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (eq,maps): set_args_path(p,q,eq,b,c,maps)

def source_parent(p: Meta.Symbol(), b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>) -> Fn.Code<Unit,Bool>:
  match p:
    case Inl{q}:
      match q:
        case Builtin.Inverse{}: Fn.Code{x => False{}}
        case Builtin.Commutation{}: Fn.Code{x => False{}}
        case Builtin.KeyFamily{n}: Fn.Code{x => False{}}
        case Builtin.Cover{n}: Fn.Code{x => False{}}
        case Builtin.Disjoint{n}: Fn.Code{x => False{}}
        case Builtin.SourceMultiplicity{range}:
          match b:
            case Graph.Code{v,Fn.Code{e}}: Fn.Code{x => Bool.and(Nat.is_eq(lower(range),1n),is_parent(e(Unit{})))}
        case Builtin.Total{}: Fn.Code{x => False{}}
        case Builtin.SingleValued{}: Fn.Code{x => False{}}
        case Builtin.Inclusion{}: Fn.Code{x => False{}}
        case Builtin.TargetMultiplicity{range}: Fn.Code{x => False{}}
        case Builtin.SetValued{}: Fn.Code{x => False{}}
    case Inr{q}: Fn.Code{x => False{}}

def source_parent_observe(f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>) -> Fn.Code<Unit,Bool>:
  match f:
    case Formula.Formula{p,b}: source_parent(p,b)

def source_parent_same(+p: Meta.Symbol(), +b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>, +c: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>,
             same: Graph.Same(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge,b,c)) -> Fn.Same(Unit,Bool,source_parent(p,b),source_parent(p,c)):
  match p:
    case Inl{q}:
      match q:
        case Builtin.Inverse{}: x => {==}
        case Builtin.Commutation{}: x => {==}
        case Builtin.KeyFamily{n}: x => {==}
        case Builtin.Cover{n}: x => {==}
        case Builtin.Disjoint{n}: x => {==}
        case Builtin.SourceMultiplicity{range}:
          match b c:
            case Graph.Code{bv,Fn.Code{be}} Graph.Code{cv,Fn.Code{ce}}:
              match same:
                case (vertices,edges): x => Equal.cong(Shape.Edge,Bool,e => Bool.and(Nat.is_eq(lower(range),1n),is_parent(e)),be(Unit{}),ce(Unit{}),edges(Unit{}))
        case Builtin.Total{}: x => {==}
        case Builtin.SingleValued{}: x => {==}
        case Builtin.Inclusion{}: x => {==}
        case Builtin.TargetMultiplicity{range}: x => {==}
        case Builtin.SetValued{}: x => {==}
    case Inr{q}: x => {==}

def source_parent_path(+p: Meta.Symbol(), +q: Meta.Symbol(), +eq: {p == q : Meta.Symbol()}, +b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>) ->
    @+c: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(q),Extension.edges(Meta.Discipline,Meta.extra_edges)(q),Shape.Node,Shape.Edge> ->
      Graph.Same(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(q),Extension.edges(Meta.Discipline,Meta.extra_edges)(q),Shape.Node,Shape.Edge,Formula.cast(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,p,q,eq,b),c) ->
      Fn.Same(Unit,Bool,source_parent(p,b),source_parent(q,c)):
  %h@eq : @+c: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(_),Extension.edges(Meta.Discipline,Meta.extra_edges)(_),Shape.Node,Shape.Edge> ->
      Graph.Same(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(_),Extension.edges(Meta.Discipline,Meta.extra_edges)(_),Shape.Node,Shape.Edge,Formula.cast(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,p,_,h,b),c) ->
      Fn.Same(Unit,Bool,source_parent(p,b),source_parent(_,c))
  c => same => source_parent_same(p,b,c,same)

# Formula equality transports the complete binding; no uniqueness of paths is used.
# [proof->req~clafer-mcs-metamodel~1]
def source_parent_respects(+f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, +g: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,f,g)) -> Fn.Same(Unit,Bool,source_parent_observe(f),source_parent_observe(g)):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (eq,maps): source_parent_path(p,q,eq,b,c,maps)

