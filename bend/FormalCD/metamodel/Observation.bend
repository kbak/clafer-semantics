import Base
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta
import ./Declarations.bend as Declarations
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# Exact source identities, independent of their displayed names.
# [impl->req~formalcd-metamodel-shape~1]
def node_index(x: Shape.Node) -> Nat:
  match x:
    case Shape.Classifier{}: 1n
    case Shape.Class{}: 2n
    case Shape.Map{}: 3n
    case Shape.Incl{}: 4n
    case Shape.Predef{}: 5n
    case Shape.Sing{}: 6n
    case Shape.Dom{}: 7n
    case Shape.StringClass{}: 8n
    case Shape.PredefStr{}: 9n
    case Shape.Formula{}: 10n
    case Shape.Signature{}: 11n

def edge_index(x: Shape.Edge) -> Nat:
  match x:
    case Shape.PredefStrIn{}: 1n
    case Shape.ClassIn{}: 2n
    case Shape.MapIn{}: 3n
    case Shape.PredefIn{}: 4n
    case Shape.SingIn{}: 5n
    case Shape.DomIn{}: 6n
    case Shape.InclIn{}: 7n
    case Shape.Name{}: 8n
    case Shape.PredefName{}: 9n
    case Shape.So{}: 10n
    case Shape.Ta{}: 11n
    case Shape.Args{}: 12n
    case Shape.Pred{}: 13n

def declaration_index(x: Declarations.Declaration) -> Nat:
  match x:
    case Declarations.PredefStrIn{}: 1n
    case Declarations.ClassIn{}: 2n
    case Declarations.MapIn{}: 3n
    case Declarations.PredefIn{}: 4n
    case Declarations.SingIn{}: 5n
    case Declarations.DomIn{}: 6n
    case Declarations.InclIn{}: 7n
    case Declarations.NameSet{}: 8n
    case Declarations.PredefNameSet{}: 9n
    case Declarations.SoSet{}: 10n
    case Declarations.TaSet{}: 11n
    case Declarations.PredSet{}: 12n
    case Declarations.NameTotal{}: 13n
    case Declarations.NameSingle{}: 14n
    case Declarations.PredefNameTotal{}: 15n
    case Declarations.PredefNameSingle{}: 16n
    case Declarations.SoTotal{}: 17n
    case Declarations.SoSingle{}: 18n
    case Declarations.TaTotal{}: 19n
    case Declarations.TaSingle{}: 20n
    case Declarations.ArgsTotal{}: 21n
    case Declarations.PredTotal{}: 22n
    case Declarations.PredSingle{}: 23n
    case Declarations.ClassifiersCover{}: 24n
    case Declarations.ClassifiersDisjoint{}: 25n
    case Declarations.PredefinedCover{}: 26n
    case Declarations.PredefinedDisjoint{}: 27n
    case Declarations.LiteralKey{}: 28n
    case Declarations.Nd{}: 29n
    case Declarations.Ad{}: 30n

def is_args(e: Shape.Edge) -> Bool:
  match e:
    case Shape.PredefStrIn{}: False{}
    case Shape.ClassIn{}: False{}
    case Shape.MapIn{}: False{}
    case Shape.PredefIn{}: False{}
    case Shape.SingIn{}: False{}
    case Shape.DomIn{}: False{}
    case Shape.InclIn{}: False{}
    case Shape.Name{}: False{}
    case Shape.PredefName{}: False{}
    case Shape.So{}: False{}
    case Shape.Ta{}: False{}
    case Shape.Args{}: True{}
    case Shape.Pred{}: False{}

def set_edge(p: Meta.Symbol(), b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>) -> Fn.Code<Unit,Bool>:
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

def observe(f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>) -> Fn.Code<Unit,Bool>:
  match f:
    case Formula.Formula{p,b}: set_edge(p,b)

def set_same(+p: Meta.Symbol(), +b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>, +c: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>,
             same: Graph.Same(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge,b,c)) -> Fn.Same(Unit,Bool,set_edge(p,b),set_edge(p,c)):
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

def path(+p: Meta.Symbol(), +q: Meta.Symbol(), +eq: {p == q : Meta.Symbol()}, +b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>) ->
    @+c: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(q),Extension.edges(Meta.Discipline,Meta.extra_edges)(q),Shape.Node,Shape.Edge> ->
      Graph.Same(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(q),Extension.edges(Meta.Discipline,Meta.extra_edges)(q),Shape.Node,Shape.Edge,Formula.cast(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,p,q,eq,b),c) ->
      Fn.Same(Unit,Bool,set_edge(p,b),set_edge(q,c)):
  %h@eq : @+c: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(_),Extension.edges(Meta.Discipline,Meta.extra_edges)(_),Shape.Node,Shape.Edge> ->
      Graph.Same(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(_),Extension.edges(Meta.Discipline,Meta.extra_edges)(_),Shape.Node,Shape.Edge,Formula.cast(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,p,_,h,b),c) ->
      Fn.Same(Unit,Bool,set_edge(p,b),set_edge(_,c))
  c => same => set_same(p,b,c,same)

# Formula equality transports the complete binding; no uniqueness of paths is used.
# [proof->req~formalcd-metamodel-shape~1]
def respects(+f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, +g: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,f,g)) -> Fn.Same(Unit,Bool,observe(f),observe(g)):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (eq,maps): path(p,q,eq,b,c,maps)
