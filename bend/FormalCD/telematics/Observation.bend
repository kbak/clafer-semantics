import Base
import ../vc/Shape.bend as VC
import ../vc/Graph.bend as Shape
import ../vc/Vocabulary.bend as Meta
import ./Declarations.bend as Declarations
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

def node_index(x: VC.Node) -> Nat:
  match x:
    case VC.Comp{}: 0n
    case VC.ECU{}: 1n
    case VC.Display{}: 2n
    case VC.Int{}: 3n

def edge_index(x: Shape.Edge) -> Nat:
  match x:
    case Shape.I1{}: 0n
    case Shape.I2{}: 1n
    case Shape.Server{}: 2n
    case Shape.Display{}: 3n
    case Shape.Version{}: 4n

def declaration_index(x: Declarations.Declaration) -> Nat:
  match x:
    case Declarations.Disjoint{}: 0n
    case Declarations.Cover{}: 1n
    case Declarations.Inverse{}: 2n
    case Declarations.I1{}: 3n
    case Declarations.I2{}: 4n
    case Declarations.DisplayMult{}: 5n
    case Declarations.VersionMult{}: 6n
    case Declarations.ServerMult{}: 7n
    case Declarations.VCDeclaration{}: 8n
    case Declarations.VersionSet{}: 9n
    case Declarations.ServerSet{}: 10n
    case Declarations.DisplaySet{}: 11n

def inclusion_tag(v: VC.Node) -> Nat:
  match v:
    case VC.Comp{}: 4n
    case VC.ECU{}: 3n
    case VC.Display{}: 4n
    case VC.Int{}: 4n

def multiplicity_tag(v: VC.Node) -> Nat:
  match v:
    case VC.Comp{}: 6n
    case VC.ECU{}: 5n
    case VC.Display{}: 7n
    case VC.Int{}: 7n

def set_tag(v: VC.Node) -> Nat:
  match v:
    case VC.Comp{}: 9n
    case VC.ECU{}: 11n
    case VC.Display{}: 10n
    case VC.Int{}: 11n

def code(p: Meta.Symbol(), b: Graph.Code<Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),VC.Node,Shape.Edge>) -> Fn.Code<Unit,Nat>:
  match p:
    case Inl{q}:
      match q:
        case Builtin.Inverse{}: Fn.Code{x => 2n}
        case Builtin.Commutation{}: Fn.Code{x => 12n}
        case Builtin.KeyFamily{n}: Fn.Code{x => 12n}
        case Builtin.Cover{n}: Fn.Code{x => 1n}
        case Builtin.Disjoint{n}: Fn.Code{x => 0n}
        case Builtin.SetValued{}:
          match b:
            case Graph.Code{Fn.Code{v},e}: Fn.Code{x => set_tag(v(Arity.Source{}))}
        case Builtin.Total{}: Fn.Code{x => 12n}
        case Builtin.SingleValued{}: Fn.Code{x => 12n}
        case Builtin.Inclusion{}:
          match b:
            case Graph.Code{Fn.Code{v},e}: Fn.Code{x => inclusion_tag(v(Arity.Source{}))}
        case Builtin.TargetMultiplicity{range}:
          match b:
            case Graph.Code{Fn.Code{v},e}: Fn.Code{x => multiplicity_tag(v(Arity.Source{}))}
        case Builtin.SourceMultiplicity{range}: Fn.Code{x => 12n}
    case Inr{q}: Fn.Code{x => 8n}

def observe(f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge>) -> Fn.Code<Unit,Nat>:
  match f:
    case Formula.Formula{p,b}: code(p,b)

def same_code(+p: Meta.Symbol(), +b: Graph.Code<Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),VC.Node,Shape.Edge>, +c: Graph.Code<Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),VC.Node,Shape.Edge>,
              same: Graph.Same(Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),VC.Node,Shape.Edge,b,c)) -> Fn.Same(Unit,Nat,code(p,b),code(p,c)):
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
            case Graph.Code{Fn.Code{bv},be} Graph.Code{Fn.Code{cv},ce}:
              match same:
                case (vertices,edges): x => Equal.cong(VC.Node,Nat,set_tag,bv(Arity.Source{}),cv(Arity.Source{}),vertices(Arity.Source{}))
        case Builtin.Total{}: x => {==}
        case Builtin.SingleValued{}: x => {==}
        case Builtin.Inclusion{}:
          match b c:
            case Graph.Code{Fn.Code{bv},be} Graph.Code{Fn.Code{cv},ce}:
              match same:
                case (vertices,edges): x => Equal.cong(VC.Node,Nat,inclusion_tag,bv(Arity.Source{}),cv(Arity.Source{}),vertices(Arity.Source{}))
        case Builtin.TargetMultiplicity{range}:
          match b c:
            case Graph.Code{Fn.Code{bv},be} Graph.Code{Fn.Code{cv},ce}:
              match same:
                case (vertices,edges): x => Equal.cong(VC.Node,Nat,multiplicity_tag,bv(Arity.Source{}),cv(Arity.Source{}),vertices(Arity.Source{}))
        case Builtin.SourceMultiplicity{range}: x => {==}
    case Inr{q}: x => {==}

def path(+p: Meta.Symbol(), +q: Meta.Symbol(), +eq: {p == q : Meta.Symbol()}, +b: Graph.Code<Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),VC.Node,Shape.Edge>) ->
    @+c: Graph.Code<Extension.vertices(Meta.Extra,Meta.vertices)(q),Extension.edges(Meta.Extra,Meta.edges)(q),VC.Node,Shape.Edge> ->
      Graph.Same(Extension.vertices(Meta.Extra,Meta.vertices)(q),Extension.edges(Meta.Extra,Meta.edges)(q),VC.Node,Shape.Edge,Formula.cast(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,p,q,eq,b),c) ->
      Fn.Same(Unit,Nat,code(p,b),code(q,c)):
  %h@eq : @+c: Graph.Code<Extension.vertices(Meta.Extra,Meta.vertices)(_),Extension.edges(Meta.Extra,Meta.edges)(_),VC.Node,Shape.Edge> ->
      Graph.Same(Extension.vertices(Meta.Extra,Meta.vertices)(_),Extension.edges(Meta.Extra,Meta.edges)(_),VC.Node,Shape.Edge,Formula.cast(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,p,_,h,b),c) ->
      Fn.Same(Unit,Nat,code(p,b),code(_,c))
  c => same => same_code(p,b,c,same)

# Formula equality transports the complete binding; no uniqueness of paths is used.
# [proof->req~formalcd-figure21-example~1]
def respects(+f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge>, +g: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge>, same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,f,g)) -> Fn.Same(Unit,Nat,observe(f),observe(g)):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (eq,maps): path(p,q,eq,b,c,maps)

# [proof->req~formalcd-figure21-example~1]
def declaration_exact(+d: Declarations.Declaration) -> Fn.Same(Unit,Nat,observe(Declarations.declaration(d)),Fn.Code{x => declaration_index(d)}):
  match d:
    case Declarations.Disjoint{}: x => {==}
    case Declarations.Cover{}: x => {==}
    case Declarations.Inverse{}: x => {==}
    case Declarations.I1{}: x => {==}
    case Declarations.I2{}: x => {==}
    case Declarations.DisplayMult{}: x => {==}
    case Declarations.VersionMult{}: x => {==}
    case Declarations.ServerMult{}: x => {==}
    case Declarations.VCDeclaration{}: x => {==}
    case Declarations.VersionSet{}: x => {==}
    case Declarations.ServerSet{}: x => {==}
    case Declarations.DisplaySet{}: x => {==}

def recover_11(n: Nat) -> Declarations.Declaration:
  Declarations.DisplaySet{}

def recover_10(n: Nat) -> Declarations.Declaration:
  match n:
    case 0n: Declarations.ServerSet{}
    case 1n+p: recover_11(p)

def recover_9(n: Nat) -> Declarations.Declaration:
  match n:
    case 0n: Declarations.VersionSet{}
    case 1n+p: recover_10(p)

def recover_8(n: Nat) -> Declarations.Declaration:
  match n:
    case 0n: Declarations.VCDeclaration{}
    case 1n+p: recover_9(p)

def recover_7(n: Nat) -> Declarations.Declaration:
  match n:
    case 0n: Declarations.ServerMult{}
    case 1n+p: recover_8(p)

def recover_6(n: Nat) -> Declarations.Declaration:
  match n:
    case 0n: Declarations.VersionMult{}
    case 1n+p: recover_7(p)

def recover_5(n: Nat) -> Declarations.Declaration:
  match n:
    case 0n: Declarations.DisplayMult{}
    case 1n+p: recover_6(p)

def recover_4(n: Nat) -> Declarations.Declaration:
  match n:
    case 0n: Declarations.I2{}
    case 1n+p: recover_5(p)

def recover_3(n: Nat) -> Declarations.Declaration:
  match n:
    case 0n: Declarations.I1{}
    case 1n+p: recover_4(p)

def recover_2(n: Nat) -> Declarations.Declaration:
  match n:
    case 0n: Declarations.Inverse{}
    case 1n+p: recover_3(p)

def recover_1(n: Nat) -> Declarations.Declaration:
  match n:
    case 0n: Declarations.Cover{}
    case 1n+p: recover_2(p)

def recover_0(n: Nat) -> Declarations.Declaration:
  match n:
    case 0n: Declarations.Disjoint{}
    case 1n+p: recover_1(p)

def recovered(+d: Declarations.Declaration) -> {recover_0(declaration_index(d)) == d : Declarations.Declaration}:
  match d:
    case Declarations.Disjoint{}: {==}
    case Declarations.Cover{}: {==}
    case Declarations.Inverse{}: {==}
    case Declarations.I1{}: {==}
    case Declarations.I2{}: {==}
    case Declarations.DisplayMult{}: {==}
    case Declarations.VersionMult{}: {==}
    case Declarations.ServerMult{}: {==}
    case Declarations.VCDeclaration{}: {==}
    case Declarations.VersionSet{}: {==}
    case Declarations.ServerSet{}: {==}
    case Declarations.DisplaySet{}: {==}

def index_injective(+a: Declarations.Declaration, +b: Declarations.Declaration, same: {declaration_index(a) == declaration_index(b) : Nat}) -> {a == b : Declarations.Declaration}:
  Equal.trans(Declarations.Declaration,a,recover_0(declaration_index(a)),b,
    Equal.sym(Declarations.Declaration,recover_0(declaration_index(a)),a,recovered(a)),
    Equal.trans(Declarations.Declaration,recover_0(declaration_index(a)),recover_0(declaration_index(b)),b,
      Equal.cong(Nat,Declarations.Declaration,recover_0,declaration_index(a),declaration_index(b),same),recovered(b)))

# A full-formula equality cannot identify two distinct effective declarations.
# [proof->req~formalcd-figure21-example~1]
def declaration_injective(+a: Declarations.Declaration, +b: Declarations.Declaration, same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,Declarations.declaration(a),Declarations.declaration(b))) -> {a == b : Declarations.Declaration}:
  index_injective(a,b,Fn.trans(Unit,Nat,Fn.Code{x => declaration_index(a)},observe(Declarations.declaration(a)),Fn.Code{x => declaration_index(b)},
    Fn.sym(Unit,Nat,observe(Declarations.declaration(a)),Fn.Code{x => declaration_index(a)},declaration_exact(a)),
    Fn.trans(Unit,Nat,observe(Declarations.declaration(a)),observe(Declarations.declaration(b)),Fn.Code{x => declaration_index(b)},
      respects(Declarations.declaration(a),Declarations.declaration(b),same),declaration_exact(b)))(Unit{}))
