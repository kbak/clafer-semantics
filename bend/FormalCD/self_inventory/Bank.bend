import Base
import ./Arity.bend as Arity
import ./Classifier.bend as Classifier
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/Extension.bend as Extension
import ../realization/Bank.bend as Bank
import ../realization/Arguments.bend as Arguments
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn

# Full formula identity uses every vertex and arrow action. The separating
# observation below is a proof for this particular inventory, not a new identity.
def All(-p: Meta.Symbol(), b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>, -d: Declarations.Declaration) -> Type:
  match b:
    case Graph.Code{vertices,Fn.Code{edges}}:
      @+i: Extension.edges(Meta.Discipline,Meta.extra_edges)(p) -> {Classifier.classify(Classifier.symbol_group(p),edges(i)) == d : Declarations.Declaration}

def cast_all(-p: Meta.Symbol(), -q: Meta.Symbol(), +path: {p == q : Meta.Symbol()},
    +b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>, -d: Declarations.Declaration,
    all: All(p,b,d)) -> All(q,Formula.cast(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,p,q,path,b),d):
  %h@path : All(_,Formula.cast(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,p,_,h,b),d)
  all

def graph_all(+p: Meta.Symbol(), +b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>, +c: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>, -d: Declarations.Declaration,
    same: Graph.Same(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge,b,c), all: All(p,b,d)) -> All(p,c,d):
  match b c:
    case Graph.Code{bv,Fn.Code{be}} Graph.Code{cv,Fn.Code{ce}}:
      match same:
        case (vs,es):
          i => Equal.trans(Declarations.Declaration,Classifier.classify(Classifier.symbol_group(p),ce(i)),Classifier.classify(Classifier.symbol_group(p),be(i)),d,
            Equal.cong(Shape.Edge,Declarations.Declaration,e => Classifier.classify(Classifier.symbol_group(p),e),ce(i),be(i),Equal.sym(Shape.Edge,be(i),ce(i),es(i))),all(i))

def FormulaAll(c: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, -d: Declarations.Declaration) -> Type:
  match c:
    case Formula.Formula{p,b}: All(p,b,d)

def formula_all(+f: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, +g: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, -d: Declarations.Declaration,
    same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,f,g), all: FormulaAll(f,d)) -> FormulaAll(g,d):
  match f g:
    case Formula.Formula{p,b} Formula.Formula{q,c}:
      match same:
        case (path,maps):
          +path: {p == q : Meta.Symbol()} = path
          graph_all(q,Formula.cast(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,p,q,path,b),c,d,maps,cast_all(p,q,path,b,d,all))

# [proof->req~formalcd-metamodel-self-instance~1]
def actual(+d: Declarations.Declaration) -> FormulaAll(Declarations.declaration(d),d):
  match d:
    case Declarations.PredefStrIn{}: i => Classifier.classifies(Declarations.PredefStrIn{},i)
    case Declarations.ClassIn{}: i => Classifier.classifies(Declarations.ClassIn{},i)
    case Declarations.MapIn{}: i => Classifier.classifies(Declarations.MapIn{},i)
    case Declarations.PredefIn{}: i => Classifier.classifies(Declarations.PredefIn{},i)
    case Declarations.SingIn{}: i => Classifier.classifies(Declarations.SingIn{},i)
    case Declarations.DomIn{}: i => Classifier.classifies(Declarations.DomIn{},i)
    case Declarations.InclIn{}: i => Classifier.classifies(Declarations.InclIn{},i)
    case Declarations.NameSet{}: i => Classifier.classifies(Declarations.NameSet{},i)
    case Declarations.PredefNameSet{}: i => Classifier.classifies(Declarations.PredefNameSet{},i)
    case Declarations.SoSet{}: i => Classifier.classifies(Declarations.SoSet{},i)
    case Declarations.TaSet{}: i => Classifier.classifies(Declarations.TaSet{},i)
    case Declarations.PredSet{}: i => Classifier.classifies(Declarations.PredSet{},i)
    case Declarations.NameTotal{}: i => Classifier.classifies(Declarations.NameTotal{},i)
    case Declarations.NameSingle{}: i => Classifier.classifies(Declarations.NameSingle{},i)
    case Declarations.PredefNameTotal{}: i => Classifier.classifies(Declarations.PredefNameTotal{},i)
    case Declarations.PredefNameSingle{}: i => Classifier.classifies(Declarations.PredefNameSingle{},i)
    case Declarations.SoTotal{}: i => Classifier.classifies(Declarations.SoTotal{},i)
    case Declarations.SoSingle{}: i => Classifier.classifies(Declarations.SoSingle{},i)
    case Declarations.TaTotal{}: i => Classifier.classifies(Declarations.TaTotal{},i)
    case Declarations.TaSingle{}: i => Classifier.classifies(Declarations.TaSingle{},i)
    case Declarations.ArgsTotal{}: i => Classifier.classifies(Declarations.ArgsTotal{},i)
    case Declarations.PredTotal{}: i => Classifier.classifies(Declarations.PredTotal{},i)
    case Declarations.PredSingle{}: i => Classifier.classifies(Declarations.PredSingle{},i)
    case Declarations.ClassifiersCover{}: i => Classifier.classifies(Declarations.ClassifiersCover{},i)
    case Declarations.ClassifiersDisjoint{}: i => Classifier.classifies(Declarations.ClassifiersDisjoint{},i)
    case Declarations.PredefinedCover{}: i => Classifier.classifies(Declarations.PredefinedCover{},i)
    case Declarations.PredefinedDisjoint{}: i => Classifier.classifies(Declarations.PredefinedDisjoint{},i)
    case Declarations.LiteralKey{}: i => Classifier.classifies(Declarations.LiteralKey{},i)
    case Declarations.Nd{}: i => Classifier.classifies(Declarations.Nd{},i)
    case Declarations.Ad{}: i => Classifier.classifies(Declarations.Ad{},i)

def first_value(+g: Declarations.Declaration, -f: Declarations.Declaration, all: FormulaAll(Declarations.declaration(g),f)) -> {g == f : Declarations.Declaration}:
  match g:
    case Declarations.PredefStrIn{}: all(Unit{})
    case Declarations.ClassIn{}: all(Unit{})
    case Declarations.MapIn{}: all(Unit{})
    case Declarations.PredefIn{}: all(Unit{})
    case Declarations.SingIn{}: all(Unit{})
    case Declarations.DomIn{}: all(Unit{})
    case Declarations.InclIn{}: all(Unit{})
    case Declarations.NameSet{}: all(Unit{})
    case Declarations.PredefNameSet{}: all(Unit{})
    case Declarations.SoSet{}: all(Unit{})
    case Declarations.TaSet{}: all(Unit{})
    case Declarations.PredSet{}: all(Unit{})
    case Declarations.NameTotal{}: all(Unit{})
    case Declarations.NameSingle{}: all(Unit{})
    case Declarations.PredefNameTotal{}: all(Unit{})
    case Declarations.PredefNameSingle{}: all(Unit{})
    case Declarations.SoTotal{}: all(Unit{})
    case Declarations.SoSingle{}: all(Unit{})
    case Declarations.TaTotal{}: all(Unit{})
    case Declarations.TaSingle{}: all(Unit{})
    case Declarations.ArgsTotal{}: all(Unit{})
    case Declarations.PredTotal{}: all(Unit{})
    case Declarations.PredSingle{}: all(Unit{})
    case Declarations.ClassifiersCover{}: all(Index.ZeroIndex{})
    case Declarations.ClassifiersDisjoint{}: all(Index.ZeroIndex{})
    case Declarations.PredefinedCover{}: all(Index.ZeroIndex{})
    case Declarations.PredefinedDisjoint{}: all(Index.ZeroIndex{})
    case Declarations.LiteralKey{}: all(Index.ZeroIndex{})
    case Declarations.Nd{}: all(Shape.NName{})
    case Declarations.Ad{}: all(Shape.AArgs{})

# [proof->req~formalcd-formula-identity~1]
# [proof->req~formalcd-metamodel-self-instance~1]
def unique(+f: Declarations.Declaration, +g: Declarations.Declaration,
    same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration(f),Declarations.declaration(g))) -> {f == g : Declarations.Declaration}:
  Equal.sym(Declarations.Declaration,g,f,first_value(g,f,formula_all(Declarations.declaration(f),Declarations.declaration(g),f,same,actual(f))))

def covers(+c: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, valid: Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),c),
    member: Declarations.declarations(Formula.symbol(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,c),Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,c))) -> &d: Declarations.Declaration -> Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration(d),c):
  match c:
    case Formula.Formula{p,b}:
      match member:
        case Declarations.Member{d,same}: (d,same)

def entry_parts(+c: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>, member: Declarations.Entry<c>) -> Declarations.declarations(Formula.symbol(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,c),Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,c)):
  match c:
    case Formula.Formula{p,b}: member

def registered(+d: Declarations.Declaration) -> Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Declarations.declaration(d)) & Declarations.declarations(Arity.symbol(d),Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration(d))):
  (Declarations.valid(d),entry_parts(Declarations.declaration(d),Declarations.indexed(d)))

# [proof->req~formalcd-metamodel-realization~1]
# [proof->req~formalcd-metamodel-self-instance~1]
def exact() -> Bank.Exact<Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),Declarations.declaration,Declarations.declarations>:
  Bank.Exact{d => (Declarations.declaration(d),{==}),registered,covers,unique}

# [proof->req~formalcd-metamodel-self-instance~1]
def target(+d: Declarations.Declaration, +i: Arity.Arrows(d)) -> Fn.At(Extension.edges(Meta.Discipline,Meta.extra_edges)(Arity.symbol(d)),Shape.Edge,Graph.edge_code(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(Arity.symbol(d)),Extension.edges(Meta.Discipline,Meta.extra_edges)(Arity.symbol(d)),Shape.Node,Shape.Edge,Formula.binding(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration(d))),i,Classifier.evaluate(d,i)):
  match d:
    case Declarations.PredefStrIn{}: {==}
    case Declarations.ClassIn{}: {==}
    case Declarations.MapIn{}: {==}
    case Declarations.PredefIn{}: {==}
    case Declarations.SingIn{}: {==}
    case Declarations.DomIn{}: {==}
    case Declarations.InclIn{}: {==}
    case Declarations.NameSet{}: {==}
    case Declarations.PredefNameSet{}: {==}
    case Declarations.SoSet{}: {==}
    case Declarations.TaSet{}: {==}
    case Declarations.PredSet{}: {==}
    case Declarations.NameTotal{}: {==}
    case Declarations.NameSingle{}: {==}
    case Declarations.PredefNameTotal{}: {==}
    case Declarations.PredefNameSingle{}: {==}
    case Declarations.SoTotal{}: {==}
    case Declarations.SoSingle{}: {==}
    case Declarations.TaTotal{}: {==}
    case Declarations.TaSingle{}: {==}
    case Declarations.ArgsTotal{}: {==}
    case Declarations.PredTotal{}: {==}
    case Declarations.PredSingle{}: {==}
    case Declarations.ClassifiersCover{}: {==}
    case Declarations.ClassifiersDisjoint{}: {==}
    case Declarations.PredefinedCover{}: {==}
    case Declarations.PredefinedDisjoint{}: {==}
    case Declarations.LiteralKey{}: {==}
    case Declarations.Nd{}: {==}
    case Declarations.Ad{}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def arguments() -> Arguments.Exact<Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration,Classifier.evaluate>:
  Arguments.Exact{d => i => (Classifier.evaluate(d,i),{==}),target}
