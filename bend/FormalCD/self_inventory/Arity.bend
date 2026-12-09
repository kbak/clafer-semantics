import Base
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/Extension.bend as Extension
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §6.1.3 Figure 21c: enumerate original identities, not argument images.
# These finite indices concern this particular metamodel only.
import ./Candidate.bend as Candidate

def symbol(d: Declarations.Declaration) -> Meta.Symbol():
  Formula.symbol(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration(d))

def Arrows(d: Declarations.Declaration) -> Data:
  Extension.edges(Meta.Discipline,Meta.extra_edges,symbol(d))

# [impl->req~formalcd-metamodel-self-instance~1]
def count(d: Declarations.Declaration) -> Nat:
  match d:
    case Declarations.PredefStrIn{}: 1n
    case Declarations.ClassIn{}: 1n
    case Declarations.MapIn{}: 1n
    case Declarations.PredefIn{}: 1n
    case Declarations.SingIn{}: 1n
    case Declarations.DomIn{}: 1n
    case Declarations.InclIn{}: 1n
    case Declarations.NameSet{}: 1n
    case Declarations.PredefNameSet{}: 1n
    case Declarations.SoSet{}: 1n
    case Declarations.TaSet{}: 1n
    case Declarations.PredSet{}: 1n
    case Declarations.NameTotal{}: 1n
    case Declarations.NameSingle{}: 1n
    case Declarations.PredefNameTotal{}: 1n
    case Declarations.PredefNameSingle{}: 1n
    case Declarations.SoTotal{}: 1n
    case Declarations.SoSingle{}: 1n
    case Declarations.TaTotal{}: 1n
    case Declarations.TaSingle{}: 1n
    case Declarations.ArgsTotal{}: 1n
    case Declarations.PredTotal{}: 1n
    case Declarations.PredSingle{}: 1n
    case Declarations.ClassifiersCover{}: 2n
    case Declarations.ClassifiersDisjoint{}: 2n
    case Declarations.PredefinedCover{}: 2n
    case Declarations.PredefinedDisjoint{}: 2n
    case Declarations.LiteralKey{}: 2n
    case Declarations.Nd{}: 9n
    case Declarations.Ad{}: 4n

def arity(i: Index.At(4n)) -> Shape.ArityEdge:
  match i:
    case Index.ZeroIndex{}: Shape.ASo{}
    case Index.NextIndex{j4}:
      match j4:
        case Index.ZeroIndex{}: Shape.ATa{}
        case Index.NextIndex{j3}:
          match j3:
            case Index.ZeroIndex{}: Shape.AArgs{}
            case Index.NextIndex{j2}:
              match j2:
                case Index.ZeroIndex{}: Shape.APred{}
                case Index.NextIndex{j1}:
                  match j1:

def arrow(+d: Declarations.Declaration, i: Index.At(count(d))) -> Arrows(d):
  match d:
    case Declarations.PredefStrIn{}: Unit{}
    case Declarations.ClassIn{}: Unit{}
    case Declarations.MapIn{}: Unit{}
    case Declarations.PredefIn{}: Unit{}
    case Declarations.SingIn{}: Unit{}
    case Declarations.DomIn{}: Unit{}
    case Declarations.InclIn{}: Unit{}
    case Declarations.NameSet{}: Unit{}
    case Declarations.PredefNameSet{}: Unit{}
    case Declarations.SoSet{}: Unit{}
    case Declarations.TaSet{}: Unit{}
    case Declarations.PredSet{}: Unit{}
    case Declarations.NameTotal{}: Unit{}
    case Declarations.NameSingle{}: Unit{}
    case Declarations.PredefNameTotal{}: Unit{}
    case Declarations.PredefNameSingle{}: Unit{}
    case Declarations.SoTotal{}: Unit{}
    case Declarations.SoSingle{}: Unit{}
    case Declarations.TaTotal{}: Unit{}
    case Declarations.TaSingle{}: Unit{}
    case Declarations.ArgsTotal{}: Unit{}
    case Declarations.PredTotal{}: Unit{}
    case Declarations.PredSingle{}: Unit{}
    case Declarations.ClassifiersCover{}: i
    case Declarations.ClassifiersDisjoint{}: i
    case Declarations.PredefinedCover{}: i
    case Declarations.PredefinedDisjoint{}: i
    case Declarations.LiteralKey{}: i
    case Declarations.Nd{}: Candidate.name(i)
    case Declarations.Ad{}: arity(i)

def index(+d: Declarations.Declaration, a: Arrows(d)) -> Index.At(count(d)):
  match d:
    case Declarations.PredefStrIn{}: Index.ZeroIndex{}
    case Declarations.ClassIn{}: Index.ZeroIndex{}
    case Declarations.MapIn{}: Index.ZeroIndex{}
    case Declarations.PredefIn{}: Index.ZeroIndex{}
    case Declarations.SingIn{}: Index.ZeroIndex{}
    case Declarations.DomIn{}: Index.ZeroIndex{}
    case Declarations.InclIn{}: Index.ZeroIndex{}
    case Declarations.NameSet{}: Index.ZeroIndex{}
    case Declarations.PredefNameSet{}: Index.ZeroIndex{}
    case Declarations.SoSet{}: Index.ZeroIndex{}
    case Declarations.TaSet{}: Index.ZeroIndex{}
    case Declarations.PredSet{}: Index.ZeroIndex{}
    case Declarations.NameTotal{}: Index.ZeroIndex{}
    case Declarations.NameSingle{}: Index.ZeroIndex{}
    case Declarations.PredefNameTotal{}: Index.ZeroIndex{}
    case Declarations.PredefNameSingle{}: Index.ZeroIndex{}
    case Declarations.SoTotal{}: Index.ZeroIndex{}
    case Declarations.SoSingle{}: Index.ZeroIndex{}
    case Declarations.TaTotal{}: Index.ZeroIndex{}
    case Declarations.TaSingle{}: Index.ZeroIndex{}
    case Declarations.ArgsTotal{}: Index.ZeroIndex{}
    case Declarations.PredTotal{}: Index.ZeroIndex{}
    case Declarations.PredSingle{}: Index.ZeroIndex{}
    case Declarations.ClassifiersCover{}: a
    case Declarations.ClassifiersDisjoint{}: a
    case Declarations.PredefinedCover{}: a
    case Declarations.PredefinedDisjoint{}: a
    case Declarations.LiteralKey{}: a
    case Declarations.Nd{}:
      match a:
        case Shape.NPredefStrIn{}: Index.ZeroIndex{}
        case Shape.NClassIn{}: Index.NextIndex{Index.ZeroIndex{}}
        case Shape.NMapIn{}: Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}
        case Shape.NPredefIn{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}
        case Shape.NSingIn{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}
        case Shape.NDomIn{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}
        case Shape.NInclIn{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}
        case Shape.NName{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}
        case Shape.NPredefName{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}
    case Declarations.Ad{}:
      match a:
        case Shape.ASo{}: Index.ZeroIndex{}
        case Shape.ATa{}: Index.NextIndex{Index.ZeroIndex{}}
        case Shape.AArgs{}: Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}
        case Shape.APred{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}
