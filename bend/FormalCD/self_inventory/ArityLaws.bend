import Base
import ./Arity.bend as Arity
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/signature/Index.bend as Index

# [proof->req~formalcd-metamodel-self-instance~1]
def arrow_index(+d: Declarations.Declaration, +a: Arity.Arrows(d)) -> {Arity.arrow(d,Arity.index(d,a)) == a : Arity.Arrows(d)}:
  match d:
    case Declarations.PredefStrIn{}:
      match a:
        case Unit{}: {==}
    case Declarations.ClassIn{}:
      match a:
        case Unit{}: {==}
    case Declarations.MapIn{}:
      match a:
        case Unit{}: {==}
    case Declarations.PredefIn{}:
      match a:
        case Unit{}: {==}
    case Declarations.SingIn{}:
      match a:
        case Unit{}: {==}
    case Declarations.DomIn{}:
      match a:
        case Unit{}: {==}
    case Declarations.InclIn{}:
      match a:
        case Unit{}: {==}
    case Declarations.NameSet{}:
      match a:
        case Unit{}: {==}
    case Declarations.PredefNameSet{}:
      match a:
        case Unit{}: {==}
    case Declarations.SoSet{}:
      match a:
        case Unit{}: {==}
    case Declarations.TaSet{}:
      match a:
        case Unit{}: {==}
    case Declarations.PredSet{}:
      match a:
        case Unit{}: {==}
    case Declarations.NameTotal{}:
      match a:
        case Unit{}: {==}
    case Declarations.NameSingle{}:
      match a:
        case Unit{}: {==}
    case Declarations.PredefNameTotal{}:
      match a:
        case Unit{}: {==}
    case Declarations.PredefNameSingle{}:
      match a:
        case Unit{}: {==}
    case Declarations.SoTotal{}:
      match a:
        case Unit{}: {==}
    case Declarations.SoSingle{}:
      match a:
        case Unit{}: {==}
    case Declarations.TaTotal{}:
      match a:
        case Unit{}: {==}
    case Declarations.TaSingle{}:
      match a:
        case Unit{}: {==}
    case Declarations.ArgsTotal{}:
      match a:
        case Unit{}: {==}
    case Declarations.PredTotal{}:
      match a:
        case Unit{}: {==}
    case Declarations.PredSingle{}:
      match a:
        case Unit{}: {==}
    case Declarations.ClassifiersCover{}: {==}
    case Declarations.ClassifiersDisjoint{}: {==}
    case Declarations.PredefinedCover{}: {==}
    case Declarations.PredefinedDisjoint{}: {==}
    case Declarations.LiteralKey{}: {==}
    case Declarations.Nd{}:
      match a:
        case Shape.NPredefStrIn{}: {==}
        case Shape.NClassIn{}: {==}
        case Shape.NMapIn{}: {==}
        case Shape.NPredefIn{}: {==}
        case Shape.NSingIn{}: {==}
        case Shape.NDomIn{}: {==}
        case Shape.NInclIn{}: {==}
        case Shape.NName{}: {==}
        case Shape.NPredefName{}: {==}
    case Declarations.Ad{}:
      match a:
        case Shape.ASo{}: {==}
        case Shape.ATa{}: {==}
        case Shape.AArgs{}: {==}
        case Shape.APred{}: {==}

# [proof->req~formalcd-metamodel-self-instance~1]
def index_arrow(+d: Declarations.Declaration, +i: Index.At(Arity.count(d))) -> {Arity.index(d,Arity.arrow(d,i)) == i : Index.At(Arity.count(d))}:
  match d:
    case Declarations.PredefStrIn{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.ClassIn{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.MapIn{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.PredefIn{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.SingIn{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.DomIn{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.InclIn{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.NameSet{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.PredefNameSet{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.SoSet{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.TaSet{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.PredSet{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.NameTotal{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.NameSingle{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.PredefNameTotal{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.PredefNameSingle{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.SoTotal{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.SoSingle{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.TaTotal{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.TaSingle{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.ArgsTotal{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.PredTotal{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.PredSingle{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j1}:
          match j1:
    case Declarations.ClassifiersCover{}: {==}
    case Declarations.ClassifiersDisjoint{}: {==}
    case Declarations.PredefinedCover{}: {==}
    case Declarations.PredefinedDisjoint{}: {==}
    case Declarations.LiteralKey{}: {==}
    case Declarations.Nd{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j9}:
          match j9:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j8}:
              match j8:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{j7}:
                  match j7:
                    case Index.ZeroIndex{}: {==}
                    case Index.NextIndex{j6}:
                      match j6:
                        case Index.ZeroIndex{}: {==}
                        case Index.NextIndex{j5}:
                          match j5:
                            case Index.ZeroIndex{}: {==}
                            case Index.NextIndex{j4}:
                              match j4:
                                case Index.ZeroIndex{}: {==}
                                case Index.NextIndex{j3}:
                                  match j3:
                                    case Index.ZeroIndex{}: {==}
                                    case Index.NextIndex{j2}:
                                      match j2:
                                        case Index.ZeroIndex{}: {==}
                                        case Index.NextIndex{j1}:
                                          match j1:
    case Declarations.Ad{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j4}:
          match j4:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j3}:
              match j3:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{j2}:
                  match j2:
                    case Index.ZeroIndex{}: {==}
                    case Index.NextIndex{j1}:
                      match j1:
