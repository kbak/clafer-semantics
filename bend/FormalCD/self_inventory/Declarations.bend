import Base
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/Extension.bend as Extension
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §6.1.3 Figure 21c: enumerate original identities, not argument images.
# These finite indices concern this particular metamodel only.

# [impl->req~formalcd-metamodel-self-instance~1]
def declaration(i: Index.At(30n)) -> Declarations.Declaration:
  match i:
    case Index.ZeroIndex{}: Declarations.PredefStrIn{}
    case Index.NextIndex{j30}:
      match j30:
        case Index.ZeroIndex{}: Declarations.ClassIn{}
        case Index.NextIndex{j29}:
          match j29:
            case Index.ZeroIndex{}: Declarations.MapIn{}
            case Index.NextIndex{j28}:
              match j28:
                case Index.ZeroIndex{}: Declarations.PredefIn{}
                case Index.NextIndex{j27}:
                  match j27:
                    case Index.ZeroIndex{}: Declarations.SingIn{}
                    case Index.NextIndex{j26}:
                      match j26:
                        case Index.ZeroIndex{}: Declarations.DomIn{}
                        case Index.NextIndex{j25}:
                          match j25:
                            case Index.ZeroIndex{}: Declarations.InclIn{}
                            case Index.NextIndex{j24}:
                              match j24:
                                case Index.ZeroIndex{}: Declarations.NameSet{}
                                case Index.NextIndex{j23}:
                                  match j23:
                                    case Index.ZeroIndex{}: Declarations.PredefNameSet{}
                                    case Index.NextIndex{j22}:
                                      match j22:
                                        case Index.ZeroIndex{}: Declarations.SoSet{}
                                        case Index.NextIndex{j21}:
                                          match j21:
                                            case Index.ZeroIndex{}: Declarations.TaSet{}
                                            case Index.NextIndex{j20}:
                                              match j20:
                                                case Index.ZeroIndex{}: Declarations.PredSet{}
                                                case Index.NextIndex{j19}:
                                                  match j19:
                                                    case Index.ZeroIndex{}: Declarations.NameTotal{}
                                                    case Index.NextIndex{j18}:
                                                      match j18:
                                                        case Index.ZeroIndex{}: Declarations.NameSingle{}
                                                        case Index.NextIndex{j17}:
                                                          match j17:
                                                            case Index.ZeroIndex{}: Declarations.PredefNameTotal{}
                                                            case Index.NextIndex{j16}:
                                                              match j16:
                                                                case Index.ZeroIndex{}: Declarations.PredefNameSingle{}
                                                                case Index.NextIndex{j15}:
                                                                  match j15:
                                                                    case Index.ZeroIndex{}: Declarations.SoTotal{}
                                                                    case Index.NextIndex{j14}:
                                                                      match j14:
                                                                        case Index.ZeroIndex{}: Declarations.SoSingle{}
                                                                        case Index.NextIndex{j13}:
                                                                          match j13:
                                                                            case Index.ZeroIndex{}: Declarations.TaTotal{}
                                                                            case Index.NextIndex{j12}:
                                                                              match j12:
                                                                                case Index.ZeroIndex{}: Declarations.TaSingle{}
                                                                                case Index.NextIndex{j11}:
                                                                                  match j11:
                                                                                    case Index.ZeroIndex{}: Declarations.ArgsTotal{}
                                                                                    case Index.NextIndex{j10}:
                                                                                      match j10:
                                                                                        case Index.ZeroIndex{}: Declarations.PredTotal{}
                                                                                        case Index.NextIndex{j9}:
                                                                                          match j9:
                                                                                            case Index.ZeroIndex{}: Declarations.PredSingle{}
                                                                                            case Index.NextIndex{j8}:
                                                                                              match j8:
                                                                                                case Index.ZeroIndex{}: Declarations.ClassifiersCover{}
                                                                                                case Index.NextIndex{j7}:
                                                                                                  match j7:
                                                                                                    case Index.ZeroIndex{}: Declarations.ClassifiersDisjoint{}
                                                                                                    case Index.NextIndex{j6}:
                                                                                                      match j6:
                                                                                                        case Index.ZeroIndex{}: Declarations.PredefinedCover{}
                                                                                                        case Index.NextIndex{j5}:
                                                                                                          match j5:
                                                                                                            case Index.ZeroIndex{}: Declarations.PredefinedDisjoint{}
                                                                                                            case Index.NextIndex{j4}:
                                                                                                              match j4:
                                                                                                                case Index.ZeroIndex{}: Declarations.LiteralKey{}
                                                                                                                case Index.NextIndex{j3}:
                                                                                                                  match j3:
                                                                                                                    case Index.ZeroIndex{}: Declarations.Nd{}
                                                                                                                    case Index.NextIndex{j2}:
                                                                                                                      match j2:
                                                                                                                        case Index.ZeroIndex{}: Declarations.Ad{}
                                                                                                                        case Index.NextIndex{j1}:
                                                                                                                          match j1:

def index(d: Declarations.Declaration) -> Index.At(30n):
  match d:
    case Declarations.PredefStrIn{}: Index.ZeroIndex{}
    case Declarations.ClassIn{}: Index.NextIndex{Index.ZeroIndex{}}
    case Declarations.MapIn{}: Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}
    case Declarations.PredefIn{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}
    case Declarations.SingIn{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}
    case Declarations.DomIn{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}
    case Declarations.InclIn{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}
    case Declarations.NameSet{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}
    case Declarations.PredefNameSet{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}
    case Declarations.SoSet{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}
    case Declarations.TaSet{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}
    case Declarations.PredSet{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}
    case Declarations.NameTotal{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}
    case Declarations.NameSingle{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}
    case Declarations.PredefNameTotal{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}
    case Declarations.PredefNameSingle{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}
    case Declarations.SoTotal{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}
    case Declarations.SoSingle{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}
    case Declarations.TaTotal{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}
    case Declarations.TaSingle{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}
    case Declarations.ArgsTotal{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}
    case Declarations.PredTotal{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.PredSingle{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.ClassifiersCover{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.ClassifiersDisjoint{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.PredefinedCover{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.PredefinedDisjoint{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.LiteralKey{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.Nd{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
    case Declarations.Ad{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

# [proof->req~formalcd-metamodel-self-instance~1]
def declaration_index(+d: Declarations.Declaration) -> {declaration(index(d)) == d : Declarations.Declaration}:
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

# [proof->req~formalcd-metamodel-self-instance~1]
def index_declaration(+i: Index.At(30n)) -> {index(declaration(i)) == i : Index.At(30n)}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j30}:
      match j30:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j29}:
          match j29:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j28}:
              match j28:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{j27}:
                  match j27:
                    case Index.ZeroIndex{}: {==}
                    case Index.NextIndex{j26}:
                      match j26:
                        case Index.ZeroIndex{}: {==}
                        case Index.NextIndex{j25}:
                          match j25:
                            case Index.ZeroIndex{}: {==}
                            case Index.NextIndex{j24}:
                              match j24:
                                case Index.ZeroIndex{}: {==}
                                case Index.NextIndex{j23}:
                                  match j23:
                                    case Index.ZeroIndex{}: {==}
                                    case Index.NextIndex{j22}:
                                      match j22:
                                        case Index.ZeroIndex{}: {==}
                                        case Index.NextIndex{j21}:
                                          match j21:
                                            case Index.ZeroIndex{}: {==}
                                            case Index.NextIndex{j20}:
                                              match j20:
                                                case Index.ZeroIndex{}: {==}
                                                case Index.NextIndex{j19}:
                                                  match j19:
                                                    case Index.ZeroIndex{}: {==}
                                                    case Index.NextIndex{j18}:
                                                      match j18:
                                                        case Index.ZeroIndex{}: {==}
                                                        case Index.NextIndex{j17}:
                                                          match j17:
                                                            case Index.ZeroIndex{}: {==}
                                                            case Index.NextIndex{j16}:
                                                              match j16:
                                                                case Index.ZeroIndex{}: {==}
                                                                case Index.NextIndex{j15}:
                                                                  match j15:
                                                                    case Index.ZeroIndex{}: {==}
                                                                    case Index.NextIndex{j14}:
                                                                      match j14:
                                                                        case Index.ZeroIndex{}: {==}
                                                                        case Index.NextIndex{j13}:
                                                                          match j13:
                                                                            case Index.ZeroIndex{}: {==}
                                                                            case Index.NextIndex{j12}:
                                                                              match j12:
                                                                                case Index.ZeroIndex{}: {==}
                                                                                case Index.NextIndex{j11}:
                                                                                  match j11:
                                                                                    case Index.ZeroIndex{}: {==}
                                                                                    case Index.NextIndex{j10}:
                                                                                      match j10:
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

def all() -> List<&2,Declarations.Declaration>:
  [Declarations.PredefStrIn{},Declarations.ClassIn{},Declarations.MapIn{},Declarations.PredefIn{},Declarations.SingIn{},Declarations.DomIn{},Declarations.InclIn{},Declarations.NameSet{},Declarations.PredefNameSet{},Declarations.SoSet{},Declarations.TaSet{},Declarations.PredSet{},Declarations.NameTotal{},Declarations.NameSingle{},Declarations.PredefNameTotal{},Declarations.PredefNameSingle{},Declarations.SoTotal{},Declarations.SoSingle{},Declarations.TaTotal{},Declarations.TaSingle{},Declarations.ArgsTotal{},Declarations.PredTotal{},Declarations.PredSingle{},Declarations.ClassifiersCover{},Declarations.ClassifiersDisjoint{},Declarations.PredefinedCover{},Declarations.PredefinedDisjoint{},Declarations.LiteralKey{},Declarations.Nd{},Declarations.Ad{}]
