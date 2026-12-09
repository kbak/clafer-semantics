import Base
import ./Arity.bend as Arity
import ./Declarations.bend as Inventory
import ../metamodel/Declarations.bend as Declarations
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §6.1.3 Figure 21c: enumerate the actual original occurrences. The
# indexed lookup laws tie each list to the complete inverse-law presentation.
def declarations() -> List<&2,Declarations.Declaration>:
  Inventory.all()

type Occurrence is Data:
  Occurrence{+formula: Declarations.Declaration, +arrow: Arity.Arrows(formula)}

def arrows(+d: Declarations.Declaration) -> List<&2,Occurrence>:
  match d:
    case Declarations.PredefStrIn{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.ClassIn{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.MapIn{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.PredefIn{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.SingIn{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.DomIn{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.InclIn{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.NameSet{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.PredefNameSet{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.SoSet{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.TaSet{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.PredSet{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.NameTotal{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.NameSingle{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.PredefNameTotal{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.PredefNameSingle{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.SoTotal{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.SoSingle{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.TaTotal{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.TaSingle{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.ArgsTotal{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.PredTotal{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.PredSingle{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})}]
    case Declarations.ClassifiersCover{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.ZeroIndex{}})}]
    case Declarations.ClassifiersDisjoint{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.ZeroIndex{}})}]
    case Declarations.PredefinedCover{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.ZeroIndex{}})}]
    case Declarations.PredefinedDisjoint{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.ZeroIndex{}})}]
    case Declarations.LiteralKey{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.ZeroIndex{}})}]
    case Declarations.Nd{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.ZeroIndex{}})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}})}]
    case Declarations.Ad{}: [Occurrence{d,Arity.arrow(d,Index.ZeroIndex{})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.ZeroIndex{}})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}})},Occurrence{d,Arity.arrow(d,Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}})}]

def collect(ds: List<&2,Declarations.Declaration>) -> List<&2,Occurrence>:
  match ds:
    case []: []
    case d <> rest: List.append(&2,Occurrence,arrows(d),collect(rest))

def arguments() -> List<&2,Occurrence>:
  collect(declarations())

# [proof->req~formalcd-metamodel-self-instance~1]
def thirty_formulas() -> {List.length(&2,Declarations.Declaration,declarations()) == 30n : Nat}:
  {==}

# [proof->req~formalcd-metamodel-self-instance~1]
def forty_six_arguments() -> {List.length(&2,Occurrence,arguments()) == 46n : Nat}:
  {==}

# [proof->req~formalcd-metamodel-self-instance~1]
def declaration_at(+i: Index.At(30n)) -> {List.get(&2,Declarations.Declaration,declarations(),Index.value(30n,i)) == Some{Inventory.declaration(i)} : Maybe<&2,Declarations.Declaration>}:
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

# [proof->req~formalcd-metamodel-self-instance~1]
def arrow_length(+d: Declarations.Declaration) -> {List.length(&2,Occurrence,arrows(d)) == Arity.count(d) : Nat}:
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
def arrow_at(+d: Declarations.Declaration, +i: Index.At(Arity.count(d))) -> {List.get(&2,Occurrence,arrows(d),Index.value(Arity.count(d),i)) == Some{Occurrence{d,Arity.arrow(d,i)}} : Maybe<&2,Occurrence>}:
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
    case Declarations.ClassifiersCover{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j2}:
          match j2:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j1}:
              match j1:
    case Declarations.ClassifiersDisjoint{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j2}:
          match j2:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j1}:
              match j1:
    case Declarations.PredefinedCover{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j2}:
          match j2:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j1}:
              match j1:
    case Declarations.PredefinedDisjoint{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j2}:
          match j2:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j1}:
              match j1:
    case Declarations.LiteralKey{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j2}:
          match j2:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{j1}:
              match j1:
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
