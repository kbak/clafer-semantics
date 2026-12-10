import Base
import ./Carriers.bend as Carriers
import ../metamodel/Declarations.bend as Declarations
import ../self_inventory/Arity.bend as Arity
import ../self_inventory/ArityLaws.bend as ArityLaws
import ../self_inventory/Enumeration.bend as Enumeration
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/signature/Index.bend as Index

# Positions are the existing complete declaration/local-arity presentation.
# Their explicit finite enumeration counts this metamodel, not arbitrary CDs.
# [impl->req~formalcd-metamodel-self-instance~1]
type Position is Data:
  Position{+declaration: Declarations.Declaration,+index: Index.At(Arity.count(declaration))}

# [impl->req~formalcd-metamodel-self-instance~1]
def from_position(p: Position) -> Carriers.ArgumentCarrier():
  match p:
    case Position{d,i}: Carriers.argument(d,Arity.arrow(d,i))

def to_position(h: Carriers.ArgumentCarrier()) -> Position:
  match h:
    case Vertex.Box{Dependent.Head{d,a}}: Position{d,Arity.index(d,a)}

# [proof->req~formalcd-metamodel-self-instance~1]
def position_from(+p: Position) -> {to_position(from_position(p)) == p : Position}:
  match p:
    case Position{d,i}:
      Equal.cong(Index.At(Arity.count(d)),Position,i => Position{d,i},Arity.index(d,Arity.arrow(d,i)),i,ArityLaws.index_arrow(d,i))

# [proof->req~formalcd-formula-identity~1]
def from_position_roundtrip(+h: Carriers.ArgumentCarrier()) -> {from_position(to_position(h)) == h : Carriers.ArgumentCarrier()}:
  match h:
    case Vertex.Box{Dependent.Head{d,a}}:
      Equal.cong(Arity.Arrows(d),Carriers.ArgumentCarrier(),a => Carriers.argument(d,a),Arity.arrow(d,Arity.index(d,a)),a,ArityLaws.arrow_index(d,a))

# The global finite index and the indexed original inventory are exact inverses.
def position(i: Index.At(46n)) -> Position:
  match i:
    case Index.ZeroIndex{}: Position{Declarations.PredefStrIn{},Index.ZeroIndex{}}
    case Index.NextIndex{rest46}:
      match rest46:
        case Index.ZeroIndex{}: Position{Declarations.ClassIn{},Index.ZeroIndex{}}
        case Index.NextIndex{rest45}:
          match rest45:
            case Index.ZeroIndex{}: Position{Declarations.MapIn{},Index.ZeroIndex{}}
            case Index.NextIndex{rest44}:
              match rest44:
                case Index.ZeroIndex{}: Position{Declarations.PredefIn{},Index.ZeroIndex{}}
                case Index.NextIndex{rest43}:
                  match rest43:
                    case Index.ZeroIndex{}: Position{Declarations.SingIn{},Index.ZeroIndex{}}
                    case Index.NextIndex{rest42}:
                      match rest42:
                        case Index.ZeroIndex{}: Position{Declarations.DomIn{},Index.ZeroIndex{}}
                        case Index.NextIndex{rest41}:
                          match rest41:
                            case Index.ZeroIndex{}: Position{Declarations.InclIn{},Index.ZeroIndex{}}
                            case Index.NextIndex{rest40}:
                              match rest40:
                                case Index.ZeroIndex{}: Position{Declarations.NameSet{},Index.ZeroIndex{}}
                                case Index.NextIndex{rest39}:
                                  match rest39:
                                    case Index.ZeroIndex{}: Position{Declarations.PredefNameSet{},Index.ZeroIndex{}}
                                    case Index.NextIndex{rest38}:
                                      match rest38:
                                        case Index.ZeroIndex{}: Position{Declarations.SoSet{},Index.ZeroIndex{}}
                                        case Index.NextIndex{rest37}:
                                          match rest37:
                                            case Index.ZeroIndex{}: Position{Declarations.TaSet{},Index.ZeroIndex{}}
                                            case Index.NextIndex{rest36}:
                                              match rest36:
                                                case Index.ZeroIndex{}: Position{Declarations.PredSet{},Index.ZeroIndex{}}
                                                case Index.NextIndex{rest35}:
                                                  match rest35:
                                                    case Index.ZeroIndex{}: Position{Declarations.NameTotal{},Index.ZeroIndex{}}
                                                    case Index.NextIndex{rest34}:
                                                      match rest34:
                                                        case Index.ZeroIndex{}: Position{Declarations.NameSingle{},Index.ZeroIndex{}}
                                                        case Index.NextIndex{rest33}:
                                                          match rest33:
                                                            case Index.ZeroIndex{}: Position{Declarations.PredefNameTotal{},Index.ZeroIndex{}}
                                                            case Index.NextIndex{rest32}:
                                                              match rest32:
                                                                case Index.ZeroIndex{}: Position{Declarations.PredefNameSingle{},Index.ZeroIndex{}}
                                                                case Index.NextIndex{rest31}:
                                                                  match rest31:
                                                                    case Index.ZeroIndex{}: Position{Declarations.SoTotal{},Index.ZeroIndex{}}
                                                                    case Index.NextIndex{rest30}:
                                                                      match rest30:
                                                                        case Index.ZeroIndex{}: Position{Declarations.SoSingle{},Index.ZeroIndex{}}
                                                                        case Index.NextIndex{rest29}:
                                                                          match rest29:
                                                                            case Index.ZeroIndex{}: Position{Declarations.TaTotal{},Index.ZeroIndex{}}
                                                                            case Index.NextIndex{rest28}:
                                                                              match rest28:
                                                                                case Index.ZeroIndex{}: Position{Declarations.TaSingle{},Index.ZeroIndex{}}
                                                                                case Index.NextIndex{rest27}:
                                                                                  match rest27:
                                                                                    case Index.ZeroIndex{}: Position{Declarations.ArgsTotal{},Index.ZeroIndex{}}
                                                                                    case Index.NextIndex{rest26}:
                                                                                      match rest26:
                                                                                        case Index.ZeroIndex{}: Position{Declarations.PredTotal{},Index.ZeroIndex{}}
                                                                                        case Index.NextIndex{rest25}:
                                                                                          match rest25:
                                                                                            case Index.ZeroIndex{}: Position{Declarations.PredSingle{},Index.ZeroIndex{}}
                                                                                            case Index.NextIndex{rest24}:
                                                                                              match rest24:
                                                                                                case Index.ZeroIndex{}: Position{Declarations.ClassifiersCover{},Index.ZeroIndex{}}
                                                                                                case Index.NextIndex{rest23}:
                                                                                                  match rest23:
                                                                                                    case Index.ZeroIndex{}: Position{Declarations.ClassifiersCover{},Index.NextIndex{Index.ZeroIndex{}}}
                                                                                                    case Index.NextIndex{rest22}:
                                                                                                      match rest22:
                                                                                                        case Index.ZeroIndex{}: Position{Declarations.ClassifiersDisjoint{},Index.ZeroIndex{}}
                                                                                                        case Index.NextIndex{rest21}:
                                                                                                          match rest21:
                                                                                                            case Index.ZeroIndex{}: Position{Declarations.ClassifiersDisjoint{},Index.NextIndex{Index.ZeroIndex{}}}
                                                                                                            case Index.NextIndex{rest20}:
                                                                                                              match rest20:
                                                                                                                case Index.ZeroIndex{}: Position{Declarations.PredefinedCover{},Index.ZeroIndex{}}
                                                                                                                case Index.NextIndex{rest19}:
                                                                                                                  match rest19:
                                                                                                                    case Index.ZeroIndex{}: Position{Declarations.PredefinedCover{},Index.NextIndex{Index.ZeroIndex{}}}
                                                                                                                    case Index.NextIndex{rest18}:
                                                                                                                      match rest18:
                                                                                                                        case Index.ZeroIndex{}: Position{Declarations.PredefinedDisjoint{},Index.ZeroIndex{}}
                                                                                                                        case Index.NextIndex{rest17}:
                                                                                                                          match rest17:
                                                                                                                            case Index.ZeroIndex{}: Position{Declarations.PredefinedDisjoint{},Index.NextIndex{Index.ZeroIndex{}}}
                                                                                                                            case Index.NextIndex{rest16}:
                                                                                                                              match rest16:
                                                                                                                                case Index.ZeroIndex{}: Position{Declarations.LiteralKey{},Index.ZeroIndex{}}
                                                                                                                                case Index.NextIndex{rest15}:
                                                                                                                                  match rest15:
                                                                                                                                    case Index.ZeroIndex{}: Position{Declarations.LiteralKey{},Index.NextIndex{Index.ZeroIndex{}}}
                                                                                                                                    case Index.NextIndex{rest14}:
                                                                                                                                      match rest14:
                                                                                                                                        case Index.ZeroIndex{}: Position{Declarations.Nd{},Index.ZeroIndex{}}
                                                                                                                                        case Index.NextIndex{rest13}:
                                                                                                                                          match rest13:
                                                                                                                                            case Index.ZeroIndex{}: Position{Declarations.Nd{},Index.NextIndex{Index.ZeroIndex{}}}
                                                                                                                                            case Index.NextIndex{rest12}:
                                                                                                                                              match rest12:
                                                                                                                                                case Index.ZeroIndex{}: Position{Declarations.Nd{},Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}
                                                                                                                                                case Index.NextIndex{rest11}:
                                                                                                                                                  match rest11:
                                                                                                                                                    case Index.ZeroIndex{}: Position{Declarations.Nd{},Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}
                                                                                                                                                    case Index.NextIndex{rest10}:
                                                                                                                                                      match rest10:
                                                                                                                                                        case Index.ZeroIndex{}: Position{Declarations.Nd{},Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}
                                                                                                                                                        case Index.NextIndex{rest9}:
                                                                                                                                                          match rest9:
                                                                                                                                                            case Index.ZeroIndex{}: Position{Declarations.Nd{},Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}
                                                                                                                                                            case Index.NextIndex{rest8}:
                                                                                                                                                              match rest8:
                                                                                                                                                                case Index.ZeroIndex{}: Position{Declarations.Nd{},Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}
                                                                                                                                                                case Index.NextIndex{rest7}:
                                                                                                                                                                  match rest7:
                                                                                                                                                                    case Index.ZeroIndex{}: Position{Declarations.Nd{},Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}
                                                                                                                                                                    case Index.NextIndex{rest6}:
                                                                                                                                                                      match rest6:
                                                                                                                                                                        case Index.ZeroIndex{}: Position{Declarations.Nd{},Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}
                                                                                                                                                                        case Index.NextIndex{rest5}:
                                                                                                                                                                          match rest5:
                                                                                                                                                                            case Index.ZeroIndex{}: Position{Declarations.Ad{},Index.ZeroIndex{}}
                                                                                                                                                                            case Index.NextIndex{rest4}:
                                                                                                                                                                              match rest4:
                                                                                                                                                                                case Index.ZeroIndex{}: Position{Declarations.Ad{},Index.NextIndex{Index.ZeroIndex{}}}
                                                                                                                                                                                case Index.NextIndex{rest3}:
                                                                                                                                                                                  match rest3:
                                                                                                                                                                                    case Index.ZeroIndex{}: Position{Declarations.Ad{},Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}
                                                                                                                                                                                    case Index.NextIndex{rest2}:
                                                                                                                                                                                      match rest2:
                                                                                                                                                                                        case Index.ZeroIndex{}: Position{Declarations.Ad{},Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}
                                                                                                                                                                                        case Index.NextIndex{rest1}:
                                                                                                                                                                                          match rest1:

def position_index(p: Position) -> Index.At(46n):
  match p:
    case Position{d,i}:
      match d:
        case Declarations.PredefStrIn{}:
          match i:
            case Index.ZeroIndex{}: Index.ZeroIndex{}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.ClassIn{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.ZeroIndex{}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.MapIn{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredefIn{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.SingIn{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.DomIn{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.InclIn{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.NameSet{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredefNameSet{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.SoSet{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.TaSet{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredSet{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.NameTotal{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.NameSingle{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredefNameTotal{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredefNameSingle{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.SoTotal{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.SoSingle{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.TaTotal{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.TaSingle{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.ArgsTotal{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredTotal{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredSingle{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.ClassifiersCover{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest2}:
              match rest2:
                case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}
                case Index.NextIndex{rest1}:
                  match rest1:
        case Declarations.ClassifiersDisjoint{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest2}:
              match rest2:
                case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}
                case Index.NextIndex{rest1}:
                  match rest1:
        case Declarations.PredefinedCover{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest2}:
              match rest2:
                case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                case Index.NextIndex{rest1}:
                  match rest1:
        case Declarations.PredefinedDisjoint{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest2}:
              match rest2:
                case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                case Index.NextIndex{rest1}:
                  match rest1:
        case Declarations.LiteralKey{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest2}:
              match rest2:
                case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                case Index.NextIndex{rest1}:
                  match rest1:
        case Declarations.Nd{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest9}:
              match rest9:
                case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                case Index.NextIndex{rest8}:
                  match rest8:
                    case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                    case Index.NextIndex{rest7}:
                      match rest7:
                        case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                        case Index.NextIndex{rest6}:
                          match rest6:
                            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                            case Index.NextIndex{rest5}:
                              match rest5:
                                case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                                case Index.NextIndex{rest4}:
                                  match rest4:
                                    case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                                    case Index.NextIndex{rest3}:
                                      match rest3:
                                        case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                                        case Index.NextIndex{rest2}:
                                          match rest2:
                                            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                                            case Index.NextIndex{rest1}:
                                              match rest1:
        case Declarations.Ad{}:
          match i:
            case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
            case Index.NextIndex{rest4}:
              match rest4:
                case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                case Index.NextIndex{rest3}:
                  match rest3:
                    case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                    case Index.NextIndex{rest2}:
                      match rest2:
                        case Index.ZeroIndex{}: Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
                        case Index.NextIndex{rest1}:
                          match rest1:

# [proof->req~formalcd-metamodel-self-instance~1]
def position_index_position(+i: Index.At(46n)) -> {position_index(position(i)) == i : Index.At(46n)}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{rest46}:
      match rest46:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{rest45}:
          match rest45:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest44}:
              match rest44:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{rest43}:
                  match rest43:
                    case Index.ZeroIndex{}: {==}
                    case Index.NextIndex{rest42}:
                      match rest42:
                        case Index.ZeroIndex{}: {==}
                        case Index.NextIndex{rest41}:
                          match rest41:
                            case Index.ZeroIndex{}: {==}
                            case Index.NextIndex{rest40}:
                              match rest40:
                                case Index.ZeroIndex{}: {==}
                                case Index.NextIndex{rest39}:
                                  match rest39:
                                    case Index.ZeroIndex{}: {==}
                                    case Index.NextIndex{rest38}:
                                      match rest38:
                                        case Index.ZeroIndex{}: {==}
                                        case Index.NextIndex{rest37}:
                                          match rest37:
                                            case Index.ZeroIndex{}: {==}
                                            case Index.NextIndex{rest36}:
                                              match rest36:
                                                case Index.ZeroIndex{}: {==}
                                                case Index.NextIndex{rest35}:
                                                  match rest35:
                                                    case Index.ZeroIndex{}: {==}
                                                    case Index.NextIndex{rest34}:
                                                      match rest34:
                                                        case Index.ZeroIndex{}: {==}
                                                        case Index.NextIndex{rest33}:
                                                          match rest33:
                                                            case Index.ZeroIndex{}: {==}
                                                            case Index.NextIndex{rest32}:
                                                              match rest32:
                                                                case Index.ZeroIndex{}: {==}
                                                                case Index.NextIndex{rest31}:
                                                                  match rest31:
                                                                    case Index.ZeroIndex{}: {==}
                                                                    case Index.NextIndex{rest30}:
                                                                      match rest30:
                                                                        case Index.ZeroIndex{}: {==}
                                                                        case Index.NextIndex{rest29}:
                                                                          match rest29:
                                                                            case Index.ZeroIndex{}: {==}
                                                                            case Index.NextIndex{rest28}:
                                                                              match rest28:
                                                                                case Index.ZeroIndex{}: {==}
                                                                                case Index.NextIndex{rest27}:
                                                                                  match rest27:
                                                                                    case Index.ZeroIndex{}: {==}
                                                                                    case Index.NextIndex{rest26}:
                                                                                      match rest26:
                                                                                        case Index.ZeroIndex{}: {==}
                                                                                        case Index.NextIndex{rest25}:
                                                                                          match rest25:
                                                                                            case Index.ZeroIndex{}: {==}
                                                                                            case Index.NextIndex{rest24}:
                                                                                              match rest24:
                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                case Index.NextIndex{rest23}:
                                                                                                  match rest23:
                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                    case Index.NextIndex{rest22}:
                                                                                                      match rest22:
                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                        case Index.NextIndex{rest21}:
                                                                                                          match rest21:
                                                                                                            case Index.ZeroIndex{}: {==}
                                                                                                            case Index.NextIndex{rest20}:
                                                                                                              match rest20:
                                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                                case Index.NextIndex{rest19}:
                                                                                                                  match rest19:
                                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                                    case Index.NextIndex{rest18}:
                                                                                                                      match rest18:
                                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                                        case Index.NextIndex{rest17}:
                                                                                                                          match rest17:
                                                                                                                            case Index.ZeroIndex{}: {==}
                                                                                                                            case Index.NextIndex{rest16}:
                                                                                                                              match rest16:
                                                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                                                case Index.NextIndex{rest15}:
                                                                                                                                  match rest15:
                                                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                                                    case Index.NextIndex{rest14}:
                                                                                                                                      match rest14:
                                                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                                                        case Index.NextIndex{rest13}:
                                                                                                                                          match rest13:
                                                                                                                                            case Index.ZeroIndex{}: {==}
                                                                                                                                            case Index.NextIndex{rest12}:
                                                                                                                                              match rest12:
                                                                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                                                                case Index.NextIndex{rest11}:
                                                                                                                                                  match rest11:
                                                                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                                                                    case Index.NextIndex{rest10}:
                                                                                                                                                      match rest10:
                                                                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                                                                        case Index.NextIndex{rest9}:
                                                                                                                                                          match rest9:
                                                                                                                                                            case Index.ZeroIndex{}: {==}
                                                                                                                                                            case Index.NextIndex{rest8}:
                                                                                                                                                              match rest8:
                                                                                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                                                                                case Index.NextIndex{rest7}:
                                                                                                                                                                  match rest7:
                                                                                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                                                                                    case Index.NextIndex{rest6}:
                                                                                                                                                                      match rest6:
                                                                                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                                                                                        case Index.NextIndex{rest5}:
                                                                                                                                                                          match rest5:
                                                                                                                                                                            case Index.ZeroIndex{}: {==}
                                                                                                                                                                            case Index.NextIndex{rest4}:
                                                                                                                                                                              match rest4:
                                                                                                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                                                                                                case Index.NextIndex{rest3}:
                                                                                                                                                                                  match rest3:
                                                                                                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                                                                                                    case Index.NextIndex{rest2}:
                                                                                                                                                                                      match rest2:
                                                                                                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                                                                                                        case Index.NextIndex{rest1}:
                                                                                                                                                                                          match rest1:

# [proof->req~formalcd-metamodel-self-instance~1]
def position_position_index(+p: Position) -> {position(position_index(p)) == p : Position}:
  match p:
    case Position{d,i}:
      match d:
        case Declarations.PredefStrIn{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.ClassIn{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.MapIn{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredefIn{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.SingIn{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.DomIn{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.InclIn{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.NameSet{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredefNameSet{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.SoSet{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.TaSet{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredSet{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.NameTotal{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.NameSingle{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredefNameTotal{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredefNameSingle{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.SoTotal{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.SoSingle{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.TaTotal{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.TaSingle{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.ArgsTotal{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredTotal{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.PredSingle{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest1}:
              match rest1:
        case Declarations.ClassifiersCover{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest2}:
              match rest2:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{rest1}:
                  match rest1:
        case Declarations.ClassifiersDisjoint{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest2}:
              match rest2:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{rest1}:
                  match rest1:
        case Declarations.PredefinedCover{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest2}:
              match rest2:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{rest1}:
                  match rest1:
        case Declarations.PredefinedDisjoint{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest2}:
              match rest2:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{rest1}:
                  match rest1:
        case Declarations.LiteralKey{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest2}:
              match rest2:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{rest1}:
                  match rest1:
        case Declarations.Nd{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest9}:
              match rest9:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{rest8}:
                  match rest8:
                    case Index.ZeroIndex{}: {==}
                    case Index.NextIndex{rest7}:
                      match rest7:
                        case Index.ZeroIndex{}: {==}
                        case Index.NextIndex{rest6}:
                          match rest6:
                            case Index.ZeroIndex{}: {==}
                            case Index.NextIndex{rest5}:
                              match rest5:
                                case Index.ZeroIndex{}: {==}
                                case Index.NextIndex{rest4}:
                                  match rest4:
                                    case Index.ZeroIndex{}: {==}
                                    case Index.NextIndex{rest3}:
                                      match rest3:
                                        case Index.ZeroIndex{}: {==}
                                        case Index.NextIndex{rest2}:
                                          match rest2:
                                            case Index.ZeroIndex{}: {==}
                                            case Index.NextIndex{rest1}:
                                              match rest1:
        case Declarations.Ad{}:
          match i:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest4}:
              match rest4:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{rest3}:
                  match rest3:
                    case Index.ZeroIndex{}: {==}
                    case Index.NextIndex{rest2}:
                      match rest2:
                        case Index.ZeroIndex{}: {==}
                        case Index.NextIndex{rest1}:
                          match rest1:

# Complete finite presentations of the actual returned semantic carriers.
# [impl->req~formalcd-metamodel-self-instance~1]
def argument(i: Index.At(46n)) -> Carriers.ArgumentCarrier():
  from_position(position(i))

def argument_index(h: Carriers.ArgumentCarrier()) -> Index.At(46n):
  position_index(to_position(h))

# [proof->req~formalcd-metamodel-self-instance~1]
def argument_index_argument(+i: Index.At(46n)) -> {argument_index(argument(i)) == i : Index.At(46n)}:
  Equal.trans(Index.At(46n),argument_index(argument(i)),position_index(position(i)),i,
    Equal.cong(Position,Index.At(46n),position_index,to_position(from_position(position(i))),position(i),position_from(position(i))),
    position_index_position(i))

# [proof->req~formalcd-metamodel-self-instance~1]
def argument_argument_index(+h: Carriers.ArgumentCarrier()) -> {argument(argument_index(h)) == h : Carriers.ArgumentCarrier()}:
  Equal.trans(Carriers.ArgumentCarrier(),argument(argument_index(h)),from_position(to_position(h)),h,
    Equal.cong(Position,Carriers.ArgumentCarrier(),from_position,position(position_index(to_position(h))),to_position(h),position_position_index(to_position(h))),
    from_position_roundtrip(h))

# Executable lists contain those same complete original carriers. The inverse
# laws above establish the cardinalities independently of list-length checks.
def formula_list(ds: List<&2,Declarations.Declaration>) -> List<&2,Carriers.FormulaCarrier()>:
  match ds:
    case []: []
    case d <> rest: Vertex.Box{d} <> formula_list(rest)

def argument_list(hs: List<&2,Enumeration.Occurrence>) -> List<&2,Carriers.ArgumentCarrier()>:
  match hs:
    case []: []
    case h <> rest: Carriers.from_occurrence(h) <> argument_list(rest)

def formulas() -> List<&2,Carriers.FormulaCarrier()>:
  formula_list(Enumeration.declarations())

def arguments() -> List<&2,Carriers.ArgumentCarrier()>:
  argument_list(Enumeration.arguments())

def formula_count() -> Nat:
  List.length(&2,Carriers.FormulaCarrier(),formulas())

def argument_count() -> Nat:
  List.length(&2,Carriers.ArgumentCarrier(),arguments())

# [proof->req~formalcd-metamodel-self-instance~1]
def thirty_formulas() -> {formula_count() == 30n : Nat}:
  {==}

# [proof->req~formalcd-metamodel-self-instance~1]
def forty_six_arguments() -> {argument_count() == 46n : Nat}:
  {==}

# [proof->req~formalcd-metamodel-self-instance~1]
def argument_surjective(+h: Carriers.ArgumentCarrier()) -> &i: Index.At(46n) -> {argument(i) == h : Carriers.ArgumentCarrier()}:
  (argument_index(h),argument_argument_index(h))

# [proof->req~formalcd-formula-identity~1]
def argument_injective(+i: Index.At(46n),+j: Index.At(46n),same: {argument(i) == argument(j) : Carriers.ArgumentCarrier()}) -> {i == j : Index.At(46n)}:
  Equal.trans(Index.At(46n),i,argument_index(argument(j)),j,
    Equal.trans(Index.At(46n),i,argument_index(argument(i)),argument_index(argument(j)),
      Equal.sym(Index.At(46n),argument_index(argument(i)),i,argument_index_argument(i)),
      Equal.cong(Carriers.ArgumentCarrier(),Index.At(46n),argument_index,argument(i),argument(j),same)),
    argument_index_argument(j))

# The executable inventory lookup returns the same actual carrier elements as
# the exact finite presentation, including their original repeated positions.
# [proof->req~formalcd-metamodel-self-instance~1]
def formula_at(+i: Index.At(30n)) -> {List.get(&2,Carriers.FormulaCarrier(),formulas(),Index.value(30n,i)) == Some{Carriers.formula(i)} : Maybe<&2,Carriers.FormulaCarrier()>}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{rest30}:
      match rest30:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{rest29}:
          match rest29:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest28}:
              match rest28:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{rest27}:
                  match rest27:
                    case Index.ZeroIndex{}: {==}
                    case Index.NextIndex{rest26}:
                      match rest26:
                        case Index.ZeroIndex{}: {==}
                        case Index.NextIndex{rest25}:
                          match rest25:
                            case Index.ZeroIndex{}: {==}
                            case Index.NextIndex{rest24}:
                              match rest24:
                                case Index.ZeroIndex{}: {==}
                                case Index.NextIndex{rest23}:
                                  match rest23:
                                    case Index.ZeroIndex{}: {==}
                                    case Index.NextIndex{rest22}:
                                      match rest22:
                                        case Index.ZeroIndex{}: {==}
                                        case Index.NextIndex{rest21}:
                                          match rest21:
                                            case Index.ZeroIndex{}: {==}
                                            case Index.NextIndex{rest20}:
                                              match rest20:
                                                case Index.ZeroIndex{}: {==}
                                                case Index.NextIndex{rest19}:
                                                  match rest19:
                                                    case Index.ZeroIndex{}: {==}
                                                    case Index.NextIndex{rest18}:
                                                      match rest18:
                                                        case Index.ZeroIndex{}: {==}
                                                        case Index.NextIndex{rest17}:
                                                          match rest17:
                                                            case Index.ZeroIndex{}: {==}
                                                            case Index.NextIndex{rest16}:
                                                              match rest16:
                                                                case Index.ZeroIndex{}: {==}
                                                                case Index.NextIndex{rest15}:
                                                                  match rest15:
                                                                    case Index.ZeroIndex{}: {==}
                                                                    case Index.NextIndex{rest14}:
                                                                      match rest14:
                                                                        case Index.ZeroIndex{}: {==}
                                                                        case Index.NextIndex{rest13}:
                                                                          match rest13:
                                                                            case Index.ZeroIndex{}: {==}
                                                                            case Index.NextIndex{rest12}:
                                                                              match rest12:
                                                                                case Index.ZeroIndex{}: {==}
                                                                                case Index.NextIndex{rest11}:
                                                                                  match rest11:
                                                                                    case Index.ZeroIndex{}: {==}
                                                                                    case Index.NextIndex{rest10}:
                                                                                      match rest10:
                                                                                        case Index.ZeroIndex{}: {==}
                                                                                        case Index.NextIndex{rest9}:
                                                                                          match rest9:
                                                                                            case Index.ZeroIndex{}: {==}
                                                                                            case Index.NextIndex{rest8}:
                                                                                              match rest8:
                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                case Index.NextIndex{rest7}:
                                                                                                  match rest7:
                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                    case Index.NextIndex{rest6}:
                                                                                                      match rest6:
                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                        case Index.NextIndex{rest5}:
                                                                                                          match rest5:
                                                                                                            case Index.ZeroIndex{}: {==}
                                                                                                            case Index.NextIndex{rest4}:
                                                                                                              match rest4:
                                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                                case Index.NextIndex{rest3}:
                                                                                                                  match rest3:
                                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                                    case Index.NextIndex{rest2}:
                                                                                                                      match rest2:
                                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                                        case Index.NextIndex{rest1}:
                                                                                                                          match rest1:

# [proof->req~formalcd-metamodel-self-instance~1]
def argument_at(+i: Index.At(46n)) -> {List.get(&2,Carriers.ArgumentCarrier(),arguments(),Index.value(46n,i)) == Some{argument(i)} : Maybe<&2,Carriers.ArgumentCarrier()>}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{rest46}:
      match rest46:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{rest45}:
          match rest45:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{rest44}:
              match rest44:
                case Index.ZeroIndex{}: {==}
                case Index.NextIndex{rest43}:
                  match rest43:
                    case Index.ZeroIndex{}: {==}
                    case Index.NextIndex{rest42}:
                      match rest42:
                        case Index.ZeroIndex{}: {==}
                        case Index.NextIndex{rest41}:
                          match rest41:
                            case Index.ZeroIndex{}: {==}
                            case Index.NextIndex{rest40}:
                              match rest40:
                                case Index.ZeroIndex{}: {==}
                                case Index.NextIndex{rest39}:
                                  match rest39:
                                    case Index.ZeroIndex{}: {==}
                                    case Index.NextIndex{rest38}:
                                      match rest38:
                                        case Index.ZeroIndex{}: {==}
                                        case Index.NextIndex{rest37}:
                                          match rest37:
                                            case Index.ZeroIndex{}: {==}
                                            case Index.NextIndex{rest36}:
                                              match rest36:
                                                case Index.ZeroIndex{}: {==}
                                                case Index.NextIndex{rest35}:
                                                  match rest35:
                                                    case Index.ZeroIndex{}: {==}
                                                    case Index.NextIndex{rest34}:
                                                      match rest34:
                                                        case Index.ZeroIndex{}: {==}
                                                        case Index.NextIndex{rest33}:
                                                          match rest33:
                                                            case Index.ZeroIndex{}: {==}
                                                            case Index.NextIndex{rest32}:
                                                              match rest32:
                                                                case Index.ZeroIndex{}: {==}
                                                                case Index.NextIndex{rest31}:
                                                                  match rest31:
                                                                    case Index.ZeroIndex{}: {==}
                                                                    case Index.NextIndex{rest30}:
                                                                      match rest30:
                                                                        case Index.ZeroIndex{}: {==}
                                                                        case Index.NextIndex{rest29}:
                                                                          match rest29:
                                                                            case Index.ZeroIndex{}: {==}
                                                                            case Index.NextIndex{rest28}:
                                                                              match rest28:
                                                                                case Index.ZeroIndex{}: {==}
                                                                                case Index.NextIndex{rest27}:
                                                                                  match rest27:
                                                                                    case Index.ZeroIndex{}: {==}
                                                                                    case Index.NextIndex{rest26}:
                                                                                      match rest26:
                                                                                        case Index.ZeroIndex{}: {==}
                                                                                        case Index.NextIndex{rest25}:
                                                                                          match rest25:
                                                                                            case Index.ZeroIndex{}: {==}
                                                                                            case Index.NextIndex{rest24}:
                                                                                              match rest24:
                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                case Index.NextIndex{rest23}:
                                                                                                  match rest23:
                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                    case Index.NextIndex{rest22}:
                                                                                                      match rest22:
                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                        case Index.NextIndex{rest21}:
                                                                                                          match rest21:
                                                                                                            case Index.ZeroIndex{}: {==}
                                                                                                            case Index.NextIndex{rest20}:
                                                                                                              match rest20:
                                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                                case Index.NextIndex{rest19}:
                                                                                                                  match rest19:
                                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                                    case Index.NextIndex{rest18}:
                                                                                                                      match rest18:
                                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                                        case Index.NextIndex{rest17}:
                                                                                                                          match rest17:
                                                                                                                            case Index.ZeroIndex{}: {==}
                                                                                                                            case Index.NextIndex{rest16}:
                                                                                                                              match rest16:
                                                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                                                case Index.NextIndex{rest15}:
                                                                                                                                  match rest15:
                                                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                                                    case Index.NextIndex{rest14}:
                                                                                                                                      match rest14:
                                                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                                                        case Index.NextIndex{rest13}:
                                                                                                                                          match rest13:
                                                                                                                                            case Index.ZeroIndex{}: {==}
                                                                                                                                            case Index.NextIndex{rest12}:
                                                                                                                                              match rest12:
                                                                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                                                                case Index.NextIndex{rest11}:
                                                                                                                                                  match rest11:
                                                                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                                                                    case Index.NextIndex{rest10}:
                                                                                                                                                      match rest10:
                                                                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                                                                        case Index.NextIndex{rest9}:
                                                                                                                                                          match rest9:
                                                                                                                                                            case Index.ZeroIndex{}: {==}
                                                                                                                                                            case Index.NextIndex{rest8}:
                                                                                                                                                              match rest8:
                                                                                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                                                                                case Index.NextIndex{rest7}:
                                                                                                                                                                  match rest7:
                                                                                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                                                                                    case Index.NextIndex{rest6}:
                                                                                                                                                                      match rest6:
                                                                                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                                                                                        case Index.NextIndex{rest5}:
                                                                                                                                                                          match rest5:
                                                                                                                                                                            case Index.ZeroIndex{}: {==}
                                                                                                                                                                            case Index.NextIndex{rest4}:
                                                                                                                                                                              match rest4:
                                                                                                                                                                                case Index.ZeroIndex{}: {==}
                                                                                                                                                                                case Index.NextIndex{rest3}:
                                                                                                                                                                                  match rest3:
                                                                                                                                                                                    case Index.ZeroIndex{}: {==}
                                                                                                                                                                                    case Index.NextIndex{rest2}:
                                                                                                                                                                                      match rest2:
                                                                                                                                                                                        case Index.ZeroIndex{}: {==}
                                                                                                                                                                                        case Index.NextIndex{rest1}:
                                                                                                                                                                                          match rest1:
