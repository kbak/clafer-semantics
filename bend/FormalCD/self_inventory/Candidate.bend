import Base
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/signature/Index.bend as Index

# A complete name-discipline arity, preserving every original arrow.
# [impl->req~formalcd-metamodel-self-instance~1]
def name(i: Index.At(9n)) -> Shape.NameEdge:
  match i:
    case Index.ZeroIndex{}: Shape.NPredefStrIn{}
    case Index.NextIndex{j9}:
      match j9:
        case Index.ZeroIndex{}: Shape.NClassIn{}
        case Index.NextIndex{j8}:
          match j8:
            case Index.ZeroIndex{}: Shape.NMapIn{}
            case Index.NextIndex{j7}:
              match j7:
                case Index.ZeroIndex{}: Shape.NPredefIn{}
                case Index.NextIndex{j6}:
                  match j6:
                    case Index.ZeroIndex{}: Shape.NSingIn{}
                    case Index.NextIndex{j5}:
                      match j5:
                        case Index.ZeroIndex{}: Shape.NDomIn{}
                        case Index.NextIndex{j4}:
                          match j4:
                            case Index.ZeroIndex{}: Shape.NInclIn{}
                            case Index.NextIndex{j3}:
                              match j3:
                                case Index.ZeroIndex{}: Shape.NName{}
                                case Index.NextIndex{j2}:
                                  match j2:
                                    case Index.ZeroIndex{}: Shape.NPredefName{}
                                    case Index.NextIndex{j1}:
                                      match j1:
