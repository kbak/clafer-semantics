import Base
import ./Arity.bend as Arity
import ../metamodel/Declarations.bend as Declarations
import ../metamodel/Shape.bend as Shape
import ../metamodel/Vocabulary.bend as Meta
import ../metamodel/Bindings.bend as Bindings
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/Extension.bend as Extension
import ../realization/Arguments.bend as Arguments
import ../realization/Conditions.bend as Conditions
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# SoSyM Figure 21c: a classifier for this fixed inventory's separating arrows.
# It is used only to prove separation, never to redefine literal argument bags.

def symbol_group(p: Meta.Symbol()) -> Nat:
  match p:
    case Inr{q}:
      match q:
        case Meta.Nd{}: 7n
        case Meta.Ad{}: 8n
    case Inl{q}:
      match q:
        case Builtin.Inverse{}: 9n
        case Builtin.Commutation{}: 9n
        case Builtin.KeyFamily{n}: 6n
        case Builtin.Cover{n}: 4n
        case Builtin.Disjoint{n}: 5n
        case Builtin.SetValued{}: 1n
        case Builtin.Total{}: 2n
        case Builtin.SingleValued{}: 3n
        case Builtin.Inclusion{}: 0n
        case Builtin.TargetMultiplicity{r}: 9n
        case Builtin.SourceMultiplicity{r}: 9n

def group(d: Declarations.Declaration) -> Nat:
  symbol_group(Arity.symbol(d))

def group0(e: Shape.Edge) -> Declarations.Declaration:
  match e:
    case Shape.PredefStrIn{}: Declarations.PredefStrIn{}
    case Shape.ClassIn{}: Declarations.ClassIn{}
    case Shape.MapIn{}: Declarations.MapIn{}
    case Shape.PredefIn{}: Declarations.PredefIn{}
    case Shape.SingIn{}: Declarations.SingIn{}
    case Shape.DomIn{}: Declarations.DomIn{}
    case Shape.InclIn{}: Declarations.InclIn{}
    case Shape.Name{}: Declarations.PredefStrIn{}
    case Shape.PredefName{}: Declarations.PredefStrIn{}
    case Shape.So{}: Declarations.PredefStrIn{}
    case Shape.Ta{}: Declarations.PredefStrIn{}
    case Shape.Args{}: Declarations.PredefStrIn{}
    case Shape.Pred{}: Declarations.PredefStrIn{}

def group1(e: Shape.Edge) -> Declarations.Declaration:
  match e:
    case Shape.PredefStrIn{}: Declarations.NameSet{}
    case Shape.ClassIn{}: Declarations.NameSet{}
    case Shape.MapIn{}: Declarations.NameSet{}
    case Shape.PredefIn{}: Declarations.NameSet{}
    case Shape.SingIn{}: Declarations.NameSet{}
    case Shape.DomIn{}: Declarations.NameSet{}
    case Shape.InclIn{}: Declarations.NameSet{}
    case Shape.Name{}: Declarations.NameSet{}
    case Shape.PredefName{}: Declarations.PredefNameSet{}
    case Shape.So{}: Declarations.SoSet{}
    case Shape.Ta{}: Declarations.TaSet{}
    case Shape.Args{}: Declarations.NameSet{}
    case Shape.Pred{}: Declarations.PredSet{}

def group2(e: Shape.Edge) -> Declarations.Declaration:
  match e:
    case Shape.PredefStrIn{}: Declarations.NameTotal{}
    case Shape.ClassIn{}: Declarations.NameTotal{}
    case Shape.MapIn{}: Declarations.NameTotal{}
    case Shape.PredefIn{}: Declarations.NameTotal{}
    case Shape.SingIn{}: Declarations.NameTotal{}
    case Shape.DomIn{}: Declarations.NameTotal{}
    case Shape.InclIn{}: Declarations.NameTotal{}
    case Shape.Name{}: Declarations.NameTotal{}
    case Shape.PredefName{}: Declarations.PredefNameTotal{}
    case Shape.So{}: Declarations.SoTotal{}
    case Shape.Ta{}: Declarations.TaTotal{}
    case Shape.Args{}: Declarations.ArgsTotal{}
    case Shape.Pred{}: Declarations.PredTotal{}

def group3(e: Shape.Edge) -> Declarations.Declaration:
  match e:
    case Shape.PredefStrIn{}: Declarations.NameSingle{}
    case Shape.ClassIn{}: Declarations.NameSingle{}
    case Shape.MapIn{}: Declarations.NameSingle{}
    case Shape.PredefIn{}: Declarations.NameSingle{}
    case Shape.SingIn{}: Declarations.NameSingle{}
    case Shape.DomIn{}: Declarations.NameSingle{}
    case Shape.InclIn{}: Declarations.NameSingle{}
    case Shape.Name{}: Declarations.NameSingle{}
    case Shape.PredefName{}: Declarations.PredefNameSingle{}
    case Shape.So{}: Declarations.SoSingle{}
    case Shape.Ta{}: Declarations.TaSingle{}
    case Shape.Args{}: Declarations.NameSingle{}
    case Shape.Pred{}: Declarations.PredSingle{}

def group4(e: Shape.Edge) -> Declarations.Declaration:
  match e:
    case Shape.PredefStrIn{}: Declarations.ClassifiersCover{}
    case Shape.ClassIn{}: Declarations.ClassifiersCover{}
    case Shape.MapIn{}: Declarations.ClassifiersCover{}
    case Shape.PredefIn{}: Declarations.ClassifiersCover{}
    case Shape.SingIn{}: Declarations.PredefinedCover{}
    case Shape.DomIn{}: Declarations.PredefinedCover{}
    case Shape.InclIn{}: Declarations.ClassifiersCover{}
    case Shape.Name{}: Declarations.ClassifiersCover{}
    case Shape.PredefName{}: Declarations.ClassifiersCover{}
    case Shape.So{}: Declarations.ClassifiersCover{}
    case Shape.Ta{}: Declarations.ClassifiersCover{}
    case Shape.Args{}: Declarations.ClassifiersCover{}
    case Shape.Pred{}: Declarations.ClassifiersCover{}

def group5(e: Shape.Edge) -> Declarations.Declaration:
  match e:
    case Shape.PredefStrIn{}: Declarations.ClassifiersDisjoint{}
    case Shape.ClassIn{}: Declarations.ClassifiersDisjoint{}
    case Shape.MapIn{}: Declarations.ClassifiersDisjoint{}
    case Shape.PredefIn{}: Declarations.ClassifiersDisjoint{}
    case Shape.SingIn{}: Declarations.PredefinedDisjoint{}
    case Shape.DomIn{}: Declarations.PredefinedDisjoint{}
    case Shape.InclIn{}: Declarations.ClassifiersDisjoint{}
    case Shape.Name{}: Declarations.ClassifiersDisjoint{}
    case Shape.PredefName{}: Declarations.ClassifiersDisjoint{}
    case Shape.So{}: Declarations.ClassifiersDisjoint{}
    case Shape.Ta{}: Declarations.ClassifiersDisjoint{}
    case Shape.Args{}: Declarations.ClassifiersDisjoint{}
    case Shape.Pred{}: Declarations.ClassifiersDisjoint{}

def classify(n: Nat, e: Shape.Edge) -> Declarations.Declaration:
  match n:
    case 0n: group0(e)
    case 1n+r0:
      match r0:
        case 0n: group1(e)
        case 1n+r1:
          match r1:
            case 0n: group2(e)
            case 1n+r2:
              match r2:
                case 0n: group3(e)
                case 1n+r3:
                  match r3:
                    case 0n: group4(e)
                    case 1n+r4:
                      match r4:
                        case 0n: group5(e)
                        case 1n+r5:
                          match r5:
                            case 0n: Declarations.LiteralKey{}
                            case 1n+r6:
                              match r6:
                                case 0n: Declarations.Nd{}
                                case 1n+r7:
                                  match r7:
                                    case 0n: Declarations.Ad{}
                                    case 1n+r8:
                                      Declarations.PredefStrIn{}

# [impl->req~formalcd-metamodel-self-instance~1]
def evaluate(d: Declarations.Declaration, i: Arity.Arrows(d)) -> Shape.Edge:
  match d:
    case Declarations.PredefStrIn{}: Shape.PredefStrIn{}
    case Declarations.ClassIn{}: Shape.ClassIn{}
    case Declarations.MapIn{}: Shape.MapIn{}
    case Declarations.PredefIn{}: Shape.PredefIn{}
    case Declarations.SingIn{}: Shape.SingIn{}
    case Declarations.DomIn{}: Shape.DomIn{}
    case Declarations.InclIn{}: Shape.InclIn{}
    case Declarations.NameSet{}: Shape.Name{}
    case Declarations.PredefNameSet{}: Shape.PredefName{}
    case Declarations.SoSet{}: Shape.So{}
    case Declarations.TaSet{}: Shape.Ta{}
    case Declarations.PredSet{}: Shape.Pred{}
    case Declarations.NameTotal{}: Shape.Name{}
    case Declarations.NameSingle{}: Shape.Name{}
    case Declarations.PredefNameTotal{}: Shape.PredefName{}
    case Declarations.PredefNameSingle{}: Shape.PredefName{}
    case Declarations.SoTotal{}: Shape.So{}
    case Declarations.SoSingle{}: Shape.So{}
    case Declarations.TaTotal{}: Shape.Ta{}
    case Declarations.TaSingle{}: Shape.Ta{}
    case Declarations.ArgsTotal{}: Shape.Args{}
    case Declarations.PredTotal{}: Shape.Pred{}
    case Declarations.PredSingle{}: Shape.Pred{}
    case Declarations.ClassifiersCover{}: Bindings.classifiers_edge(i)
    case Declarations.ClassifiersDisjoint{}: Bindings.classifiers_edge(i)
    case Declarations.PredefinedCover{}: Bindings.predefined_edge(i)
    case Declarations.PredefinedDisjoint{}: Bindings.predefined_edge(i)
    case Declarations.LiteralKey{}: Bindings.key_edge(i)
    case Declarations.Nd{}: Shape.name_edge(i)
    case Declarations.Ad{}: Shape.arity_edge(i)

# [proof->req~formalcd-metamodel-self-instance~1]
def classifies(+d: Declarations.Declaration, +i: Arity.Arrows(d)) -> {classify(group(d),evaluate(d,i)) == d : Declarations.Declaration}:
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
    case Declarations.ClassifiersCover{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}:
          match j:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{k}:
              match k:
    case Declarations.ClassifiersDisjoint{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}:
          match j:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{k}:
              match k:
    case Declarations.PredefinedCover{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}:
          match j:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{k}:
              match k:
    case Declarations.PredefinedDisjoint{}:
      match i:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{j}:
          match j:
            case Index.ZeroIndex{}: {==}
            case Index.NextIndex{k}:
              match k:
    case Declarations.LiteralKey{}: {==}
    case Declarations.Nd{}: {==}
    case Declarations.Ad{}: {==}

def first(+d: Declarations.Declaration) -> Arity.Arrows(d):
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
    case Declarations.ClassifiersCover{}: Index.ZeroIndex{}
    case Declarations.ClassifiersDisjoint{}: Index.ZeroIndex{}
    case Declarations.PredefinedCover{}: Index.ZeroIndex{}
    case Declarations.PredefinedDisjoint{}: Index.ZeroIndex{}
    case Declarations.LiteralKey{}: Index.ZeroIndex{}
    case Declarations.Nd{}: Shape.NName{}
    case Declarations.Ad{}: Shape.AArgs{}

# [proof->req~formalcd-metamodel-self-instance~1]
def supported() -> Conditions.Supported(Declarations.Declaration,Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.declaration):
  d => (first(d),Unit{})
