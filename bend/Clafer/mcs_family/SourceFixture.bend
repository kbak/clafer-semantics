import Base
import ./Family.bend as Family
import ./Reference.bend as Reference
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn

# An unbounded owner carrier, with a legal reference cycle and genuine
# inheritance. Only containment/super edges are constrained by rank.
def selected_reference(owner: Nat) -> Reference.Reference<Nat>:
  match owner:
    case 0n: Reference.Basic{}
    case 1n+n:
      match n:
        case 0n: Reference.Set{2n}
        case 1n+k:
          match k:
            case 0n: Reference.Set{1n}
            case 1n+tail: Reference.Basic{}

def selected_super(owner: Nat) -> Maybe<&2,Nat>:
  match owner:
    case 0n: None{}
    case 1n+n:
      match n:
        case 0n: None{}
        case 1n+k:
          match k:
            case 0n: Some{1n}
            case 1n+tail: None{}

def group() -> Syntax.GroupMultiplicity:
  Syntax.GroupMultiplicity{Some{Syntax.Opt{}},Syntax.Opt{}}

# [impl->req~clafer-mcs-disciplines~1]
# [impl->req~clafer-compile-group-data~1]
def row(owner: Nat) -> Family.Row<Nat>:
  match owner:
    case 0n:
      Family.Row{None{},Reference.Basic{},None{},Syntax.SyntheticRoot{},False{},Name.Name{"Sing",{==}},Defaults.one(),group()}
    case 1n+n:
      +child: Nat = 1n+n
      Family.Row{Some{0n},selected_reference(child),selected_super(child),Syntax.User{},False{},Name.Name{"same",{==}},Defaults.one(),group()}

def family() -> Family.Code<Nat>:
  Family.Code{0n,Fn.Code{row}}

# [proof->req~clafer-mcs-disciplines~1]
def live() -> Family.Live(Nat,family()):
  c => (row(c),{==})

# [proof->req~clafer-mcs-disciplines~1]
def cycle() -> (Family.ReferenceAt(Nat,family(),1n,Reference.Set{2n}) & Family.ReferenceAt(Nat,family(),2n,Reference.Set{1n})):
  ({==},{==})

# [proof->req~clafer-compile-group-data~1]
def group_retained(+owner: Nat) -> {Family.group(Nat,row(owner)) == group() : Syntax.GroupMultiplicity}:
  match owner:
    case 0n: {==}
    case 1n+n: {==}
