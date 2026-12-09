import Base
import ../vc/Shape.bend as VC
import ../vc/Graph.bend as Shape
import ../vc/Vocabulary.bend as Meta
import ./Bindings.bend as Bindings
import ./Candidate.bend as Candidate
import ../structure/Arrow.bend as Arrow
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as FormulaEquality
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Graph.bend as Graph

# SoSyM Figure 21b, PDF p.21: the complete effective declaration bank.
# [impl->req~formalcd-figure21-example~1]
type Declaration is Data:
  Disjoint{}
  Cover{}
  Inverse{}
  I1{}
  I2{}
  DisplayMult{}
  VersionMult{}
  ServerMult{}
  VCDeclaration{}
  VersionSet{}
  ServerSet{}
  DisplaySet{}

def declaration(d: Declaration) -> Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge>:
  match d:
    case Disjoint{}: Formula.Formula{Inl{Builtin.Disjoint{2n}},Bindings.inclusions()}
    case Cover{}: Formula.Formula{Inl{Builtin.Cover{2n}},Bindings.inclusions()}
    case Inverse{}: Formula.Formula{Inl{Builtin.Inverse{}},Bindings.opposite()}
    case I1{}: Formula.Formula{Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.I1{})}
    case I2{}: Formula.Formula{Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.I2{})}
    case DisplayMult{}: Formula.Formula{Inl{Builtin.TargetMultiplicity{Builtin.Range{0n,Builtin.Finite{5n}}}},Arrow.binding(VC.Node,Shape.Edge,Shape.shape(),Shape.Display{})}
    case VersionMult{}: Formula.Formula{Inl{Builtin.TargetMultiplicity{Builtin.Range{1n,Builtin.Finite{1n}}}},Arrow.binding(VC.Node,Shape.Edge,Shape.shape(),Shape.Version{})}
    case ServerMult{}: Formula.Formula{Inl{Builtin.TargetMultiplicity{Builtin.Range{Candidate.server_lower(),Builtin.Finite{1n}}}},Arrow.binding(VC.Node,Shape.Edge,Shape.shape(),Shape.Server{})}
    case VCDeclaration{}: Meta.formula()
    case VersionSet{}: Formula.Formula{Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Version{})}
    case ServerSet{}: Formula.Formula{Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Server{})}
    case DisplaySet{}: Formula.Formula{Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Display{})}

# [proof->req~formalcd-figure21-example~1]
def valid(+d: Declaration) -> Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),VC.Node,Shape.Edge,Shape.shape(),declaration(d)):
  match d:
    case Disjoint{}: Bindings.inclusions_valid()
    case Cover{}: Bindings.inclusions_valid()
    case Inverse{}: Bindings.opposite_valid()
    case I1{}: Arrow.inclusion_valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.I1{},Extension.at(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra(),Builtin.Inclusion{}),Shape.valid())
    case I2{}: Arrow.inclusion_valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.I2{},Extension.at(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra(),Builtin.Inclusion{}),Shape.valid())
    case DisplayMult{}: Arrow.valid(VC.Node,Shape.Edge,Shape.shape(),Shape.Display{},Shape.valid())
    case VersionMult{}: Arrow.valid(VC.Node,Shape.Edge,Shape.shape(),Shape.Version{},Shape.valid())
    case ServerMult{}: Arrow.valid(VC.Node,Shape.Edge,Shape.shape(),Shape.Server{},Shape.valid())
    case VCDeclaration{}: Meta.formula_valid()
    case VersionSet{}: Arrow.set_valued_valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Version{},Extension.at(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra(),Builtin.SetValued{}),Shape.valid())
    case ServerSet{}: Arrow.set_valued_valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Server{},Extension.at(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra(),Builtin.SetValued{}),Shape.valid())
    case DisplaySet{}: Arrow.set_valued_valid(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),Extension.shape(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra()),Extension.include(Meta.Extra),VC.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Display{},Extension.at(Meta.Extra,Meta.vertices,Meta.edges,Meta.extra(),Builtin.SetValued{}),Shape.valid())

# Full formula equality retains the declared symbol and every vertex/arrow action.
type Entry<-formula: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge>> is Type:
  Member{+item: Declaration, same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,declaration(item),formula)}

def declarations(p: Meta.Symbol(), b: Graph.Code<Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),VC.Node,Shape.Edge>) -> Type:
  Entry<Formula.Formula{p,b}>

# [proof->req~formalcd-figure21-example~1]
def indexed(+d: Declaration) -> Entry<declaration(d)>:
  Member{d,Formula.refl(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,declaration(d))}

def respects(+p: Meta.Symbol(), +b: Graph.Code<Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),VC.Node,Shape.Edge>, +c: Graph.Code<Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),VC.Node,Shape.Edge>,
             same: Graph.Same(Extension.vertices(Meta.Extra,Meta.vertices)(p),Extension.edges(Meta.Extra,Meta.edges)(p),VC.Node,Shape.Edge,b,c), mem: declarations(p,b)) -> declarations(p,c):
  match mem:
    case Member{d,original}:
      Member{d,FormulaEquality.trans(Meta.Symbol(),Extension.vertices(Meta.Extra,Meta.vertices),Extension.edges(Meta.Extra,Meta.edges),VC.Node,Shape.Edge,declaration(d),Formula.Formula{p,b},Formula.Formula{p,c},original,({==},same))}
