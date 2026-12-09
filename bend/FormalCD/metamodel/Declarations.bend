import Base
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta
import ./Bindings.bend as Bindings
import ./Candidate.bend as Candidate
import ../structure/Arrow.bend as Arrow
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as FormulaEquality
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Graph.bend as Graph

# SoSyM Figure 21c: one authoritative, exact effective declaration bank.
# [impl->req~formalcd-metamodel-shape~1]
type Declaration is Data:
  PredefStrIn{}
  ClassIn{}
  MapIn{}
  PredefIn{}
  SingIn{}
  DomIn{}
  InclIn{}
  NameSet{}
  PredefNameSet{}
  SoSet{}
  TaSet{}
  PredSet{}
  NameTotal{}
  NameSingle{}
  PredefNameTotal{}
  PredefNameSingle{}
  SoTotal{}
  SoSingle{}
  TaTotal{}
  TaSingle{}
  ArgsTotal{}
  PredTotal{}
  PredSingle{}
  ClassifiersCover{}
  ClassifiersDisjoint{}
  PredefinedCover{}
  PredefinedDisjoint{}
  LiteralKey{}
  Nd{}
  Ad{}

def args_formula(selected: Bool) -> Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>:
  match selected:
    case True{}: Formula.Formula{Inl{Builtin.Total{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Args{})}
    case False{}: Formula.Formula{Inl{Builtin.SetValued{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Args{})}

def args_valid(+selected: Bool) -> Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),args_formula(selected)):
  match selected:
    case True{}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),Shape.Args{},Shape.valid())
    case False{}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),Shape.Args{},Shape.valid())

def declaration(d: Declaration) -> Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>:
  match d:
    case PredefStrIn{}: Formula.Formula{Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.PredefStrIn{})}
    case ClassIn{}: Formula.Formula{Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.ClassIn{})}
    case MapIn{}: Formula.Formula{Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.MapIn{})}
    case PredefIn{}: Formula.Formula{Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.PredefIn{})}
    case SingIn{}: Formula.Formula{Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.SingIn{})}
    case DomIn{}: Formula.Formula{Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.DomIn{})}
    case InclIn{}: Formula.Formula{Inl{Builtin.Inclusion{}},Arrow.inclusion(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.InclIn{})}
    case NameSet{}: Formula.Formula{Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Name{})}
    case PredefNameSet{}: Formula.Formula{Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.PredefName{})}
    case SoSet{}: Formula.Formula{Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.So{})}
    case TaSet{}: Formula.Formula{Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Ta{})}
    case PredSet{}: Formula.Formula{Inl{Builtin.SetValued{}},Arrow.set_valued(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Pred{})}
    case NameTotal{}: Formula.Formula{Inl{Builtin.Total{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Name{})}
    case NameSingle{}: Formula.Formula{Inl{Builtin.SingleValued{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Name{})}
    case PredefNameTotal{}: Formula.Formula{Inl{Builtin.Total{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.PredefName{})}
    case PredefNameSingle{}: Formula.Formula{Inl{Builtin.SingleValued{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.PredefName{})}
    case SoTotal{}: Formula.Formula{Inl{Builtin.Total{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.So{})}
    case SoSingle{}: Formula.Formula{Inl{Builtin.SingleValued{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.So{})}
    case TaTotal{}: Formula.Formula{Inl{Builtin.Total{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Ta{})}
    case TaSingle{}: Formula.Formula{Inl{Builtin.SingleValued{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Ta{})}
    case ArgsTotal{}: args_formula(Candidate.total())
    case PredTotal{}: Formula.Formula{Inl{Builtin.Total{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Pred{})}
    case PredSingle{}: Formula.Formula{Inl{Builtin.SingleValued{}},Arrow.binding(Shape.Node,Shape.Edge,Shape.shape(),Shape.Pred{})}
    case ClassifiersCover{}: Formula.Formula{Inl{Builtin.Cover{2n}},Bindings.classifiers()}
    case ClassifiersDisjoint{}: Formula.Formula{Inl{Builtin.Disjoint{2n}},Bindings.classifiers()}
    case PredefinedCover{}: Formula.Formula{Inl{Builtin.Cover{2n}},Bindings.predefined()}
    case PredefinedDisjoint{}: Formula.Formula{Inl{Builtin.Disjoint{2n}},Bindings.predefined()}
    case LiteralKey{}: Formula.Formula{Inl{Builtin.KeyFamily{2n}},Bindings.key()}
    case Nd{}: Meta.nd()
    case Ad{}: Meta.ad()

# [proof->req~formalcd-metamodel-shape~1]
def valid(+d: Declaration) -> Formula.Valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Shape.Node,Shape.Edge,Shape.shape(),declaration(d)):
  match d:
    case PredefStrIn{}: Arrow.inclusion_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.PredefStrIn{},Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.Inclusion{}),Shape.valid())
    case ClassIn{}: Arrow.inclusion_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.ClassIn{},Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.Inclusion{}),Shape.valid())
    case MapIn{}: Arrow.inclusion_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.MapIn{},Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.Inclusion{}),Shape.valid())
    case PredefIn{}: Arrow.inclusion_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.PredefIn{},Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.Inclusion{}),Shape.valid())
    case SingIn{}: Arrow.inclusion_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.SingIn{},Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.Inclusion{}),Shape.valid())
    case DomIn{}: Arrow.inclusion_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.DomIn{},Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.Inclusion{}),Shape.valid())
    case InclIn{}: Arrow.inclusion_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.InclIn{},Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.Inclusion{}),Shape.valid())
    case NameSet{}: Arrow.set_valued_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Name{},Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.SetValued{}),Shape.valid())
    case PredefNameSet{}: Arrow.set_valued_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.PredefName{},Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.SetValued{}),Shape.valid())
    case SoSet{}: Arrow.set_valued_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.So{},Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.SetValued{}),Shape.valid())
    case TaSet{}: Arrow.set_valued_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Ta{},Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.SetValued{}),Shape.valid())
    case PredSet{}: Arrow.set_valued_valid(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Extension.shape(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra()),Extension.include(Meta.Discipline),Shape.Node,Shape.Edge,Meta.code(),Shape.shape(),Shape.Pred{},Extension.at(Meta.Discipline,Meta.extra_vertices,Meta.extra_edges,Meta.extra(),Builtin.SetValued{}),Shape.valid())
    case NameTotal{}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),Shape.Name{},Shape.valid())
    case NameSingle{}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),Shape.Name{},Shape.valid())
    case PredefNameTotal{}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),Shape.PredefName{},Shape.valid())
    case PredefNameSingle{}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),Shape.PredefName{},Shape.valid())
    case SoTotal{}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),Shape.So{},Shape.valid())
    case SoSingle{}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),Shape.So{},Shape.valid())
    case TaTotal{}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),Shape.Ta{},Shape.valid())
    case TaSingle{}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),Shape.Ta{},Shape.valid())
    case ArgsTotal{}: args_valid(Candidate.total())
    case PredTotal{}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),Shape.Pred{},Shape.valid())
    case PredSingle{}: Arrow.valid(Shape.Node,Shape.Edge,Shape.shape(),Shape.Pred{},Shape.valid())
    case ClassifiersCover{}: Bindings.classifiers_valid()
    case ClassifiersDisjoint{}: Bindings.classifiers_valid()
    case PredefinedCover{}: Bindings.predefined_valid()
    case PredefinedDisjoint{}: Bindings.predefined_valid()
    case LiteralKey{}: Bindings.key_valid()
    case Nd{}: Meta.nd_valid()
    case Ad{}: Meta.ad_valid()

# Full formula equality retains the declared symbol and every vertex/arrow action.
type Entry<-formula: Formula.Code<Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge>> is Type:
  Member{+item: Declaration, same: Formula.Same(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,declaration(item),formula)}

def declarations(p: Meta.Symbol(), b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>) -> Type:
  Entry<Formula.Formula{p,b}>

# [proof->req~formalcd-metamodel-shape~1]
def indexed(+d: Declaration) -> Entry<declaration(d)>:
  Member{d,Formula.refl(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,declaration(d))}

def respects(+p: Meta.Symbol(), +b: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>, +c: Graph.Code<Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge>,
             same: Graph.Same(Extension.vertices(Meta.Discipline,Meta.extra_vertices)(p),Extension.edges(Meta.Discipline,Meta.extra_edges)(p),Shape.Node,Shape.Edge,b,c), mem: declarations(p,b)) -> declarations(p,c):
  match mem:
    case Member{d,original}:
      Member{d,FormulaEquality.trans(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,declaration(d),Formula.Formula{p,b},Formula.Formula{p,c},original,({==},same))}
