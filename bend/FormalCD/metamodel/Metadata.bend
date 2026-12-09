import Base
import ./Shape.bend as Shape
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic

# Figure 21c marks the SING metaclass as singleton; this syntax registry
# supplies no concrete domain for String, PredefStr or Signature.
# [impl->req~formalcd-metamodel-shape~1]
def canonical_name() -> Name.Name:
  Name.Name{"SING",{==}}

def registry() -> Metadata.Registry<Unit>:
  Metadata.Registry{Fn.Code{i => canonical_name()},Fn.Code{i => Metadata.Singleton{}}}

def class_name(v: Shape.Node) -> Name.Name:
  match v:
    case Shape.Classifier{}: Name.Name{"Classifier",{==}}
    case Shape.Class{}: Name.Name{"Class",{==}}
    case Shape.Map{}: Name.Name{"Map",{==}}
    case Shape.Incl{}: Name.Name{"Incl",{==}}
    case Shape.Predef{}: Name.Name{"Predef",{==}}
    case Shape.Sing{}: Name.Name{"SING",{==}}
    case Shape.Dom{}: Name.Name{"Dom",{==}}
    case Shape.StringClass{}: Name.Name{"String",{==}}
    case Shape.PredefStr{}: Name.Name{"PredefStr",{==}}
    case Shape.Formula{}: Name.Name{"Formula",{==}}
    case Shape.Signature{}: Name.Name{"Signature",{==}}

def predefined(v: Shape.Node) -> Metadata.Annotation<Unit>:
  match v:
    case Shape.Classifier{}: Metadata.NoPredefined{}
    case Shape.Class{}: Metadata.NoPredefined{}
    case Shape.Map{}: Metadata.NoPredefined{}
    case Shape.Incl{}: Metadata.NoPredefined{}
    case Shape.Predef{}: Metadata.NoPredefined{}
    case Shape.Sing{}: Metadata.Predefined{Unit{}}
    case Shape.Dom{}: Metadata.NoPredefined{}
    case Shape.StringClass{}: Metadata.NoPredefined{}
    case Shape.PredefStr{}: Metadata.NoPredefined{}
    case Shape.Formula{}: Metadata.NoPredefined{}
    case Shape.Signature{}: Metadata.NoPredefined{}

def map_name(e: Shape.Edge) -> Name.Name:
  match e:
    case Shape.PredefStrIn{}: Name.Name{"isA",{==}}
    case Shape.ClassIn{}: Name.Name{"isA",{==}}
    case Shape.MapIn{}: Name.Name{"isA",{==}}
    case Shape.PredefIn{}: Name.Name{"isA",{==}}
    case Shape.SingIn{}: Name.Name{"isA",{==}}
    case Shape.DomIn{}: Name.Name{"isA",{==}}
    case Shape.InclIn{}: Name.Name{"isA",{==}}
    case Shape.Name{}: Name.Name{"name",{==}}
    case Shape.PredefName{}: Name.Name{"name",{==}}
    case Shape.So{}: Name.Name{"so",{==}}
    case Shape.Ta{}: Name.Name{"ta",{==}}
    case Shape.Args{}: Name.Name{"args",{==}}
    case Shape.Pred{}: Name.Name{"pred",{==}}

def mode(e: Shape.Edge) -> Metadata.Mode:
  match e:
    case Shape.PredefStrIn{}: Metadata.Inclusion{}
    case Shape.ClassIn{}: Metadata.Inclusion{}
    case Shape.MapIn{}: Metadata.Inclusion{}
    case Shape.PredefIn{}: Metadata.Inclusion{}
    case Shape.SingIn{}: Metadata.Inclusion{}
    case Shape.DomIn{}: Metadata.Inclusion{}
    case Shape.InclIn{}: Metadata.Inclusion{}
    case Shape.Name{}: Metadata.Ordinary{}
    case Shape.PredefName{}: Metadata.Ordinary{}
    case Shape.So{}: Metadata.Ordinary{}
    case Shape.Ta{}: Metadata.Ordinary{}
    case Shape.Args{}: Metadata.Bag{}
    case Shape.Pred{}: Metadata.Ordinary{}

def code() -> Metadata.Code<Shape.Node,Shape.Edge,Unit>:
  Metadata.Code{Fn.Code{class_name},Fn.Code{map_name},Fn.Code{predefined},Fn.Code{mode}}

def has_predefined(a: Metadata.Annotation<Unit>) -> Bool:
  match a:
    case Metadata.NoPredefined{}: False{}
    case Metadata.Predefined{i}: True{}

def no_some(+i: Unit, h: {Metadata.NoPredefined{} == Metadata.Predefined{i} : Metadata.Annotation<Unit>}) -> Empty:
  Logic.false_true(Equal.cong(Metadata.Annotation<Unit>,Bool,has_predefined,Metadata.NoPredefined{},Metadata.Predefined{i},h))

def some_no(h: {Metadata.Predefined{Unit{}} == Metadata.NoPredefined{} : Metadata.Annotation<Unit>}) -> Empty:
  no_some(Unit{},Equal.sym(Metadata.Annotation<Unit>,Metadata.Predefined{Unit{}},Metadata.NoPredefined{},h))

def canonical(+v: Shape.Node, +i: Unit, h: {predefined(v) == Metadata.Predefined{i} : Metadata.Annotation<Unit>}) -> Name.Same(class_name(v),canonical_name()):
  match v:
    case Shape.Classifier{}: Logic.absurd(Name.Same(class_name(Shape.Classifier{}),canonical_name()),no_some(i,h))
    case Shape.Class{}: Logic.absurd(Name.Same(class_name(Shape.Class{}),canonical_name()),no_some(i,h))
    case Shape.Map{}: Logic.absurd(Name.Same(class_name(Shape.Map{}),canonical_name()),no_some(i,h))
    case Shape.Incl{}: Logic.absurd(Name.Same(class_name(Shape.Incl{}),canonical_name()),no_some(i,h))
    case Shape.Predef{}: Logic.absurd(Name.Same(class_name(Shape.Predef{}),canonical_name()),no_some(i,h))
    case Shape.Sing{}: {==}
    case Shape.Dom{}: Logic.absurd(Name.Same(class_name(Shape.Dom{}),canonical_name()),no_some(i,h))
    case Shape.StringClass{}: Logic.absurd(Name.Same(class_name(Shape.StringClass{}),canonical_name()),no_some(i,h))
    case Shape.PredefStr{}: Logic.absurd(Name.Same(class_name(Shape.PredefStr{}),canonical_name()),no_some(i,h))
    case Shape.Formula{}: Logic.absurd(Name.Same(class_name(Shape.Formula{}),canonical_name()),no_some(i,h))
    case Shape.Signature{}: Logic.absurd(Name.Same(class_name(Shape.Signature{}),canonical_name()),no_some(i,h))

def unreserved(+v: Shape.Node, h: {predefined(v) == Metadata.NoPredefined{} : Metadata.Annotation<Unit>}, +i: Unit,
               eq: Name.Same(canonical_name(),class_name(v))) -> Empty:
  match v:
    case Shape.Classifier{}: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("SING"),"SING","Classifier",eq)))
    case Shape.Class{}: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("SING"),"SING","Class",eq)))
    case Shape.Map{}: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("SING"),"SING","Map",eq)))
    case Shape.Incl{}: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("SING"),"SING","Incl",eq)))
    case Shape.Predef{}: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("SING"),"SING","Predef",eq)))
    case Shape.Sing{}: some_no(h)
    case Shape.Dom{}: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("SING"),"SING","Dom",eq)))
    case Shape.StringClass{}: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("SING"),"SING","String",eq)))
    case Shape.PredefStr{}: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("SING"),"SING","PredefStr",eq)))
    case Shape.Formula{}: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("SING"),"SING","Formula",eq)))
    case Shape.Signature{}: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("SING"),"SING","Signature",eq)))

def selected(+v: Shape.Node, +i: Unit, h: {predefined(v) == Metadata.Predefined{i} : Metadata.Annotation<Unit>}) -> {v == Shape.Sing{} : Shape.Node}:
  match v:
    case Shape.Classifier{}: Logic.absurd({Shape.Classifier{} == Shape.Sing{} : Shape.Node},no_some(i,h))
    case Shape.Class{}: Logic.absurd({Shape.Class{} == Shape.Sing{} : Shape.Node},no_some(i,h))
    case Shape.Map{}: Logic.absurd({Shape.Map{} == Shape.Sing{} : Shape.Node},no_some(i,h))
    case Shape.Incl{}: Logic.absurd({Shape.Incl{} == Shape.Sing{} : Shape.Node},no_some(i,h))
    case Shape.Predef{}: Logic.absurd({Shape.Predef{} == Shape.Sing{} : Shape.Node},no_some(i,h))
    case Shape.Sing{}: {==}
    case Shape.Dom{}: Logic.absurd({Shape.Dom{} == Shape.Sing{} : Shape.Node},no_some(i,h))
    case Shape.StringClass{}: Logic.absurd({Shape.StringClass{} == Shape.Sing{} : Shape.Node},no_some(i,h))
    case Shape.PredefStr{}: Logic.absurd({Shape.PredefStr{} == Shape.Sing{} : Shape.Node},no_some(i,h))
    case Shape.Formula{}: Logic.absurd({Shape.Formula{} == Shape.Sing{} : Shape.Node},no_some(i,h))
    case Shape.Signature{}: Logic.absurd({Shape.Signature{} == Shape.Sing{} : Shape.Node},no_some(i,h))

def unique(+v: Shape.Node, +w: Shape.Node, +i: Unit,
           hv: {predefined(v) == Metadata.Predefined{i} : Metadata.Annotation<Unit>},
           hw: {predefined(w) == Metadata.Predefined{i} : Metadata.Annotation<Unit>}) -> {v == w : Shape.Node}:
  Equal.trans(Shape.Node,v,Shape.Sing{},w,selected(v,i,hv),Equal.sym(Shape.Node,w,Shape.Sing{},selected(w,i,hw)))

def is_inclusion(m: Metadata.Mode) -> Bool:
  match m:
    case Metadata.Inclusion{}: True{}
    case Metadata.Ordinary{}: False{}
    case Metadata.Bag{}: False{}

def inclusion_name(+e: Shape.Edge, h: {mode(e) == Metadata.Inclusion{} : Metadata.Mode}) -> Name.Same(map_name(e),Name.inclusion()):
  match e:
    case Shape.PredefStrIn{}: {==}
    case Shape.ClassIn{}: {==}
    case Shape.MapIn{}: {==}
    case Shape.PredefIn{}: {==}
    case Shape.SingIn{}: {==}
    case Shape.DomIn{}: {==}
    case Shape.InclIn{}: {==}
    case Shape.Name{}: Logic.absurd(Name.Same(map_name(Shape.Name{}),Name.inclusion()),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},h)))
    case Shape.PredefName{}: Logic.absurd(Name.Same(map_name(Shape.PredefName{}),Name.inclusion()),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},h)))
    case Shape.So{}: Logic.absurd(Name.Same(map_name(Shape.So{}),Name.inclusion()),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},h)))
    case Shape.Ta{}: Logic.absurd(Name.Same(map_name(Shape.Ta{}),Name.inclusion()),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},h)))
    case Shape.Args{}: Logic.absurd(Name.Same(map_name(Shape.Args{}),Name.inclusion()),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Bag{},Metadata.Inclusion{},h)))
    case Shape.Pred{}: Logic.absurd(Name.Same(map_name(Shape.Pred{}),Name.inclusion()),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},h)))

# [proof->req~formalcd-metamodel-shape~1]
def naming() -> Metadata.Naming<Shape.Node,Shape.Edge,Unit,registry(),code()>:
  Metadata.Naming{canonical,unreserved,unique,inclusion_name}

def live() -> Metadata.Live(Shape.Node,Shape.Edge,Unit,code()):
  ((v => (class_name(v),{==}),e => (map_name(e),{==})),(v => (predefined(v),{==}),e => (mode(e),{==})))
