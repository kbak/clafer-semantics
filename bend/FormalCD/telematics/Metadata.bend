import Base
import ../vc/Shape.bend as VC
import ../vc/Graph.bend as Shape
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic

# Figure 21b / SoSyM §6.1.1–3: only Int is selected as a primitive.
# [impl->req~formalcd-figure21-example~1]
def canonical_name() -> Name.Name:
  Name.Name{"Int",{==}}

def registry() -> Metadata.Registry<Unit>:
  Metadata.Registry{Fn.Code{i => canonical_name()},Fn.Code{i => Metadata.Primitive{}}}

def class_name(v: VC.Node) -> Name.Name:
  match v:
    case VC.Comp{}: Name.Name{"Comp",{==}}
    case VC.ECU{}: Name.Name{"ECU",{==}}
    case VC.Display{}: Name.Name{"Display",{==}}
    case VC.Int{}: Name.Name{"Int",{==}}

def predefined(v: VC.Node) -> Metadata.Annotation<Unit>:
  match v:
    case VC.Comp{}: Metadata.NoPredefined{}
    case VC.ECU{}: Metadata.NoPredefined{}
    case VC.Display{}: Metadata.NoPredefined{}
    case VC.Int{}: Metadata.Predefined{Unit{}}

def map_name(e: Shape.Edge) -> Name.Name:
  match e:
    case Shape.I1{}: Name.Name{"isA",{==}}
    case Shape.I2{}: Name.Name{"isA",{==}}
    case Shape.Server{}: Name.Name{"server",{==}}
    case Shape.Display{}: Name.Name{"display",{==}}
    case Shape.Version{}: Name.Name{"version",{==}}

def mode(e: Shape.Edge) -> Metadata.Mode:
  match e:
    case Shape.I1{}: Metadata.Inclusion{}
    case Shape.I2{}: Metadata.Inclusion{}
    case Shape.Server{}: Metadata.Ordinary{}
    case Shape.Display{}: Metadata.Ordinary{}
    case Shape.Version{}: Metadata.Ordinary{}

def code() -> Metadata.Code<VC.Node,Shape.Edge,Unit>:
  Metadata.Code{Fn.Code{class_name},Fn.Code{map_name},Fn.Code{predefined},Fn.Code{mode}}

def has_predefined(a: Metadata.Annotation<Unit>) -> Bool:
  match a:
    case Metadata.NoPredefined{}: False{}
    case Metadata.Predefined{i}: True{}

def no_some(+i: Unit, h: {Metadata.NoPredefined{} == Metadata.Predefined{i} : Metadata.Annotation<Unit>}) -> Empty:
  Logic.false_true(Equal.cong(Metadata.Annotation<Unit>,Bool,has_predefined,Metadata.NoPredefined{},Metadata.Predefined{i},h))

def some_no(h: {Metadata.Predefined{Unit{}} == Metadata.NoPredefined{} : Metadata.Annotation<Unit>}) -> Empty:
  no_some(Unit{},Equal.sym(Metadata.Annotation<Unit>,Metadata.Predefined{Unit{}},Metadata.NoPredefined{},h))

def canonical(+v: VC.Node, +i: Unit, h: {predefined(v) == Metadata.Predefined{i} : Metadata.Annotation<Unit>}) -> Name.Same(class_name(v),canonical_name()):
  match v:
    case VC.Comp{}: Logic.absurd(Name.Same(class_name(VC.Comp{}),canonical_name()),no_some(i,h))
    case VC.ECU{}: Logic.absurd(Name.Same(class_name(VC.ECU{}),canonical_name()),no_some(i,h))
    case VC.Display{}: Logic.absurd(Name.Same(class_name(VC.Display{}),canonical_name()),no_some(i,h))
    case VC.Int{}: {==}

def unreserved(+v: VC.Node, h: {predefined(v) == Metadata.NoPredefined{} : Metadata.Annotation<Unit>}, +i: Unit,
               eq: Name.Same(canonical_name(),class_name(v))) -> Empty:
  match v:
    case VC.Comp{}: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("Int"),"Int","Comp",eq)))
    case VC.ECU{}: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("Int"),"Int","ECU",eq)))
    case VC.Display{}: Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,String.eq("Int"),"Int","Display",eq)))
    case VC.Int{}: some_no(h)

def selected(+v: VC.Node, +i: Unit, h: {predefined(v) == Metadata.Predefined{i} : Metadata.Annotation<Unit>}) -> {v == VC.Int{} : VC.Node}:
  match v:
    case VC.Comp{}: Logic.absurd({VC.Comp{} == VC.Int{} : VC.Node},no_some(i,h))
    case VC.ECU{}: Logic.absurd({VC.ECU{} == VC.Int{} : VC.Node},no_some(i,h))
    case VC.Display{}: Logic.absurd({VC.Display{} == VC.Int{} : VC.Node},no_some(i,h))
    case VC.Int{}: {==}

def unique(+v: VC.Node, +w: VC.Node, +i: Unit,
           hv: {predefined(v) == Metadata.Predefined{i} : Metadata.Annotation<Unit>},
           hw: {predefined(w) == Metadata.Predefined{i} : Metadata.Annotation<Unit>}) -> {v == w : VC.Node}:
  Equal.trans(VC.Node,v,VC.Int{},w,selected(v,i,hv),Equal.sym(VC.Node,w,VC.Int{},selected(w,i,hw)))

def is_inclusion(m: Metadata.Mode) -> Bool:
  match m:
    case Metadata.Inclusion{}: True{}
    case Metadata.Ordinary{}: False{}
    case Metadata.Bag{}: False{}

def inclusion_name(+e: Shape.Edge, h: {mode(e) == Metadata.Inclusion{} : Metadata.Mode}) -> Name.Same(map_name(e),Name.inclusion()):
  match e:
    case Shape.I1{}: {==}
    case Shape.I2{}: {==}
    case Shape.Server{}: Logic.absurd(Name.Same(map_name(Shape.Server{}),Name.inclusion()),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},h)))
    case Shape.Display{}: Logic.absurd(Name.Same(map_name(Shape.Display{}),Name.inclusion()),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},h)))
    case Shape.Version{}: Logic.absurd(Name.Same(map_name(Shape.Version{}),Name.inclusion()),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,Metadata.Ordinary{},Metadata.Inclusion{},h)))

# [proof->req~formalcd-figure21-example~1]
def naming() -> Metadata.Naming<VC.Node,Shape.Edge,Unit,registry(),code()>:
  Metadata.Naming{canonical,unreserved,unique,inclusion_name}

def live() -> Metadata.Live(VC.Node,Shape.Edge,Unit,code()):
  ((v => (class_name(v),{==}),e => (map_name(e),{==})),(v => (predefined(v),{==}),e => (mode(e),{==})))
