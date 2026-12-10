import Base
import ./Shape.bend as Shape
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index

# SoSyM §6.2.3/Figure 23: repeated names remain distinct arrow identities.
# [impl->req~clafer-mcs-metamodel~1]
def node_name(node: Shape.Node) -> Name.Name:
  match node:
    case Shape.Clafer{}: Name.Name{"Clafer",{==}}
    case Shape.Role{}: Name.Name{"Role",{==}}
    case Shape.ClassRole{}: Name.Name{"ClassRole",{==}}
    case Shape.MapRole{}: Name.Name{"MapRole",{==}}
    case Shape.InclRole{}: Name.Name{"InclRole",{==}}
    case Shape.StringClass{}: Name.Name{"String",{==}}
    case Shape.PredefStr{}: Name.Name{"PredefStr",{==}}
    case Shape.Formula{}: Name.Name{"Formula",{==}}
    case Shape.Signature{}: Name.Name{"Signature",{==}}

def edge_name(edge: Shape.Edge) -> Name.Name:
  match edge:
    case Shape.ClassIn{}: Name.Name{"isA",{==}}
    case Shape.MapIn{}: Name.Name{"isA",{==}}
    case Shape.InclIn{}: Name.Name{"isA",{==}}
    case Shape.PredefStrIn{}: Name.Name{"isA",{==}}
    case Shape.Label{}: Name.Name{"label",{==}}
    case Shape.So{}: Name.Name{"so",{==}}
    case Shape.Ta{}: Name.Name{"ta",{==}}
    case Shape.Args{}: Name.Name{"args",{==}}
    case Shape.Pred{}: Name.Name{"pred",{==}}
    case Shape.HeadClass{}: Name.Name{"head",{==}}
    case Shape.SourceClass{}: Name.Name{"source",{==}}
    case Shape.TargetClass{}: Name.Name{"target",{==}}
    case Shape.HeadMap{}: Name.Name{"head",{==}}
    case Shape.ParentMap{}: Name.Name{"parent",{==}}
    case Shape.DrefMap{}: Name.Name{"dref",{==}}
    case Shape.TargetMap{}: Name.Name{"target",{==}}
    case Shape.SuperS{}: Name.Name{"super_s",{==}}
    case Shape.SuperH{}: Name.Name{"super_h",{==}}
    case Shape.SuperT{}: Name.Name{"super_t",{==}}
    case Shape.Formulas{}: Name.Name{"formulas",{==}}

def mode(edge: Shape.Edge) -> Metadata.Mode:
  match edge:
    case Shape.ClassIn{}: Metadata.Inclusion{}
    case Shape.MapIn{}: Metadata.Inclusion{}
    case Shape.InclIn{}: Metadata.Inclusion{}
    case Shape.PredefStrIn{}: Metadata.Inclusion{}
    case Shape.Label{}: Metadata.Ordinary{}
    case Shape.So{}: Metadata.Ordinary{}
    case Shape.Ta{}: Metadata.Ordinary{}
    case Shape.Args{}: Metadata.Bag{}
    case Shape.Pred{}: Metadata.Ordinary{}
    case Shape.HeadClass{}: Metadata.Ordinary{}
    case Shape.SourceClass{}: Metadata.Ordinary{}
    case Shape.TargetClass{}: Metadata.Ordinary{}
    case Shape.HeadMap{}: Metadata.Ordinary{}
    case Shape.ParentMap{}: Metadata.Ordinary{}
    case Shape.DrefMap{}: Metadata.Ordinary{}
    case Shape.TargetMap{}: Metadata.Ordinary{}
    case Shape.SuperS{}: Metadata.Ordinary{}
    case Shape.SuperH{}: Metadata.Ordinary{}
    case Shape.SuperT{}: Metadata.Ordinary{}
    case Shape.Formulas{}: Metadata.Ordinary{}

# [impl->req~clafer-mcs-metamodel~1]
def is_total(edge: Shape.Edge) -> Bool:
  match edge:
    case Shape.ClassIn{}: False{}
    case Shape.MapIn{}: False{}
    case Shape.InclIn{}: False{}
    case Shape.PredefStrIn{}: False{}
    case Shape.Label{}: True{}
    case Shape.So{}: True{}
    case Shape.Ta{}: True{}
    case Shape.Args{}: True{}
    case Shape.Pred{}: True{}
    case Shape.HeadClass{}: True{}
    case Shape.SourceClass{}: False{}
    case Shape.TargetClass{}: False{}
    case Shape.HeadMap{}: False{}
    case Shape.ParentMap{}: False{}
    case Shape.DrefMap{}: False{}
    case Shape.TargetMap{}: False{}
    case Shape.SuperS{}: False{}
    case Shape.SuperH{}: False{}
    case Shape.SuperT{}: False{}
    case Shape.Formulas{}: False{}

# [impl->req~clafer-mcs-metamodel~1]
def is_single(edge: Shape.Edge) -> Bool:
  match edge:
    case Shape.ClassIn{}: False{}
    case Shape.MapIn{}: False{}
    case Shape.InclIn{}: False{}
    case Shape.PredefStrIn{}: False{}
    case Shape.Label{}: True{}
    case Shape.So{}: True{}
    case Shape.Ta{}: True{}
    case Shape.Args{}: False{}
    case Shape.Pred{}: True{}
    case Shape.HeadClass{}: True{}
    case Shape.SourceClass{}: True{}
    case Shape.TargetClass{}: True{}
    case Shape.HeadMap{}: True{}
    case Shape.ParentMap{}: True{}
    case Shape.DrefMap{}: True{}
    case Shape.TargetMap{}: True{}
    case Shape.SuperS{}: True{}
    case Shape.SuperH{}: True{}
    case Shape.SuperT{}: True{}
    case Shape.Formulas{}: False{}

# [impl->req~clafer-mcs-metamodel~1]
def is_owned(edge: Shape.Edge) -> Bool:
  match edge:
    case Shape.ClassIn{}: False{}
    case Shape.MapIn{}: False{}
    case Shape.InclIn{}: False{}
    case Shape.PredefStrIn{}: False{}
    case Shape.Label{}: False{}
    case Shape.So{}: False{}
    case Shape.Ta{}: False{}
    case Shape.Args{}: False{}
    case Shape.Pred{}: False{}
    case Shape.HeadClass{}: True{}
    case Shape.SourceClass{}: False{}
    case Shape.TargetClass{}: False{}
    case Shape.HeadMap{}: False{}
    case Shape.ParentMap{}: False{}
    case Shape.DrefMap{}: False{}
    case Shape.TargetMap{}: False{}
    case Shape.SuperS{}: False{}
    case Shape.SuperH{}: False{}
    case Shape.SuperT{}: False{}
    case Shape.Formulas{}: True{}

# [impl->req~clafer-mcs-metamodel~1]
def corrected(edge: Shape.Edge) -> Bool:
  match edge:
    case Shape.ClassIn{}: False{}
    case Shape.MapIn{}: False{}
    case Shape.InclIn{}: False{}
    case Shape.PredefStrIn{}: False{}
    case Shape.Label{}: False{}
    case Shape.So{}: False{}
    case Shape.Ta{}: False{}
    case Shape.Args{}: False{}
    case Shape.Pred{}: False{}
    case Shape.HeadClass{}: False{}
    case Shape.SourceClass{}: False{}
    case Shape.TargetClass{}: False{}
    case Shape.HeadMap{}: True{}
    case Shape.ParentMap{}: True{}
    case Shape.DrefMap{}: True{}
    case Shape.TargetMap{}: True{}
    case Shape.SuperS{}: True{}
    case Shape.SuperH{}: True{}
    case Shape.SuperT{}: True{}
    case Shape.Formulas{}: False{}

def registry() -> Metadata.Registry<Empty>:
  Metadata.Registry{Fn.Code{i => Index.absurd(Name.Name,i)},Fn.Code{i => Index.absurd(Metadata.PredefinedKind,i)}}

def code() -> Metadata.Code<Shape.Node,Shape.Edge,Empty>:
  Metadata.Code{Fn.Code{node_name},Fn.Code{edge_name},Fn.Code{v => Metadata.NoPredefined{}},Fn.Code{mode}}

def is_inclusion(mode: Metadata.Mode) -> Bool:
  match mode:
    case Metadata.Inclusion{}: True{}
    case Metadata.Ordinary{}: False{}
    case Metadata.Bag{}: False{}

# [proof->req~formalcd-naming~1]
def inclusion_name(+edge: Shape.Edge,proof: Metadata.ModeAt(Shape.Node,Shape.Edge,Empty,code(),edge,Metadata.Inclusion{})) -> Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),edge):
  match edge:
    case Shape.ClassIn{}: {==}
    case Shape.MapIn{}: {==}
    case Shape.InclIn{}: {==}
    case Shape.PredefStrIn{}: {==}
    case Shape.Label{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.Label{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.Label{}),Metadata.Inclusion{},proof)))
    case Shape.So{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.So{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.So{}),Metadata.Inclusion{},proof)))
    case Shape.Ta{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.Ta{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.Ta{}),Metadata.Inclusion{},proof)))
    case Shape.Args{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.Args{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.Args{}),Metadata.Inclusion{},proof)))
    case Shape.Pred{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.Pred{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.Pred{}),Metadata.Inclusion{},proof)))
    case Shape.HeadClass{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.HeadClass{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.HeadClass{}),Metadata.Inclusion{},proof)))
    case Shape.SourceClass{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.SourceClass{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.SourceClass{}),Metadata.Inclusion{},proof)))
    case Shape.TargetClass{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.TargetClass{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.TargetClass{}),Metadata.Inclusion{},proof)))
    case Shape.HeadMap{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.HeadMap{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.HeadMap{}),Metadata.Inclusion{},proof)))
    case Shape.ParentMap{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.ParentMap{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.ParentMap{}),Metadata.Inclusion{},proof)))
    case Shape.DrefMap{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.DrefMap{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.DrefMap{}),Metadata.Inclusion{},proof)))
    case Shape.TargetMap{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.TargetMap{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.TargetMap{}),Metadata.Inclusion{},proof)))
    case Shape.SuperS{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.SuperS{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.SuperS{}),Metadata.Inclusion{},proof)))
    case Shape.SuperH{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.SuperH{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.SuperH{}),Metadata.Inclusion{},proof)))
    case Shape.SuperT{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.SuperT{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.SuperT{}),Metadata.Inclusion{},proof)))
    case Shape.Formulas{}: Logic.absurd(Metadata.InclusionNameAt(Shape.Node,Shape.Edge,Empty,code(),Shape.Formulas{}),Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_inclusion,mode(Shape.Formulas{}),Metadata.Inclusion{},proof)))

# [proof->req~clafer-mcs-metamodel~1]
def naming() -> Metadata.Naming<Shape.Node,Shape.Edge,Empty,registry(),code()>:
  Metadata.Naming{
    v => i => proof => Index.absurd(Metadata.CanonicalAt(Shape.Node,Shape.Edge,Empty,registry(),code(),v,i),i),
    v => user => i => proof => i,
    v => w => i => first => second => Index.absurd({v == w : Shape.Node},i),inclusion_name}

def live() -> Metadata.Live(Shape.Node,Shape.Edge,Empty,code()):
  ((v => (node_name(v),{==}),e => (edge_name(e),{==})),(v => (Metadata.NoPredefined{},{==}),e => (mode(e),{==})))

# [proof->req~clafer-mcs-metamodel~1]
def correction_boundary() ->
    (({corrected(Shape.HeadClass{}) == False{} : Bool} & {corrected(Shape.Formulas{}) == False{} : Bool}) &
     ({corrected(Shape.ParentMap{}) == True{} : Bool} & ({corrected(Shape.SuperH{}) == True{} : Bool} & {is_total(Shape.HeadClass{}) == True{} : Bool}))):
  (({==},{==}),({==},({==},{==})))

# args has total support without becoming single-valued or ordinary.
# [proof->req~clafer-mcs-metamodel~1]
def args_flags() -> (({mode(Shape.Args{}) == Metadata.Bag{} : Metadata.Mode} & {is_total(Shape.Args{}) == True{} : Bool}) &
    ({is_single(Shape.Args{}) == False{} : Bool} & {is_owned(Shape.Args{}) == False{} : Bool})):
  (({==},{==}),({==},{==}))
