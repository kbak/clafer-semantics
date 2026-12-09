import Base
import ../canonical_restrictions/Fixture.bend as Syntax
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../reification/Classification.bend as Classification
import ../reification/Reserved.bend as Reserved
import ../canonical_names/Construct.bend as Names
import ../canonical_names/Square.bend as Square
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic

# All source arrows are bags, so these small source banks require no implicit
# set-valued or inclusion defaults. No registry identifier is postulated.
def registry() -> Metadata.Registry<Empty>:
  Metadata.Registry{Fn.Code{Logic.absurd(Name.Name)},Fn.Code{Logic.absurd(Metadata.PredefinedKind)}}

def metadata() -> Metadata.Code<Bool,Syntax.Edge,Empty>:
  Metadata.Code{Fn.Code{v => Name.Name{"class",{==}}},Fn.Code{e => Name.Name{"map",{==}}},Fn.Code{v => Metadata.NoPredefined{}},Fn.Code{e => Metadata.Bag{}}}

def image() -> Image.Code<Empty,Name.Name,Empty>:
  Image.Code{Fn.Code{Logic.absurd(Empty)},Fn.Code{Logic.absurd(Name.Name)},Fn.Code{Logic.absurd(Empty)}}

def annotations() -> Fn.Realizes(Bool,Metadata.Annotation<Empty>,Metadata.annotations(Bool,Syntax.Edge,Empty,metadata())):
  v => (Metadata.NoPredefined{},{==})

def classes() -> Fn.Realizes(Bool,Name.Name,Metadata.class_names(Bool,Syntax.Edge,Empty,metadata())):
  v => (Name.Name{"class",{==}},{==})

def modes() -> Fn.Realizes(Syntax.Edge,Metadata.Mode,Metadata.modes(Bool,Syntax.Edge,Empty,metadata())):
  e => (Metadata.Bag{},{==})

def metadata_live() -> Metadata.Live(Bool,Syntax.Edge,Empty,metadata()):
  ((classes(),e => (Name.Name{"map",{==}},{==})),(annotations(),modes()))

def kinds() -> Metadata.RegistryLive(Empty,registry()):
  (i => (Logic.absurd(Name.Name,i),{==}),i => (Logic.absurd(Metadata.PredefinedKind,i),{==}))

def no_inclusion(same: {Metadata.Bag{} == Metadata.Inclusion{} : Metadata.Mode}) -> Empty:
  Logic.false_true(Equal.cong(Metadata.Mode,Bool,Classification.inclusion,Metadata.Bag{},Metadata.Inclusion{},same))

# [proof->req~formalcd-naming~1]
def naming() -> Metadata.Naming<Bool,Syntax.Edge,Empty,registry(),metadata()>:
  Metadata.Naming{
    v => i => h => Logic.absurd(Metadata.CanonicalAt(Bool,Syntax.Edge,Empty,registry(),metadata(),v,i),i),
    v => h => i => same => i,
    v => w => i => h => k => Logic.absurd({v == w : Bool},i),
    e => same => Logic.absurd(Metadata.InclusionNameAt(Bool,Syntax.Edge,Empty,metadata(),e),no_inclusion(same))}

# Exact empty image observations concern the fixed empty registry-name map.
# [proof->req~dpgraph-referent-image~1]
def image_valid() -> Image.Valid<Empty,Name.Name,Empty,Reserved.names(Empty,registry()),image()>:
  Image.Valid{
    x => y => Logic.absurd(Image.Images<Empty,Empty,Image.label(Empty,Name.Name,Empty,image()),x,y>,x),
    x => (Logic.absurd(Name.Name,x),{==}),
    x => (Logic.absurd(Empty,x),{==}),
    x => y => Logic.absurd(Image.Factors<Empty,Name.Name,Empty,Reserved.names(Empty,registry()),image(),x,y>,x),
    x => y => same => Logic.absurd({x == y : Empty},x),
    x => Logic.absurd(Image.SectionAt(Empty,Name.Name,Empty,image(),x),x)}

def agreement() -> Square.AgreementInputs<Bool,Syntax.Edge,Empty,Empty,registry(),metadata(),image()>:
  Square.AgreementInputs{naming(),image_valid(),annotations(),classes(),i => (Logic.absurd(Name.Name,i),{==})}

def square() -> Square.Inputs<Bool,Syntax.Edge,Empty,Empty,registry(),metadata(),image()>:
  Square.Inputs{agreement(),agreement(),agreement(),agreement(),metadata_live(),image_valid(),metadata_live(),image_valid()}

def name_inputs() -> Names.Inputs<Bool,Syntax.Edge,Empty,Empty,registry(),metadata(),image()>:
  Names.Inputs{naming(),naming(),naming(),naming(),annotations(),image_valid(),image_valid(),
    annotations(),i => (Logic.absurd(Metadata.PredefinedKind,i),{==}),annotations(),i => (Logic.absurd(Metadata.PredefinedKind,i),{==}),modes(),square()}
