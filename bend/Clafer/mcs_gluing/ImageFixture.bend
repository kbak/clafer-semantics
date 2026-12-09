import Base
import ./SourceFixture.bend as Source
import ./LabelFixture.bend as Labels
import ./Code.bend as Glue
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/referent/Graph.bend as Used
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

def class_representative(b: Bool) -> Source.Owner:
  match b:
    case False{}: Source.Root{}
    case True{}: Source.Left{}

def map_representative(ref: Labels.MapRef) -> Source.Maps():
  match ref:
    case Labels.MergedHead{}: Source.left_head()
    case Labels.LeftParent{}: Source.left_parent()
    case Labels.RightParent{}: Source.right_parent()

def classes() -> Image.Code<Source.Owner,Bool,Bool>:
  Image.Code{Fn.Code{Labels.class_ref},Fn.identity(Bool),Fn.Code{class_representative}}

def maps() -> Image.Code<Source.Maps(),Labels.MapRef,Labels.MapRef>:
  Image.Code{Fn.Code{Labels.map_ref},Fn.identity(Labels.MapRef),Fn.Code{map_representative}}

def class_section(+b: Bool) -> Image.SectionAt(Source.Owner,Bool,Bool,classes(),b):
  match b:
    case False{}: {==}
    case True{}: {==}

def map_section(+ref: Labels.MapRef) -> Image.SectionAt(Source.Maps(),Labels.MapRef,Labels.MapRef,maps(),ref):
  match ref:
    case Labels.MergedHead{}: {==}
    case Labels.LeftParent{}: {==}
    case Labels.RightParent{}: {==}

# Actual image and representative evidence is executable on both carriers.
# [proof->req~clafer-gluing-examples~1]
def classes_valid() -> Image.Valid<Source.Owner,Bool,Bool,Fn.Code{Labels.class_ref},classes()>:
  Image.Valid{x => y => Image.Images{Labels.class_ref(x),Labels.class_ref(y),{==},{==}},Fn.realize_identity(Bool),
    b => (class_representative(b),{==}),x => y => Image.Factors{{==},{==}},x => y => same => same,class_section}

# [proof->req~clafer-gluing-examples~1]
def maps_valid() -> Image.Valid<Source.Maps(),Labels.MapRef,Labels.MapRef,Fn.Code{Labels.map_ref},maps()>:
  Image.Valid{x => y => Image.Images{Labels.map_ref(x),Labels.map_ref(y),{==},{==}},Fn.realize_identity(Labels.MapRef),
    ref => (map_representative(ref),{==}),x => y => Image.Factors{{==},{==}},x => y => same => same,map_section}

def code() -> Glue.Code<Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.family()>:
  Glue.Code{classes(),maps()}

# [proof->req~clafer-gluing-examples~1]
def inputs() -> Glue.Inputs(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),code()):
  Used.Inputs{classes_valid(),classes_valid(),classes_valid(),maps_valid(),
    (x => y => Image.Images{Source.source(x),Source.source(y),{==},{==}},x => y => Image.Images{Source.target(x),Source.target(y),{==},{==}}),Labels.incidence()}

def graph() -> Graph.Shape<Bool,Labels.MapRef>:
  Glue.graph(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.family(),Source.roles(),code())

def label() -> Graph.Code<Source.Owner,Source.Maps(),Bool,Labels.MapRef>:
  Glue.label(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.family(),code())

# [proof->req~clafer-gluing-examples~1]
def label_valid() -> Graph.Valid(Source.Owner,Source.Maps(),Bool,Labels.MapRef,Source.graph(),graph(),label()):
  Glue.label_valid(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.family(),Source.roles(),Labels.labels(),code(),inputs())

# [proof->req~clafer-gluing-examples~1]
def graph_valid() -> Graph.ShapeValid(Bool,Labels.MapRef,graph()):
  Glue.graph_valid(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.family(),Source.roles(),code(),Source.endpoints(),
    ref => (map_representative(ref),{==}),ref => (map_representative(ref),{==}),v => (Labels.class_ref(v),{==}),v => (Labels.class_ref(v),{==}))

def source_code(shape: Graph.Shape<Bool,Labels.MapRef>) -> Fn.Code<Labels.MapRef,Bool>:
  match shape:
    case Graph.Shape{s,t}: s

def target_code(shape: Graph.Shape<Bool,Labels.MapRef>) -> Fn.Code<Labels.MapRef,Bool>:
  match shape:
    case Graph.Shape{s,t}: t

# [proof->req~clafer-gluing-examples~1]
def source_at(+ref: Labels.MapRef) -> Fn.At(Labels.MapRef,Bool,source_code(graph()),ref,Labels.source_ref(ref)):
  match ref:
    case Labels.MergedHead{}: {==}
    case Labels.LeftParent{}: {==}
    case Labels.RightParent{}: {==}

# [proof->req~clafer-gluing-examples~1]
def target_at(+ref: Labels.MapRef) -> Fn.At(Labels.MapRef,Bool,target_code(graph()),ref,Labels.target_ref(ref)):
  match ref:
    case Labels.MergedHead{}: {==}
    case Labels.LeftParent{}: {==}
    case Labels.RightParent{}: {==}
