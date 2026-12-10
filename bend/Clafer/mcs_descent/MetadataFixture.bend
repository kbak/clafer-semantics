import Base
import ../mcs_gluing/SourceFixture.bend as Source
import ../mcs_gluing/LabelFixture.bend as Labels
import ../mcs_gluing/ImageFixture.bend as Images
import ../mcs_family/Occurrence.bend as Occurrence
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Metadata.bend as Meta
import ../../FormalCD/descent/Metadata.bend as Descend
import ../../FormalCD/descent/Naming.bend as Naming
import ./Metadata.bend as Metadata

# The explicit registry marks the root; class spelling is not a decoder.
# [impl->req~clafer-gluing-examples~1]
def registry() -> Meta.Registry<Unit>:
  Meta.Registry{Fn.Code{i => Source.name(Source.Root{})},Fn.Code{i => Meta.Singleton{}}}

def annotation(v: Source.Owner) -> Meta.Annotation<Unit>:
  match v:
    case Source.Root{}: Meta.Predefined{Unit{}}
    case Source.Left{}: Meta.NoPredefined{}
    case Source.Right{}: Meta.NoPredefined{}

def annotations() -> Fn.Code<Source.Owner,Meta.Annotation<Unit>>:
  Fn.Code{annotation}

def code() -> Meta.Code<Source.Owner,Source.Maps(),Unit>:
  Metadata.code(Source.Owner,Source.Owner,Bool,Labels.MapRef,Unit,Source.family(),Labels.labels(),annotations())

def mode(e: Source.Maps()) -> Meta.Mode:
  Occurrence.mode_function(Source.Owner,Source.Root{},c => Source.row(c),e)

def ordinary_tag(+tag: Source.Tag) -> {mode(Source.actual(tag)) == Meta.Ordinary{} : Meta.Mode}:
  match tag:
    case Source.LeftHead{}: {==}
    case Source.RightHead{}: {==}
    case Source.LeftParent{}: {==}
    case Source.RightParent{}: {==}

# [proof->req~clafer-gluing-examples~1]
def ordinary(+e: Source.Maps()) -> {mode(e) == Meta.Ordinary{} : Meta.Mode}:
  Equal.trans(Meta.Mode,mode(e),mode(Source.actual(Source.tag(e))),Meta.Ordinary{},
    Equal.cong(Source.Maps(),Meta.Mode,mode,e,Source.actual(Source.tag(e)),Equal.sym(Source.Maps(),Source.actual(Source.tag(e)),e,Source.normalize(e))),ordinary_tag(Source.tag(e)))

def true_false(h: {True{} == False{} : Bool}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},h))

def ordinary_flag(m: Meta.Mode) -> Bool:
  match m:
    case Meta.Ordinary{}: True{}
    case Meta.Bag{}: False{}
    case Meta.Inclusion{}: False{}

def no_inclusion(+e: Source.Maps(),h: {mode(e) == Meta.Inclusion{} : Meta.Mode}) -> Empty:
  true_false(Equal.cong(Meta.Mode,Bool,ordinary_flag,Meta.Ordinary{},Meta.Inclusion{},
    Equal.trans(Meta.Mode,Meta.Ordinary{},mode(e),Meta.Inclusion{},Equal.sym(Meta.Mode,mode(e),Meta.Ordinary{},ordinary(e)),h)))

def class_same(+v: Source.Owner,+w: Source.Owner,h: {Labels.class_ref(v) == Labels.class_ref(w) : Bool}) -> Name.Same(Source.name(v),Source.name(w)):
  match v w:
    case Source.Root{} Source.Root{}: {==}
    case Source.Root{} Source.Left{}: Logic.absurd(Name.Same(Source.name(v),Source.name(w)),Logic.false_true(h))
    case Source.Root{} Source.Right{}: Logic.absurd(Name.Same(Source.name(v),Source.name(w)),Logic.false_true(h))
    case Source.Left{} Source.Root{}: Logic.absurd(Name.Same(Source.name(v),Source.name(w)),true_false(h))
    case Source.Right{} Source.Root{}: Logic.absurd(Name.Same(Source.name(v),Source.name(w)),true_false(h))
    case Source.Left{} Source.Left{}: {==}
    case Source.Left{} Source.Right{}: {==}
    case Source.Right{} Source.Left{}: {==}
    case Source.Right{} Source.Right{}: {==}

def annotation_same(+v: Source.Owner,+w: Source.Owner,h: {Labels.class_ref(v) == Labels.class_ref(w) : Bool}) -> {annotation(v) == annotation(w) : Meta.Annotation<Unit>}:
  match v w:
    case Source.Root{} Source.Root{}: {==}
    case Source.Root{} Source.Left{}: Logic.absurd({annotation(v) == annotation(w) : Meta.Annotation<Unit>},Logic.false_true(h))
    case Source.Root{} Source.Right{}: Logic.absurd({annotation(v) == annotation(w) : Meta.Annotation<Unit>},Logic.false_true(h))
    case Source.Left{} Source.Root{}: Logic.absurd({annotation(v) == annotation(w) : Meta.Annotation<Unit>},true_false(h))
    case Source.Right{} Source.Root{}: Logic.absurd({annotation(v) == annotation(w) : Meta.Annotation<Unit>},true_false(h))
    case Source.Left{} Source.Left{}: {==}
    case Source.Left{} Source.Right{}: {==}
    case Source.Right{} Source.Left{}: {==}
    case Source.Right{} Source.Right{}: {==}

# [proof->req~clafer-gluing-examples~1]
def compatible() -> Metadata.Compatible<Source.Owner,Source.Owner,Bool,Labels.MapRef,Unit,Source.family(),Source.roles(),Labels.labels(),annotations()>:
  Metadata.Compatible{Labels.incidence(),Descend.Compatible{class_same,
    x => y => h => Equal.cong(Labels.MapRef,String,z => Name.text(Labels.referent_name(z)),Labels.map_ref(x),Labels.map_ref(y),h),
    annotation_same,x => y => h => Equal.trans(Meta.Mode,mode(x),Meta.Ordinary{},mode(y),ordinary(x),Equal.sym(Meta.Mode,mode(y),Meta.Ordinary{},ordinary(y)))}}

def present(a: Meta.Annotation<Unit>) -> Bool:
  match a:
    case Meta.NoPredefined{}: False{}
    case Meta.Predefined{i}: True{}

def no_some(+i: Unit,h: {Meta.NoPredefined{} == Meta.Predefined{i} : Meta.Annotation<Unit>}) -> Empty:
  Logic.false_true(Equal.cong(Meta.Annotation<Unit>,Bool,present,Meta.NoPredefined{},Meta.Predefined{i},h))

def canonical(+v: Source.Owner,+i: Unit,h: {annotation(v) == Meta.Predefined{i} : Meta.Annotation<Unit>}) -> Name.Same(Source.name(v),Source.name(Source.Root{})):
  match v:
    case Source.Root{}: {==}
    case Source.Left{}: Logic.absurd(Name.Same(Source.name(v),Source.name(Source.Root{})),no_some(i,h))
    case Source.Right{}: Logic.absurd(Name.Same(Source.name(v),Source.name(Source.Root{})),no_some(i,h))

def unreserved(+v: Source.Owner,h: {annotation(v) == Meta.NoPredefined{} : Meta.Annotation<Unit>},+i: Unit,same: Name.Same(Source.name(Source.Root{}),Source.name(v))) -> Empty:
  match v:
    case Source.Root{}: true_false(Equal.cong(Meta.Annotation<Unit>,Bool,present,Meta.Predefined{Unit{}},Meta.NoPredefined{},h))
    case Source.Left{}: true_false(Equal.cong(String,Bool,String.eq("Sing"),"Sing","item",same))
    case Source.Right{}: true_false(Equal.cong(String,Bool,String.eq("Sing"),"Sing","item",same))

def predefined_ref(+v: Source.Owner,+i: Unit,h: {annotation(v) == Meta.Predefined{i} : Meta.Annotation<Unit>}) -> {Labels.class_ref(v) == False{} : Bool}:
  match v:
    case Source.Root{}: {==}
    case Source.Left{}: Logic.absurd({True{} == False{} : Bool},no_some(i,h))
    case Source.Right{}: Logic.absurd({True{} == False{} : Bool},no_some(i,h))

# [proof->req~clafer-gluing-examples~1]
def source_naming() -> Naming.SourceNaming<Source.Owner,Source.Maps(),Bool,Unit,Fn.Code{Labels.class_ref},registry(),code()>:
  Naming.SourceNaming{canonical,unreserved,
    v => w => i => hv => hw => Equal.trans(Bool,Labels.class_ref(v),False{},Labels.class_ref(w),predefined_ref(v,i,hv),Equal.sym(Bool,Labels.class_ref(w),False{},predefined_ref(w,i,hw))),
    e => h => Logic.absurd(Meta.InclusionNameAt(Source.Owner,Source.Maps(),Unit,code(),e),no_inclusion(e,h))}

def naming_inputs() -> Naming.Inputs<Source.Owner,Source.Maps(),Bool,Labels.MapRef,Bool,Labels.MapRef,Fn.Code{Labels.class_ref},Fn.Code{Labels.map_ref},Images.classes(),Images.maps()>:
  Naming.Inputs{Images.classes_valid(),Images.classes_valid(),Images.classes_valid(),Images.classes_valid(),Images.classes_valid(),Images.maps_valid()}

def inputs() -> Descend.Inputs<Source.Owner,Source.Maps(),Bool,Labels.MapRef,Bool,Labels.MapRef,Fn.Code{Labels.class_ref},Fn.Code{Labels.map_ref},Images.classes(),Images.maps()>:
  Descend.Inputs{Images.classes_valid(),Images.maps_valid(),Images.classes_valid(),Images.maps_valid()}

# [proof->req~clafer-gluing-examples~1]
def preserved() -> Metadata.Preserved(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Unit,Source.family(),Labels.labels(),annotations(),Images.code()):
  Metadata.labeling(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Unit,Source.family(),Source.roles(),Labels.labels(),annotations(),Images.code(),inputs(),compatible())
