import Base
import ./Metadata.bend as MCS
import ../mcs_gluing/Code.bend as Gluing
import ../mcs_gluing/SourceFixture.bend as Source
import ../mcs_gluing/LabelFixture.bend as Original
import ../mcs_labels/SourceFixture.bend as Rich
import ../mcs_labels/Code.bend as Labels
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../shape/Slots.bend as Slots
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/descent/Metadata.bend as Descend
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic

# Every rejected fiber is an actual role/referent fiber from the MCS fixtures.
def no_annotations() -> Fn.Code<Source.Owner,Metadata.Annotation<Unit>>:
  Fn.Code{v => Metadata.NoPredefined{}}

def different_class_name(v: Source.Owner) -> Name.Name:
  match v:
    case Source.Root{}: Name.Name{"Sing",{==}}
    case Source.Left{}: Name.Name{"left",{==}}
    case Source.Right{}: Name.Name{"right",{==}}

def class_labels() -> Labels.Code<Source.Owner,Source.Maps(),Bool,Original.MapRef>:
  Labels.Code{Fn.Code{Original.class_ref},Fn.Code{Original.map_ref},Fn.Code{different_class_name},Fn.Code{Original.map_name}}

# [proof->req~clafer-gluing-examples~1]
def class_name_rejected(valid: MCS.Compatible<Source.Owner,Source.Owner,Bool,Original.MapRef,Unit,Source.family(),Source.roles(),class_labels(),no_annotations()>) -> Empty:
  match valid:
    case MCS.Compatible{incidence,Descend.Compatible{classes,maps,annotations,modes}}:
      Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"right"),"left","right",classes(Source.Left{},Source.Right{},{==})))

def different_map_name(tag: Source.Tag) -> Name.Name:
  match tag:
    case Source.LeftHead{}: Name.Name{"first",{==}}
    case Source.RightHead{}: Name.Name{"second",{==}}
    case Source.LeftParent{}: Name.Name{"parent",{==}}
    case Source.RightParent{}: Name.Name{"parent",{==}}

def map_labels() -> Labels.Code<Source.Owner,Source.Maps(),Bool,Original.MapRef>:
  Labels.Code{Fn.Code{Original.class_ref},Fn.Code{Original.map_ref},Fn.Code{Source.name},Fn.Code{e => different_map_name(Source.tag(e))}}

# [proof->req~clafer-gluing-examples~1]
def map_name_rejected(valid: MCS.Compatible<Source.Owner,Source.Owner,Bool,Original.MapRef,Unit,Source.family(),Source.roles(),map_labels(),no_annotations()>) -> Empty:
  match valid:
    case MCS.Compatible{incidence,Descend.Compatible{classes,maps,annotations,modes}}:
      Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"second"),"first","second",maps(Source.left_head(),Source.right_head(),{==})))

def optional_annotation(v: Source.Owner) -> Metadata.Annotation<Unit>:
  match v:
    case Source.Root{}: Metadata.NoPredefined{}
    case Source.Left{}: Metadata.Predefined{Unit{}}
    case Source.Right{}: Metadata.NoPredefined{}

def is_missing(-Id: Data,value: Metadata.Annotation<Id>) -> Bool:
  match value:
    case Metadata.NoPredefined{}: True{}
    case Metadata.Predefined{id}: False{}

# [proof->req~clafer-gluing-examples~1]
def optional_annotation_rejected(valid: MCS.Compatible<Source.Owner,Source.Owner,Bool,Original.MapRef,Unit,Source.family(),Source.roles(),Original.labels(),Fn.Code{optional_annotation}>) -> Empty:
  match valid:
    case MCS.Compatible{incidence,Descend.Compatible{classes,maps,annotations,modes}}:
      Logic.false_true(Equal.cong(Metadata.Annotation<Unit>,Bool,is_missing(Unit),Metadata.Predefined{Unit{}},Metadata.NoPredefined{},annotations(Source.Left{},Source.Right{},{==})))

def distinct_annotation(v: Source.Owner) -> Metadata.Annotation<Bool>:
  match v:
    case Source.Root{}: Metadata.NoPredefined{}
    case Source.Left{}: Metadata.Predefined{False{}}
    case Source.Right{}: Metadata.Predefined{True{}}

def identity(value: Metadata.Annotation<Bool>) -> Bool:
  match value:
    case Metadata.NoPredefined{}: False{}
    case Metadata.Predefined{id}: id

def registry_kind(id: Bool) -> Metadata.PredefinedKind:
  match id:
    case False{}: Metadata.Singleton{}
    case True{}: Metadata.Primitive{}

def registry() -> Metadata.Registry<Bool>:
  Metadata.Registry{Fn.Code{id => Name.Name{"item",{==}}},Fn.Code{registry_kind}}

def is_primitive(value: Metadata.PredefinedKind) -> Bool:
  match value:
    case Metadata.Singleton{}: False{}
    case Metadata.Primitive{}: True{}

# Same display name does not erase either registry identity or its kind.
# [proof->req~clafer-gluing-examples~1]
def registry_kinds_distinct(same: {registry_kind(False{}) == registry_kind(True{}) : Metadata.PredefinedKind}) -> Empty:
  Logic.false_true(Equal.cong(Metadata.PredefinedKind,Bool,is_primitive,Metadata.Singleton{},Metadata.Primitive{},same))

# [proof->req~clafer-gluing-examples~1]
def predefined_identity_rejected(valid: MCS.Compatible<Source.Owner,Source.Owner,Bool,Original.MapRef,Bool,Source.family(),Source.roles(),Original.labels(),Fn.Code{distinct_annotation}>) -> Empty:
  match valid:
    case MCS.Compatible{incidence,Descend.Compatible{classes,maps,annotations,modes}}:
      Logic.false_true(Equal.cong(Metadata.Annotation<Bool>,Bool,identity,Metadata.Predefined{False{}},Metadata.Predefined{True{}},annotations(Source.Left{},Source.Right{},{==})))

# These are existing roles from the eight-owner family, not free-standing modes.
def basic_parent() -> Rich.Maps():
  Occurrence.Ordinary{Rich.BasicOwner{},Family.MapBox{Slots.ParentMap{Unit{}}}}

def bag_target() -> Rich.Maps():
  Occurrence.Ordinary{Rich.BagOwner{},Family.MapBox{Slots.TargetMap{Unit{},Unit{}}}}

def mode_labels() -> Labels.Code<Rich.Owner,Rich.Maps(),Unit,Unit>:
  Labels.Code{Fn.Code{v => Unit{}},Fn.Code{e => Unit{}},Fn.Code{v => Name.Name{"item",{==}}},Fn.Code{e => Name.Name{"map",{==}}}}

def mode_annotations() -> Fn.Code<Rich.Owner,Metadata.Annotation<Unit>>:
  Fn.Code{v => Metadata.NoPredefined{}}

# All class referents agree, so this proposed merge satisfies incidence.
# [proof->req~clafer-gluing-examples~1]
def mode_incidence() -> Gluing.Incidence(Rich.Owner,Rich.Owner,Unit,Unit,Rich.family(),Rich.roles(),mode_labels()):
  (m => n => same => {==},m => n => same => {==})

def is_bag(mode: Metadata.Mode) -> Bool:
  match mode:
    case Metadata.Ordinary{}: False{}
    case Metadata.Bag{}: True{}
    case Metadata.Inclusion{}: False{}

# [proof->req~clafer-gluing-examples~1]
def mode_rejected(valid: MCS.Compatible<Rich.Owner,Rich.Owner,Unit,Unit,Unit,Rich.family(),Rich.roles(),mode_labels(),mode_annotations()>) -> Empty:
  match valid:
    case MCS.Compatible{incidence,Descend.Compatible{classes,maps,annotations,modes}}:
      Logic.false_true(Equal.cong(Metadata.Mode,Bool,is_bag,Metadata.Ordinary{},Metadata.Bag{},modes(basic_parent(),bag_target(),{==})))
