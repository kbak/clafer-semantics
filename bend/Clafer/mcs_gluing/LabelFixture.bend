import Base
import ./SourceFixture.bend as Source
import ../mcs_labels/Code.bend as Labels
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/referent/Graph.bend as Used
import ../../DPGraph/semantic/Graph.bend as Graph

# Original map referents, with precisely one intentional pair identification.
type MapRef is Data:
  MergedHead{}
  LeftParent{}
  RightParent{}

def class_ref(v: Source.Owner) -> Bool:
  match v:
    case Source.Root{}: False{}
    case Source.Left{}: True{}
    case Source.Right{}: True{}

def tag_ref(tag: Source.Tag) -> MapRef:
  match tag:
    case Source.LeftHead{}: MergedHead{}
    case Source.RightHead{}: MergedHead{}
    case Source.LeftParent{}: LeftParent{}
    case Source.RightParent{}: RightParent{}

def map_ref(e: Source.Maps()) -> MapRef:
  tag_ref(Source.tag(e))

def referent_name(ref: MapRef) -> Name.Name:
  match ref:
    case MergedHead{}: Name.Name{"item",{==}}
    case LeftParent{}: Name.Name{"parent",{==}}
    case RightParent{}: Name.Name{"parent",{==}}

def map_name(e: Source.Maps()) -> Name.Name:
  referent_name(map_ref(e))

# [impl->req~clafer-gluing-examples~1]
def labels() -> Labels.Code<Source.Owner,Source.Maps(),Bool,MapRef>:
  Labels.Code{Fn.Code{class_ref},Fn.Code{map_ref},Fn.Code{Source.name},Fn.Code{map_name}}

def source_ref(ref: MapRef) -> Bool:
  match ref:
    case MergedHead{}: False{}
    case LeftParent{}: True{}
    case RightParent{}: True{}

def target_ref(ref: MapRef) -> Bool:
  match ref:
    case MergedHead{}: True{}
    case LeftParent{}: False{}
    case RightParent{}: False{}

def source_tag(+tag: Source.Tag) -> {class_ref(Source.source(Source.actual(tag))) == source_ref(tag_ref(tag)) : Bool}:
  match tag:
    case Source.LeftHead{}: {==}
    case Source.RightHead{}: {==}
    case Source.LeftParent{}: {==}
    case Source.RightParent{}: {==}

def target_tag(+tag: Source.Tag) -> {class_ref(Source.target(Source.actual(tag))) == target_ref(tag_ref(tag)) : Bool}:
  match tag:
    case Source.LeftHead{}: {==}
    case Source.RightHead{}: {==}
    case Source.LeftParent{}: {==}
    case Source.RightParent{}: {==}

def source_factor(+e: Source.Maps()) -> {class_ref(Source.source(e)) == source_ref(map_ref(e)) : Bool}:
  Equal.trans(Bool,class_ref(Source.source(e)),class_ref(Source.source(Source.actual(Source.tag(e)))),source_ref(map_ref(e)),
    Equal.cong(Source.Maps(),Bool,x => class_ref(Source.source(x)),e,Source.actual(Source.tag(e)),Equal.sym(Source.Maps(),Source.actual(Source.tag(e)),e,Source.normalize(e))),source_tag(Source.tag(e)))

def target_factor(+e: Source.Maps()) -> {class_ref(Source.target(e)) == target_ref(map_ref(e)) : Bool}:
  Equal.trans(Bool,class_ref(Source.target(e)),class_ref(Source.target(Source.actual(Source.tag(e)))),target_ref(map_ref(e)),
    Equal.cong(Source.Maps(),Bool,x => class_ref(Source.target(x)),e,Source.actual(Source.tag(e)),Equal.sym(Source.Maps(),Source.actual(Source.tag(e)),e,Source.normalize(e))),target_tag(Source.tag(e)))

def source_respects(+x: Source.Maps(),+y: Source.Maps(),same: {map_ref(x) == map_ref(y) : MapRef}) -> {class_ref(Source.source(x)) == class_ref(Source.source(y)) : Bool}:
  Equal.trans(Bool,class_ref(Source.source(x)),source_ref(map_ref(x)),class_ref(Source.source(y)),source_factor(x),
    Equal.trans(Bool,source_ref(map_ref(x)),source_ref(map_ref(y)),class_ref(Source.source(y)),Equal.cong(MapRef,Bool,source_ref,map_ref(x),map_ref(y),same),Equal.sym(Bool,class_ref(Source.source(y)),source_ref(map_ref(y)),source_factor(y))))

def target_respects(+x: Source.Maps(),+y: Source.Maps(),same: {map_ref(x) == map_ref(y) : MapRef}) -> {class_ref(Source.target(x)) == class_ref(Source.target(y)) : Bool}:
  Equal.trans(Bool,class_ref(Source.target(x)),target_ref(map_ref(x)),class_ref(Source.target(y)),target_factor(x),
    Equal.trans(Bool,target_ref(map_ref(x)),target_ref(map_ref(y)),class_ref(Source.target(y)),Equal.cong(MapRef,Bool,target_ref,map_ref(x),map_ref(y),same),Equal.sym(Bool,class_ref(Source.target(y)),target_ref(map_ref(y)),target_factor(y))))

# [proof->req~clafer-gluing-examples~1]
def incidence() -> Used.Incidence(Source.Owner,Source.Maps(),Bool,MapRef,Source.graph(),Fn.Code{class_ref},Fn.Code{map_ref}):
  (source_respects,target_respects)

def is_left(ref: MapRef) -> Bool:
  match ref:
    case MergedHead{}: False{}
    case LeftParent{}: True{}
    case RightParent{}: False{}

# Equal names and endpoints do not merge the two original parent referents.
# [proof->req~clafer-gluing-examples~1]
def parents_distinct(same: {LeftParent{} == RightParent{} : MapRef}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(MapRef,Bool,is_left,LeftParent{},RightParent{},same)))

# [proof->req~clafer-gluing-examples~1]
def parent_names() -> Name.Same(map_name(Source.left_parent()),map_name(Source.right_parent())):
  {==}
