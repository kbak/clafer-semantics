import Base
import ./SourceFixture.bend as Source
import ./LabelFixture.bend as Labels
import ./ImageFixture.bend as Images
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/referent/Image.bend as Image

# This is the actual complete labeling map used by candidate translations.
# The alternate action merges two distinct same-endpoint parent referents.
# [impl->req~clafer-gluing-examples~1]
def preserve_parents() -> Bool:
  True{}

def move(keep: Bool,ref: Labels.MapRef) -> Labels.MapRef:
  match keep:
    case True{}: ref
    case False{}:
      match ref:
        case Labels.MergedHead{}: Labels.MergedHead{}
        case Labels.LeftParent{}: Labels.LeftParent{}
        case Labels.RightParent{}: Labels.LeftParent{}

def label_at(+keep: Bool) -> Graph.Code<Source.Owner,Source.Maps(),Bool,Labels.MapRef>:
  Graph.Code{Fn.Code{Labels.class_ref},Fn.Code{e => move(keep,Labels.map_ref(e))}}

def label() -> Graph.Code<Source.Owner,Source.Maps(),Bool,Labels.MapRef>:
  label_at(preserve_parents())

def edge_tag(+keep: Bool,+tag: Source.Tag) -> Graph.EdgeAt(Source.Owner,Source.Maps(),Bool,Labels.MapRef,Source.graph(),Images.graph(),label_at(keep),Source.actual(tag)):
  match keep:
    case True{}:
      match tag:
        case Source.LeftHead{}: (Labels.MergedHead{},({==},({==},{==})))
        case Source.RightHead{}: (Labels.MergedHead{},({==},({==},{==})))
        case Source.LeftParent{}: (Labels.LeftParent{},({==},({==},{==})))
        case Source.RightParent{}: (Labels.RightParent{},({==},({==},{==})))
    case False{}:
      match tag:
        case Source.LeftHead{}: (Labels.MergedHead{},({==},({==},{==})))
        case Source.RightHead{}: (Labels.MergedHead{},({==},({==},{==})))
        case Source.LeftParent{}: (Labels.LeftParent{},({==},({==},{==})))
        case Source.RightParent{}: (Labels.LeftParent{},({==},({==},{==})))

def edge_at(+keep: Bool,+e: Source.Maps()) -> Graph.EdgeAt(Source.Owner,Source.Maps(),Bool,Labels.MapRef,Source.graph(),Images.graph(),label_at(keep),e):
  %Source.normalize(e) : Graph.EdgeAt(Source.Owner,Source.Maps(),Bool,Labels.MapRef,Source.graph(),Images.graph(),label_at(keep),_)
  edge_tag(keep,Source.tag(e))

# [proof->req~clafer-gluing-examples~1]
def valid_at(+keep: Bool) -> Graph.Valid(Source.Owner,Source.Maps(),Bool,Labels.MapRef,Source.graph(),Images.graph(),label_at(keep)):
  (v => (Labels.class_ref(v),{==}),e => edge_at(keep,e))

# [proof->req~clafer-gluing-examples~1]
def valid() -> Graph.Valid(Source.Owner,Source.Maps(),Bool,Labels.MapRef,Source.graph(),Images.graph(),label()):
  valid_at(preserve_parents())

# [proof->req~clafer-gluing-examples~1]
def original_exact() -> Graph.Same(Source.Owner,Source.Maps(),Bool,Labels.MapRef,label_at(True{}),Images.label()):
  (Fn.refl(Source.Owner,Bool,Fn.Code{Labels.class_ref}),Fn.refl(Source.Maps(),Labels.MapRef,Fn.Code{Labels.map_ref}))

# [proof->req~clafer-gluing-examples~1]
def moved_rejected(same: Graph.Same(Source.Owner,Source.Maps(),Bool,Labels.MapRef,label_at(False{}),Images.label())) -> Empty:
  match same:
    case (vertices,edges): Labels.parents_distinct(edges(Source.right_parent()))

# Q4 requires reflection of the original referents, independently of any
# chosen presentation's syntactic equality with a reference implementation.
def Reflection(+keep: Bool) -> Type:
  @+x: Source.Maps() -> @+y: Source.Maps() ->
    Image.Same(Source.Maps(),Labels.MapRef,Graph.edge_code(Source.Owner,Source.Maps(),Bool,Labels.MapRef,label_at(keep)),x,y) ->
    Image.Same(Source.Maps(),Labels.MapRef,Fn.Code{Labels.map_ref},x,y)

# [proof->req~clafer-gluing-examples~1]
def original_reflection() -> Reflection(True{}):
  x => y => same => same

# [proof->req~clafer-gluing-examples~1]
def moved_identifies() -> Image.Same(Source.Maps(),Labels.MapRef,Graph.edge_code(Source.Owner,Source.Maps(),Bool,Labels.MapRef,label_at(False{})),Source.left_parent(),Source.right_parent()):
  {==}

# [proof->req~clafer-gluing-examples~1]
def moved_identity_rejected(reflect: Reflection(False{})) -> Empty:
  Labels.parents_distinct(reflect(Source.left_parent(),Source.right_parent(),moved_identifies()))
