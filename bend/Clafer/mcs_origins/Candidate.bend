import Base
import ./RichFixture.bend as Rich
import ./Registry.bend as Registry
import ../mcs_labels/SourceFixture.bend as Source
import ../../DPGraph/semantic/Function.bend as Fn
import ../../FormalCD/structure/Metadata.bend as Metadata

# This changes actual retained annotations, not the family or its names.
# [impl->req~clafer-gluing-examples~1]
def preserve_users() -> Bool:
  True{}

def promote(value: Metadata.Annotation<Registry.Id>) -> Metadata.Annotation<Registry.Id>:
  match value:
    case Metadata.NoPredefined{}: Metadata.Predefined{Registry.Sing{}}
    case Metadata.Predefined{id}: Metadata.Predefined{id}

def adjust(keep: Bool,value: Metadata.Annotation<Registry.Id>) -> Metadata.Annotation<Registry.Id>:
  match keep:
    case True{}: value
    case False{}: promote(value)

def code_at(+keep: Bool) -> Fn.Code<Source.Owner,Metadata.Annotation<Registry.Id>>:
  Fn.compose(Source.Owner,Metadata.Annotation<Registry.Id>,Metadata.Annotation<Registry.Id>,Rich.annotations(),Fn.Code{a => adjust(keep,a)})

def code() -> Fn.Code<Source.Owner,Metadata.Annotation<Registry.Id>>:
  code_at(preserve_users())

# Admission observes the same fixed original choice before postcomposition.
# [proof->req~clafer-gluing-examples~1]
def live_at(+keep: Bool) -> Fn.Realizes(Source.Owner,Metadata.Annotation<Registry.Id>,code_at(keep)):
  Fn.realize_compose(Source.Owner,Metadata.Annotation<Registry.Id>,Metadata.Annotation<Registry.Id>,Rich.annotations(),Fn.Code{a => adjust(keep,a)},Rich.live(),a => (adjust(keep,a),{==}))

def value(+v: Source.Owner) -> Metadata.Annotation<Registry.Id>:
  Fn.observe(Source.Owner,Metadata.Annotation<Registry.Id>,code(),v,live_at(preserve_users()))
