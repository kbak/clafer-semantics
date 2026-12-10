import Base
import ./Annotations.bend as Annotations
import ./Registry.bend as Registry
import ../mcs_family/Family.bend as Family
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Roles.bend as Roles
import ../syntax/Data.bend as Syntax
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Metadata.bend as Metadata

# This raw family intentionally has a user origin at a reserved spelling.
# No family validity or naming claim is made; classification remains defined.
def row(+name: Name.Name) -> Family.Row<Unit>:
  Family.Row{None{},Reference.Basic{},None{},Syntax.User{},False{},name,Symbol.Range{1n,Symbol.Finite{1n}},Syntax.GroupMultiplicity{None{},Syntax.Numeric{Symbol.Range{0n,Symbol.Unbounded{}}}}}

def family(+name: Name.Name) -> Family.Code<Unit>:
  Family.Code{Unit{},Fn.Code{x => row(name)}}

def code(+name: Name.Name) -> Fn.Code<Unit,Metadata.Annotation<Registry.Id>>:
  Annotations.canonical(Unit,Unit,family(name),Canonical.code(Unit,family(name)),Annotations.selection(Unit,Unit,family(name),Canonical.code(Unit,family(name)),Canonical.cojoining(Unit,family(name))))

# [proof->req~clafer-gluing-examples~1]
def ignores_name(+name: Name.Name) -> Fn.Same(Unit,Metadata.Annotation<Registry.Id>,code(name),Fn.Code{x => Metadata.NoPredefined{}}):
  x => {==}

def live(+name: Name.Name) -> Fn.Realizes(Unit,Metadata.Annotation<Registry.Id>,code(name)):
  x => (Metadata.NoPredefined{},{==})

def value(+name: Name.Name) -> Metadata.Annotation<Registry.Id>:
  Fn.observe(Unit,Metadata.Annotation<Registry.Id>,code(name),Unit{},live(name))
