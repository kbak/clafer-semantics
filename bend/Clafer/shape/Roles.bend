import Base
import ../syntax/Data.bend as Syntax
import ./Slots.bend as Slots
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index

# SoSyM Figure16/Table4, section5.5/Figure18, and section6.2.3/Figure23.
# Roles are local identities; neither declaration IDs nor display names.
type ClassRole is Data:
  HeadRole{}
  SourceRole{}
  TargetRole{}

type MapRole is Data:
  HeadArrow{}
  ParentArrow{}
  DereferenceArrow{}
  TargetArrow{}

def reference(kind: Syntax.DeclKind) -> Bool:
  match kind:
    case Syntax.Basic{}: False{}
    case Syntax.ReferenceSet{}: True{}
    case Syntax.ReferenceBag{}: True{}

def class_present(+kind: Syntax.DeclKind,+parent: Bool,role: ClassRole) -> Bool:
  match role:
    case HeadRole{}: True{}
    case SourceRole{}: parent
    case TargetRole{}: reference(kind)

def map_present(+kind: Syntax.DeclKind,+parent: Bool,role: MapRole) -> Bool:
  match role:
    case HeadArrow{}: parent
    case ParentArrow{}: parent
    case DereferenceArrow{}: reference(kind)
    case TargetArrow{}: Bool.and(parent,reference(kind))

def source_role(role: MapRole) -> ClassRole:
  match role:
    case HeadArrow{}: SourceRole{}
    case ParentArrow{}: HeadRole{}
    case DereferenceArrow{}: HeadRole{}
    case TargetArrow{}: SourceRole{}

def target_role(role: MapRole) -> ClassRole:
  match role:
    case HeadArrow{}: HeadRole{}
    case ParentArrow{}: SourceRole{}
    case DereferenceArrow{}: TargetRole{}
    case TargetArrow{}: TargetRole{}

def class_role(-P: Data,-R: Data,role: Slots.ClassSlots<P,R>) -> ClassRole:
  match role:
    case Slots.HeadClass{}: HeadRole{}
    case Slots.SourceClass{present}: SourceRole{}
    case Slots.TargetClass{present}: TargetRole{}

def map_role(-P: Data,-R: Data,role: Slots.MapSlots<P,R>) -> MapRole:
  match role:
    case Slots.HeadMap{parent}: HeadArrow{}
    case Slots.ParentMap{parent}: ParentArrow{}
    case Slots.DereferenceMap{reference}: DereferenceArrow{}
    case Slots.TargetMap{parent,reference}: TargetArrow{}

# [impl->req~clafer-individual-shapes~1]
def Class(kind: Syntax.DeclKind,parent: Bool) -> Data:
  Slots.Class(parent,reference(kind))

def Maps(kind: Syntax.DeclKind,parent: Bool) -> Data:
  Slots.Maps(parent,reference(kind))

def head(-kind: Syntax.DeclKind,-parent: Bool) -> Class(kind,parent):
  Slots.HeadClass{}

def source(-kind: Syntax.DeclKind,-parent: Bool,map: Maps(kind,parent)) -> Class(kind,parent):
  Slots.source(Slots.Enabled(parent),Slots.Enabled(reference(kind)),map)

def target(-kind: Syntax.DeclKind,-parent: Bool,map: Maps(kind,parent)) -> Class(kind,parent):
  Slots.target(Slots.Enabled(parent),Slots.Enabled(reference(kind)),map)

# The full total-edge graph includes the head when no arrows are present.
def graph(-kind: Syntax.DeclKind,-parent: Bool) -> Graph.Shape<Class(kind,parent),Maps(kind,parent)>:
  Graph.Shape{Fn.Code{source(kind,parent)},Fn.Code{target(kind,parent)}}

# [proof->req~clafer-individual-shapes~1]
def graph_valid(-kind: Syntax.DeclKind,-parent: Bool) -> Graph.ShapeValid(Class(kind,parent),Maps(kind,parent),graph(kind,parent)):
  (edge => (source(kind,parent,edge),{==}),edge => (target(kind,parent,edge),{==}))

# [proof->req~clafer-individual-shapes~1]
def source_incidence(-P: Data,-R: Data,+edge: Slots.MapSlots<P,R>) ->
    {class_role(P,R,Slots.source(P,R,edge)) == source_role(map_role(P,R,edge)) : ClassRole}:
  match edge:
    case Slots.HeadMap{parent}: {==}
    case Slots.ParentMap{parent}: {==}
    case Slots.DereferenceMap{reference}: {==}
    case Slots.TargetMap{parent,reference}: {==}

# [proof->req~clafer-individual-shapes~1]
def target_incidence(-P: Data,-R: Data,+edge: Slots.MapSlots<P,R>) ->
    {class_role(P,R,Slots.target(P,R,edge)) == target_role(map_role(P,R,edge)) : ClassRole}:
  match edge:
    case Slots.HeadMap{parent}: {==}
    case Slots.ParentMap{parent}: {==}
    case Slots.DereferenceMap{reference}: {==}
    case Slots.TargetMap{parent,reference}: {==}

# Only a bag reference's composite target map is a bag.
# [impl->req~clafer-individual-shapes~1]
def mode(kind: Syntax.DeclKind,role: MapRole) -> Metadata.Mode:
  match kind:
    case Syntax.Basic{}: Metadata.Ordinary{}
    case Syntax.ReferenceSet{}: Metadata.Ordinary{}
    case Syntax.ReferenceBag{}:
      match role:
        case HeadArrow{}: Metadata.Ordinary{}
        case ParentArrow{}: Metadata.Ordinary{}
        case DereferenceArrow{}: Metadata.Ordinary{}
        case TargetArrow{}: Metadata.Bag{}

def needs_reference_key(kind: Syntax.DeclKind,+parent: Bool) -> Bool:
  match kind:
    case Syntax.Basic{}: False{}
    case Syntax.ReferenceSet{}: parent
    case Syntax.ReferenceBag{}: False{}

# Immutable semantic mode laws; a target metadata mutation is tested separately.
# [proof->req~clafer-individual-shapes~1]
def bag_target() -> {mode(Syntax.ReferenceBag{},TargetArrow{}) == Metadata.Bag{} : Metadata.Mode}:
  {==}

# [proof->req~clafer-individual-shapes~1]
def set_ordinary(+role: MapRole) -> {mode(Syntax.ReferenceSet{},role) == Metadata.Ordinary{} : Metadata.Mode}:
  {==}

# [proof->req~clafer-individual-shapes~1]
def bag_dereference() -> {mode(Syntax.ReferenceBag{},DereferenceArrow{}) == Metadata.Ordinary{} : Metadata.Mode}:
  {==}
