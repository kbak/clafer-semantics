import Base
import ../syntax/Data.bend as Syntax
import ./Slots.bend as Slots
import ./Roles.bend as Roles
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/semantic/Fixture.bend as Logic

# [proof->req~clafer-individual-shapes~1]
def enabled(+flag: Bool,present: Slots.Enabled(flag)) -> {flag == True{} : Bool}:
  match flag:
    case False{}: Index.absurd({False{} == True{} : Bool},present)
    case True{}: {==}

def and_true(+a: Bool,+b: Bool,first: {a == True{} : Bool},second: {b == True{} : Bool}) -> {Bool.and(a,b) == True{} : Bool}:
  match a b:
    case False{} False{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(first))
    case False{} True{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(first))
    case True{} False{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(second))
    case True{} True{}: {==}

# [proof->req~clafer-individual-shapes~1]
def class_present(+kind: Syntax.DeclKind,+parent: Bool,+role: Roles.Class(kind,parent)) ->
    {Roles.class_present(kind,parent,Roles.class_role(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),role)) == True{} : Bool}:
  match role:
    case Slots.HeadClass{}: {==}
    case Slots.SourceClass{slot}: enabled(parent,slot)
    case Slots.TargetClass{slot}: enabled(Roles.reference(kind),slot)

# [proof->req~clafer-individual-shapes~1]
def map_present(+kind: Syntax.DeclKind,+parent: Bool,+role: Roles.Maps(kind,parent)) ->
    {Roles.map_present(kind,parent,Roles.map_role(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),role)) == True{} : Bool}:
  match role:
    case Slots.HeadMap{slot}: enabled(parent,slot)
    case Slots.ParentMap{slot}: enabled(parent,slot)
    case Slots.DereferenceMap{slot}: enabled(Roles.reference(kind),slot)
    case Slots.TargetMap{p_slot,r_slot}: and_true(parent,Roles.reference(kind),enabled(parent,p_slot),enabled(Roles.reference(kind),r_slot))

# [proof->req~clafer-individual-shapes~1]
def no_basic_target(+parent: Bool,+role: Roles.Class(Syntax.Basic{},parent)) ->
    {Roles.class_role(Slots.Enabled(parent),Empty,role) == Roles.TargetRole{} : Roles.ClassRole} -> Empty:
  equal => Logic.false_true(Equal.trans(Bool,False{},Roles.class_present(Syntax.Basic{},parent,Roles.class_role(Slots.Enabled(parent),Empty,role)),True{},
    Equal.sym(Bool,Roles.class_present(Syntax.Basic{},parent,Roles.class_role(Slots.Enabled(parent),Empty,role)),False{},
      Equal.cong(Roles.ClassRole,Bool,x => Roles.class_present(Syntax.Basic{},parent,x),Roles.class_role(Slots.Enabled(parent),Empty,role),Roles.TargetRole{},equal)),
    class_present(Syntax.Basic{},parent,role)))

# [proof->req~clafer-individual-shapes~1]
def no_parent_source(+kind: Syntax.DeclKind,+role: Roles.Class(kind,False{})) ->
    {Roles.class_role(Empty,Slots.Enabled(Roles.reference(kind)),role) == Roles.SourceRole{} : Roles.ClassRole} -> Empty:
  equal => Logic.false_true(Equal.trans(Bool,False{},Roles.class_present(kind,False{},Roles.class_role(Empty,Slots.Enabled(Roles.reference(kind)),role)),True{},
    Equal.sym(Bool,Roles.class_present(kind,False{},Roles.class_role(Empty,Slots.Enabled(Roles.reference(kind)),role)),False{},
      Equal.cong(Roles.ClassRole,Bool,x => Roles.class_present(kind,False{},x),Roles.class_role(Empty,Slots.Enabled(Roles.reference(kind)),role),Roles.SourceRole{},equal)),
    class_present(kind,False{},role)))

# [proof->req~clafer-individual-shapes~1]
def no_parent_maps(-kind: Syntax.DeclKind,+map: Roles.Maps(kind,False{})) ->
    {Roles.map_role(Empty,Slots.Enabled(Roles.reference(kind)),map) == Roles.DereferenceArrow{} : Roles.MapRole}:
  match map:
    case Slots.HeadMap{slot}: Index.absurd({Roles.map_role(Empty,Slots.Enabled(Roles.reference(kind)),map) == Roles.DereferenceArrow{} : Roles.MapRole},slot)
    case Slots.ParentMap{slot}: Index.absurd({Roles.map_role(Empty,Slots.Enabled(Roles.reference(kind)),map) == Roles.DereferenceArrow{} : Roles.MapRole},slot)
    case Slots.DereferenceMap{slot}: {==}
    case Slots.TargetMap{p_slot,r_slot}: Index.absurd({Roles.map_role(Empty,Slots.Enabled(Roles.reference(kind)),map) == Roles.DereferenceArrow{} : Roles.MapRole},p_slot)

# [proof->req~clafer-individual-shapes~1]
def root_only_head(+role: Roles.Class(Syntax.Basic{},False{})) -> {role == Roles.head(Syntax.Basic{},False{}) : Roles.Class(Syntax.Basic{},False{})}:
  match role:
    case Slots.HeadClass{}: {==}
    case Slots.SourceClass{slot}: Index.absurd({role == Roles.head(Syntax.Basic{},False{}) : Roles.Class(Syntax.Basic{},False{})},slot)
    case Slots.TargetClass{slot}: Index.absurd({role == Roles.head(Syntax.Basic{},False{}) : Roles.Class(Syntax.Basic{},False{})},slot)

# [proof->req~clafer-individual-shapes~1]
def root_no_maps(map: Roles.Maps(Syntax.Basic{},False{})) -> Empty:
  match map:
    case Slots.HeadMap{slot}: slot
    case Slots.ParentMap{slot}: slot
    case Slots.DereferenceMap{slot}: slot
    case Slots.TargetMap{p_slot,r_slot}: p_slot

# A source-role head arrow cannot start at the head-role vertex.
def is_head(role: Roles.ClassRole) -> Bool:
  match role:
    case Roles.HeadRole{}: True{}
    case Roles.SourceRole{}: False{}
    case Roles.TargetRole{}: False{}

# [proof->req~clafer-individual-shapes~1]
def no_head_from_head(+kind: Syntax.DeclKind,+parent: Bool,+edge: Roles.Maps(kind,parent),
    is_arrow: {Roles.map_role(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),edge) == Roles.HeadArrow{} : Roles.MapRole},
    is_source: {Roles.source(kind,parent,edge) == Roles.head(kind,parent) : Roles.Class(kind,parent)}) -> Empty:
  Logic.false_true(Equal.cong(Roles.ClassRole,Bool,is_head,Roles.SourceRole{},Roles.HeadRole{},
    Equal.trans(Roles.ClassRole,Roles.SourceRole{},Roles.class_role(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),Roles.source(kind,parent,edge)),Roles.HeadRole{},
      Equal.sym(Roles.ClassRole,Roles.class_role(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),Roles.source(kind,parent,edge)),Roles.SourceRole{},
        Equal.trans(Roles.ClassRole,Roles.class_role(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),Roles.source(kind,parent,edge)),
          Roles.source_role(Roles.map_role(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),edge)),Roles.SourceRole{},
          Roles.source_incidence(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),edge),
          Equal.cong(Roles.MapRole,Roles.ClassRole,Roles.source_role,Roles.map_role(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),edge),Roles.HeadArrow{},is_arrow))),
      Equal.cong(Roles.Class(kind,parent),Roles.ClassRole,x => Roles.class_role(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),x),Roles.source(kind,parent,edge),Roles.head(kind,parent),is_source))))

# [proof->req~clafer-individual-shapes~1]
def no_source_when(+kind: Syntax.DeclKind,+parent: Bool,+role: Roles.Class(kind,parent),
    absent: {parent == False{} : Bool},
    equal: {Roles.class_role(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),role) == Roles.SourceRole{} : Roles.ClassRole}) -> Empty:
  Logic.false_true(Equal.trans(Bool,False{},parent,True{},Equal.sym(Bool,parent,False{},absent),
    Equal.trans(Bool,parent,Roles.class_present(kind,parent,Roles.class_role(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),role)),True{},
      Equal.sym(Bool,Roles.class_present(kind,parent,Roles.class_role(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),role)),parent,
        Equal.cong(Roles.ClassRole,Bool,x => Roles.class_present(kind,parent,x),Roles.class_role(Slots.Enabled(parent),Slots.Enabled(Roles.reference(kind)),role),Roles.SourceRole{},equal)),
      class_present(kind,parent,role))))
