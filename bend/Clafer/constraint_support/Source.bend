import Base
import ./Support.bend as Support
import ../syntax/Context.bend as Context
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../validity/SourceFixture.bend as ValiditySource
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/signature/Index.bend as Index

# Exact 5-vertex, 7-map resolved constraint support witness from
# Clafer.Constraints.Examples over Clafer.Examples.sample, plus zero-map and
# integer-annotated boundary witnesses.
def ast() -> Traversal.AST:
  ValiditySource.original()

# Preorder indices in ValiditySource.original() (9 entries):
# 0: root(0), 1: int(1), 2: basic(2), 3: set(3), 4: bag(4),
# 5: derived(7), 6: abstract(5), 7: abstract_child(8), 8: abstract_reference(6)
def ast_pos0() -> Occurrence.At(ast()):
  Index.ZeroIndex{}

def ast_pos1() -> Occurrence.At(ast()):
  Index.NextIndex{Index.ZeroIndex{}}

def ast_pos2() -> Occurrence.At(ast()):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def ast_pos5() -> Occurrence.At(ast()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}

def ast_pos8() -> Occurrence.At(ast()):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}}}

# 5 support vertices: 0->0, 1->7 (context), 2->6, 3->2, 4->2 (repeated DeclId 2).
def v0() -> Index.At(5n):
  Index.ZeroIndex{}

def v1() -> Index.At(5n):
  Index.NextIndex{Index.ZeroIndex{}}

def v2() -> Index.At(5n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def v3() -> Index.At(5n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def v4() -> Index.At(5n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}

# 7 support map edges: e1 and e6 repeat the exact same dereference MapRef.
def e0() -> Index.At(7n):
  Index.ZeroIndex{}

def e1() -> Index.At(7n):
  Index.NextIndex{Index.ZeroIndex{}}

def e2() -> Index.At(7n):
  Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def e3() -> Index.At(7n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def e6() -> Index.At(7n):
  Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}}

def support_classes() -> List<&2,Support.ClassNode>:
  [Support.ClassNode{Context.DeclId{0n},False{}},
   Support.ClassNode{Context.DeclId{7n},False{}},
   Support.ClassNode{Context.DeclId{6n},False{}},
   Support.ClassNode{Context.DeclId{2n},False{}},
   Support.ClassNode{Context.DeclId{2n},False{}}]

def maps_with_incl_target(incl_target: Index.At(5n)) -> List<&2,Support.MapRef<5n>>:
  [Support.MapRef{Context.DeclId{7n},Support.HeadKind{},v0(),v1(),Name.Name{"derived",{==}}},
   Support.MapRef{Context.DeclId{7n},Support.DereferenceKind{},v1(),v3(),Name.Name{"dref",{==}}},
   Support.MapRef{Context.DeclId{6n},Support.DereferenceKind{},v2(),v3(),Name.Name{"dref",{==}}},
   Support.MapRef{Context.DeclId{7n},Support.InclusionKind{},v1(),incl_target,Name.Name{"",{==}}},
   Support.MapRef{Context.DeclId{7n},Support.ParentKind{},v1(),v0(),Name.Name{"parent",{==}}},
   Support.MapRef{Context.DeclId{7n},Support.TargetKind{},v0(),v3(),Name.Name{"target",{==}}},
   Support.MapRef{Context.DeclId{7n},Support.DereferenceKind{},v1(),v3(),Name.Name{"dref",{==}}}]

# [impl->req~clafer-core-support~1]
def support() -> Support.Support:
  Support.Support{support_classes(),maps_with_incl_target(v2()),v1()}

# Zero-arrow support with an explicit integer-primitive vertex (intDecl = 1).
# [impl->req~clafer-integer-extraction~1]
def int_support() -> Support.Support:
  Support.Support{
    [Support.ClassNode{Context.DeclId{7n},False{}},
     Support.ClassNode{Context.DeclId{1n},True{}}],
    [],
    Index.ZeroIndex{}}

# Malformed integer annotation: derived (DeclId 7) is a User declaration, not Primitive IntDomain.
def bad_int_support() -> Support.Support:
  Support.Support{
    [Support.ClassNode{Context.DeclId{7n},True{}}],
    [],
    Index.ZeroIndex{}}

# Constraint boundaries with repeated scope and binder-domain occurrences.
# [impl->req~clafer-core-binding~1]
def boundary() -> Context.Constraint:
  Context.Constraint{21n,Context.DeclId{7n},
    [Context.DeclId{2n},Context.DeclId{2n},Context.DeclId{6n},Context.DeclId{7n},Context.DeclId{0n}],
    []}

def binder_x() -> Context.Binder:
  Context.Binder{Context.BinderId{10n},Name.Name{"x",{==}},[Context.DeclId{2n},Context.DeclId{2n}]}

def external_boundary() -> Context.Constraint:
  Context.Constraint{21n,Context.DeclId{7n},
    [Context.DeclId{2n},Context.DeclId{2n},Context.DeclId{6n},Context.DeclId{7n},Context.DeclId{0n}],
    [binder_x()]}
