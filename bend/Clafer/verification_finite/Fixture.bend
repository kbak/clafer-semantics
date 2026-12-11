import Base
import ./Candidate.bend as Candidate
import ./Count.bend as Count
import ./Checker.bend as Checker
import ./Correctness.bend as Correctness
import ./Representation.bend as Representation
import ../structural_semantics/Core.bend as Core
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Interpret.bend as Interpret
import ../structural_semantics/Bridge.bend as Bridge
import ../structural_semantics/Normalization.bend as Normalization
import ../inherited_realization/Core.bend as InhCore
import ../inherited_realization/Views.bend as InhViews
import ../inherited_realization/Source.bend as InhSource
import ../compile_structure/Lookup.bend as Lookup
import ../compile_local/Bank.bend as LocalBank
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as FamOcc
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding
import ../../DPGraph/admitted/Pair.bend as Pair
import ../../DPGraph/interpretation/Packet.bend as Packet
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Raw

# SoSyM §§5.3–5.5, §6.1–6.2; Clafer.Verification.Examples &
# Clafer.BendVerificationFiniteExamples:
# Concrete finite cores, finite relational candidates, and 10 kernel-checked
# whole-model, reachability, diagnostic, mutant-killing, guarded-compatibility,
# and finite-model-representability witnesses. All proofs target Checker.check_occ
# so single-site mutation of Checker.check leaves this module valid.

# ============================================================================
# Section 1: Ranges, Indices, Boolean Matrix Builders & Generic Helpers
# ============================================================================

def unrestricted() -> Builtin.Range:
  Defaults.unrestricted()

def one() -> Builtin.Range:
  Defaults.one()

def optional() -> Builtin.Range:
  Defaults.optional()

def range00() -> Builtin.Range:
  Builtin.Range{0n,Builtin.Finite{0n}}

def range01() -> Builtin.Range:
  Builtin.Range{0n,Builtin.Finite{1n}}

def range22() -> Builtin.Range:
  Builtin.Range{2n,Builtin.Finite{2n}}

def range23() -> Builtin.Range:
  Builtin.Range{2n,Builtin.Finite{3n}}

def range33() -> Builtin.Range:
  Builtin.Range{3n,Builtin.Finite{3n}}

def range3u() -> Builtin.Range:
  Builtin.Range{3n,Builtin.Unbounded{}}

def gnum(+r: Builtin.Range) -> Syntax.GroupMultiplicity:
  Syntax.GroupMultiplicity{None{},Syntax.Numeric{r}}

def i1_0() -> Index.At(1n): Index.ZeroIndex{}

def i2_0() -> Index.At(2n): Index.ZeroIndex{}
def i2_1() -> Index.At(2n): Index.NextIndex{Index.ZeroIndex{}}

def i3_0() -> Index.At(3n): Index.ZeroIndex{}
def i3_1() -> Index.At(3n): Index.NextIndex{Index.ZeroIndex{}}
def i3_2() -> Index.At(3n): Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}

def i4_0() -> Index.At(4n): Index.ZeroIndex{}
def i4_1() -> Index.At(4n): Index.NextIndex{Index.ZeroIndex{}}
def i4_2() -> Index.At(4n): Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}
def i4_3() -> Index.At(4n): Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}

def i5_0() -> Index.At(5n): Index.ZeroIndex{}
def i5_1() -> Index.At(5n): Index.NextIndex{Index.ZeroIndex{}}
def i5_2() -> Index.At(5n): Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}
def i5_3() -> Index.At(5n): Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}
def i5_4() -> Index.At(5n): Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}

def i6_0() -> Index.At(6n): Index.ZeroIndex{}
def i6_1() -> Index.At(6n): Index.NextIndex{Index.ZeroIndex{}}
def i6_2() -> Index.At(6n): Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}
def i6_3() -> Index.At(6n): Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}
def i6_4() -> Index.At(6n): Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}
def i6_5() -> Index.At(6n): Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}}}}

def b1(+a: Bool) -> Finite.Vec(Bool,1n):
  Finite.Cell{a,Unit{}}

def b2(+a: Bool, +b: Bool) -> Finite.Vec(Bool,2n):
  Finite.Cell{a,Finite.Cell{b,Unit{}}}

def b3(+a: Bool, +b: Bool, +c: Bool) -> Finite.Vec(Bool,3n):
  Finite.Cell{a,Finite.Cell{b,Finite.Cell{c,Unit{}}}}

def b4(+a: Bool, +b: Bool, +c: Bool, +d: Bool) -> Finite.Vec(Bool,4n):
  Finite.Cell{a,Finite.Cell{b,Finite.Cell{c,Finite.Cell{d,Unit{}}}}}

def b5(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +e: Bool) -> Finite.Vec(Bool,5n):
  Finite.Cell{a,Finite.Cell{b,Finite.Cell{c,Finite.Cell{d,Finite.Cell{e,Unit{}}}}}}

def false_vec(+k: Nat) -> Finite.Vec(Bool,k):
  match k:
    case 0n: Unit{}
    case 1n+p: Finite.Cell{False{},false_vec(p)}

def false_grid(+k: Nat, +size: Nat) -> Finite.Vec(Finite.Vec(Bool,size),k):
  match k:
    case 0n: Unit{}
    case 1n+p: Finite.Cell{false_vec(size),false_grid(p,size)}

def false_grids(+n: Nat, +size: Nat) -> Finite.Vec(Finite.Vec(Finite.Vec(Bool,size),size),n):
  match n:
    case 0n: Unit{}
    case 1n+p: Finite.Cell{false_grid(size,size),false_grids(p,size)}

def grid2(+r0: Finite.Vec(Bool,2n), +r1: Finite.Vec(Bool,2n)) ->
    Finite.Vec(Finite.Vec(Bool,2n),2n):
  Finite.Cell{r0,Finite.Cell{r1,Unit{}}}

def grid3(+r0: Finite.Vec(Bool,3n), +r1: Finite.Vec(Bool,3n), +r2: Finite.Vec(Bool,3n)) ->
    Finite.Vec(Finite.Vec(Bool,3n),3n):
  Finite.Cell{r0,Finite.Cell{r1,Finite.Cell{r2,Unit{}}}}

def grid4(+r0: Finite.Vec(Bool,4n), +r1: Finite.Vec(Bool,4n),
    +r2: Finite.Vec(Bool,4n), +r3: Finite.Vec(Bool,4n)) ->
    Finite.Vec(Finite.Vec(Bool,4n),4n):
  Finite.Cell{r0,Finite.Cell{r1,Finite.Cell{r2,Finite.Cell{r3,Unit{}}}}}

def grid5(+r0: Finite.Vec(Bool,5n), +r1: Finite.Vec(Bool,5n),
    +r2: Finite.Vec(Bool,5n), +r3: Finite.Vec(Bool,5n), +r4: Finite.Vec(Bool,5n)) ->
    Finite.Vec(Finite.Vec(Bool,5n),5n):
  Finite.Cell{r0,Finite.Cell{r1,Finite.Cell{r2,Finite.Cell{r3,Finite.Cell{r4,Unit{}}}}}}

def vec2(-A: Data, +a: A, +b: A) -> Finite.Vec(A,2n):
  Finite.Cell{a,Finite.Cell{b,Unit{}}}

def vec3(-A: Data, +a: A, +b: A, +c: A) -> Finite.Vec(A,3n):
  Finite.Cell{a,Finite.Cell{b,Finite.Cell{c,Unit{}}}}

def vec5(-A: Data, +a: A, +b: A, +c: A, +d: A, +e: A) -> Finite.Vec(A,5n):
  Finite.Cell{a,Finite.Cell{b,Finite.Cell{c,Finite.Cell{d,Finite.Cell{e,Unit{}}}}}}

def vec6(-A: Data, +a: A, +b: A, +c: A, +d: A, +e: A, +f: A) -> Finite.Vec(A,6n):
  Finite.Cell{a,Finite.Cell{b,Finite.Cell{c,Finite.Cell{d,Finite.Cell{e,Finite.Cell{f,Unit{}}}}}}}

def ids2() -> Finite.Vec(Context.DeclId,2n):
  vec2(Context.DeclId,Context.DeclId{0n},Context.DeclId{1n})

def ids3() -> Finite.Vec(Context.DeclId,3n):
  vec3(Context.DeclId,Context.DeclId{0n},Context.DeclId{1n},Context.DeclId{2n})

def ids5() -> Finite.Vec(Context.DeclId,5n):
  vec5(Context.DeclId,Context.DeclId{0n},Context.DeclId{1n},Context.DeclId{2n},
    Context.DeclId{3n},Context.DeclId{4n})

def ids6() -> Finite.Vec(Context.DeclId,6n):
  vec6(Context.DeclId,Context.DeclId{0n},Context.DeclId{1n},Context.DeclId{2n},
    Context.DeclId{3n},Context.DeclId{4n},Context.DeclId{5n})

def none_some_absurd(-A: Data, -R: Type, -a: A,
    h: {None{} == Some{a} : Maybe<&2,A>}) -> R:
  Index.absurd(R,
    Logic.false_true(Equal.cong(Maybe<&2,A>,Bool,FamilyRef.present(A),None{},Some{a},h)))

def with_pair_type(-A: Type, -B: Type, -R: Type, p: A & B, k: A -> B -> R) -> R:
  match p:
    case (a,b): k(a,b)

# ============================================================================
# Section 2: Concrete Effective Cores (Examples.lean)
# ============================================================================

def ref_for(+is_set: Bool) -> FamilyRef.Reference<Index.At(3n)>:
  match is_set:
    case True{}: FamilyRef.Set{i3_1()}
    case False{}: FamilyRef.Bag{i3_1()}

# [impl->req~clafer-checker-witnesses~1]
def refs(+is_set: Bool, +bounds: Builtin.Range, +grp: Builtin.Range) -> Core.Core<3n>:
  Core.Core{
    i3_0(),
    vec3(Family.Row<Index.At(3n)>,
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.SyntheticRoot{},False{},
        Name.Name{"Sing",{==}},one(),gnum(grp)},
      Family.Row{Some{i3_0()},FamilyRef.Basic{},None{},Syntax.User{},False{},
        Name.Name{"repeated-name",{==}},one(),gnum(unrestricted())},
      Family.Row{Some{i3_0()},ref_for(is_set),None{},Syntax.User{},False{},
        Name.Name{"repeated-name",{==}},bounds,gnum(unrestricted())}),
    ids3(),
    vec3(Builtin.Range,grp,unrestricted(),unrestricted())
  }

def refs_wf(+is_set: Bool, +bounds: Builtin.Range, +grp: Builtin.Range,
    +hok: {Core.check_core_wf(3n,refs(is_set,bounds,grp),vec3(Nat,0n,1n,1n),vec3(Nat,0n,0n,0n)) == True{} : Bool}) ->
    Core.WellFormed<3n,refs(is_set,bounds,grp)>:
  Core.WellFormed{vec3(Nat,0n,1n,1n),vec3(Nat,0n,0n,0n),hok}

def refs_supported(+is_set: Bool, +bounds: Builtin.Range, +grp: Builtin.Range,
    +hok: {Core.check_core_supported(3n,refs(is_set,bounds,grp)) == True{} : Bool}) ->
    Core.Supported<3n,refs(is_set,bounds,grp)>:
  Core.Supported{hok}

# [impl->req~clafer-checker-witnesses~1]
def inheritance() -> Core.Core<6n>:
  Core.Core{
    i6_0(),
    vec6(Family.Row<Index.At(6n)>,
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.SyntheticRoot{},False{},
        Name.Name{"Sing",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.User{},True{},
        Name.Name{"C",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{None{},FamilyRef.Basic{},Some{i6_1()},Syntax.User{},True{},
        Name.Name{"C",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{Some{i6_0()},FamilyRef.Basic{},Some{i6_2()},Syntax.User{},False{},
        Name.Name{"C",{==}},unrestricted(),gnum(one())},
      Family.Row{Some{i6_0()},FamilyRef.Basic{},Some{i6_2()},Syntax.User{},False{},
        Name.Name{"C",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{Some{i6_3()},FamilyRef.Basic{},None{},Syntax.User{},False{},
        Name.Name{"C",{==}},unrestricted(),gnum(unrestricted())}),
    ids6(),
    vec6(Builtin.Range,unrestricted(),unrestricted(),unrestricted(),one(),unrestricted(),unrestricted())
  }

def inheritance_wf() -> Core.WellFormed<6n,inheritance()>:
  Core.WellFormed{vec6(Nat,0n,0n,0n,1n,1n,2n),vec6(Nat,0n,0n,1n,2n,2n,0n),{==}}

def inheritance_supported() -> Core.Supported<6n,inheritance()>:
  Core.Supported{{==}}

# [impl->req~clafer-checker-witnesses~1]
def relaxed_group() -> Core.Core<6n>:
  Core.Core{
    i6_0(),
    vec6(Family.Row<Index.At(6n)>,
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.SyntheticRoot{},False{},
        Name.Name{"Sing",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.User{},True{},
        Name.Name{"C",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{None{},FamilyRef.Basic{},Some{i6_1()},Syntax.User{},True{},
        Name.Name{"C",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{Some{i6_0()},FamilyRef.Basic{},Some{i6_2()},Syntax.User{},False{},
        Name.Name{"C",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{Some{i6_0()},FamilyRef.Basic{},Some{i6_2()},Syntax.User{},False{},
        Name.Name{"C",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{Some{i6_3()},FamilyRef.Basic{},None{},Syntax.User{},False{},
        Name.Name{"C",{==}},unrestricted(),gnum(unrestricted())}),
    ids6(),
    vec6(Builtin.Range,unrestricted(),unrestricted(),unrestricted(),unrestricted(),unrestricted(),unrestricted())
  }

# [impl->req~clafer-checker-witnesses~1]
def separate_trees() -> Core.Core<5n>:
  Core.Core{
    i5_0(),
    vec5(Family.Row<Index.At(5n)>,
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.SyntheticRoot{},False{},
        Name.Name{"Sing",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.User{},True{},
        Name.Name{"same-name",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.User{},True{},
        Name.Name{"same-name",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{Some{i5_0()},FamilyRef.Basic{},Some{i5_1()},Syntax.User{},False{},
        Name.Name{"same-name",{==}},unrestricted(),gnum(unrestricted())},
      Family.Row{Some{i5_0()},FamilyRef.Basic{},Some{i5_2()},Syntax.User{},False{},
        Name.Name{"same-name",{==}},unrestricted(),gnum(unrestricted())}),
    ids5(),
    vec5(Builtin.Range,unrestricted(),unrestricted(),unrestricted(),unrestricted(),unrestricted())
  }

# [impl->req~clafer-checker-witnesses~1]
def cyclic() -> Core.Core<3n>:
  Core.Core{
    i3_0(),
    vec3(Family.Row<Index.At(3n)>,
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.SyntheticRoot{},False{},
        Name.Name{"Sing",{==}},one(),gnum(unrestricted())},
      Family.Row{Some{i3_0()},FamilyRef.Bag{i3_2()},None{},Syntax.User{},False{},
        Name.Name{"R",{==}},one(),gnum(unrestricted())},
      Family.Row{Some{i3_1()},FamilyRef.Bag{i3_1()},None{},Syntax.User{},False{},
        Name.Name{"R",{==}},one(),gnum(unrestricted())}),
    ids3(),
    vec3(Builtin.Range,unrestricted(),unrestricted(),unrestricted())
  }

# [impl->req~clafer-checker-witnesses~1]
def two_parents() -> Core.Core<3n>:
  Core.Core{
    i3_0(),
    vec3(Family.Row<Index.At(3n)>,
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.SyntheticRoot{},False{},
        Name.Name{"Sing",{==}},one(),gnum(unrestricted())},
      Family.Row{Some{i3_0()},FamilyRef.Basic{},None{},Syntax.User{},False{},
        Name.Name{"repeated-name",{==}},range22(),gnum(unrestricted())},
      Family.Row{Some{i3_1()},FamilyRef.Set{i3_1()},None{},Syntax.User{},False{},
        Name.Name{"repeated-name",{==}},one(),gnum(unrestricted())}),
    ids3(),
    vec3(Builtin.Range,unrestricted(),unrestricted(),unrestricted())
  }

# [impl->req~clafer-checker-witnesses~1]
def unused_chain() -> Core.Core<3n>:
  Core.Core{
    i3_0(),
    vec3(Family.Row<Index.At(3n)>,
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.SyntheticRoot{},False{},
        Name.Name{"Sing",{==}},range00(),gnum(unrestricted())},
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.User{},True{},
        Name.Name{"A",{==}},range00(),gnum(unrestricted())},
      Family.Row{None{},FamilyRef.Basic{},Some{i3_1()},Syntax.User{},True{},
        Name.Name{"A",{==}},range00(),gnum(unrestricted())}),
    ids3(),
    vec3(Builtin.Range,unrestricted(),unrestricted(),unrestricted())
  }

def unused_chain_wf() -> Core.WellFormed<3n,unused_chain()>:
  Core.WellFormed{vec3(Nat,0n,0n,0n),vec3(Nat,0n,1n,2n),{==}}

def unused_chain_supported() -> Core.Supported<3n,unused_chain()>:
  Core.Supported{{==}}

# ============================================================================
# Section 3: Concrete Finite Candidates (Examples.lean & BendVerificationFiniteExamples.lean)
# ============================================================================

# [impl->req~clafer-checker-witnesses~1]
def bag() -> Candidate.Candidate<3n,4n>:
  +f4: Finite.Vec(Bool,4n) = false_vec(4n)
  +g4: Finite.Vec(Finite.Vec(Bool,4n),4n) = false_grid(4n,4n)
  Candidate.Candidate{
    i4_0(),
    vec3(Finite.Vec(Bool,4n),
      b4(True{},False{},False{},False{}),
      b4(False{},True{},False{},False{}),
      b4(False{},False{},True{},True{})),
    vec3(Finite.Vec(Finite.Vec(Bool,4n),4n),
      g4,
      grid4(b4(False{},True{},False{},False{}),f4,f4,f4),
      grid4(b4(False{},False{},True{},True{}),f4,f4,f4)),
    vec3(Finite.Vec(Finite.Vec(Bool,4n),4n),
      g4,
      g4,
      grid4(f4,f4,b4(False{},True{},False{},False{}),b4(False{},True{},False{},False{})))
  }

# [impl->req~clafer-checker-witnesses~1]
def missing_target() -> Candidate.Candidate<3n,4n>:
  +f4: Finite.Vec(Bool,4n) = false_vec(4n)
  +g4: Finite.Vec(Finite.Vec(Bool,4n),4n) = false_grid(4n,4n)
  Candidate.Candidate{
    i4_0(),
    vec3(Finite.Vec(Bool,4n),
      b4(True{},False{},False{},False{}),
      b4(False{},True{},False{},False{}),
      b4(False{},False{},True{},True{})),
    vec3(Finite.Vec(Finite.Vec(Bool,4n),4n),
      g4,
      grid4(b4(False{},True{},False{},False{}),f4,f4,f4),
      grid4(b4(False{},False{},True{},True{}),f4,f4,f4)),
    false_grids(3n,4n)
  }

# [impl->req~clafer-checker-witnesses~1]
def collapsed() -> Candidate.Candidate<3n,3n>:
  +f3: Finite.Vec(Bool,3n) = false_vec(3n)
  +g3: Finite.Vec(Finite.Vec(Bool,3n),3n) = false_grid(3n,3n)
  Candidate.Candidate{
    i3_0(),
    vec3(Finite.Vec(Bool,3n),
      b3(True{},False{},False{}),
      b3(False{},True{},False{}),
      b3(False{},False{},True{})),
    vec3(Finite.Vec(Finite.Vec(Bool,3n),3n),
      g3,
      grid3(b3(False{},True{},False{}),f3,f3),
      grid3(b3(False{},False{},True{}),f3,f3)),
    vec3(Finite.Vec(Finite.Vec(Bool,3n),3n),
      g3,
      g3,
      grid3(f3,f3,b3(False{},True{},False{})))
  }

# [impl->req~clafer-checker-witnesses~1]
def overlapping() -> Candidate.Candidate<3n,3n>:
  +f3: Finite.Vec(Bool,3n) = false_vec(3n)
  +g3: Finite.Vec(Finite.Vec(Bool,3n),3n) = false_grid(3n,3n)
  Candidate.Candidate{
    i3_0(),
    vec3(Finite.Vec(Bool,3n),
      b3(True{},False{},False{}),
      b3(False{},True{},False{}),
      b3(False{},True{},True{})),
    vec3(Finite.Vec(Finite.Vec(Bool,3n),3n),
      g3,
      grid3(b3(False{},True{},False{}),f3,f3),
      grid3(b3(False{},True{},True{}),f3,f3)),
    vec3(Finite.Vec(Finite.Vec(Bool,3n),3n),
      g3,
      g3,
      grid3(f3,b3(False{},True{},False{}),b3(False{},True{},False{})))
  }

# [impl->req~clafer-checker-witnesses~1]
def no_occurrences() -> Candidate.Candidate<3n,2n>:
  +f2: Finite.Vec(Bool,2n) = false_vec(2n)
  +g2: Finite.Vec(Finite.Vec(Bool,2n),2n) = false_grid(2n,2n)
  Candidate.Candidate{
    i2_0(),
    vec3(Finite.Vec(Bool,2n),
      b2(True{},False{}),
      b2(False{},True{}),
      b2(False{},False{})),
    vec3(Finite.Vec(Finite.Vec(Bool,2n),2n),
      g2,
      grid2(b2(False{},True{}),f2),
      g2),
    false_grids(3n,2n)
  }

# [impl->req~clafer-checker-witnesses~1]
def nested() -> Candidate.Candidate<6n,4n>:
  +f4: Finite.Vec(Bool,4n) = false_vec(4n)
  +g4: Finite.Vec(Finite.Vec(Bool,4n),4n) = false_grid(4n,4n)
  Candidate.Candidate{
    i4_0(),
    vec6(Finite.Vec(Bool,4n),
      b4(True{},False{},False{},False{}),
      b4(False{},True{},True{},False{}),
      b4(False{},True{},True{},False{}),
      b4(False{},True{},False{},False{}),
      b4(False{},False{},True{},False{}),
      b4(False{},False{},False{},True{})),
    vec6(Finite.Vec(Finite.Vec(Bool,4n),4n),
      g4,
      g4,
      g4,
      grid4(b4(False{},True{},False{},False{}),f4,f4,f4),
      grid4(b4(False{},False{},True{},False{}),f4,f4,f4),
      grid4(f4,b4(False{},False{},False{},True{}),f4,f4)),
    false_grids(6n,4n)
  }

# [impl->req~clafer-checker-witnesses~1]
def sibling_overlap() -> Candidate.Candidate<6n,4n>:
  +f4: Finite.Vec(Bool,4n) = false_vec(4n)
  +g4: Finite.Vec(Finite.Vec(Bool,4n),4n) = false_grid(4n,4n)
  Candidate.Candidate{
    i4_0(),
    vec6(Finite.Vec(Bool,4n),
      b4(True{},False{},False{},False{}),
      b4(False{},True{},True{},False{}),
      b4(False{},True{},True{},False{}),
      b4(False{},True{},False{},False{}),
      b4(False{},True{},True{},False{}),
      b4(False{},False{},False{},True{})),
    vec6(Finite.Vec(Finite.Vec(Bool,4n),4n),
      g4,
      g4,
      g4,
      grid4(b4(False{},True{},False{},False{}),f4,f4,f4),
      grid4(b4(False{},True{},True{},False{}),f4,f4,f4),
      grid4(f4,b4(False{},False{},False{},True{}),f4,f4)),
    false_grids(6n,4n)
  }

# [impl->req~clafer-checker-witnesses~1]
def nested_overlap() -> Candidate.Candidate<6n,3n>:
  +f3: Finite.Vec(Bool,3n) = false_vec(3n)
  +g3: Finite.Vec(Finite.Vec(Bool,3n),3n) = false_grid(3n,3n)
  Candidate.Candidate{
    i3_0(),
    vec6(Finite.Vec(Bool,3n),
      b3(True{},False{},False{}),
      b3(False{},True{},True{}),
      b3(False{},True{},True{}),
      b3(False{},True{},False{}),
      b3(False{},False{},True{}),
      b3(False{},True{},False{})),
    vec6(Finite.Vec(Finite.Vec(Bool,3n),3n),
      g3,
      g3,
      g3,
      grid3(b3(False{},True{},False{}),f3,f3),
      grid3(b3(False{},False{},True{}),f3,f3),
      grid3(f3,b3(False{},True{},False{}),f3)),
    false_grids(6n,3n)
  }

# [impl->req~clafer-checker-witnesses~1]
def uncovered() -> Candidate.Candidate<6n,4n>:
  +f4: Finite.Vec(Bool,4n) = false_vec(4n)
  +g4: Finite.Vec(Finite.Vec(Bool,4n),4n) = false_grid(4n,4n)
  Candidate.Candidate{
    i4_0(),
    vec6(Finite.Vec(Bool,4n),
      b4(True{},False{},False{},False{}),
      b4(False{},True{},True{},True{}),
      b4(False{},True{},True{},False{}),
      b4(False{},True{},False{},False{}),
      b4(False{},False{},True{},False{}),
      b4(False{},False{},False{},True{})),
    vec6(Finite.Vec(Finite.Vec(Bool,4n),4n),
      g4,
      g4,
      g4,
      grid4(b4(False{},True{},False{},False{}),f4,f4,f4),
      grid4(b4(False{},False{},True{},False{}),f4,f4,f4),
      grid4(f4,b4(False{},False{},False{},True{}),f4,f4)),
    false_grids(6n,4n)
  }

# [impl->req~clafer-checker-witnesses~1]
def empty_classes() -> Candidate.Candidate<6n,1n>:
  Candidate.Candidate{
    i1_0(),
    vec6(Finite.Vec(Bool,1n),
      b1(True{}),b1(False{}),b1(False{}),b1(False{}),b1(False{}),b1(False{})),
    false_grids(6n,1n),
    false_grids(6n,1n)
  }

# [impl->req~clafer-checker-witnesses~1]
def missing_child() -> Candidate.Candidate<6n,3n>:
  +f3: Finite.Vec(Bool,3n) = false_vec(3n)
  +g3: Finite.Vec(Finite.Vec(Bool,3n),3n) = false_grid(3n,3n)
  Candidate.Candidate{
    i3_0(),
    vec6(Finite.Vec(Bool,3n),
      b3(True{},False{},False{}),
      b3(False{},True{},True{}),
      b3(False{},True{},True{}),
      b3(False{},True{},False{}),
      b3(False{},False{},True{}),
      b3(False{},False{},False{})),
    vec6(Finite.Vec(Finite.Vec(Bool,3n),3n),
      g3,
      g3,
      g3,
      grid3(b3(False{},True{},False{}),f3,f3),
      grid3(b3(False{},False{},True{}),f3,f3),
      g3),
    false_grids(6n,3n)
  }

# [impl->req~clafer-checker-witnesses~1]
def tree_overlap_cand() -> Candidate.Candidate<5n,2n>:
  +f2: Finite.Vec(Bool,2n) = false_vec(2n)
  +g2: Finite.Vec(Finite.Vec(Bool,2n),2n) = false_grid(2n,2n)
  Candidate.Candidate{
    i2_0(),
    vec5(Finite.Vec(Bool,2n),
      b2(True{},False{}),
      b2(False{},True{}),
      b2(False{},True{}),
      b2(False{},True{}),
      b2(False{},True{})),
    vec5(Finite.Vec(Finite.Vec(Bool,2n),2n),
      g2,
      g2,
      g2,
      grid2(b2(False{},True{}),f2),
      grid2(b2(False{},True{}),f2)),
    false_grids(5n,2n)
  }

# [impl->req~clafer-checker-witnesses~1]
def distinct_trees_cand() -> Candidate.Candidate<5n,3n>:
  +f3: Finite.Vec(Bool,3n) = false_vec(3n)
  +g3: Finite.Vec(Finite.Vec(Bool,3n),3n) = false_grid(3n,3n)
  Candidate.Candidate{
    i3_0(),
    vec5(Finite.Vec(Bool,3n),
      b3(True{},False{},False{}),
      b3(False{},True{},False{}),
      b3(False{},False{},True{}),
      b3(False{},True{},False{}),
      b3(False{},False{},True{})),
    vec5(Finite.Vec(Finite.Vec(Bool,3n),3n),
      g3,
      g3,
      g3,
      grid3(b3(False{},True{},False{}),f3,f3),
      grid3(b3(False{},False{},True{}),f3,f3)),
    false_grids(5n,3n)
  }

# [impl->req~clafer-checker-witnesses~1]
def cycle() -> Candidate.Candidate<3n,3n>:
  +f3: Finite.Vec(Bool,3n) = false_vec(3n)
  +g3: Finite.Vec(Finite.Vec(Bool,3n),3n) = false_grid(3n,3n)
  Candidate.Candidate{
    i3_0(),
    vec3(Finite.Vec(Bool,3n),
      b3(True{},False{},False{}),
      b3(False{},True{},False{}),
      b3(False{},False{},True{})),
    vec3(Finite.Vec(Finite.Vec(Bool,3n),3n),
      g3,
      grid3(b3(False{},True{},False{}),f3,f3),
      grid3(f3,b3(False{},False{},True{}),f3)),
    vec3(Finite.Vec(Finite.Vec(Bool,3n),3n),
      g3,
      grid3(f3,b3(False{},False{},True{}),f3),
      grid3(f3,f3,b3(False{},True{},False{})))
  }

# [impl->req~clafer-checker-witnesses~1]
def shared_target() -> Candidate.Candidate<3n,5n>:
  +f5: Finite.Vec(Bool,5n) = false_vec(5n)
  +g5: Finite.Vec(Finite.Vec(Bool,5n),5n) = false_grid(5n,5n)
  Candidate.Candidate{
    i5_0(),
    vec3(Finite.Vec(Bool,5n),
      b5(True{},False{},False{},False{},False{}),
      b5(False{},True{},True{},False{},False{}),
      b5(False{},False{},False{},True{},True{})),
    vec3(Finite.Vec(Finite.Vec(Bool,5n),5n),
      g5,
      grid5(b5(False{},True{},True{},False{},False{}),f5,f5,f5,f5),
      grid5(f5,b5(False{},False{},False{},True{},False{}),
        b5(False{},False{},False{},False{},True{}),f5,f5)),
    vec3(Finite.Vec(Finite.Vec(Bool,5n),5n),
      g5,
      g5,
      grid5(f5,f5,f5,b5(False{},True{},False{},False{},False{}),
        b5(False{},True{},False{},False{},False{})))
  }

# [impl->req~clafer-checker-witnesses~1]
def multiple_parents() -> Candidate.Candidate<3n,5n>:
  +f5: Finite.Vec(Bool,5n) = false_vec(5n)
  +g5: Finite.Vec(Finite.Vec(Bool,5n),5n) = false_grid(5n,5n)
  Candidate.Candidate{
    i5_0(),
    vec3(Finite.Vec(Bool,5n),
      b5(True{},False{},False{},False{},False{}),
      b5(False{},True{},True{},False{},False{}),
      b5(False{},False{},False{},True{},True{})),
    vec3(Finite.Vec(Finite.Vec(Bool,5n),5n),
      g5,
      grid5(b5(False{},True{},True{},False{},False{}),f5,f5,f5,f5),
      grid5(f5,b5(False{},False{},False{},True{},False{}),
        b5(False{},False{},False{},True{},True{}),f5,f5)),
    vec3(Finite.Vec(Finite.Vec(Bool,5n),5n),
      g5,
      g5,
      grid5(f5,f5,f5,b5(False{},True{},False{},False{},False{}),
        b5(False{},True{},False{},False{},False{})))
  }

# [impl->req~clafer-checker-witnesses~1]
def multiple_targets() -> Candidate.Candidate<3n,5n>:
  +f5: Finite.Vec(Bool,5n) = false_vec(5n)
  +g5: Finite.Vec(Finite.Vec(Bool,5n),5n) = false_grid(5n,5n)
  Candidate.Candidate{
    i5_0(),
    vec3(Finite.Vec(Bool,5n),
      b5(True{},False{},False{},False{},False{}),
      b5(False{},True{},True{},False{},False{}),
      b5(False{},False{},False{},True{},True{})),
    vec3(Finite.Vec(Finite.Vec(Bool,5n),5n),
      g5,
      grid5(b5(False{},True{},True{},False{},False{}),f5,f5,f5,f5),
      grid5(f5,b5(False{},False{},False{},True{},False{}),
        b5(False{},False{},False{},False{},True{}),f5,f5)),
    vec3(Finite.Vec(Finite.Vec(Bool,5n),5n),
      g5,
      g5,
      grid5(f5,f5,f5,b5(False{},True{},True{},False{},False{}),
        b5(False{},True{},False{},False{},False{})))
  }

# [impl->req~clafer-checker-witnesses~1]
def only_root() -> Candidate.Candidate<3n,1n>:
  Candidate.Candidate{
    i1_0(),
    vec3(Finite.Vec(Bool,1n),b1(True{}),b1(False{}),b1(False{})),
    false_grids(3n,1n),
    false_grids(3n,1n)
  }

# [impl->req~clafer-checker-witnesses~1]
def guarded_cand() -> Candidate.Candidate<3n,2n>:
  +f2: Finite.Vec(Bool,2n) = false_vec(2n)
  +g2: Finite.Vec(Finite.Vec(Bool,2n),2n) = false_grid(2n,2n)
  Candidate.Candidate{
    i2_0(),
    vec3(Finite.Vec(Bool,2n),
      b2(True{},False{}),
      b2(False{},True{}),
      b2(False{},True{})),
    vec3(Finite.Vec(Finite.Vec(Bool,2n),2n),
      g2,
      grid2(b2(False{},True{}),f2),
      g2),
    false_grids(3n,2n)
  }

# ============================================================================
# Section 4: Generic Reachability Table Builder From check_occ == True
# ============================================================================

def cov_slot_of_check(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +habs_chk: {Checker.check_abstracts(n,size,m,c) == True{} : Bool}, +d: Index.At(n)) ->
    Structural.AbstractCoverSlot(n,Index.At(size),m,Candidate.realize(n,size,c),d):
  habs =>
    with_pair_type(
      Structural.AbstractCoverAt(n,Index.At(size),m,Candidate.realize(n,size,c),d),
      Structural.AbstractDisjointAt(n,Index.At(size),m,Candidate.realize(n,size,c),d),
      Structural.AbstractCoverAt(n,Index.At(size),m,Candidate.realize(n,size,c),d),
      Correctness.check_abstracts_sound(n,size,m,c,habs_chk)(d,habs),
      cov => disj => cov)

def parent_step_use_typed(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +d: Index.At(n), +p: Index.At(n),
    hpar: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    +y: Index.At(size), +x: Index.At(size),
    hcont: Structural.InContains(n,Index.At(size),Candidate.realize(n,size,c),d,y,x),
    tres: Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),d,x) &
      (&k: Index.At(n) ->
        ({Core.row_parent(n,m,d) == Some{k} : Maybe<&2,Index.At(n)>} &
         Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),k,y)))) ->
    (&y0: Index.At(size) ->
      (Structural.InContains(n,Index.At(size),Candidate.realize(n,size,c),d,y0,x) &
       Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),p,y0))):
  match tres:
    case (hdx,(+k,(hpar_k,hky))):
      +ekp: {k == p : Index.At(n)} =
        InhViews.some_idx_inj(n,k,p,
          Equal.trans(Maybe<&2,Index.At(n)>,Some{k},Core.row_parent(n,m,d),Some{p},
            Equal.sym(Maybe<&2,Index.At(n)>,Core.row_parent(n,m,d),Some{k},hpar_k),hpar))
      (y,
       (hcont,
        (%ekp : Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),_,y)
         hky)))

def parent_step_use_par(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +htyp_chk: {Checker.check_typed(n,size,m,c) == True{} : Bool},
    +d: Index.At(n), +p: Index.At(n),
    hpar: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
    +x: Index.At(size),
    up: Structural.UniqueParent(n,Index.At(size),Candidate.realize(n,size,c),d,x)) ->
    (&y: Index.At(size) ->
      (Structural.InContains(n,Index.At(size),Candidate.realize(n,size,c),d,y,x) &
       Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),p,y))):
  match up:
    case (+y,(+hcont,uniq)):
      with_pair_type(
        Structural.ContainsTyped(n,Index.At(size),m,Candidate.realize(n,size,c)),
        Structural.DerefTyped(n,Index.At(size),m,Candidate.realize(n,size,c)),
        &y0: Index.At(size) ->
          (Structural.InContains(n,Index.At(size),Candidate.realize(n,size,c),d,y0,x) &
           Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),p,y0)),
        Correctness.check_typed_sound(n,size,m,c,htyp_chk),
        ct => dt => parent_step_use_typed(n,size,m,c,d,p,hpar,y,x,hcont,ct(d,y,x,hcont)))

def clone_opt_idx_eq(+n: Nat, +a: Maybe<&2,Index.At(n)>, +b: Maybe<&2,Index.At(n)>,
    +flag: Bool, +hflag: {Core.opt_idx_eq(n,a,b) == flag : Bool},
    h: {a == b : Maybe<&2,Index.At(n)>}) ->
    Finite.Cell<{a == b : Maybe<&2,Index.At(n)>},{a == b : Maybe<&2,Index.At(n)>}>:
  match flag:
    case True{}:
      Finite.Cell{Core.opt_idx_eq_sound(n,a,b,hflag),Core.opt_idx_eq_sound(n,a,b,hflag)}
    case False{}:
      Index.absurd(
        Finite.Cell<{a == b : Maybe<&2,Index.At(n)>},{a == b : Maybe<&2,Index.At(n)>}>,
        Correctness.false_absurd(Core.opt_idx_eq(n,a,b),hflag,Core.opt_idx_eq_complete(n,a,b,h)))

def parent_slot_use(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +htyp_chk: {Checker.check_typed(n,size,m,c) == True{} : Bool},
    +hpar_chk: {Checker.check_parents(n,size,m,c) == True{} : Bool},
    +d: Index.At(n), +p: Index.At(n), +x: Index.At(size),
    hx: Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),d,x),
    hpars: Finite.Cell<{Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>},
      {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>}>) ->
    (&y: Index.At(size) ->
      (Structural.InContains(n,Index.At(size),Candidate.realize(n,size,c),d,y,x) &
       Structural.InHead(n,Index.At(size),Candidate.realize(n,size,c),p,y))):
  match hpars:
    case Finite.Cell{hpar1,hpar2}:
      parent_step_use_par(n,size,m,c,htyp_chk,d,p,hpar1,x,
        Correctness.check_parents_sound(n,size,m,c,hpar_chk)(d,p,hpar2,x,hx))

def parent_slot_of_check(+n: Nat, +size: Nat, +m: Core.Core<n>, +c: Candidate.Candidate<n,size>,
    +htyp_chk: {Checker.check_typed(n,size,m,c) == True{} : Bool},
    +hpar_chk: {Checker.check_parents(n,size,m,c) == True{} : Bool},
    +d: Index.At(n)) ->
    Structural.ParentStepSlot(n,Index.At(size),m,Candidate.realize(n,size,c),d):
  p => hpar => x => hx =>
    parent_slot_use(n,size,m,c,htyp_chk,hpar_chk,d,p,x,hx,
      clone_opt_idx_eq(n,Core.row_parent(n,m,d),Some{p},
        Core.opt_idx_eq(n,Core.row_parent(n,m,d),Some{p}),{==},hpar))

def nested_cov_table() ->
    Structural.AbstractCoverTable(6n,Index.At(4n),inheritance(),Candidate.realize(6n,4n,nested())):
  (cov_slot_of_check(6n,4n,inheritance(),nested(),{==},i6_0()),
  (cov_slot_of_check(6n,4n,inheritance(),nested(),{==},i6_1()),
  (cov_slot_of_check(6n,4n,inheritance(),nested(),{==},i6_2()),
  (cov_slot_of_check(6n,4n,inheritance(),nested(),{==},i6_3()),
  (cov_slot_of_check(6n,4n,inheritance(),nested(),{==},i6_4()),
  (cov_slot_of_check(6n,4n,inheritance(),nested(),{==},i6_5()),Unit{}))))))

def nested_parent_table() ->
    Structural.ParentStepTable(6n,Index.At(4n),inheritance(),Candidate.realize(6n,4n,nested())):
  (parent_slot_of_check(6n,4n,inheritance(),nested(),{==},{==},i6_0()),
  (parent_slot_of_check(6n,4n,inheritance(),nested(),{==},{==},i6_1()),
  (parent_slot_of_check(6n,4n,inheritance(),nested(),{==},{==},i6_2()),
  (parent_slot_of_check(6n,4n,inheritance(),nested(),{==},{==},i6_3()),
  (parent_slot_of_check(6n,4n,inheritance(),nested(),{==},{==},i6_4()),
  (parent_slot_of_check(6n,4n,inheritance(),nested(),{==},{==},i6_5()),Unit{}))))))

# ============================================================================
# Section 5: Guarded 3-Declaration Selected Core Proof (inherited_realization/Source)
# ============================================================================

def guarded_rcore() -> InhCore.Core<3n>:
  InhCore.of_ast(InhSource.guarded_ast(),InhSource.g_sing())

def guarded_sel_exp_ok(+d: Index.At(3n),
    hd: {InhCore.explicit_abstract_at(3n,guarded_rcore(),d) == True{} : Bool}) ->
    ({Core.row_abstract(3n,InhSource.guarded_core(),d) == True{} : Bool} &
     {Core.row_parent(3n,InhSource.guarded_core(),d) == None{} : Maybe<&2,Index.At(3n)>}):
  match d:
    case Index.ZeroIndex{}:
      Index.absurd({Core.row_abstract(3n,InhSource.guarded_core(),InhSource.g_sing()) == True{} : Bool} &
        {Core.row_parent(3n,InhSource.guarded_core(),InhSource.g_sing()) == None{} : Maybe<&2,Index.At(3n)>},Logic.false_true(hd))
    case Index.NextIndex{Index.ZeroIndex{}}:
      Index.absurd({Core.row_abstract(3n,InhSource.guarded_core(),InhSource.g_sub()) == True{} : Bool} &
        {Core.row_parent(3n,InhSource.guarded_core(),InhSource.g_sub()) == None{} : Maybe<&2,Index.At(3n)>},Logic.false_true(hd))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: ({==},{==})
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd({Core.row_abstract(3n,InhSource.guarded_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}) == True{} : Bool} &
        {Core.row_parent(3n,InhSource.guarded_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}) == None{} : Maybe<&2,Index.At(3n)>},emp)

def guarded_sel_par_none_exp(+d: Index.At(3n),
    hp: {Core.row_parent(3n,InhSource.guarded_core(),d) == None{} : Maybe<&2,Index.At(3n)>},
    ha: {Core.row_abstract(3n,InhSource.guarded_core(),d) == True{} : Bool}) ->
    {InhCore.explicit_abstract_at(3n,guarded_rcore(),d) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}: Index.absurd({False{} == True{} : Bool},Logic.false_true(ha))
    case Index.NextIndex{Index.ZeroIndex{}}: Index.absurd({False{} == True{} : Bool},Logic.false_true(ha))
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}: {==}
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd({InhCore.explicit_abstract_at(3n,guarded_rcore(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}) == True{} : Bool},emp)

def guarded_sel_sup_ok(+d: Index.At(3n), +c: Index.At(3n),
    hs: {Core.row_super(3n,InhSource.guarded_core(),d) == Some{c} : Maybe<&2,Index.At(3n)>}) ->
    ({InhCore.explicit_abstract_at(3n,guarded_rcore(),c) == True{} : Bool} &
     {Core.row_ref(3n,InhSource.guarded_core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(3n)>}):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(3n),
        {InhCore.explicit_abstract_at(3n,guarded_rcore(),c) == True{} : Bool} &
        {Core.row_ref(3n,InhSource.guarded_core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(3n)>},c,hs)
    case Index.NextIndex{Index.ZeroIndex{}}:
      %InhViews.some_idx_inj(3n,InhSource.g_abs(),c,hs) :
        ({InhCore.explicit_abstract_at(3n,guarded_rcore(),_) == True{} : Bool} &
         {Core.row_ref(3n,InhSource.guarded_core(),_) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(3n)>})
      ({==},{==})
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(3n),
        {InhCore.explicit_abstract_at(3n,guarded_rcore(),c) == True{} : Bool} &
        {Core.row_ref(3n,InhSource.guarded_core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(3n)>},c,hs)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(
        {InhCore.explicit_abstract_at(3n,guarded_rcore(),c) == True{} : Bool} &
        {Core.row_ref(3n,InhSource.guarded_core(),c) == FamilyRef.Basic{} : FamilyRef.Reference<Index.At(3n)>},emp)

def guarded_sel_tgt_ok(+d: Index.At(3n), +t: Index.At(3n),
    ht: {Core.row_target(3n,InhSource.guarded_core(),d) == Some{t} : Maybe<&2,Index.At(3n)>}) ->
    {FamilyRef.present(Index.At(3n),Core.row_parent(3n,InhSource.guarded_core(),d)) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(3n),{FamilyRef.present(Index.At(3n),Core.row_parent(3n,InhSource.guarded_core(),InhSource.g_sing())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.ZeroIndex{}}:
      none_some_absurd(Index.At(3n),{FamilyRef.present(Index.At(3n),Core.row_parent(3n,InhSource.guarded_core(),InhSource.g_sub())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(3n),{FamilyRef.present(Index.At(3n),Core.row_parent(3n,InhSource.guarded_core(),InhSource.g_abs())) == True{} : Bool},t,ht)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd({FamilyRef.present(Index.At(3n),Core.row_parent(3n,InhSource.guarded_core(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}})) == True{} : Bool},emp)

def guarded_sel_subrank(+d: Index.At(3n), +c: Index.At(3n),
    hd: {InhCore.explicit_abstract_at(3n,guarded_rcore(),d) == True{} : Bool},
    hs: {Core.row_super(3n,InhSource.guarded_core(),c) == Some{d} : Maybe<&2,Index.At(3n)>}) ->
    Order.LE(1n+Finite.get(Nat,3n,InhSource.guarded_rank_vec(),c),Finite.get(Nat,3n,InhSource.guarded_rank_vec(),d)):
  match c:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(3n),Order.LE(1n+Finite.get(Nat,3n,InhSource.guarded_rank_vec(),InhSource.g_sing()),Finite.get(Nat,3n,InhSource.guarded_rank_vec(),d)),d,hs)
    case Index.NextIndex{Index.ZeroIndex{}}:
      %InhViews.some_idx_inj(3n,InhSource.g_abs(),d,hs) :
        Order.LE(1n+Finite.get(Nat,3n,InhSource.guarded_rank_vec(),InhSource.g_sub()),Finite.get(Nat,3n,InhSource.guarded_rank_vec(),_))
      Unit{}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(3n),Order.LE(1n+Finite.get(Nat,3n,InhSource.guarded_rank_vec(),InhSource.g_abs()),Finite.get(Nat,3n,InhSource.guarded_rank_vec(),d)),d,hs)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(Order.LE(1n+Finite.get(Nat,3n,InhSource.guarded_rank_vec(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}),Finite.get(Nat,3n,InhSource.guarded_rank_vec(),d)),emp)

def guarded_sel_parentrank(+d: Index.At(3n), +p: Index.At(3n),
    hd: {InhCore.explicit_abstract_at(3n,guarded_rcore(),d) == False{} : Bool},
    hp: {Core.row_parent(3n,InhSource.guarded_core(),d) == Some{p} : Maybe<&2,Index.At(3n)>}) ->
    Order.LE(1n+Finite.get(Nat,3n,InhSource.guarded_rank_vec(),p),Finite.get(Nat,3n,InhSource.guarded_rank_vec(),d)):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(3n),Order.LE(1n+Finite.get(Nat,3n,InhSource.guarded_rank_vec(),p),Finite.get(Nat,3n,InhSource.guarded_rank_vec(),InhSource.g_sing())),p,hp)
    case Index.NextIndex{Index.ZeroIndex{}}:
      %InhViews.some_idx_inj(3n,InhSource.g_sing(),p,hp) :
        Order.LE(1n+Finite.get(Nat,3n,InhSource.guarded_rank_vec(),_),Finite.get(Nat,3n,InhSource.guarded_rank_vec(),InhSource.g_sub()))
      Unit{}
    case Index.NextIndex{Index.NextIndex{Index.ZeroIndex{}}}:
      none_some_absurd(Index.At(3n),Order.LE(1n+Finite.get(Nat,3n,InhSource.guarded_rank_vec(),p),Finite.get(Nat,3n,InhSource.guarded_rank_vec(),InhSource.g_abs())),p,hp)
    case Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}}:
      Index.absurd(Order.LE(1n+Finite.get(Nat,3n,InhSource.guarded_rank_vec(),p),Finite.get(Nat,3n,InhSource.guarded_rank_vec(),Index.NextIndex{Index.NextIndex{Index.NextIndex{emp}}})),emp)

def guarded_selected() -> InhCore.Selected(3n,guarded_rcore()):
  (guarded_sel_exp_ok,
   (guarded_sel_par_none_exp,
    (guarded_sel_sup_ok,
     (guarded_sel_tgt_ok,
      (InhSource.guarded_rank_vec(),(guarded_sel_subrank,guarded_sel_parentrank))))))

# ============================================================================
# Section 6: Compact 2-Decl Finite Model For Representation.finite_model_representable
# ============================================================================

# [impl->req~clafer-checker-witnesses~1]
def rep_core() -> Core.Core<2n>:
  Core.Core{
    i2_0(),
    vec2(Family.Row<Index.At(2n)>,
      Family.Row{None{},FamilyRef.Basic{},None{},Syntax.SyntheticRoot{},False{},
        Name.Name{"Sing",{==}},one(),gnum(unrestricted())},
      Family.Row{Some{i2_0()},FamilyRef.Basic{},None{},Syntax.User{},False{},
        Name.Name{"A",{==}},one(),gnum(unrestricted())}),
    ids2(),
    vec2(Builtin.Range,unrestricted(),unrestricted())
  }

def rep_core_wf() -> Core.WellFormed<2n,rep_core()>:
  Core.WellFormed{vec2(Nat,0n,1n),vec2(Nat,0n,0n),{==}}

def rep_core_supported() -> Core.Supported<2n,rep_core()>:
  Core.Supported{{==}}

def rep_tables() -> Representation.DecidableTables<2n,2n>:
  +f2: Finite.Vec(Bool,2n) = false_vec(2n)
  +g2: Finite.Vec(Finite.Vec(Bool,2n),2n) = false_grid(2n,2n)
  Representation.DecidableTables{
    vec2(Finite.Vec(Bool,2n),b2(True{},False{}),b2(False{},True{})),
    vec2(Finite.Vec(Finite.Vec(Bool,2n),2n),g2,grid2(b2(False{},True{}),f2)),
    false_grids(2n,2n)
  }

def rep_cand() -> Candidate.Candidate<2n,2n>:
  Representation.encode(2n,2n,i2_0(),rep_tables())

def rep_config() -> Structural.Configuration<2n,Index.At(2n)>:
  Candidate.realize(2n,2n,rep_cand())

def rep_graph() ->
    Graph.Code<Index.At(2n),FamOcc.MapId<Index.At(2n),Core.core_family(2n,rep_core())>,
      Vertex.Code<Index.At(2n)>,Arrow.Code<Index.At(2n)>>:
  Interpret.interpret_code(2n,Index.At(2n),rep_core(),rep_config())

def rep_span_table() -> Normalization.ModelTable<2n,Index.At(2n)>:
  +m: Core.Core<2n> = rep_core()
  +s: Structural.Configuration<2n,Index.At(2n)> = rep_config()
  +v0: Vertex.Code<Index.At(2n)> = Structural.head_at(2n,Index.At(2n),s,i2_0())
  +v1: Vertex.Code<Index.At(2n)> = Structural.head_at(2n,Index.At(2n),s,i2_1())
  Normalization.ModelTable{
    Structural.config_heads(2n,Index.At(2n),s),
    vec2(Arrow.Code<Index.At(2n)>,
      Normalization.empty_arrow(Index.At(2n),v0,v0),
      Interpret.head_arrow(2n,Index.At(2n),m,s,i2_1())),
    vec2(Arrow.Code<Index.At(2n)>,
      Normalization.empty_arrow(Index.At(2n),v0,v0),
      Interpret.parent_arrow(2n,Index.At(2n),m,s,i2_1())),
    vec2(Arrow.Code<Index.At(2n)>,
      Normalization.empty_arrow(Index.At(2n),v0,v0),
      Normalization.empty_arrow(Index.At(2n),v1,v1)),
    vec2(Arrow.Code<Index.At(2n)>,
      Normalization.empty_arrow(Index.At(2n),v0,v0),
      Normalization.empty_arrow(Index.At(2n),v0,v1)),
    vec2(Arrow.Code<Index.At(2n)>,
      Normalization.empty_arrow(Index.At(2n),v0,v0),
      Normalization.empty_arrow(Index.At(2n),v1,v1))
  }

def rep_norm_config() -> Structural.Configuration<2n,Index.At(2n)>:
  Normalization.normalize_code(2n,Index.At(2n),rep_span_table(),i2_0())

def id_bij2() -> Structural.AmbientBijection<Index.At(2n),Index.At(2n)>:
  Structural.AmbientBijection{Fn.identity(Index.At(2n)),Fn.identity(Index.At(2n))}

def id_bij2_vec_rel(+len: Nat, +us: Finite.Vec(Index.At(2n),len)) ->
    Structural.VecBijectionRel(Index.At(2n),Index.At(2n),id_bij2(),len,us,us):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match us:
        case Finite.Cell{u,ut}: Finite.Cell{Finite.Cell{{==},{==}},id_bij2_vec_rel(p,ut)}

def id_bij2_valid() -> Structural.BijectionValid<Index.At(2n),Index.At(2n),id_bij2()>:
  Structural.BijectionValid{
    len => us => (us,id_bij2_vec_rel(len,us)),
    len => vs => (vs,id_bij2_vec_rel(len,vs))
  }

def id_bij2_valid_copies(+k: Nat) ->
    Structural.Copies(k,Structural.BijectionValid<Index.At(2n),Index.At(2n),id_bij2()>):
  match k:
    case 0n: Unit{}
    case 1n+p: (id_bij2_valid(),id_bij2_valid_copies(p))

def rep_typed() -> Structural.Typed(2n,Index.At(2n),rep_core(),rep_config()):
  Correctness.check_typed_sound(2n,2n,rep_core(),rep_cand(),{==})

def rep_typed_copies(+k: Nat) -> Structural.Copies(k,Structural.Typed(2n,Index.At(2n),rep_core(),rep_config())):
  match k:
    case 0n: Unit{}
    case 1n+p: (rep_typed(),rep_typed_copies(p))

def rep_admitted() -> Structural.Admitted(2n,Index.At(2n),rep_config()):
  Candidate.realize_admitted(2n,2n,rep_cand())

def rep_admitted_copies(+k: Nat) -> Structural.Copies(k,Structural.Admitted(2n,Index.At(2n),rep_config())):
  match k:
    case 0n: Unit{}
    case 1n+p: (rep_admitted(),rep_admitted_copies(p))

def rep_local() -> Bridge.LocalConditions(2n,Index.At(2n),rep_core(),rep_config()):
  (Correctness.check_inherits_sound(2n,2n,rep_core(),rep_cand(),{==}),
   (Correctness.check_parents_sound(2n,2n,rep_core(),rep_cand(),{==}),
    (Correctness.check_references_sound(2n,2n,rep_core(),rep_cand(),{==}),
     (Correctness.check_keys_sound(2n,2n,rep_core(),rep_cand(),{==}),
      Correctness.check_multiplicities_sound(2n,2n,rep_core(),rep_cand(),{==})))))

def rep_local_copies(+k: Nat) ->
    Structural.Copies(k,Bridge.LocalConditions(2n,Index.At(2n),rep_core(),rep_config())):
  match k:
    case 0n: Unit{}
    case 1n+p: (rep_local(),rep_local_copies(p))

def rep_cfib_in_head(+d: Index.At(2n), +pu: Index.At(2n),
    +y: Structural.ContainsFiber<2n,Index.At(2n),rep_config(),d,pu>) ->
    Structural.InHead(2n,Index.At(2n),rep_config(),d,
      Structural.contains_fiber_obj(2n,Index.At(2n),rep_config(),d,pu,y)):
  Structural.with_contains_fiber(2n,Index.At(2n),rep_config(),d,pu,
    z => Structural.InHead(2n,Index.At(2n),rep_config(),d,
      Structural.contains_fiber_obj(2n,Index.At(2n),rep_config(),d,pu,z)),
    y,
    xu => mem =>
      with_pair_type(
        Structural.InHead(2n,Index.At(2n),rep_config(),d,xu),
        &c: Index.At(2n) -> ({Core.row_parent(2n,rep_core(),d) == Some{c} : Maybe<&2,Index.At(2n)>} &
          Structural.InHead(2n,Index.At(2n),rep_config(),c,pu)),
        Structural.InHead(2n,Index.At(2n),rep_config(),d,xu),
        Correctness.check_contains_typed_sound(2n,2n,rep_core(),rep_cand(),{==})(d,pu,xu,mem),
        hx => par => hx))

def rep_contains_heads_vec(+d: Index.At(2n), +pu: Index.At(2n), +len: Nat,
    +ys: Finite.Vec(Structural.ContainsFiber<2n,Index.At(2n),rep_config(),d,pu>,len)) ->
    Interpret.ContainsHeadsVec(2n,Index.At(2n),rep_config(),d,pu,len,ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match ys:
        case Finite.Cell{y,yt}:
          Finite.Cell{rep_cfib_in_head(d,pu,y),rep_contains_heads_vec(d,pu,p,yt)}

def rep_batch_contains_heads() -> Interpret.BatchContainsHeads(2n,Index.At(2n),rep_config()):
  d => pu => len => ys => rep_contains_heads_vec(d,pu,len,ys)

def rep_batch_deref_targets_at(+d: Index.At(2n), +t: Index.At(2n),
    htgt: {Core.row_target(2n,rep_core(),d) == Some{t} : Maybe<&2,Index.At(2n)>},
    +len: Nat, +xs: Finite.Vec(Index.At(2n),len),
    hxs: Interpret.HeadMembersVec(2n,Index.At(2n),rep_config(),d,len,xs)) ->
    Interpret.DerefStepsVec(2n,Index.At(2n),rep_core(),rep_config(),d,len,xs):
  match d:
    case Index.ZeroIndex{}:
      none_some_absurd(Index.At(2n),
        Interpret.DerefStepsVec(2n,Index.At(2n),rep_core(),rep_config(),i2_0(),len,xs),t,htgt)
    case Index.NextIndex{Index.ZeroIndex{}}:
      none_some_absurd(Index.At(2n),
        Interpret.DerefStepsVec(2n,Index.At(2n),rep_core(),rep_config(),i2_1(),len,xs),t,htgt)
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd(
        Interpret.DerefStepsVec(2n,Index.At(2n),rep_core(),rep_config(),
          Index.NextIndex{Index.NextIndex{emp}},len,xs),emp)

def rep_batch_deref_targets() -> Interpret.BatchDerefTargets(2n,Index.At(2n),rep_core(),rep_config()):
  d => t => htgt => len => xs => hxs => rep_batch_deref_targets_at(d,t,htgt,len,xs,hxs)

def rep_local_is_model() -> Bridge.LocalIsModel(2n,Index.At(2n),rep_core(),rep_graph()):
  Bridge.local_model(2n,Index.At(2n),rep_core(),rep_config(),rep_core_supported(),
    rep_typed_copies(3n),rep_admitted_copies(13n),rep_local_copies(4n),
    rep_batch_contains_heads(),rep_batch_deref_targets(),rep_batch_deref_targets())

def rep_local_is_model_copies(+k: Nat) ->
    Structural.Copies(k,Bridge.LocalIsModel(2n,Index.At(2n),rep_core(),rep_graph())):
  match k:
    case 0n: Unit{}
    case 1n+p: (rep_local_is_model(),rep_local_is_model_copies(p))

def rep_adm() -> Normalization.NormAdm(2n,Index.At(2n),rep_core(),rep_graph()):
  Normalization.with_pair_type(
    Graph.Valid(Index.At(2n),FamOcc.MapId<Index.At(2n),Core.core_family(2n,rep_core())>,
      Vertex.Code<Index.At(2n)>,Arrow.Code<Index.At(2n)>,
      LocalBank.graph(Index.At(2n),Core.core_family(2n,rep_core())),
      Binding.shape(Index.At(2n)),rep_graph()),
    Normalization.NormAdm(2n,Index.At(2n),rep_core(),rep_graph()),
    Normalization.NormAdm(2n,Index.At(2n),rep_core(),rep_graph()),
    Interpret.interpret_admitted(2n,Index.At(2n),rep_core(),rep_config(),
      rep_admitted(),rep_admitted(),rep_admitted()),
    gv => adm => adm)

def rep_adm_copies(+k: Nat) ->
    Structural.Copies(k,Normalization.NormAdm(2n,Index.At(2n),rep_core(),rep_graph())):
  match k:
    case 0n: Unit{}
    case 1n+p: (rep_adm(),rep_adm_copies(p))

def rep_table_aligned() ->
    Normalization.TableAligned(2n,Index.At(2n),rep_core(),rep_graph(),rep_span_table()):
  Finite.Cell{
    Normalization.SlotAligned{{==},Normalization.HeadSlotInactive{{==},{==}},
      Normalization.DerefSlotInactive{{==},{==}},Normalization.TargetSlotNoParent{{==}},
      Normalization.InclSlotInactive{{==}}},
  Finite.Cell{
    Normalization.SlotAligned{{==},Normalization.HeadSlotActive{{==},{==},{==},{==},{==},{==},{==}},
      Normalization.DerefSlotInactive{{==},{==}},Normalization.TargetSlotNoRef{{==}},
      Normalization.InclSlotInactive{{==}}},
  Unit{}}}

def bit_row0_eq_0(+p: Index.At(2n),
    +hp: {Finite.get(Bool,2n,b2(True{},False{}),p) == True{} : Bool}) -> {p == i2_0() : Index.At(2n)}:
  match p:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{Index.ZeroIndex{}}: Index.absurd({i2_1() == i2_0() : Index.At(2n)},Logic.false_true(hp))
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd({Index.NextIndex{Index.NextIndex{emp}} == i2_0() : Index.At(2n)},emp)

def bit_row1_eq_1(+x: Index.At(2n),
    +hx: {Finite.get(Bool,2n,b2(False{},True{}),x) == True{} : Bool}) -> {x == i2_1() : Index.At(2n)}:
  match x:
    case Index.ZeroIndex{}: Index.absurd({i2_0() == i2_1() : Index.At(2n)},Logic.false_true(hx))
    case Index.NextIndex{Index.ZeroIndex{}}: {==}
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd({Index.NextIndex{Index.NextIndex{emp}} == i2_1() : Index.At(2n)},emp)

def true_index_r0_eq(+t1: Candidate.TrueIndex<2n,b2(True{},False{})>,
    +t2: Candidate.TrueIndex<2n,b2(True{},False{})>) ->
    {t1 == t2 : Candidate.TrueIndex<2n,b2(True{},False{})>}:
  match t1 t2:
    case Candidate.TrueIndex{i1,ok1} Candidate.TrueIndex{i2,ok2}:
      Candidate.true_index_injective(2n,b2(True{},False{}),
        Candidate.TrueIndex{i1,ok1},Candidate.TrueIndex{i2,ok2},
        Equal.trans(Index.At(2n),i1,i2_0(),i2,
          bit_row0_eq_0(i1,ok1),
          Equal.sym(Index.At(2n),i2,i2_0(),bit_row0_eq_0(i2,ok2))))

def true_index_r1_eq(+t1: Candidate.TrueIndex<2n,b2(False{},True{})>,
    +t2: Candidate.TrueIndex<2n,b2(False{},True{})>) ->
    {t1 == t2 : Candidate.TrueIndex<2n,b2(False{},True{})>}:
  match t1 t2:
    case Candidate.TrueIndex{i1,ok1} Candidate.TrueIndex{i2,ok2}:
      Candidate.true_index_injective(2n,b2(False{},True{}),
        Candidate.TrueIndex{i1,ok1},Candidate.TrueIndex{i2,ok2},
        Equal.trans(Index.At(2n),i1,i2_1(),i2,
          bit_row1_eq_1(i1,ok1),
          Equal.sym(Index.At(2n),i2,i2_1(),bit_row1_eq_1(i2,ok2))))

def true_index_r0_box_eq(+bx: Vertex.Box<Candidate.TrueIndex<2n,b2(True{},False{})>>,
    +by: Vertex.Box<Candidate.TrueIndex<2n,b2(True{},False{})>>) ->
    {bx == by : Vertex.Box<Candidate.TrueIndex<2n,b2(True{},False{})>>}:
  match bx by:
    case Vertex.Box{t1} Vertex.Box{t2}:
      Equal.cong(Candidate.TrueIndex<2n,b2(True{},False{})>,
        Vertex.Box<Candidate.TrueIndex<2n,b2(True{},False{})>>,
        t => Vertex.Box{t},t1,t2,true_index_r0_eq(t1,t2))

def true_index_r1_box_eq(+bx: Vertex.Box<Candidate.TrueIndex<2n,b2(False{},True{})>>,
    +by: Vertex.Box<Candidate.TrueIndex<2n,b2(False{},True{})>>) ->
    {bx == by : Vertex.Box<Candidate.TrueIndex<2n,b2(False{},True{})>>}:
  match bx by:
    case Vertex.Box{t1} Vertex.Box{t2}:
      Equal.cong(Candidate.TrueIndex<2n,b2(False{},True{})>,
        Vertex.Box<Candidate.TrueIndex<2n,b2(False{},True{})>>,
        t => Vertex.Box{t},t1,t2,true_index_r1_eq(t1,t2))

def true_index_r0_batch_inj(+len: Nat,
    +xs: Finite.Vec(Vertex.Box<Candidate.TrueIndex<2n,b2(True{},False{})>>,len),
    +ys: Finite.Vec(Vertex.Box<Candidate.TrueIndex<2n,b2(True{},False{})>>,len)) ->
    Normalization.VecCarrierEq(Vertex.Box<Candidate.TrueIndex<2n,b2(True{},False{})>>,len,xs,ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          Finite.Cell{true_index_r0_box_eq(x,y),true_index_r0_batch_inj(p,xt,yt)}

def true_index_r1_batch_inj(+len: Nat,
    +xs: Finite.Vec(Vertex.Box<Candidate.TrueIndex<2n,b2(False{},True{})>>,len),
    +ys: Finite.Vec(Vertex.Box<Candidate.TrueIndex<2n,b2(False{},True{})>>,len)) ->
    Normalization.VecCarrierEq(Vertex.Box<Candidate.TrueIndex<2n,b2(False{},True{})>>,len,xs,ys):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs ys:
        case Finite.Cell{x,xt} Finite.Cell{y,yt}:
          Finite.Cell{true_index_r1_box_eq(x,y),true_index_r1_batch_inj(p,xt,yt)}

def true_index_vals(+size: Nat, +row: Finite.Vec(Bool,size), +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Candidate.TrueIndex<size,row>>,len)) -> Finite.Vec(Index.At(size),len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{bx,xt}:
          Finite.Cell{Candidate.true_index_val(size,row,Vertex.unbox(Candidate.TrueIndex<size,row>,bx)),
            true_index_vals(size,row,p,xt)}

def true_index_vals_at(+size: Nat, +row: Finite.Vec(Bool,size), +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Candidate.TrueIndex<size,row>>,len)) ->
    Structural.VecAt(Vertex.Box<Candidate.TrueIndex<size,row>>,Index.At(size),
      Vertex.embedding(Index.At(size),Candidate.head_vertex(size,row)),
      len,xs,true_index_vals(size,row,len,xs)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{bx,xt}: Finite.Cell{{==},true_index_vals_at(size,row,p,xt)}

def true_index_batch_real(+size: Nat, +row: Finite.Vec(Bool,size)) ->
    Structural.BatchRealizes(Vertex.Box<Candidate.TrueIndex<size,row>>,Index.At(size),
      Vertex.embedding(Index.At(size),Candidate.head_vertex(size,row))):
  len => xs => (true_index_vals(size,row,len,xs),true_index_vals_at(size,row,len,xs))

def map_rlink_left_vec(-src: Vertex.Code<Index.At(2n)>, -dst: Vertex.Code<Index.At(2n)>,
    -rel: Vertex.Code<Pair.LinkPair<Index.At(2n),Index.At(2n)>>,
    +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,len)) ->
    Finite.Vec(Vertex.Carrier(Index.At(2n),src),len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{bx,xt}:
          Finite.Cell{
            Interpret.rlink_left(Index.At(2n),src,dst,rel,
              Vertex.unbox(Interpret.RestrictedLink<Index.At(2n),src,dst,rel>,bx)),
            map_rlink_left_vec(src,dst,rel,p,xt)}

def map_rlink_left_at(-src: Vertex.Code<Index.At(2n)>, -dst: Vertex.Code<Index.At(2n)>,
    -rel: Vertex.Code<Pair.LinkPair<Index.At(2n),Index.At(2n)>>,
    +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,len)) ->
    Structural.VecAt(Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,
      Vertex.Carrier(Index.At(2n),src),
      Raw.source(Vertex.Carrier(Index.At(2n),src),Vertex.Carrier(Index.At(2n),dst),
        Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,
        Arrow.wrap_span(Vertex.Carrier(Index.At(2n),src),Vertex.Carrier(Index.At(2n),dst),
          Interpret.RestrictedLink<Index.At(2n),src,dst,rel>,
          Interpret.rel_span(Index.At(2n),src,dst,rel))),
      len,xs,map_rlink_left_vec(src,dst,rel,len,xs)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{bx,xt}: Finite.Cell{{==},map_rlink_left_at(src,dst,rel,p,xt)}

def map_rlink_right_vec(-src: Vertex.Code<Index.At(2n)>, -dst: Vertex.Code<Index.At(2n)>,
    -rel: Vertex.Code<Pair.LinkPair<Index.At(2n),Index.At(2n)>>,
    +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,len)) ->
    Finite.Vec(Vertex.Carrier(Index.At(2n),dst),len):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{bx,xt}:
          Finite.Cell{
            Interpret.rlink_right(Index.At(2n),src,dst,rel,
              Vertex.unbox(Interpret.RestrictedLink<Index.At(2n),src,dst,rel>,bx)),
            map_rlink_right_vec(src,dst,rel,p,xt)}

def map_rlink_right_at(-src: Vertex.Code<Index.At(2n)>, -dst: Vertex.Code<Index.At(2n)>,
    -rel: Vertex.Code<Pair.LinkPair<Index.At(2n),Index.At(2n)>>,
    +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,len)) ->
    Structural.VecAt(Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,
      Vertex.Carrier(Index.At(2n),dst),
      Raw.target(Vertex.Carrier(Index.At(2n),src),Vertex.Carrier(Index.At(2n),dst),
        Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,
        Arrow.wrap_span(Vertex.Carrier(Index.At(2n),src),Vertex.Carrier(Index.At(2n),dst),
          Interpret.RestrictedLink<Index.At(2n),src,dst,rel>,
          Interpret.rel_span(Index.At(2n),src,dst,rel))),
      len,xs,map_rlink_right_vec(src,dst,rel,len,xs)):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match xs:
        case Finite.Cell{bx,xt}: Finite.Cell{{==},map_rlink_right_at(src,dst,rel,p,xt)}

def rlink_left_batch_real(-src: Vertex.Code<Index.At(2n)>, -dst: Vertex.Code<Index.At(2n)>,
    -rel: Vertex.Code<Pair.LinkPair<Index.At(2n),Index.At(2n)>>,
    +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,len)) ->
    (&ys: Finite.Vec(Vertex.Carrier(Index.At(2n),src),len) ->
      Structural.VecAt(Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,
        Vertex.Carrier(Index.At(2n),src),
        Raw.source(Vertex.Carrier(Index.At(2n),src),Vertex.Carrier(Index.At(2n),dst),
          Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,
          Arrow.wrap_span(Vertex.Carrier(Index.At(2n),src),Vertex.Carrier(Index.At(2n),dst),
            Interpret.RestrictedLink<Index.At(2n),src,dst,rel>,
            Interpret.rel_span(Index.At(2n),src,dst,rel))),
        len,xs,ys)):
  (map_rlink_left_vec(src,dst,rel,len,xs),map_rlink_left_at(src,dst,rel,len,xs))

def rlink_right_batch_real(-src: Vertex.Code<Index.At(2n)>, -dst: Vertex.Code<Index.At(2n)>,
    -rel: Vertex.Code<Pair.LinkPair<Index.At(2n),Index.At(2n)>>,
    +len: Nat,
    +xs: Finite.Vec(Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,len)) ->
    (&ys: Finite.Vec(Vertex.Carrier(Index.At(2n),dst),len) ->
      Structural.VecAt(Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,
        Vertex.Carrier(Index.At(2n),dst),
        Raw.target(Vertex.Carrier(Index.At(2n),src),Vertex.Carrier(Index.At(2n),dst),
          Vertex.Box<Interpret.RestrictedLink<Index.At(2n),src,dst,rel>>,
          Arrow.wrap_span(Vertex.Carrier(Index.At(2n),src),Vertex.Carrier(Index.At(2n),dst),
            Interpret.RestrictedLink<Index.At(2n),src,dst,rel>,
            Interpret.rel_span(Index.At(2n),src,dst,rel))),
        len,xs,ys)):
  (map_rlink_right_vec(src,dst,rel,len,xs),map_rlink_right_at(src,dst,rel,len,xs))

def idx2_elim(-P: Index.At(2n) -> Type, +d: Index.At(2n), p0: P(i2_0()), p1: P(i2_1())) -> P(d):
  match d:
    case Index.ZeroIndex{}: p0
    case Index.NextIndex{Index.ZeroIndex{}}: p1
    case Index.NextIndex{Index.NextIndex{emp}}: Index.absurd(P(Index.NextIndex{Index.NextIndex{emp}}),emp)

def RepBatchInjMotive(d: Index.At(2n)) -> Type:
  Normalization.BatchInjective(Index.At(2n),Normalization.tab_head(2n,Index.At(2n),rep_span_table(),d))

def rep_batch_inj_at(+d: Index.At(2n)) -> RepBatchInjMotive(d):
  idx2_elim(RepBatchInjMotive,d,
    len => xs => ys => eqs => true_index_r0_batch_inj(len,xs,ys),
    len => xs => ys => eqs => true_index_r1_batch_inj(len,xs,ys))

def pack_batch_arrow_realizes(-U: Data, +arrow: Arrow.Code<U>,
    rs: Structural.BatchRealizes(Arrow.Head(U,arrow),Vertex.Carrier(U,Arrow.source(U,arrow)),
      Raw.source(Vertex.Carrier(U,Arrow.source(U,arrow)),Vertex.Carrier(U,Arrow.target(U,arrow)),Arrow.Head(U,arrow),Arrow.span(U,arrow))),
    rt: Structural.BatchRealizes(Arrow.Head(U,arrow),Vertex.Carrier(U,Arrow.target(U,arrow)),
      Raw.target(Vertex.Carrier(U,Arrow.source(U,arrow)),Vertex.Carrier(U,Arrow.target(U,arrow)),Arrow.Head(U,arrow),Arrow.span(U,arrow))),
    es: Structural.BatchRealizes(Vertex.Carrier(U,Arrow.source(U,arrow)),U,Vertex.embedding(U,Arrow.source(U,arrow))),
    et: Structural.BatchRealizes(Vertex.Carrier(U,Arrow.target(U,arrow)),U,Vertex.embedding(U,Arrow.target(U,arrow)))) ->
    Normalization.BatchArrowRealizes(U,arrow):
  ((rs,rt),(es,et))

def RepBatchArrowMotive(d: Index.At(2n)) -> Type:
  Normalization.BatchArrowRealizes(Index.At(2n),Normalization.tab_head_arrow(2n,Index.At(2n),rep_span_table(),d))

def rep_batch_arrow_real_at(+d: Index.At(2n)) -> RepBatchArrowMotive(d):
  +r0: Finite.Vec(Bool,2n) = b2(True{},False{})
  +r1: Finite.Vec(Bool,2n) = b2(False{},True{})
  +g1: Finite.Vec(Finite.Vec(Bool,2n),2n) = grid2(b2(False{},True{}),false_vec(2n))
  idx2_elim(RepBatchArrowMotive,d,
    pack_batch_arrow_realizes(Index.At(2n),Normalization.tab_head_arrow(2n,Index.At(2n),rep_span_table(),i2_0()),
      Normalization.empty_batch_arrow_realizes_vec(Vertex.Box<Candidate.TrueIndex<2n,r0>>),
      Normalization.empty_batch_arrow_realizes_vec(Vertex.Box<Candidate.TrueIndex<2n,r0>>),
      true_index_batch_real(2n,r0),true_index_batch_real(2n,r0)),
    pack_batch_arrow_realizes(Index.At(2n),Normalization.tab_head_arrow(2n,Index.At(2n),rep_span_table(),i2_1()),
      rlink_left_batch_real(Candidate.head_vertex(2n,r0),Candidate.head_vertex(2n,r1),Candidate.pair_vertex(2n,g1)),
      rlink_right_batch_real(Candidate.head_vertex(2n,r0),Candidate.head_vertex(2n,r1),Candidate.pair_vertex(2n,g1)),
      true_index_batch_real(2n,r0),true_index_batch_real(2n,r1)))

def rep_batch_table_inputs() -> Normalization.BatchTableInputs(2n,Index.At(2n),rep_span_table()):
  (rep_batch_inj_at,(rep_batch_inj_at,rep_batch_arrow_real_at))

def rep_inverse_witness_at(+d: Index.At(2n),
    +hp: {FamilyRef.present(Index.At(2n),Core.row_parent(2n,rep_core(),d)) == True{} : Bool}) ->
    Normalization.InverseWitness<Index.At(2n),
      Normalization.inverse_formula_binding(2n,Index.At(2n),rep_core(),rep_graph(),d,hp)>:
  +m: Core.Core<2n> = rep_core()
  +s: Structural.Configuration<2n,Index.At(2n)> = rep_config()
  +pos: Index.At(2n) = Interpret.parent_or_self(2n,m,d)
  +pkt: Packet.Opposite<Index.At(2n)> = Interpret.inverse_packet(2n,Index.At(2n),m,s,d)
  Normalization.introduce_inverse_witness(Index.At(2n),pkt,
    Normalization.inverse_formula_binding(2n,Index.At(2n),m,rep_graph(),d,hp),
    Bridge.opposite_packet_admitted(Index.At(2n),
      Structural.head_at(2n,Index.At(2n),s,pos),
      Structural.head_at(2n,Index.At(2n),s,d),
      Interpret.head_edge(2n,Index.At(2n),m,s,d),
      Interpret.parent_edge(2n,Index.At(2n),m,s,d),
      rep_admitted()(pos),
      rep_admitted()(d),
      Interpret.head_arrow_valid(2n,Index.At(2n),m,s,d,rep_admitted()(pos),rep_admitted()(d)),
      Interpret.parent_arrow_valid(2n,Index.At(2n),m,s,d,rep_admitted()(d),rep_admitted()(pos))),
    Interpret.parent_inverse(2n,Index.At(2n),m,s,d),
    Pair.LinkPair{
      Pair.LinkPair{
        Bridge.inverse_binding_same_v(2n,Index.At(2n),m,s,d,hp,Arity.Left{}),
        Bridge.inverse_binding_same_v(2n,Index.At(2n),m,s,d,hp,Arity.Right{})},
      Pair.LinkPair{
        Bridge.inverse_binding_same_e(2n,Index.At(2n),m,s,d,hp,False{}),
        Bridge.inverse_binding_same_e(2n,Index.At(2n),m,s,d,hp,True{})}})

def rep_inverse_witnesses_copies(+k: Nat) ->
    Structural.Copies(k,Normalization.LocalInverseWitnesses(2n,Index.At(2n),rep_core(),rep_graph())):
  match k:
    case 0n: Unit{}
    case 1n+p: (rep_inverse_witness_at,rep_inverse_witnesses_copies(p))

def RepNormGroupsMotive(d: Index.At(2n)) -> Type:
  {Core.row_abstract(2n,rep_core(),d) == False{} : Bool} ->
  @+p: Index.At(2n) ->
  Structural.InHead(2n,Index.At(2n),rep_norm_config(),d,p) ->
  Range.InRange(Structural.ChildFiber<2n,Index.At(2n),rep_core(),rep_norm_config(),d,p>,
    Index.At(2n),Structural.child_fiber_key(2n,Index.At(2n),rep_core(),rep_norm_config(),d,p),
    Core.group_at(2n,rep_core(),d))

def rep_norm_groups_slot(+d: Index.At(2n)) -> RepNormGroupsMotive(d):
  idx2_elim(RepNormGroupsMotive,d,
    hconc => p => hp =>
      Range.zero_unbounded(
        Structural.ChildFiber<2n,Index.At(2n),rep_core(),rep_norm_config(),i2_0(),p>,
        Index.At(2n),Structural.child_fiber_key(2n,Index.At(2n),rep_core(),rep_norm_config(),i2_0(),p)),
    hconc => p => hp =>
      Range.zero_unbounded(
        Structural.ChildFiber<2n,Index.At(2n),rep_core(),rep_norm_config(),i2_1(),p>,
        Index.At(2n),Structural.child_fiber_key(2n,Index.At(2n),rep_core(),rep_norm_config(),i2_1(),p)))

def rep_norm_global_conditions() ->
    Bridge.GlobalConditions(2n,Index.At(2n),rep_core(),rep_norm_config()):
  (Correctness.check_rooted_sound(2n,2n,rep_core(),rep_cand(),{==}),
   (Correctness.check_abstracts_sound(2n,2n,rep_core(),rep_cand(),{==}),
    (d => hconc => p => hp => rep_norm_groups_slot(d)(hconc,p,hp),
     Correctness.check_declaration_disjoint_sound(2n,2n,rep_core(),rep_cand(),{==}))))

# Constructive DecidableConfig for rep_norm_config() under id_bij2().
def rep_head_to_vec(+len: Nat, +qs: Finite.Vec(Representation.HeadQuery<2n,2n,rep_cand()>,len)) ->
    Representation.VecHeadWit(2n,2n,Index.At(2n),rep_norm_config(),id_bij2(),i2_0(),rep_cand(),len,qs):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match qs:
        case Finite.Cell{Representation.HeadQuery{d,x,ok},qt}:
          Finite.Cell{
            Structural.head_rel_to(2n,Index.At(2n),Index.At(2n),rep_norm_config(),
              id_bij2(),i2_0(),d,x,x,Finite.Cell{{==},{==}},
              Candidate.in_head_of(2n,2n,rep_cand(),d,x,ok)),
            rep_head_to_vec(p,qt)}

def rep_head_of(+d: Index.At(2n), +x: Index.At(2n),
    mem: Structural.InHead(2n,Index.At(2n),
      Structural.rename(2n,Index.At(2n),Index.At(2n),rep_norm_config(),id_bij2(),i2_0()),d,x)) ->
    {Candidate.head_bit(2n,2n,rep_cand(),d,x) == True{} : Bool}:
  Candidate.in_head_to(2n,2n,rep_cand(),d,x,
    Structural.head_rel_of(2n,Index.At(2n),Index.At(2n),rep_norm_config(),
      id_bij2(),i2_0(),d,x,x,Finite.Cell{{==},{==}},mem))

def rep_norm_contains_01() ->
    Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_1(),i2_0(),i2_1()):
  Structural.Member{
    Vertex.Box{
      Normalization.AmbientLink{
        Vertex.Box{
          Interpret.RestrictedLink{
            Vertex.Box{Candidate.TrueIndex{i2_0(),{==}}},
            Vertex.Box{Candidate.TrueIndex{i2_1(),{==}}},
            i2_0(),i2_1(),{==},{==},
            Candidate.in_contains_of(2n,2n,rep_cand(),i2_1(),i2_0(),i2_1(),{==})
          }},
        Vertex.Box{Candidate.TrueIndex{i2_0(),{==}}},
        Vertex.Box{Candidate.TrueIndex{i2_1(),{==}}},
        i2_0(),i2_1(),{==},{==},{==},{==}
      }},
    {==}}

def rep_contains_to_d0(+p: Index.At(2n), +x: Index.At(2n),
    +ok: {Candidate.contains_bit(2n,2n,rep_cand(),i2_0(),p,x) == True{} : Bool}) ->
    Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_0(),p,x):
  match p:
    case Index.ZeroIndex{}:
      match x:
        case Index.ZeroIndex{}:
          Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_0(),i2_0(),i2_0()),Logic.false_true(ok))
        case Index.NextIndex{Index.ZeroIndex{}}:
          Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_0(),i2_0(),i2_1()),Logic.false_true(ok))
        case Index.NextIndex{Index.NextIndex{emp}}:
          Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_0(),i2_0(),Index.NextIndex{Index.NextIndex{emp}}),emp)
    case Index.NextIndex{Index.ZeroIndex{}}:
      match x:
        case Index.ZeroIndex{}:
          Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_0(),i2_1(),i2_0()),Logic.false_true(ok))
        case Index.NextIndex{Index.ZeroIndex{}}:
          Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_0(),i2_1(),i2_1()),Logic.false_true(ok))
        case Index.NextIndex{Index.NextIndex{emp}}:
          Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_0(),i2_1(),Index.NextIndex{Index.NextIndex{emp}}),emp)
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_0(),Index.NextIndex{Index.NextIndex{emp}},x),emp)

def rep_contains_to_d1(+p: Index.At(2n), +x: Index.At(2n),
    +ok: {Candidate.contains_bit(2n,2n,rep_cand(),i2_1(),p,x) == True{} : Bool}) ->
    Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_1(),p,x):
  match p:
    case Index.ZeroIndex{}:
      match x:
        case Index.ZeroIndex{}:
          Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_1(),i2_0(),i2_0()),Logic.false_true(ok))
        case Index.NextIndex{Index.ZeroIndex{}}:
          rep_norm_contains_01()
        case Index.NextIndex{Index.NextIndex{emp}}:
          Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_1(),i2_0(),Index.NextIndex{Index.NextIndex{emp}}),emp)
    case Index.NextIndex{Index.ZeroIndex{}}:
      match x:
        case Index.ZeroIndex{}:
          Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_1(),i2_1(),i2_0()),Logic.false_true(ok))
        case Index.NextIndex{Index.ZeroIndex{}}:
          Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_1(),i2_1(),i2_1()),Logic.false_true(ok))
        case Index.NextIndex{Index.NextIndex{emp}}:
          Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_1(),i2_1(),Index.NextIndex{Index.NextIndex{emp}}),emp)
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),i2_1(),Index.NextIndex{Index.NextIndex{emp}},x),emp)

def rep_contains_to_one(+d: Index.At(2n), +p: Index.At(2n), +x: Index.At(2n),
    +ok: {Candidate.contains_bit(2n,2n,rep_cand(),d,p,x) == True{} : Bool}) ->
    Structural.InContains(2n,Index.At(2n),rep_norm_config(),d,p,x):
  match d:
    case Index.ZeroIndex{}: rep_contains_to_d0(p,x,ok)
    case Index.NextIndex{Index.ZeroIndex{}}: rep_contains_to_d1(p,x,ok)
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd(Structural.InContains(2n,Index.At(2n),rep_norm_config(),Index.NextIndex{Index.NextIndex{emp}},p,x),emp)

def rep_contains_to_vec(+len: Nat,
    +qs: Finite.Vec(Representation.ContainsQuery<2n,2n,rep_cand()>,len)) ->
    Representation.VecContainsWit(2n,2n,Index.At(2n),rep_norm_config(),id_bij2(),i2_0(),rep_cand(),len,qs):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match qs:
        case Finite.Cell{Representation.ContainsQuery{d,par,x,ok},qt}:
          Finite.Cell{
            Structural.contains_rel_to(2n,Index.At(2n),Index.At(2n),rep_norm_config(),
              id_bij2(),i2_0(),d,par,x,par,x,Finite.Cell{{==},{==}},Finite.Cell{{==},{==}},
              rep_contains_to_one(d,par,x,ok)),
            rep_contains_to_vec(p,qt)}

def rep_contains_of_one(+d: Index.At(2n), +p: Index.At(2n), +x: Index.At(2n),
    +mem: Structural.InContains(2n,Index.At(2n),rep_norm_config(),d,p,x)) ->
    {Candidate.contains_bit(2n,2n,rep_cand(),d,p,x) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}:
      +v0: Vertex.Code<Index.At(2n)> = Structural.head_at(2n,Index.At(2n),rep_config(),i2_0())
      Index.absurd({Candidate.contains_bit(2n,2n,rep_cand(),i2_0(),p,x) == True{} : Bool},
        Normalization.empty_ambient_absurd(Index.At(2n),v0,v0,p,x,mem))
    case Index.NextIndex{Index.ZeroIndex{}}:
      +v0: Vertex.Code<Index.At(2n)> = Structural.head_at(2n,Index.At(2n),rep_config(),i2_0())
      +v1: Vertex.Code<Index.At(2n)> = Structural.head_at(2n,Index.At(2n),rep_config(),i2_1())
      +hp: {p == i2_0() : Index.At(2n)} =
        bit_row0_eq_0(p,
          Candidate.head_member_to_bit(2n,b2(True{},False{}),p,
            Normalization.ambient_member_left_head(Index.At(2n),
              Interpret.head_arrow(2n,Index.At(2n),rep_core(),rep_config(),i2_1()),v0,{==},p,x,mem)))
      +hx: {x == i2_1() : Index.At(2n)} =
        bit_row1_eq_1(x,
          Candidate.head_member_to_bit(2n,b2(False{},True{}),x,
            Normalization.ambient_member_right_head(Index.At(2n),
              Interpret.head_arrow(2n,Index.At(2n),rep_core(),rep_config(),i2_1()),v1,{==},p,x,mem)))
      %Equal.sym(Index.At(2n),p,i2_0(),hp) : {Candidate.contains_bit(2n,2n,rep_cand(),i2_1(),_,x) == True{} : Bool}
      %Equal.sym(Index.At(2n),x,i2_1(),hx) : {Candidate.contains_bit(2n,2n,rep_cand(),i2_1(),i2_0(),_) == True{} : Bool}
      {==}
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd({Candidate.contains_bit(2n,2n,rep_cand(),Index.NextIndex{Index.NextIndex{emp}},p,x) == True{} : Bool},emp)

def rep_contains_of(+d: Index.At(2n), +p: Index.At(2n), +x: Index.At(2n),
    mem: Structural.InContains(2n,Index.At(2n),
      Structural.rename(2n,Index.At(2n),Index.At(2n),rep_norm_config(),id_bij2(),i2_0()),d,p,x)) ->
    {Candidate.contains_bit(2n,2n,rep_cand(),d,p,x) == True{} : Bool}:
  rep_contains_of_one(d,p,x,
    Structural.contains_rel_of(2n,Index.At(2n),Index.At(2n),rep_norm_config(),
      id_bij2(),i2_0(),d,p,x,p,x,Finite.Cell{{==},{==}},Finite.Cell{{==},{==}},mem))

def false_grid2_absurd(+a: Index.At(2n), +b: Index.At(2n),
    +ok: {Finite.get(Bool,2n,Finite.get(Finite.Vec(Bool,2n),2n,false_grid(2n,2n),a),b) == True{} : Bool}) -> Empty:
  match a:
    case Index.ZeroIndex{}:
      match b:
        case Index.ZeroIndex{}: Logic.false_true(ok)
        case Index.NextIndex{Index.ZeroIndex{}}: Logic.false_true(ok)
        case Index.NextIndex{Index.NextIndex{emp}}: emp
    case Index.NextIndex{Index.ZeroIndex{}}:
      match b:
        case Index.ZeroIndex{}: Logic.false_true(ok)
        case Index.NextIndex{Index.ZeroIndex{}}: Logic.false_true(ok)
        case Index.NextIndex{Index.NextIndex{emp}}: emp
    case Index.NextIndex{Index.NextIndex{emp}}: emp

def rep_deref_to_absurd(+d: Index.At(2n), +x: Index.At(2n), +t: Index.At(2n),
    +ok: {Candidate.deref_bit(2n,2n,rep_cand(),d,x,t) == True{} : Bool}) -> Empty:
  match d:
    case Index.ZeroIndex{}: false_grid2_absurd(x,t,ok)
    case Index.NextIndex{Index.ZeroIndex{}}: false_grid2_absurd(x,t,ok)
    case Index.NextIndex{Index.NextIndex{emp}}: emp

def rep_deref_to_vec(+len: Nat,
    +qs: Finite.Vec(Representation.DerefQuery<2n,2n,rep_cand()>,len)) ->
    Representation.VecDerefWit(2n,2n,Index.At(2n),rep_norm_config(),id_bij2(),i2_0(),rep_cand(),len,qs):
  match len:
    case 0n: Unit{}
    case 1n+p:
      match qs:
        case Finite.Cell{Representation.DerefQuery{d,x,t,ok},qt}:
          Index.absurd(
            Representation.VecDerefWit(2n,2n,Index.At(2n),rep_norm_config(),id_bij2(),i2_0(),
              rep_cand(),1n+p,Finite.Cell{Representation.DerefQuery{d,x,t,ok},qt}),
            rep_deref_to_absurd(d,x,t,ok))

def rep_deref_of_one(+d: Index.At(2n), +x: Index.At(2n), +t: Index.At(2n),
    +mem: Structural.InDeref(2n,Index.At(2n),rep_norm_config(),d,x,t)) ->
    {Candidate.deref_bit(2n,2n,rep_cand(),d,x,t) == True{} : Bool}:
  match d:
    case Index.ZeroIndex{}:
      +v0: Vertex.Code<Index.At(2n)> = Structural.head_at(2n,Index.At(2n),rep_config(),i2_0())
      Index.absurd({Candidate.deref_bit(2n,2n,rep_cand(),i2_0(),x,t) == True{} : Bool},
        Normalization.empty_ambient_absurd(Index.At(2n),v0,v0,x,t,mem))
    case Index.NextIndex{Index.ZeroIndex{}}:
      +v1: Vertex.Code<Index.At(2n)> = Structural.head_at(2n,Index.At(2n),rep_config(),i2_1())
      Index.absurd({Candidate.deref_bit(2n,2n,rep_cand(),i2_1(),x,t) == True{} : Bool},
        Normalization.empty_ambient_absurd(Index.At(2n),v1,v1,x,t,mem))
    case Index.NextIndex{Index.NextIndex{emp}}:
      Index.absurd({Candidate.deref_bit(2n,2n,rep_cand(),Index.NextIndex{Index.NextIndex{emp}},x,t) == True{} : Bool},emp)

def rep_deref_of(+d: Index.At(2n), +x: Index.At(2n), +t: Index.At(2n),
    mem: Structural.InDeref(2n,Index.At(2n),
      Structural.rename(2n,Index.At(2n),Index.At(2n),rep_norm_config(),id_bij2(),i2_0()),d,x,t)) ->
    {Candidate.deref_bit(2n,2n,rep_cand(),d,x,t) == True{} : Bool}:
  rep_deref_of_one(d,x,t,
    Structural.deref_rel_of(2n,Index.At(2n),Index.At(2n),rep_norm_config(),
      id_bij2(),i2_0(),d,x,t,x,t,Finite.Cell{{==},{==}},Finite.Cell{{==},{==}},mem))

def rep_decidable_config() ->
    Representation.DecidableConfig<2n,2n,Index.At(2n),rep_norm_config(),id_bij2(),i2_0(),rep_tables()>:
  Representation.DecidableConfig{
    rep_head_to_vec,
    rep_head_of,
    rep_contains_to_vec,
    rep_contains_of,
    rep_deref_to_vec,
    rep_deref_of
  }

# ============================================================================
# Section 7: Ten Exported Kernel-Checked Witnesses For LAWS.bend
# ============================================================================

# [proof->req~clafer-checker-witnesses~1]
def fixture_bag_satisfies() ->
    Structural.StructuralSatisfies<3n,Index.At(4n),refs(False{},range23(),unrestricted()),
      Candidate.realize(3n,4n,bag())>:
  Correctness.checks_sound(3n,4n,refs(False{},range23(),unrestricted()),bag(),{==})

# [proof->req~clafer-checker-witnesses~1]
def fixture_set_not_satisfies(
    sat: Structural.StructuralSatisfies<3n,Index.At(4n),refs(True{},range23(),unrestricted()),
      Candidate.realize(3n,4n,bag())>) -> Empty:
  Correctness.false_absurd(
    Checker.check_occ(3n,4n,refs(True{},range23(),unrestricted()),bag()),
    {==},
    Correctness.checks_complete(3n,4n,refs(True{},range23(),unrestricted()),bag(),sat))

# [proof->req~clafer-checker-witnesses~1]
def fixture_nested_satisfies() ->
    Structural.StructuralSatisfies<6n,Index.At(4n),inheritance(),Candidate.realize(6n,4n,nested())>:
  Correctness.checks_sound(6n,4n,inheritance(),nested(),{==})

# [proof->req~clafer-checker-witnesses~1]
def fixture_nested_reachable(+x: Index.At(4n)) ->
    Structural.Reaches<6n,Index.At(4n),Candidate.realize(6n,4n,nested()),x>:
  Structural.structural_reaches(6n,Index.At(4n),inheritance(),inheritance_wf(),inheritance_supported(),
    Candidate.realize(6n,4n,nested()),
    Correctness.check_rooted_sound(6n,4n,inheritance(),nested(),{==}),
    nested_cov_table(),nested_parent_table(),x)

# [proof->req~clafer-checker-witnesses~1]
def fixture_unused_chain_satisfies() ->
    Core.WellFormed<3n,unused_chain()> &
    (Core.Supported<3n,unused_chain()> &
     Structural.StructuralSatisfies<3n,Index.At(1n),unused_chain(),Candidate.realize(3n,1n,only_root())>):
  (unused_chain_wf(),
   (unused_chain_supported(),
    Correctness.checks_sound(3n,1n,unused_chain(),only_root(),{==})))

# [proof->req~clafer-checker-witnesses~1]
# [utest->req~clafer-checker-witnesses~1]
def fixture_overlapping_failed_predicates() ->
    {Checker.failed_predicates(3n,3n,refs(False{},range22(),range22()),overlapping()) ==
     [Checker.DeclarationDisjoint{}] : List<&2,Checker.PredicateTag>}:
  {==}

# [utest->req~clafer-finite-checker~1]
# [utest->req~clafer-checker-witnesses~1]
def fixture_collapse_mutant_killed() ->
    {Checker.check_collapsed(3n,4n,refs(False{},range23(),unrestricted()),bag()) == False{} : Bool} &
    {Checker.check_collapsed(3n,4n,refs(False{},range01(),unrestricted()),bag()) == True{} : Bool}:
  ({==},{==})

# [utest->req~clafer-finite-checker~1]
# [utest->req~clafer-checker-witnesses~1]
def fixture_upper_bound_mutant_killed() ->
    {Checker.check_upper_bound_mutant(3n,4n,refs(False{},range01(),unrestricted()),bag()) == True{} : Bool} &
    {Checker.check_occ(3n,4n,refs(False{},range01(),unrestricted()),bag()) == False{} : Bool}:
  ({==},{==})

# [proof->req~clafer-checker-witnesses~1]
# [proof->req~clafer-inherited-realization~1]
def fixture_supported_checker_compat() ->
    {Checker.check_occ(3n,2n,Core.erase_code(InhSource.guarded_ast(),InhSource.g_sing()),guarded_cand()) == True{} : Bool} &
    InhCore.Satisfies<3n,Index.At(2n),InhCore.of_ast(InhSource.guarded_ast(),InhSource.g_sing()),
      Candidate.realize(3n,2n,guarded_cand())>:
  ({==},
   Correctness.supported_checker_compatibility_to(
     InhSource.guarded_ast(),InhSource.g_sing(),2n,guarded_cand(),
     guarded_selected(),InhSource.guarded_core_supported(),{==}))

# [proof->req~clafer-checker-witnesses~1]
# [proof->req~clafer-structural-satisfaction~1]
def fixture_finite_model_representable() ->
    (&c: Candidate.Candidate<2n,2n> ->
      (Representation.ConfigEquiv<2n,Index.At(2n),Candidate.realize(2n,2n,c),
         Structural.rename(2n,Index.At(2n),Index.At(2n),rep_norm_config(),id_bij2(),i2_0())> &
       {Checker.check_occ(2n,2n,rep_core(),c) == True{} : Bool})):
  Representation.finite_model_representable(
    2n,2n,Index.At(2n),rep_core(),rep_core_wf(),rep_core_supported(),
    rep_graph(),rep_span_table(),i2_0(),rep_table_aligned(),
    rep_norm_global_conditions(),
    rep_adm_copies(941n),
    rep_batch_table_inputs(),
    rep_batch_table_inputs(),
    rep_local_is_model_copies(63n),
    rep_inverse_witnesses_copies(16n),
    id_bij2(),i2_0(),Finite.Cell{{==},{==}},rep_tables(),
    id_bij2_valid_copies(18n),
    rep_decidable_config(),
    rep_decidable_config())
