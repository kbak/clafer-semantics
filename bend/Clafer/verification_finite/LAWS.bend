import Base
import ./Candidate.bend as Candidate
import ./Count.bend as Count
import ./Checker.bend as Checker
import ./Representation.bend as Representation
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../structural_semantics/Core.bend as Core
import ../structural_semantics/Structural.bend as Structural
import ../structural_semantics/Bridge.bend as Bridge
import ../structural_semantics/Normalization.bend as Normalization
import ../inherited_realization/Core.bend as InhCore
import ../inherited_realization/Source.bend as InhSource
import ../mcs_family/Occurrence.bend as FamOcc
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/navigation/FiniteCount.bend as FiniteCount
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §§5.3–5.5, §6.1–6.2, Table 3/A.1, Appendix 5, B.1–B.5 and Appendix 6
# (Clafer.Verification.Finite, Clafer.Verification.Representation,
# Clafer.Semantics.RealizationCompatibility, Clafer.BendVerificationFinite):
# 31 kernel-checked laws covering candidate realization admission, finite
# fiber counting & range reflection, occurrence checker soundness/completeness,
# single-site check soundness/completeness gate, malformed rejection,
# diagnostic predicate completeness, guarded inherited-realization compatibility,
# finite configuration & whole-model representability, 10 concrete witnesses,
# and exact 29-element executable observation agreement.

# ============================================================================
# Section 1: Candidate Realization & Finite Fiber Counting (Laws 1–7)
# ============================================================================

# [proof->req~clafer-finite-checker~1]
law realize_admitted:
  for +n: Nat
  for +size: Nat
  for +c: Candidate.Candidate<n,size>
  (Structural.Admitted(n,Index.At(size),Candidate.realize(n,size,c)))

# [proof->req~clafer-finite-checker~1]
law count_in_range_sound:
  for +r: Builtin.Range
  for +k: Nat
  for +h: {Count.count_in_range_bool(r,k) == True{} : Bool}
  (FiniteCount.CountInRange(r,k))

# [proof->req~clafer-finite-checker~1]
law count_in_range_complete:
  for +r: Builtin.Range
  for +k: Nat
  for cr: FiniteCount.CountInRange(r,k)
  ({Count.count_in_range_bool(r,k) == True{} : Bool})

# [proof->req~clafer-finite-checker~1]
law contains_fiber_in_range_to:
  for +n: Nat
  for +size: Nat
  for +c: Candidate.Candidate<n,size>
  for +d: Index.At(n)
  for +p: Index.At(size)
  for +r: Builtin.Range
  for bounds: Range.InRange(
    Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
    Index.At(size),
    Structural.contains_fiber_key(n,Index.At(size),Candidate.realize(n,size,c),d,p),r)
  (FiniteCount.CountInRange(r,Count.contains_count(n,size,c,d,p)))

# [proof->req~clafer-finite-checker~1]
law contains_fiber_in_range_of:
  for +n: Nat
  for +size: Nat
  for +c: Candidate.Candidate<n,size>
  for +d: Index.At(n)
  for +p: Index.At(size)
  for +r: Builtin.Range
  for cr: FiniteCount.CountInRange(r,Count.contains_count(n,size,c,d,p))
  (Range.InRange(
    Structural.ContainsFiber<n,Index.At(size),Candidate.realize(n,size,c),d,p>,
    Index.At(size),
    Structural.contains_fiber_key(n,Index.At(size),Candidate.realize(n,size,c),d,p),r))

# [proof->req~clafer-finite-checker~1]
law child_fiber_in_range_to:
  for +n: Nat
  for +size: Nat
  for +m: Core.Core<n>
  for +c: Candidate.Candidate<n,size>
  for +d: Index.At(n)
  for +p: Index.At(size)
  for +r: Builtin.Range
  for bounds: Range.InRange(
    Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
    Index.At(size),
    Structural.child_fiber_key(n,Index.At(size),m,Candidate.realize(n,size,c),d,p),r)
  (FiniteCount.CountInRange(r,Count.child_count(n,size,m,c,d,p)))

# [proof->req~clafer-finite-checker~1]
law child_fiber_in_range_of:
  for +n: Nat
  for +size: Nat
  for +m: Core.Core<n>
  for +c: Candidate.Candidate<n,size>
  for +d: Index.At(n)
  for +p: Index.At(size)
  for +r: Builtin.Range
  for cr: FiniteCount.CountInRange(r,Count.child_count(n,size,m,c,d,p))
  (Range.InRange(
    Structural.ChildFiber<n,Index.At(size),m,Candidate.realize(n,size,c),d,p>,
    Index.At(size),
    Structural.child_fiber_key(n,Index.At(size),m,Candidate.realize(n,size,c),d,p),r))

# ============================================================================
# Section 2: Checker Soundness, Completeness, Diagnostics & Compatibility (Laws 8–16)
# ============================================================================

# [proof->req~clafer-finite-checker~1]
law checks_sound:
  for +n: Nat
  for +size: Nat
  for +m: Core.Core<n>
  for +c: Candidate.Candidate<n,size>
  for +hok: {Checker.check_occ(n,size,m,c) == True{} : Bool}
  (Structural.StructuralSatisfies<n,Index.At(size),m,Candidate.realize(n,size,c)>)

# [proof->req~clafer-finite-checker~1]
law checks_complete:
  for +n: Nat
  for +size: Nat
  for +m: Core.Core<n>
  for +c: Candidate.Candidate<n,size>
  for sat: Structural.StructuralSatisfies<n,Index.At(size),m,Candidate.realize(n,size,c)>
  ({Checker.check_occ(n,size,m,c) == True{} : Bool})

# [proof->req~clafer-finite-checker~1]
law check_sound:
  for +n: Nat
  for +size: Nat
  for +m: Core.Core<n>
  for +c: Candidate.Candidate<n,size>
  for +wf: Core.WellFormed<n,m>
  for +sup: Core.Supported<n,m>
  for +hok: {Checker.check(n,size,m,c) == True{} : Bool}
  (Structural.StructuralSatisfies<n,Index.At(size),m,Candidate.realize(n,size,c)>)

# [proof->req~clafer-finite-checker~1]
law check_complete:
  for +n: Nat
  for +size: Nat
  for +m: Core.Core<n>
  for +c: Candidate.Candidate<n,size>
  for +wf: Core.WellFormed<n,m>
  for +sup: Core.Supported<n,m>
  for sat: Structural.StructuralSatisfies<n,Index.At(size),m,Candidate.realize(n,size,c)>
  ({Checker.check(n,size,m,c) == True{} : Bool})

# [proof->req~clafer-finite-checker~1]
law malformed_rejected:
  for +n: Nat
  for +size: Nat
  for +m: Core.Core<n>
  for +c: Candidate.Candidate<n,size>
  for ntyped: Structural.Typed(n,Index.At(size),m,Candidate.realize(n,size,c)) -> Empty
  ({Checker.check_occ(n,size,m,c) == False{} : Bool})

# [proof->req~clafer-finite-checker~1]
law failed_predicates_nil_to:
  for +n: Nat
  for +size: Nat
  for +m: Core.Core<n>
  for +c: Candidate.Candidate<n,size>
  for +hnil: {Checker.failed_predicates(n,size,m,c) == [] : List<&2,Checker.PredicateTag>}
  ({Checker.check_occ(n,size,m,c) == True{} : Bool})

# [proof->req~clafer-finite-checker~1]
law failed_predicates_nil_of:
  for +n: Nat
  for +size: Nat
  for +m: Core.Core<n>
  for +c: Candidate.Candidate<n,size>
  for +hok: {Checker.check_occ(n,size,m,c) == True{} : Bool}
  ({Checker.failed_predicates(n,size,m,c) == [] : List<&2,Checker.PredicateTag>})

# [proof->req~clafer-inherited-realization~1]
law supported_checker_compatibility_to:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +size: Nat
  for +c: Candidate.Candidate<Core.entry_count(ast),size>
  for selected: InhCore.Selected(Core.entry_count(ast),InhCore.of_ast(ast,rf))
  for +sup: Core.Supported<Core.entry_count(ast),Core.erase_code(ast,rf)>
  for +hok: {Checker.check_occ(Core.entry_count(ast),size,Core.erase_code(ast,rf),c) == True{} : Bool}
  (InhCore.Satisfies<Core.entry_count(ast),Index.At(size),InhCore.of_ast(ast,rf),
     Candidate.realize(Core.entry_count(ast),size,c)>)

# [proof->req~clafer-inherited-realization~1]
law supported_checker_compatibility_of:
  for +ast: Traversal.AST
  for +rf: Occurrence.At(ast)
  for +size: Nat
  for +c: Candidate.Candidate<Core.entry_count(ast),size>
  for selected: InhCore.Selected(Core.entry_count(ast),InhCore.of_ast(ast,rf))
  for +sup: Core.Supported<Core.entry_count(ast),Core.erase_code(ast,rf)>
  for sat: InhCore.Satisfies<Core.entry_count(ast),Index.At(size),InhCore.of_ast(ast,rf),
             Candidate.realize(Core.entry_count(ast),size,c)>
  ({Checker.check_occ(Core.entry_count(ast),size,Core.erase_code(ast,rf),c) == True{} : Bool})

# ============================================================================
# Section 3: Finite Representation & Whole-Model Representability (Laws 17–20)
# ============================================================================

# [proof->req~clafer-structural-satisfaction~1]
law realize_encode_equiv:
  for +n: Nat
  for +size: Nat
  for -U: Data
  for +s: Structural.Configuration<n,U>
  for +bij: Structural.AmbientBijection<U,Index.At(size)>
  for +root_v: Index.At(size)
  for +tables: Representation.DecidableTables<n,size>
  for dec: Representation.DecidableConfig<n,size,U,s,bij,root_v,tables>
  (Representation.ConfigEquiv<n,Index.At(size),
     Candidate.realize(n,size,Representation.encode(n,size,root_v,tables)),
     Structural.rename(n,U,Index.At(size),s,bij,root_v)>)

# [proof->req~clafer-structural-satisfaction~1]
law representable_to:
  for +n: Nat
  for +size: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +bij: Structural.AmbientBijection<U,Index.At(size)>
  for +root_v: Index.At(size)
  for +hroot: Structural.BijectionRel(U,Index.At(size),bij,Structural.config_root(n,U,s),root_v)
  for +tables: Representation.DecidableTables<n,size>
  for bvs: Structural.Copies(18n,Structural.BijectionValid<U,Index.At(size),bij>)
  for decs: Structural.Copies(13n,Representation.DecidableConfig<n,size,U,s,bij,root_v,tables>)
  for sat_c: Structural.StructuralSatisfies<n,Index.At(size),m,
               Candidate.realize(n,size,Representation.encode(n,size,root_v,tables))>
  (Structural.StructuralSatisfies<n,U,m,s>)

# [proof->req~clafer-structural-satisfaction~1]
law representable_of:
  for +n: Nat
  for +size: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +bij: Structural.AmbientBijection<U,Index.At(size)>
  for +root_v: Index.At(size)
  for +hroot: Structural.BijectionRel(U,Index.At(size),bij,Structural.config_root(n,U,s),root_v)
  for +tables: Representation.DecidableTables<n,size>
  for bvs: Structural.Copies(18n,Structural.BijectionValid<U,Index.At(size),bij>)
  for dec: Representation.DecidableConfig<n,size,U,s,bij,root_v,tables>
  for sat: Structural.StructuralSatisfies<n,U,m,s>
  (Structural.StructuralSatisfies<n,Index.At(size),m,
     Candidate.realize(n,size,Representation.encode(n,size,root_v,tables))>)

# [proof->req~clafer-structural-satisfaction~1]
law finite_model_representable:
  for +n: Nat
  for +size: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +wf: Core.WellFormed<n,m>
  for +sup: Core.Supported<n,m>
  for +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>
  for +tab: Normalization.ModelTable<n,U>
  for +root: U
  for +aligned: Normalization.TableAligned(n,U,m,g,tab)
  for glob: Bridge.GlobalConditions(n,U,m,Normalization.normalize_code(n,U,tab,root))
  for adms: Structural.Copies(941n,Normalization.NormAdm(n,U,m,g))
  for bti1: Normalization.BatchTableInputs(n,U,tab)
  for bti2: Normalization.BatchTableInputs(n,U,tab)
  for models: Structural.Copies(63n,Bridge.LocalIsModel(n,U,m,g))
  for iws: Structural.Copies(16n,Normalization.LocalInverseWitnesses(n,U,m,g))
  for +bij: Structural.AmbientBijection<U,Index.At(size)>
  for +root_v: Index.At(size)
  for +hroot: Structural.BijectionRel(U,Index.At(size),bij,
    Structural.config_root(n,U,Normalization.normalize_code(n,U,tab,root)),root_v)
  for +tables: Representation.DecidableTables<n,size>
  for bvs: Structural.Copies(18n,Structural.BijectionValid<U,Index.At(size),bij>)
  for dec_equiv: Representation.DecidableConfig<n,size,U,Normalization.normalize_code(n,U,tab,root),bij,root_v,tables>
  for dec_sat: Representation.DecidableConfig<n,size,U,Normalization.normalize_code(n,U,tab,root),bij,root_v,tables>
  (&c: Candidate.Candidate<n,size> ->
    (Representation.ConfigEquiv<n,Index.At(size),Candidate.realize(n,size,c),
       Structural.rename(n,U,Index.At(size),Normalization.normalize_code(n,U,tab,root),bij,root_v)> &
     {Checker.check_occ(n,size,m,c) == True{} : Bool}))

# ============================================================================
# Section 4: Ten Concrete Witnesses & Executable Observations (Laws 21–31)
# ============================================================================

# [proof->req~clafer-checker-witnesses~1]
law fixture_bag_satisfies:
  (Structural.StructuralSatisfies<3n,Index.At(4n),
     Fixture.refs(False{},Fixture.range23(),Fixture.unrestricted()),
     Candidate.realize(3n,4n,Fixture.bag())>)

# [proof->req~clafer-checker-witnesses~1]
law fixture_set_not_satisfies:
  for sat: Structural.StructuralSatisfies<3n,Index.At(4n),
             Fixture.refs(True{},Fixture.range23(),Fixture.unrestricted()),
             Candidate.realize(3n,4n,Fixture.bag())>
  (Empty)

# [proof->req~clafer-checker-witnesses~1]
law fixture_nested_satisfies:
  (Structural.StructuralSatisfies<6n,Index.At(4n),Fixture.inheritance(),
     Candidate.realize(6n,4n,Fixture.nested())>)

# [proof->req~clafer-checker-witnesses~1]
law fixture_nested_reachable:
  for +x: Index.At(4n)
  (Structural.Reaches<6n,Index.At(4n),Candidate.realize(6n,4n,Fixture.nested()),x>)

# [proof->req~clafer-checker-witnesses~1]
law fixture_unused_chain_satisfies:
  (Core.WellFormed<3n,Fixture.unused_chain()> &
   (Core.Supported<3n,Fixture.unused_chain()> &
    Structural.StructuralSatisfies<3n,Index.At(1n),Fixture.unused_chain(),
      Candidate.realize(3n,1n,Fixture.only_root())>))

# [proof->req~clafer-checker-witnesses~1]
# [utest->req~clafer-checker-witnesses~1]
law fixture_overlapping_failed_predicates:
  ({Checker.failed_predicates(3n,3n,Fixture.refs(False{},Fixture.range22(),Fixture.range22()),
      Fixture.overlapping()) == [Checker.DeclarationDisjoint{}] : List<&2,Checker.PredicateTag>})

# [utest->req~clafer-finite-checker~1]
# [utest->req~clafer-checker-witnesses~1]
law fixture_collapse_mutant_killed:
  ({Checker.check_collapsed(3n,4n,Fixture.refs(False{},Fixture.range23(),Fixture.unrestricted()),
      Fixture.bag()) == False{} : Bool} &
   {Checker.check_collapsed(3n,4n,Fixture.refs(False{},Fixture.range01(),Fixture.unrestricted()),
      Fixture.bag()) == True{} : Bool})

# [utest->req~clafer-finite-checker~1]
# [utest->req~clafer-checker-witnesses~1]
law fixture_upper_bound_mutant_killed:
  ({Checker.check_upper_bound_mutant(3n,4n,Fixture.refs(False{},Fixture.range01(),Fixture.unrestricted()),
      Fixture.bag()) == True{} : Bool} &
   {Checker.check_occ(3n,4n,Fixture.refs(False{},Fixture.range01(),Fixture.unrestricted()),
      Fixture.bag()) == False{} : Bool})

# [proof->req~clafer-checker-witnesses~1]
# [proof->req~clafer-inherited-realization~1]
law fixture_supported_checker_compat:
  ({Checker.check_occ(3n,2n,Core.erase_code(InhSource.guarded_ast(),InhSource.g_sing()),
      Fixture.guarded_cand()) == True{} : Bool} &
   InhCore.Satisfies<3n,Index.At(2n),InhCore.of_ast(InhSource.guarded_ast(),InhSource.g_sing()),
     Candidate.realize(3n,2n,Fixture.guarded_cand())>)

# [proof->req~clafer-checker-witnesses~1]
# [proof->req~clafer-structural-satisfaction~1]
law fixture_finite_model_representable:
  (&c: Candidate.Candidate<2n,2n> ->
    (Representation.ConfigEquiv<2n,Index.At(2n),Candidate.realize(2n,2n,c),
       Structural.rename(2n,Index.At(2n),Index.At(2n),Fixture.rep_norm_config(),
         Fixture.id_bij2(),Fixture.i2_0())> &
     {Checker.check_occ(2n,2n,Fixture.rep_core(),c) == True{} : Bool}))

# [utest->req~clafer-finite-checker~1]
# [utest->req~clafer-checker-witnesses~1]
law observations:
  ({Comparison.main() ==
    [0n,1n,1n,0n,0n,0n,0n,0n,1n,1n,1n,0n,1n,1n,0n,0n,0n,1n,0n,1n,0n,1n,1n,1n,0n,0n,1n,1n,0n] :
    List<&2,Nat>})
