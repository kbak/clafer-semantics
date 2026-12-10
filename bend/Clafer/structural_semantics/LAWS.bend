import Base
import ./Core.bend as Core
import ./Structural.bend as Structural
import ./AbstractMultiplicity.bend as AbstractMultiplicity
import ./Interpret.bend as Interpret
import ./Bridge.bend as Bridge
import ./Normalization.bend as Normalization
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ../compile_structure/Lookup.bend as Lookup
import ../compile_structure/Input.bend as CompileInput
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../shape/Recipe.bend as Recipe
import ../mcs_family/Reference.bend as FamilyRef
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_family/WellFormed.bend as FamWF
import ../syntax/Defaults.bend as Defaults
import ../../DPGraph/interpretation/Dispatch.bend as Dispatch
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/coverage/Meaning.bend as Coverage
import ../../DPGraph/multiplicity/BatchedIso.bend as BatchedIso
import ../../DPGraph/multiplicity/Embedding.bend as Embedding
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/multiplicity/Range.bend as Range
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin

# SoSyM §§5.2–5.5, §6.1–6.2, Table 3/A.1, Appendix 5, B.1/B.5 and #87/#193:
# structural effective core erasure, whole-model relational satisfaction,
# abstract coverage and aggregate multiplicity, reachability, object renaming,
# local MCS bridge, and SpanModel normalization.

# ============================================================================
# Section 1: Structural Effective Core &Bounded Ancestry
# ============================================================================

# [proof->req~clafer-structural-satisfaction~1]
law ancestor_to_bounded:
  for +n: Nat
  for +m: Core.Core<n>
  for +d: Index.At(n)
  for +e: Index.At(n)
  for +anc: Core.Ancestor<n,m,d,e>
  (&idx: Index.At(n) -> {Core.iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)})

# [proof->req~clafer-structural-satisfaction~1]
law bounded_to_ancestor:
  for +n: Nat
  for +m: Core.Core<n>
  for +d: Index.At(n)
  for +e: Index.At(n)
  for +idx: Index.At(n)
  for hk: {Core.iterate_next(n,m,Index.value(n,idx),d) == e : Index.At(n)}
  (Core.Ancestor<n,m,d,e>)

# [proof->req~clafer-effective-core~1]
law wf_to_family_wf:
  for +n: Nat
  for +m: Core.Core<n>
  for +wf: Core.WellFormed<n,m>
  (FamWF.WellFormed<Index.At(n),Core.core_family(n,m)>)

# [proof->req~clafer-effective-core~1]
law erase_shape_preserved:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +c: Occurrence.At(ast)
  for parent_known: @+id: Context.DeclId ->
    {Occurrence.parent(ast,c) == Some{id} : Maybe<&2,Context.DeclId>} -> Occurrence.Known(ast,id)
  ({Core.row_shape(Core.entry_count(ast),Core.erase_code(ast,root_fallback),c) ==
    Recipe.Code{Syntax.kind(Syntax.reference(Occurrence.declaration(ast,c))),
      FamilyRef.present(Context.DeclId,Occurrence.parent(ast,c)),
      Syntax.name(Occurrence.declaration(ast,c)),
      Syntax.effective_multiplicity(Syntax.multiplicity(Occurrence.declaration(ast,c)))} : Recipe.Code})

# [proof->req~clafer-effective-core~1]
law erase_well_formed:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for input: CompileInput.Input<ast>
  (Core.WellFormed<Core.entry_count(ast),Core.erase_code(ast,root_fallback)>)

# ============================================================================
# Section 2: Structural Satisfaction, Coverage, Reachability & Renaming
# ============================================================================

# [proof->req~clafer-structural-satisfaction~1]
law declaration_disjoint_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for dd: Structural.DeclarationDisjoint(n,U,m,s)
  (Structural.PairwiseIncomparableDisjoint(n,U,m,s))

# [proof->req~clafer-structural-satisfaction~1]
law declaration_disjoint_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for pw: Structural.PairwiseIncomparableDisjoint(n,U,m,s)
  (Structural.DeclarationDisjoint(n,U,m,s))

# [proof->req~clafer-structural-satisfaction~1]
law abstract_cover_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  for cov: Structural.AbstractCoverAt(n,U,m,s,d)
  for +x: U
  for hx: Structural.InHead(n,U,s,d,x)
  (Coverage.At(Index.At(n),U,
    c => Structural.SubtypeHead<n,U,m,s,d,c>,
    c => Structural.SubtypeHead<n,U,m,s,d,c>,
    c => U,
    Structural.abstract_fan(n,U,m,s,d),x))

# [proof->req~clafer-structural-satisfaction~1]
law abstract_cover_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  for cov: @+x: U -> Structural.InHead(n,U,s,d,x) ->
    Coverage.At(Index.At(n),U,
      c => Structural.SubtypeHead<n,U,m,s,d,c>,
      c => Structural.SubtypeHead<n,U,m,s,d,c>,
      c => U,
      Structural.abstract_fan(n,U,m,s,d),x)
  (Structural.AbstractCoverAt(n,U,m,s,d))

# [proof->req~clafer-structural-satisfaction~1]
law abstract_disjoint_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  for disj: Structural.AbstractDisjointAt(n,U,m,s,d)
  (Coverage.Disjoint(Index.At(n),U,
    c => Structural.SubtypeHead<n,U,m,s,d,c>,
    c => Structural.SubtypeHead<n,U,m,s,d,c>,
    c => U,
    Structural.abstract_fan(n,U,m,s,d)))

# [proof->req~clafer-structural-satisfaction~1]
law abstract_disjoint_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  for disj: Coverage.Disjoint(Index.At(n),U,
    c => Structural.SubtypeHead<n,U,m,s,d,c>,
    c => Structural.SubtypeHead<n,U,m,s,d,c>,
    c => U,
    Structural.abstract_fan(n,U,m,s,d))
  (Structural.AbstractDisjointAt(n,U,m,s,d))

# [proof->req~clafer-structural-satisfaction~1]
law unused_abstract_empty:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +wf: Core.WellFormed<n,m>
  for +s: Structural.Configuration<n,U>
  for cov_tab: Structural.AbstractCoverTable(n,U,m,s)
  for +d: Index.At(n)
  for +hd_abs: {Core.row_abstract(n,m,d) == True{} : Bool}
  for unused: @+c: Index.At(n) -> {Core.row_abstract(n,m,c) == False{} : Bool} -> Core.SuperPlus<n,m,c,d> -> Empty
  for +x: U
  for +hx: Structural.InHead(n,U,s,d,x)
  (Empty)

# [proof->req~clafer-structural-satisfaction~1]
law structural_reaches:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +wf: Core.WellFormed<n,m>
  for +sup: Core.Supported<n,m>
  for +s: Structural.Configuration<n,U>
  for rooted: Structural.Rooted(n,U,m,s)
  for cov_tab: Structural.AbstractCoverTable(n,U,m,s)
  for ptab: Structural.ParentStepTable(n,U,m,s)
  for +x: U
  (Structural.Reaches<n,U,s,x>)

# [proof->req~clafer-structural-satisfaction~1]
law structural_rename_forward:
  for +n: Nat
  for -U: Data
  for -V: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +bij: Structural.AmbientBijection<U,V>
  for +root_v: V
  for +hroot: Structural.BijectionRel(U,V,bij,Structural.config_root(n,U,s),root_v)
  for bvs: Structural.Copies(18n,Structural.BijectionValid<U,V,bij>)
  for sat: Structural.StructuralSatisfies<n,U,m,s>
  (Structural.StructuralSatisfies<n,V,m,Structural.rename(n,U,V,s,bij,root_v)>)

# [proof->req~clafer-structural-satisfaction~1]
law structural_rename_backward:
  for +n: Nat
  for -U: Data
  for -V: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +bij: Structural.AmbientBijection<U,V>
  for +root_v: V
  for +hroot: Structural.BijectionRel(U,V,bij,Structural.config_root(n,U,s),root_v)
  for bvs: Structural.Copies(18n,Structural.BijectionValid<U,V,bij>)
  for sat_v: Structural.StructuralSatisfies<n,V,m,Structural.rename(n,U,V,s,bij,root_v)>
  (Structural.StructuralSatisfies<n,U,m,s>)

# ============================================================================
# Section 3: Aggregate Abstract Multiplicity
# ============================================================================

# [proof->req~abstract-multiplicity~1]
law unrestricted_holds:
  for -H: Data
  for -I: Data
  for +key: Fn.Code<H,I>
  (Range.InRange(H,I,key,AbstractMultiplicity.unrestricted()))

# [proof->req~abstract-multiplicity~1]
law abstract_multiplicity_omitted:
  for +n: Nat
  for -U: Data
  for +parents: Finite.Vec(Maybe<&2,Index.At(n)>,n)
  for +abstracts: Finite.Vec(Bool,n)
  for +s: Structural.Configuration<n,U>
  (AbstractMultiplicity.Holds(n,U,parents,abstracts,AbstractMultiplicity.none_ranges(n),s))

# [proof->req~abstract-multiplicity~1]
law global_fin_to:
  for +n: Nat
  for -U: Data
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  for +r: Builtin.Range
  for +k: Nat
  for e1: BatchedIso.Iso<Unit,Unit,AbstractMultiplicity.HeadMember<n,U,s,d>,Index.At(k),U,Index.At(k),
    Embedding.point(AbstractMultiplicity.HeadMember<n,U,s,d>),Embedding.point(Index.At(k)),
    AbstractMultiplicity.head_member_key(n,U,s,d),Fn.identity(Index.At(k))>
  for e2: BatchedIso.Iso<Unit,Unit,AbstractMultiplicity.HeadMember<n,U,s,d>,Index.At(k),U,Index.At(k),
    Embedding.point(AbstractMultiplicity.HeadMember<n,U,s,d>),Embedding.point(Index.At(k)),
    AbstractMultiplicity.head_member_key(n,U,s,d),Fn.identity(Index.At(k))>
  for g: AbstractMultiplicity.Global(n,U,s,d,r)
  (AbstractMultiplicity.CountInRange(r,k))

# [proof->req~abstract-multiplicity~1]
law global_fin_of:
  for +n: Nat
  for -U: Data
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  for +r: Builtin.Range
  for +k: Nat
  for e1: BatchedIso.Iso<Unit,Unit,AbstractMultiplicity.HeadMember<n,U,s,d>,Index.At(k),U,Index.At(k),
    Embedding.point(AbstractMultiplicity.HeadMember<n,U,s,d>),Embedding.point(Index.At(k)),
    AbstractMultiplicity.head_member_key(n,U,s,d),Fn.identity(Index.At(k))>
  for e2: BatchedIso.Iso<Unit,Unit,AbstractMultiplicity.HeadMember<n,U,s,d>,Index.At(k),U,Index.At(k),
    Embedding.point(AbstractMultiplicity.HeadMember<n,U,s,d>),Embedding.point(Index.At(k)),
    AbstractMultiplicity.head_member_key(n,U,s,d),Fn.identity(Index.At(k))>
  for c: AbstractMultiplicity.CountInRange(r,k)
  (AbstractMultiplicity.Global(n,U,s,d,r))

# [proof->req~abstract-multiplicity~1]
law per_parent_fin_at_to:
  for +n: Nat
  for -U: Data
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  for +r: Builtin.Range
  for +p: U
  for +k: Nat
  for e1: BatchedIso.Iso<Unit,Unit,Structural.ContainsFiber<n,U,s,d,p>,Index.At(k),U,Index.At(k),
    Embedding.point(Structural.ContainsFiber<n,U,s,d,p>),Embedding.point(Index.At(k)),
    Structural.contains_fiber_key(n,U,s,d,p),Fn.identity(Index.At(k))>
  for e2: BatchedIso.Iso<Unit,Unit,Structural.ContainsFiber<n,U,s,d,p>,Index.At(k),U,Index.At(k),
    Embedding.point(Structural.ContainsFiber<n,U,s,d,p>),Embedding.point(Index.At(k)),
    Structural.contains_fiber_key(n,U,s,d,p),Fn.identity(Index.At(k))>
  for bounds: Range.InRange(Structural.ContainsFiber<n,U,s,d,p>,U,Structural.contains_fiber_key(n,U,s,d,p),r)
  (AbstractMultiplicity.CountInRange(r,k))

# [proof->req~abstract-multiplicity~1]
law per_parent_fin_at_of:
  for +n: Nat
  for -U: Data
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  for +r: Builtin.Range
  for +p: U
  for +k: Nat
  for e1: BatchedIso.Iso<Unit,Unit,Structural.ContainsFiber<n,U,s,d,p>,Index.At(k),U,Index.At(k),
    Embedding.point(Structural.ContainsFiber<n,U,s,d,p>),Embedding.point(Index.At(k)),
    Structural.contains_fiber_key(n,U,s,d,p),Fn.identity(Index.At(k))>
  for e2: BatchedIso.Iso<Unit,Unit,Structural.ContainsFiber<n,U,s,d,p>,Index.At(k),U,Index.At(k),
    Embedding.point(Structural.ContainsFiber<n,U,s,d,p>),Embedding.point(Index.At(k)),
    Structural.contains_fiber_key(n,U,s,d,p),Fn.identity(Index.At(k))>
  for c: AbstractMultiplicity.CountInRange(r,k)
  (Range.InRange(Structural.ContainsFiber<n,U,s,d,p>,U,Structural.contains_fiber_key(n,U,s,d,p),r))

# [proof->req~abstract-multiplicity~1]
law subview_upper:
  for +n: Nat
  for -U: Data
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  for +a: Index.At(n)
  for -lo: Nat
  for +hi: Nat
  for subset: AbstractMultiplicity.BatchHeadSubset(n,U,s,d,a)
  for bound: AbstractMultiplicity.Global(n,U,s,a,Builtin.Range{lo,Builtin.Finite{hi}})
  (Embedding.Embedding<AbstractMultiplicity.HeadMember<n,U,s,d>,Index.At(hi),U,Index.At(hi),
    AbstractMultiplicity.head_member_key(n,U,s,d),Fn.identity(Index.At(hi))>)

# [proof->req~abstract-multiplicity~1]
law inherited_union_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +wf: Core.WellFormed<n,m>
  for +s: Structural.Configuration<n,U>
  for inh_tab: Core.AllIndex(n,v => Structural.InheritsAt(n,U,m,s,v))
  for +d: Index.At(n)
  for +a: Index.At(n)
  for +path: Core.Ancestor<n,m,d,a>
  for +x: U
  for u: Either<&1,&1,Structural.InHead(n,U,s,d,x),Structural.InHead(n,U,s,a,x)>
  (Structural.InHead(n,U,s,a,x))

# [proof->req~abstract-multiplicity~1]
law inherited_union_of:
  for +n: Nat
  for -U: Data
  for +s: Structural.Configuration<n,U>
  for -d: Index.At(n)
  for +a: Index.At(n)
  for -x: U
  for hax: Structural.InHead(n,U,s,a,x)
  (Either<&1,&1,Structural.InHead(n,U,s,d,x),Structural.InHead(n,U,s,a,x)>)

# [proof->req~abstract-multiplicity~1]
law per_parent_of_multiplicities:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for h: Structural.Multiplicities(n,U,m,s)
  for +d: Index.At(n)
  for +p: Index.At(n)
  for hpar: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>}
  (AbstractMultiplicity.PerParent(n,U,s,d,p,Core.row_mult(n,m,d)))

# ============================================================================
# Section 4: Relational Interpretation & Local MCS Equivalences
# ============================================================================

# [proof->req~clafer-structural-satisfaction~1]
law head_set_valued:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  (Dispatch.set_valued(U,Interpret.head_packet(n,U,m,s,d)))

# [proof->req~clafer-structural-satisfaction~1]
law deref_set_valued:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  (Dispatch.set_valued(U,Interpret.deref_packet(n,U,m,s,d)))

# [proof->req~clafer-structural-satisfaction~1]
law parent_inverse:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  (Dispatch.inverse(U,Interpret.inverse_packet(n,U,m,s,d)))

# [proof->req~clafer-structural-satisfaction~1]
law target_commutes:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +d: Index.At(n)
  (Dispatch.commutation(U,Interpret.triangle_packet(n,U,m,s,d)))

# [proof->req~clafer-structural-satisfaction~1]
law parent_one_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for typed1: Structural.Typed(n,U,m,s)
  for typed2: Structural.Typed(n,U,m,s)
  for +d: Index.At(n)
  for -p: Index.At(n)
  for -hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>}
  for one: Dispatch.target_multiplicity(U,Defaults.one(),Interpret.parent_packet(n,U,m,s,d))
  for +xu: U
  for hx: Structural.InHead(n,U,s,d,xu)
  (Structural.UniqueParent(n,U,s,d,xu))

# [proof->req~clafer-structural-satisfaction~1]
law parent_one_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for typed: Structural.Typed(n,U,m,s)
  for adm1: Structural.Admitted(n,U,s)
  for adm2: Structural.Admitted(n,U,s)
  for +d: Index.At(n)
  for +p: Index.At(n)
  for +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>}
  for parents: Structural.Parents(n,U,m,s)
  (Dispatch.target_multiplicity(U,Defaults.one(),Interpret.parent_packet(n,U,m,s,d)))

# [proof->req~clafer-structural-satisfaction~1]
law deref_one_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for typed1: Structural.Typed(n,U,m,s)
  for typed2: Structural.Typed(n,U,m,s)
  for +d: Index.At(n)
  for -t: Index.At(n)
  for -ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>}
  for one: Dispatch.target_multiplicity(U,Defaults.one(),Interpret.deref_packet(n,U,m,s,d))
  for +xu: U
  for hx: Structural.InHead(n,U,s,d,xu)
  (Structural.UniqueDeref(n,U,s,d,xu))

# [proof->req~clafer-structural-satisfaction~1]
law deref_one_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for typed: Structural.Typed(n,U,m,s)
  for adm1: Structural.Admitted(n,U,s)
  for adm2: Structural.Admitted(n,U,s)
  for +d: Index.At(n)
  for +t: Index.At(n)
  for +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>}
  for refs: Structural.References(n,U,m,s)
  (Dispatch.target_multiplicity(U,Defaults.one(),Interpret.deref_packet(n,U,m,s,d)))

# [proof->req~clafer-structural-satisfaction~1]
law head_multiplicity_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for bch: Interpret.BatchContainsHeads(n,U,s)
  for adm1: Structural.Admitted(n,U,s)
  for adm2: Structural.Admitted(n,U,s)
  for +d: Index.At(n)
  for +p: Index.At(n)
  for +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>}
  for tm: Dispatch.target_multiplicity(U,Core.row_mult(n,m,d),Interpret.head_packet(n,U,m,s,d))
  for +pu: U
  for hp_mem: Structural.InHead(n,U,s,p,pu)
  (Range.InRange(Structural.ContainsFiber<n,U,s,d,pu>,U,
    Structural.contains_fiber_key(n,U,s,d,pu),Core.row_mult(n,m,d)))

# [proof->req~clafer-structural-satisfaction~1]
law head_multiplicity_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for bch: Interpret.BatchContainsHeads(n,U,s)
  for adm_live: Structural.Admitted(n,U,s)
  for adm_inj1: Structural.Admitted(n,U,s)
  for adm_inj2: Structural.Admitted(n,U,s)
  for +d: Index.At(n)
  for +p: Index.At(n)
  for +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>}
  for mults: Structural.Multiplicities(n,U,m,s)
  (Dispatch.target_multiplicity(U,Core.row_mult(n,m,d),Interpret.head_packet(n,U,m,s,d)))

# [proof->req~clafer-structural-satisfaction~1]
law key_local_to_keys:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for typed: Structural.Typed(n,U,m,s)
  for ps: Structural.Copies(6n,Structural.Parents(n,U,m,s))
  for rs: Structural.Copies(6n,Structural.References(n,U,m,s))
  for adms: Structural.Copies(6n,Structural.Admitted(n,U,s))
  for +d: Index.At(n)
  for +p: Index.At(n)
  for +t: Index.At(n)
  for +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>}
  for +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>}
  for key: Dispatch.key(U,2n,Interpret.key_packet(n,U,m,s,d))
  for +xu: U
  for +yu: U
  for ant: Structural.KeyAntecedent(n,U,s,d,xu,yu)
  ({xu == yu : U})

# [proof->req~clafer-structural-satisfaction~1]
law key_local_of_keys:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for typed: Structural.Typed(n,U,m,s)
  for adms: Structural.Copies(5n,Structural.Admitted(n,U,s))
  for parents: Structural.Parents(n,U,m,s)
  for refs: Structural.References(n,U,m,s)
  for keys: Structural.Keys(n,U,m,s)
  for +d: Index.At(n)
  for +p: Index.At(n)
  for +t: Index.At(n)
  for +hk: {FamilyRef.kind(Index.At(n),Core.row_ref(n,m,d)) == Syntax.ReferenceSet{} : Syntax.DeclKind}
  for +hp: {Core.row_parent(n,m,d) == Some{p} : Maybe<&2,Index.At(n)>}
  for +ht: {Core.row_target(n,m,d) == Some{t} : Maybe<&2,Index.At(n)>}
  (Dispatch.key(U,2n,Interpret.key_packet(n,U,m,s,d)))

# ============================================================================
# Section 5: Structural-to-MCS Bridge & Erasure Correspondence
# ============================================================================

# [proof->req~clafer-structural-satisfaction~1]
law structural_split_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for sat: Structural.StructuralSatisfies<n,U,m,s>
  (Structural.Typed(n,U,m,s) & (Bridge.GlobalConditions(n,U,m,s) & Bridge.LocalConditions(n,U,m,s)))

# [proof->req~clafer-structural-satisfaction~1]
law structural_split_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for typed: Structural.Typed(n,U,m,s)
  for glob: Bridge.GlobalConditions(n,U,m,s)
  for loc: Bridge.LocalConditions(n,U,m,s)
  (Structural.StructuralSatisfies<n,U,m,s>)

# [proof->req~clafer-structural-satisfaction~1]
law local_model:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +sup: Core.Supported<n,m>
  for typeds: Structural.Copies(3n,Structural.Typed(n,U,m,s))
  for adms: Structural.Copies(13n,Structural.Admitted(n,U,s))
  for locs: Structural.Copies(4n,Bridge.LocalConditions(n,U,m,s))
  for bch: Interpret.BatchContainsHeads(n,U,s)
  for bdt1: Interpret.BatchDerefTargets(n,U,m,s)
  for bdt2: Interpret.BatchDerefTargets(n,U,m,s)
  (Bridge.LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)))

# [proof->req~clafer-structural-satisfaction~1]
law local_model_backward:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +wf: Core.WellFormed<n,m>
  for +sup: Core.Supported<n,m>
  for typeds_main: Structural.Copies(5n,Structural.Typed(n,U,m,s))
  for typeds_p: Structural.Copies(12n,Structural.Typed(n,U,m,s))
  for typeds_r: Structural.Copies(12n,Structural.Typed(n,U,m,s))
  for adms: Structural.Copies(8n,Structural.Admitted(n,U,s))
  for bch: Interpret.BatchContainsHeads(n,U,s)
  for models_main: Structural.Copies(5n,Bridge.LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)))
  for models_p: Structural.Copies(6n,Bridge.LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)))
  for models_r: Structural.Copies(6n,Bridge.LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)))
  (Bridge.LocalConditions(n,U,m,s))

# [proof->req~clafer-structural-satisfaction~1]
law structural_model_to:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +sup: Core.Supported<n,m>
  for adms: Structural.Copies(13n,Structural.Admitted(n,U,s))
  for bch: Interpret.BatchContainsHeads(n,U,s)
  for bdt1: Interpret.BatchDerefTargets(n,U,m,s)
  for bdt2: Interpret.BatchDerefTargets(n,U,m,s)
  for sats: Structural.Copies(7n,Structural.StructuralSatisfies<n,U,m,s>)
  (Structural.Typed(n,U,m,s) &
   (Bridge.GlobalConditions(n,U,m,s) &
    Bridge.LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s))))

# [proof->req~clafer-structural-satisfaction~1]
law structural_model_of:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +s: Structural.Configuration<n,U>
  for +wf: Core.WellFormed<n,m>
  for +sup: Core.Supported<n,m>
  for typed: Structural.Typed(n,U,m,s)
  for glob: Bridge.GlobalConditions(n,U,m,s)
  for typeds_main: Structural.Copies(5n,Structural.Typed(n,U,m,s))
  for typeds_p: Structural.Copies(12n,Structural.Typed(n,U,m,s))
  for typeds_r: Structural.Copies(12n,Structural.Typed(n,U,m,s))
  for adms: Structural.Copies(8n,Structural.Admitted(n,U,s))
  for bch: Interpret.BatchContainsHeads(n,U,s)
  for models_main: Structural.Copies(5n,Bridge.LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)))
  for models_p: Structural.Copies(6n,Bridge.LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)))
  for models_r: Structural.Copies(6n,Bridge.LocalIsModel(n,U,m,Interpret.interpret_code(n,U,m,s)))
  (Structural.StructuralSatisfies<n,U,m,s>)

# [proof->req~clafer-structural-satisfaction~1]
law compiled_bank_to:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +h: Bridge.ConstraintFree(ast)
  for -U: Data
  for +s: Structural.Configuration<Core.entry_count(ast),U>
  for model: Bridge.CompiledIsModel(ast,root_fallback,hnodup,attachments,h,U,Bridge.interpret_ast_code(ast,root_fallback,U,s))
  (Bridge.LocalIsModel(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),
    Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s)))

# [proof->req~clafer-structural-satisfaction~1]
law compiled_bank_of:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +h: Bridge.ConstraintFree(ast)
  for -U: Data
  for +s: Structural.Configuration<Core.entry_count(ast),U>
  for model: Bridge.LocalIsModel(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),
    Interpret.interpret_code(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))
  (Bridge.CompiledIsModel(ast,root_fallback,hnodup,attachments,h,U,Bridge.interpret_ast_code(ast,root_fallback,U,s)))

# [proof->req~clafer-effective-core~1]
law erasure_correspondence_to:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for input: CompileInput.Input<ast>
  for +h: Bridge.ConstraintFree(ast)
  for +sup: Core.Supported<Core.entry_count(ast),Core.erase_code(ast,root_fallback)>
  for -U: Data
  for +s: Structural.Configuration<Core.entry_count(ast),U>
  for adms: Structural.Copies(8n,Structural.Admitted(Core.entry_count(ast),U,s))
  for bch: Interpret.BatchContainsHeads(Core.entry_count(ast),U,s)
  for sat0: Bridge.SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s)
  for sats_ts: Structural.Copies(5n,Bridge.SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s))
  for sats_ms: Structural.Copies(5n,Bridge.SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s))
  for sats_p1: Structural.Copies(6n,Bridge.SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s))
  for sats_p2: Structural.Copies(12n,Structural.Typed(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))
  for sats_r1: Structural.Copies(6n,Bridge.SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s))
  for sats_r2: Structural.Copies(12n,Structural.Typed(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s))
  (Structural.StructuralSatisfies<Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s>)

# [proof->req~clafer-effective-core~1]
law erasure_correspondence_of:
  for +ast: Traversal.AST
  for +root_fallback: Occurrence.At(ast)
  for +hnodup: {Lookup.is_nodup_ids(Traversal.ast_entries(ast)) == True{} : Bool}
  for +attachments: CompileInput.Attachments(ast)
  for +h: Bridge.ConstraintFree(ast)
  for +sup: Core.Supported<Core.entry_count(ast),Core.erase_code(ast,root_fallback)>
  for -U: Data
  for +s: Structural.Configuration<Core.entry_count(ast),U>
  for adms: Structural.Copies(13n,Structural.Admitted(Core.entry_count(ast),U,s))
  for bch: Interpret.BatchContainsHeads(Core.entry_count(ast),U,s)
  for bdt1: Interpret.BatchDerefTargets(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s)
  for bdt2: Interpret.BatchDerefTargets(Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s)
  for sats: Structural.Copies(7n,Structural.StructuralSatisfies<Core.entry_count(ast),U,Core.erase_code(ast,root_fallback),s>)
  (Bridge.SatisfiesAST(ast,root_fallback,hnodup,attachments,h,U,s))

# [proof->req~clafer-effective-core~1]
law equal_erasure_satisfaction_to:
  for +a: Traversal.AST
  for +rf_a: Occurrence.At(a)
  for +hnodup_a: {Lookup.is_nodup_ids(Traversal.ast_entries(a)) == True{} : Bool}
  for +att_a: CompileInput.Attachments(a)
  for +ha: Bridge.ConstraintFree(a)
  for +sa: Core.Supported<Core.entry_count(a),Core.erase_code(a,rf_a)>
  for +b: Traversal.AST
  for +rf_b: Occurrence.At(b)
  for +hnodup_b: {Lookup.is_nodup_ids(Traversal.ast_entries(b)) == True{} : Bool}
  for +att_b: CompileInput.Attachments(b)
  for +hb: Bridge.ConstraintFree(b)
  for +sb: Core.Supported<Core.entry_count(b),Core.erase_code(b,rf_b)>
  for +he: {Bridge.ErasedCore{Core.entry_count(a),Core.erase_code(a,rf_a)} ==
            Bridge.ErasedCore{Core.entry_count(b),Core.erase_code(b,rf_b)} : Bridge.ErasedCore}
  for -U: Data
  for +raw: Bridge.DeclIdConfiguration<U>
  for adms_b: Structural.Copies(13n,Structural.Admitted(Core.entry_count(b),U,
    Bridge.pullback_decl_id(Core.entry_count(b),U,raw,Core.core_ids(Core.entry_count(b),Core.erase_code(b,rf_b)))))
  for bch_b: Interpret.BatchContainsHeads(Core.entry_count(b),U,
    Bridge.pullback_decl_id(Core.entry_count(b),U,raw,Core.core_ids(Core.entry_count(b),Core.erase_code(b,rf_b))))
  for bdt1_b: Interpret.BatchDerefTargets(Core.entry_count(b),U,Core.erase_code(b,rf_b),
    Bridge.pullback_decl_id(Core.entry_count(b),U,raw,Core.core_ids(Core.entry_count(b),Core.erase_code(b,rf_b))))
  for bdt2_b: Interpret.BatchDerefTargets(Core.entry_count(b),U,Core.erase_code(b,rf_b),
    Bridge.pullback_decl_id(Core.entry_count(b),U,raw,Core.core_ids(Core.entry_count(b),Core.erase_code(b,rf_b))))
  for sats_a_core: Structural.Copies(7n,Structural.StructuralSatisfies<Core.entry_count(a),U,Core.erase_code(a,rf_a),
    Bridge.pullback_decl_id(Core.entry_count(a),U,raw,Core.core_ids(Core.entry_count(a),Core.erase_code(a,rf_a)))>)
  (Bridge.SatisfiesAST(b,rf_b,hnodup_b,att_b,hb,U,
    Bridge.pullback_decl_id(Core.entry_count(b),U,raw,Core.core_ids(Core.entry_count(b),Core.erase_code(b,rf_b)))))

# [proof->req~clafer-effective-core~1]
law equal_erasure_satisfaction_of:
  for +a: Traversal.AST
  for +rf_a: Occurrence.At(a)
  for +hnodup_a: {Lookup.is_nodup_ids(Traversal.ast_entries(a)) == True{} : Bool}
  for +att_a: CompileInput.Attachments(a)
  for +ha: Bridge.ConstraintFree(a)
  for +sa: Core.Supported<Core.entry_count(a),Core.erase_code(a,rf_a)>
  for +b: Traversal.AST
  for +rf_b: Occurrence.At(b)
  for +hnodup_b: {Lookup.is_nodup_ids(Traversal.ast_entries(b)) == True{} : Bool}
  for +att_b: CompileInput.Attachments(b)
  for +hb: Bridge.ConstraintFree(b)
  for +sb: Core.Supported<Core.entry_count(b),Core.erase_code(b,rf_b)>
  for +he: {Bridge.ErasedCore{Core.entry_count(a),Core.erase_code(a,rf_a)} ==
            Bridge.ErasedCore{Core.entry_count(b),Core.erase_code(b,rf_b)} : Bridge.ErasedCore}
  for -U: Data
  for +raw: Bridge.DeclIdConfiguration<U>
  for adms_a: Structural.Copies(13n,Structural.Admitted(Core.entry_count(a),U,
    Bridge.pullback_decl_id(Core.entry_count(a),U,raw,Core.core_ids(Core.entry_count(a),Core.erase_code(a,rf_a)))))
  for bch_a: Interpret.BatchContainsHeads(Core.entry_count(a),U,
    Bridge.pullback_decl_id(Core.entry_count(a),U,raw,Core.core_ids(Core.entry_count(a),Core.erase_code(a,rf_a))))
  for bdt1_a: Interpret.BatchDerefTargets(Core.entry_count(a),U,Core.erase_code(a,rf_a),
    Bridge.pullback_decl_id(Core.entry_count(a),U,raw,Core.core_ids(Core.entry_count(a),Core.erase_code(a,rf_a))))
  for bdt2_a: Interpret.BatchDerefTargets(Core.entry_count(a),U,Core.erase_code(a,rf_a),
    Bridge.pullback_decl_id(Core.entry_count(a),U,raw,Core.core_ids(Core.entry_count(a),Core.erase_code(a,rf_a))))
  for sats_b_core: Structural.Copies(7n,Structural.StructuralSatisfies<Core.entry_count(b),U,Core.erase_code(b,rf_b),
    Bridge.pullback_decl_id(Core.entry_count(b),U,raw,Core.core_ids(Core.entry_count(b),Core.erase_code(b,rf_b)))>)
  (Bridge.SatisfiesAST(a,rf_a,hnodup_a,att_a,ha,U,
    Bridge.pullback_decl_id(Core.entry_count(a),U,raw,Core.core_ids(Core.entry_count(a),Core.erase_code(a,rf_a)))))

# ============================================================================
# Section 6: SpanModel Normalization
# ============================================================================

# [proof->req~clafer-structural-satisfaction~1]
law normalize_typed:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>
  for +tab: Normalization.ModelTable<n,U>
  for +root: U
  for +aligned: Normalization.TableAligned(n,U,m,g,tab)
  (Structural.Typed(n,U,m,Normalization.normalize_code(n,U,tab,root)))

# [proof->req~clafer-structural-satisfaction~1]
law normalize_local_conditions:
  for +n: Nat
  for -U: Data
  for +m: Core.Core<n>
  for +wf: Core.WellFormed<n,m>
  for +sup: Core.Supported<n,m>
  for +g: Graph.Code<Index.At(n),FamOcc.MapId<Index.At(n),Core.core_family(n,m)>,Vertex.Code<U>,Arrow.Code<U>>
  for +tab: Normalization.ModelTable<n,U>
  for +root: U
  for +aligned: Normalization.TableAligned(n,U,m,g,tab)
  for adms: Structural.Copies(941n,Normalization.NormAdm(n,U,m,g))
  for bti1: Normalization.BatchTableInputs(n,U,tab)
  for bti2: Normalization.BatchTableInputs(n,U,tab)
  for models: Structural.Copies(63n,Bridge.LocalIsModel(n,U,m,g))
  for iws: Structural.Copies(16n,Normalization.LocalInverseWitnesses(n,U,m,g))
  (Bridge.LocalConditions(n,U,m,Normalization.normalize_code(n,U,tab,root)))

# [proof->req~clafer-structural-satisfaction~1]
law normalize_satisfies:
  for +n: Nat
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
  (Structural.StructuralSatisfies<n,U,m,Normalization.normalize_code(n,U,tab,root)>)

# ============================================================================
# Section 7: Concrete 6-Declaration Fixture & Comparison Observations
# ============================================================================

# [proof->req~clafer-structural-satisfaction~1]
law fixture_satisfies_true:
  (Structural.StructuralSatisfies<6n,Index.At(3n),Source.core(),Candidate.config(True{})>)

# [itest->req~clafer-effective-core~1]
law fixture_satisfies_ast_true:
  (Bridge.SatisfiesAST(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),
    Source.constraint_free(),Index.At(3n),Candidate.config(True{})))

# [itest->req~clafer-effective-core~1]
law fixture_equal_erasure_alt_satisfies:
  (Bridge.SatisfiesAST(Source.ast_alt(),Source.c0(),Source.hnodup_alt(),Source.attachments_alt(),
    Source.constraint_free_alt(),Index.At(3n),
    Bridge.pullback_decl_id(6n,Index.At(3n),Candidate.raw_decl_config(),Core.core_ids(6n,Source.core_alt()))))

# [itest->req~clafer-effective-core~1]
law fixture_overlap_compiled_model_accepted:
  (Bridge.CompiledIsModel(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.constraint_free(),
    Index.At(3n),Bridge.interpret_ast_code(Source.ast(),Source.c0(),Index.At(3n),Candidate.config(False{}))))

# [proof->req~clafer-structural-satisfaction~1]
law fixture_overlap_satisfies_rejected:
  for bad: Structural.StructuralSatisfies<6n,Index.At(3n),Source.core(),Candidate.config(False{})>
  (Empty)

# [itest->req~clafer-effective-core~1]
law fixture_overlap_satisfies_ast_rejected:
  for bad: Bridge.SatisfiesAST(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),
    Source.constraint_free(),Index.At(3n),Candidate.config(False{}))
  (Empty)

# [utest->req~abstract-multiplicity~1]
law fixture_abstract_mult_omitted:
  (AbstractMultiplicity.Holds(6n,Index.At(3n),Source.core_parents(),Source.core_abstracts(),
    AbstractMultiplicity.none_ranges(6n),Candidate.config(True{})))

# [utest->req~abstract-multiplicity~1]
law fixture_abstract_mult_exact:
  (AbstractMultiplicity.Holds(6n,Index.At(3n),Source.core_parents(),Source.core_abstracts(),
    Source.authored_abstract_ok(),Candidate.config(True{})))

# [utest->req~abstract-multiplicity~1]
law fixture_abstract_mult_tight_rejected:
  for bad: AbstractMultiplicity.Holds(6n,Index.At(3n),Source.core_parents(),Source.core_abstracts(),
    Source.authored_abstract_bad(),Candidate.config(True{}))
  (Empty)

# [proof->req~clafer-structural-satisfaction~1]
law fixture_all_objects_reachable:
  for +u: Index.At(3n)
  (Structural.Reaches<6n,Index.At(3n),Candidate.config(True{}),u>)

# [proof->req~clafer-structural-satisfaction~1]
law fixture_renamed_satisfies:
  (Structural.StructuralSatisfies<6n,Index.At(3n),Source.core(),
    Structural.rename(6n,Index.At(3n),Index.At(3n),Candidate.config(True{}),Candidate.swap_bijection(),Candidate.o_root())>)

# [proof->req~clafer-structural-satisfaction~1]
law fixture_normalized_satisfies:
  (Structural.StructuralSatisfies<6n,Index.At(3n),Source.core(),Candidate.normalized_config()>)

# [proof->req~clafer-structural-satisfaction~1]
law candidate_selected_exact:
  ({Candidate.selected_config() == Candidate.config(True{}) : Structural.Configuration<6n,Index.At(3n)>})

# [itest->req~clafer-effective-core~1]
law candidate_selected_compiled_model:
  for +keep: Bool
  (Bridge.CompiledIsModel(Source.ast(),Source.c0(),Source.hnodup(),Source.attachments(),Source.constraint_free(),
    Index.At(3n),Bridge.interpret_ast_code(Source.ast(),Source.c0(),Index.At(3n),Candidate.config(keep))))

# [itest->req~clafer-effective-core~1]
law observations:
  ({Comparison.main() == [1n,1n,1n,1n,0n,0n,0n,1n,1n,0n,1n,1n,1n,1n,1n,1n,1n] : List<&2,Nat>})
