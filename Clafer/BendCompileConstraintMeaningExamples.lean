module

public import Clafer.BendCompileConstraintMeaning
public import Mathlib.Tactic.FinCases

/-!
# Compiled constraint meaning & glued whole-model witnesses for Bend

Independent Lean oracle mirroring `bend/Clafer/compile_constraint_meaning/` for
`#390` (Milestone 3.4, `Clafer.Compile.ConstraintMeaning`):
- 4-declaration selected AST: `Sing` (id 0, synthetic root, `one`), `int`
  (id 1, `.primitive .int`, parent `Sing`, unrestricted `0..*`), `Base`
  (id 2, top-level explicit abstract, unrestricted `0..*`), and `Item`
  (id 3, parent `Sing`, super `Base`, optional `0..1`), with forest preorder
  indices `dSing = 0`, `dInt = 1`, `dItem = 2`, `dBase = 3`,
- unique authored constraint `q0` on `Sing` (`some (this . e0)`) with a 4-class,
  3-map support having isolated integer vertex `vInt`, `HeadKind` `e0`,
  `InclusionKind` `e1`, and repeated `HeadKind` `e2` (distinct display name),
- explicit Bend direct-subtype enumeration `explicitEnums` listing `[dItem]` as
  the unique direct subtype of `dBase`,
- all-integer universe `U includeItem := Sum (Fin (if includeItem then 2 else 1)) Int`
  with genuine `FormalCD.IntegerRealization (U includeItem)` (`Int ↪ U`, so all
  mathematical integers inhabit `dInt = R.domain`, while `Configuration.Rooted`
  and `DeclarationDisjoint` hold for both `includeItem = true` and
  `includeItem = false`),
- parametric configuration `config (includeItem : Bool)` and inadmissible
  `badIntConfig` (empty `dInt`), proving all 12 pinned witnesses matching
  `[1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1]`.
-/

@[expose] public section

namespace Clafer.BendCompileConstraintMeaningExamples

open CategoryTheory DPGraph DPGraph.Predicates
open Clafer.MCS Clafer.Compile Clafer.Semantics Clafer.Constraints
open Clafer.BendCompileRealization Clafer.BendCompileConstraintMeaning

private theorem inRange_unrestricted {α : Type} : InRange unrestricted α := by
  unfold InRange unrestricted
  exact ⟨⟨Function.Embedding.ofIsEmpty⟩, trivial⟩

private theorem family_ext {C : Type} {f g : MCS.Family C}
    (hp : f.parent = g.parent) (hr : f.reference = g.reference) (hs : f.super = g.super)
    (ho : f.origin = g.origin) (ha : f.isAbstract = g.isAbstract) (hn : f.name = g.name)
    (hm : f.multiplicity = g.multiplicity) (hroot : f.root = g.root) (hg : f.group = g.group) :
    f = g := by
  cases f; cases g
  cases hp; cases hr; cases hs; cases ho; cases ha; cases hn; cases hm; cases hroot; cases hg
  rfl

/-! ## 1. 4-Declaration Selected AST & Unique Constraint `q0` -/

def q0Boundary : ConstraintBoundary where
  id := 1
  context := ⟨0⟩
  scopeOccurrences := [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩]

def singDecl : Declaration :=
  { id := ⟨0⟩, name := "Sing", origin := .syntheticRoot,
    multiplicity := ⟨none, Clafer.one⟩,
    group := ⟨none, .bounds unrestricted⟩,
    constraints := [q0Boundary] }

def intDecl : Declaration :=
  { id := ⟨1⟩, name := "int", origin := .primitive .int,
    authoredAbstract := false, isAbstract := false,
    multiplicity := ⟨some unrestricted, unrestricted⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def baseDecl : Declaration :=
  { id := ⟨2⟩, name := "Base", origin := .user,
    authoredAbstract := true, isAbstract := true,
    multiplicity := ⟨some unrestricted, unrestricted⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def itemDecl : Declaration :=
  { id := ⟨3⟩, name := "Item", origin := .user,
    super := some ⟨2⟩,
    authoredAbstract := false, isAbstract := false,
    multiplicity := ⟨some optional, optional⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def ast : Clafer.AST :=
  ⟨⟨0⟩,
    [.branch singDecl [.branch intDecl [], .branch itemDecl []],
     .branch baseDecl []]⟩

theorem entries_eq : ast.entries =
    [⟨singDecl, none, 0⟩, ⟨intDecl, some ⟨0⟩, 1⟩,
     ⟨itemDecl, some ⟨0⟩, 1⟩, ⟨baseDecl, none, 0⟩] := rfl

@[simp] theorem ast_root : ast.root = ⟨0⟩ := rfl
@[simp] theorem entries_length : ast.entries.length = 4 := rfl

abbrev dSing : Fin 4 := 0
abbrev dInt  : Fin 4 := 1
abbrev dItem : Fin 4 := 2
abbrev dBase : Fin 4 := 3

theorem ast_wellFormed : ast.WellFormed := by
  constructor
  all_goals try { simp [AST.Known, entries_eq, singDecl, intDecl, baseDecl, itemDecl,
    q0Boundary, Reference.kind, Reference.target, Kind.CanExtend, PrimitiveDomain.name,
    ValidRange, GroupCard.range, Clafer.one, optional, unrestricted,
    ConstraintBoundary.Resolved] }
  · refine ⟨fun i : DeclId => if i = ⟨3⟩ then 1 else 0, ?_⟩
    simp [entries_eq, singDecl, intDecl, baseDecl, itemDecl]
  · intro d hd hu p s hp hpm hs hsm
    simp only [entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    all_goals cases p <;> cases s <;>
      simp_all [entries_eq, singDecl, intDecl, baseDecl, itemDecl,
        Defaults, GroupCard.childDefault, Clafer.one, optional, unrestricted]
    aesop

/-- 4-class, 3-map support with isolated integer vertex `vInt`, `HeadKind` `e0`,
`InclusionKind` `e1`, and repeated `HeadKind` `e2`. -/
def q0Support : Constraints.Support where
  classCount := 4
  mapCount := 3
  classId
    | ⟨0, _⟩ => ⟨0⟩
    | ⟨1, _⟩ => ⟨1⟩
    | ⟨2, _⟩ => ⟨2⟩
    | ⟨3, _⟩ => ⟨3⟩
  mapRef
    | ⟨0, _⟩ => { owner := ⟨3⟩, kind := .head, source := 0, target := 3, name := "Item" }
    | ⟨1, _⟩ => { owner := ⟨3⟩, kind := .inclusion, source := 3, target := 2, name := "inc" }
    | ⟨2, _⟩ => { owner := ⟨3⟩, kind := .head, source := 0, target := 3, name := "Item_dup" }
  context := 0
  integer
    | ⟨1, _⟩ => true
    | _ => false

abbrev vSing : q0Support.Vertex := ⟨0, by decide⟩
abbrev vInt  : q0Support.Vertex := ⟨1, by decide⟩
abbrev vBase : q0Support.Vertex := ⟨2, by decide⟩
abbrev vItem : q0Support.Vertex := ⟨3, by decide⟩

abbrev e0 : q0Support.Edge := ⟨0, by decide⟩
abbrev e1 : q0Support.Edge := ⟨1, by decide⟩
abbrev e2 : q0Support.Edge := ⟨2, by decide⟩

def q0Body : Constraints.Expr q0Support [] .boolean :=
  Constraints.Expr.some (.image (.this (s := q0Support)) (.map (s := q0Support) e0))

def q0Constraint : Constraints.Constraint :=
  ⟨q0Support, [], q0Body⟩

def q0 : Compile.ConstraintId ast := ⟨dSing, ⟨0, by decide⟩⟩

theorem constraintId_unique (q : Compile.ConstraintId ast) : q = q0 := by
  rcases q with ⟨c, j⟩
  change Fin 4 at c
  fin_cases c
  · have hlt : j.val < 1 := j.isLt
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by change j.val = 0; omega)
    subst hj
    rfl
  · have hlt : j.val < 0 := j.isLt
    omega
  · have hlt : j.val < 0 := j.isLt
    omega
  · have hlt : j.val < 0 := j.isLt
    omega

theorem q0_boundary (q : Compile.ConstraintId ast) : Compile.boundary ast q = q0Boundary := by
  rw [constraintId_unique q]
  rfl

def q0BoundaryBinding : q0Support.Boundary q0Boundary where
  context_eq := rfl
  occurrence := id
  occurrence_eq k := by
    fin_cases k <;> rfl
  domain b := Fin.elim0 b
  domain_eq b := Fin.elim0 b

theorem q0_typed (q : Compile.ConstraintId ast) :
    q0Constraint.Input ast (Compile.boundary ast q) := by
  rw [q0_boundary]
  refine ⟨ast_wellFormed, ?_, ?_, ⟨q0BoundaryBinding⟩, rfl, ⟨.nil⟩⟩
  · constructor
    · intro v
      fin_cases v <;> simp [q0Constraint, q0Support, AST.Known, entries_eq,
        singDecl, intDecl, baseDecl, itemDecl]
    · intro e
      fin_cases e <;> simp [Constraints.Support.MapResolved, q0Constraint, q0Support,
        entries_eq, singDecl, intDecl, baseDecl, itemDecl]
    · intro v hv
      fin_cases v <;> simp [q0Constraint, q0Support] at hv
      exact ⟨⟨intDecl, some ⟨0⟩, 1⟩, by simp [entries_eq], rfl, rfl⟩
  · simp [ConstraintBoundary.Resolved, q0Boundary, AST.Known, entries_eq,
      singDecl, intDecl, baseDecl, itemDecl]

noncomputable def input : Compile.Input ast where
  ast := ast_wellFormed
  root_name := by
    intro d hd
    simp only [entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  user_names := by
    intro d hd
    simp only [entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    all_goals simp [singDecl, intDecl, baseDecl, itemDecl, MCS.predefinedStrings]
    all_goals intro dom; cases dom <;> decide
  constraint _ := q0Constraint
  typed := q0_typed
  positive_support _ := by decide

def domains : ∀ q : Compile.ConstraintId ast,
    Constraints.Domains (input.constraint q).support (input.constraint q).locals :=
  fun _ => .nil

noncomputable abbrev realCore : Semantics.Realization.Core 4 :=
  Semantics.Realization.Core.ofInput input

private theorem resolve_ast_eq (id : DeclId) (k : Fin 4)
    (hk : (ast.entries.get k).declaration.id = id) {h : ast.Known id} :
    Compile.resolve ast id h = k := by
  have hspec : (ast.entries.get (Compile.resolve ast id h)).declaration.id = id :=
    Compile.find_spec ast.entries id h
  generalize hidx : Compile.resolve ast id h = idx
  rw [hidx] at hspec
  fin_cases idx <;> fin_cases k <;>
    simp [entries_eq, singDecl, intDecl, baseDecl, itemDecl] at hk hspec <;>
    subst hk <;> cases hspec <;> rfl

def explicitFamily : MCS.Family (Fin 4) where
  root := dSing
  parent c :=
    match c.val with
    | 0 => none
    | 1 => some dSing
    | 2 => some dSing
    | _ => none
  reference _ := .basic
  super c :=
    match c.val with
    | 2 => some dBase
    | _ => none
  origin c :=
    match c.val with
    | 0 => .syntheticRoot
    | 1 => .primitive .int
    | _ => .user
  isAbstract c :=
    match c.val with
    | 3 => true
    | _ => false
  name c :=
    match c.val with
    | 0 => "Sing"
    | 1 => "int"
    | 2 => "Item"
    | _ => "Base"
  multiplicity c :=
    match c.val with
    | 0 => Clafer.one
    | 1 => unrestricted
    | 2 => optional
    | _ => unrestricted
  group _ := ⟨none, .bounds unrestricted⟩

theorem family_eq : realCore.family = explicitFamily := by
  have hroot : realCore.family.root = dSing :=
    @resolve_ast_eq ⟨0⟩ dSing rfl ast_wellFormed.root_exists
  have hparent : realCore.family.parent = explicitFamily.parent := by
    funext c
    fin_cases c
    · rfl
    · exact congrArg some (resolve_ast_eq ⟨0⟩ dSing rfl)
    · exact congrArg some (resolve_ast_eq ⟨0⟩ dSing rfl)
    · rfl
  have href : realCore.family.reference = explicitFamily.reference := by
    funext c; fin_cases c <;> rfl
  have hsuper : realCore.family.super = explicitFamily.super := by
    funext c
    fin_cases c
    · rfl
    · rfl
    · exact congrArg some (resolve_ast_eq ⟨2⟩ dBase rfl)
    · rfl
  have horigin : realCore.family.origin = explicitFamily.origin := by
    funext c; fin_cases c <;> rfl
  have habs : realCore.family.isAbstract = explicitFamily.isAbstract := by
    funext c; fin_cases c <;> rfl
  have hname : realCore.family.name = explicitFamily.name := by
    funext c; fin_cases c <;> rfl
  have hmult : realCore.family.multiplicity = explicitFamily.multiplicity := by
    funext c; fin_cases c <;> rfl
  have hgrp : realCore.family.group = explicitFamily.group := by
    funext c; fin_cases c <;> rfl
  exact family_ext hparent href hsuper horigin habs hname hmult hroot hgrp

theorem explicitAbstract_eq (d : Fin 4) :
    realCore.explicitAbstract d = (d == dBase) := by
  fin_cases d <;> rfl

theorem realCore_selected : realCore.Selected := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [explicitAbstract_eq] at hd
    rw [family_eq]
    fin_cases d <;> simp [explicitFamily, dBase] at hd ⊢
  · intro d hp ha
    rw [family_eq] at hp ha
    rw [explicitAbstract_eq]
    fin_cases d <;> simp [explicitFamily, dBase] at hp ha ⊢
  · intro d c hs
    rw [family_eq] at hs ⊢
    rw [explicitAbstract_eq]
    fin_cases d <;> simp [explicitFamily] at hs
    subst hs
    simp [explicitFamily]
  · intro d t ht
    rw [family_eq] at ht
    simp [explicitFamily, ReferenceTo.target] at ht
  · refine ⟨fun d => match d.val with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 2, ?_, ?_⟩
    · intro d c hd hs
      rw [explicitAbstract_eq] at hd
      rw [family_eq] at hs
      fin_cases d <;> fin_cases c <;> simp [explicitFamily, dBase] at hd hs ⊢
    · intro d p hd hp
      rw [explicitAbstract_eq] at hd
      rw [family_eq] at hp
      fin_cases d <;> fin_cases p <;> simp [explicitFamily, dSing, dBase] at hd hp ⊢

/-- Explicit Bend direct-subtype enumeration for `dBase` listing `[dItem]`. -/
noncomputable def explicitEnums : BendCompileRealization.SubtypeEnums input := fun p =>
  have hp : p.val = dBase := by
    rcases p with ⟨d, hd⟩
    change Fin 4 at d
    change realCore.explicitAbstract d = true at hd
    rw [explicitAbstract_eq] at hd
    fin_cases d
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · exact absurd hd (by decide)
    · rfl
  { count := 1
    member := fun _ => dItem
    super_eq := fun _ => by
      rw [hp]
      change realCore.family.super dItem = some dBase
      rw [family_eq]; rfl
    injective := fun j₁ j₂ _ => by
      cases j₁ with
      | zero =>
        cases j₂ with
        | zero => rfl
        | next k => exact nomatch k
      | next k => exact nomatch k
    complete := fun c hc => by
      rw [hp] at hc
      change realCore.family.super c = some dBase at hc
      rw [family_eq] at hc
      fin_cases c <;> simp [explicitFamily] at hc
      exact ⟨.zero, rfl⟩ }

/-! ## 2. Parametric All-Integer Universe, `config`, and `badIntConfig` -/

/-- Universe for `config includeItem`: structural atoms (`oSing`, plus `oItem`
when `includeItem = true`) disjoint from all mathematical integers (`Int ↪ U`). -/
abbrev U (includeItem : Bool) : Type :=
  Sum (Fin (if includeItem then 2 else 1)) Int

def oSing (includeItem : Bool) : U includeItem :=
  .inl ⟨0, by cases includeItem <;> decide⟩

def oItem : U true := .inl ⟨1, by decide⟩

def integers (includeItem : Bool) : FormalCD.IntegerRealization (U includeItem) where
  encode := ⟨Sum.inr, Sum.inr_injective⟩
  decode | .inl _ => 0 | .inr n => n
  decode_encode _ := rfl

def config (includeItem : Bool) : Configuration (Fin 4) (U includeItem) where
  root := oSing includeItem
  head c :=
    match c.val with
    | 0 => {oSing includeItem}
    | 1 => (integers includeItem).domain
    | 2 => match includeItem with | true => {oItem} | false => ∅
    | _ => match includeItem with | true => {oItem} | false => ∅
  contains c p x :=
    match c.val with
    | 1 => p = oSing includeItem ∧ x ∈ (integers includeItem).domain
    | 2 => match includeItem with
           | true => p = oSing true ∧ x = oItem
           | false => False
    | _ => False
  deref _ _ _ := False

/-- Variant of `config true` whose primitive `dInt` head extent is empty,
violating `Admissible` / `BendAdmissible`. -/
def badIntConfig : Configuration (Fin 4) (U true) where
  root := oSing true
  head c :=
    match c.val with
    | 0 => {oSing true}
    | 1 => ∅
    | 2 => {oItem}
    | _ => {oItem}
  contains c p x :=
    match c.val with
    | 2 => p = oSing true ∧ x = oItem
    | _ => False
  deref _ _ _ := False

/-! ## 3. Structural Satisfaction & Admissibility Proofs for `config` -/

theorem config_typed (includeItem : Bool) :
    (config includeItem).Typed realCore.toEffectiveCore := by
  constructor
  · intro d p x h
    change (config includeItem).contains d p x at h
    fin_cases d <;> simp [config] at h
    · rcases h with ⟨rfl, hx⟩
      refine ⟨by simpa [config] using hx, dSing, ?_, by simp [config]⟩
      change realCore.family.parent dInt = some dSing
      rw [family_eq]; rfl
    · cases includeItem with
      | false => cases h
      | true =>
        rcases h with ⟨rfl, rfl⟩
        refine ⟨by simp [config], dSing, ?_, by simp [config]⟩
        change realCore.family.parent dItem = some dSing
        rw [family_eq]; rfl
  · intro d x t h
    simp [config] at h

theorem config_rooted (includeItem : Bool) :
    (config includeItem).Rooted realCore.toEffectiveCore := by
  have hroot : realCore.toEffectiveCore.family.root = dSing := by
    rw [family_eq]; rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hroot]
    simp [config]
  · intro d hne hmem
    rw [hroot] at hne
    fin_cases d
    · exact hne rfl
    · rcases hmem with ⟨n, hn⟩
      change Sum.inr n = oSing includeItem at hn
      cases hn
    · cases includeItem with
      | false => exact hmem
      | true =>
        change oSing true = oItem at hmem
        simp [oSing, oItem] at hmem
    · cases includeItem with
      | false => exact hmem
      | true =>
        change oSing true = oItem at hmem
        simp [oSing, oItem] at hmem
  · intro x
    rw [hroot]
    cases x with
    | inl i =>
      cases includeItem with
      | true =>
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr ⟨dItem, by decide, by simp [config, oItem]⟩
      | false =>
        fin_cases i
        exact Or.inl rfl
    | inr n =>
      exact Or.inr ⟨dInt, by decide, ⟨n, rfl⟩⟩

theorem config_localConditions (includeItem : Bool) :
    (config includeItem).LocalConditions realCore.toEffectiveCore := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d c hs x hx
    change realCore.family.super d = some c at hs
    rw [family_eq] at hs
    fin_cases d <;> simp [explicitFamily] at hs
    subst hs
    simpa [config] using hx
  · intro d c hp x hx
    change realCore.family.parent d = some c at hp
    rw [family_eq] at hp
    fin_cases d <;> simp [explicitFamily] at hp
    · subst hp
      exact ⟨oSing includeItem, ⟨rfl, hx⟩, fun p hp' => hp'.1⟩
    · subst hp
      cases includeItem with
      | false => simp [config] at hx
      | true =>
        have hx' : x = oItem := by simpa [config] using hx
        subst hx'
        exact ⟨oSing true, ⟨rfl, rfl⟩, fun p hp' => hp'.1⟩
  · intro d c ht
    change (realCore.family.reference d).target = some c at ht
    rw [family_eq] at ht
    simp [explicitFamily, ReferenceTo.target] at ht
  · intro d hk
    change (realCore.family.reference d).kind = .referenceSet at hk
    rw [family_eq] at hk
    simp [explicitFamily, ReferenceTo.kind] at hk
  · intro d c hp p hpm
    change realCore.family.parent d = some c at hp
    rw [family_eq] at hp ⊢
    fin_cases d <;> simp [explicitFamily] at hp
    · subst hp
      change InRange unrestricted _
      exact inRange_unrestricted
    · subst hp
      have hp' : p = oSing includeItem := by simpa [config] using hpm
      subst hp'
      cases includeItem with
      | true =>
        have e : {x : U true // (config true).contains dItem (oSing true) x} ≃ Fin 1 :=
          { toFun := fun _ => ⟨0, by decide⟩
            invFun := fun _ => ⟨oItem, ⟨rfl, rfl⟩⟩
            left_inv := fun ⟨x, hx⟩ => Subtype.ext hx.2.symm
            right_inv := fun i => Fin.ext (by omega) }
        change InRange optional {x : U true // (config true).contains dItem (oSing true) x}
        rw [inRange_iff _ e, inRange_card]
        decide
      | false =>
        have e : {x : U false // (config false).contains dItem (oSing false) x} ≃ Fin 0 :=
          { toFun := fun ⟨_, hx⟩ => False.elim hx
            invFun := fun i => Fin.elim0 i
            left_inv := fun ⟨_, hx⟩ => False.elim hx
            right_inv := fun i => Fin.elim0 i }
        change InRange optional {x : U false // (config false).contains dItem (oSing false) x}
        rw [inRange_iff _ e, inRange_card]
        decide

theorem config_abstracts (includeItem : Bool) :
    Semantics.Realization.Abstracts realCore (config includeItem) := by
  intro d hd
  rw [explicitAbstract_eq] at hd
  fin_cases d <;> simp [dBase] at hd
  constructor
  · intro x hx
    exact ⟨dItem, by rw [family_eq]; rfl, hx⟩
  · intro c e hc he hne
    rw [family_eq] at hc he
    fin_cases c <;> fin_cases e <;> simp [explicitFamily] at hc he
    exact absurd rfl hne

theorem config_groups (includeItem : Bool) :
    Semantics.Realization.Groups realCore (config includeItem) := by
  intro d _ x
  rw [family_eq]
  exact inRange_unrestricted

theorem config_declarationDisjoint (includeItem : Bool) :
    (config includeItem).DeclarationDisjoint realCore.toEffectiveCore := by
  intro d e x hd he
  fin_cases d <;> fin_cases e
  · exact Or.inl .refl
  · have hx : x = oSing includeItem := hd
    subst hx
    rcases he with ⟨n, hn⟩
    change Sum.inr n = oSing includeItem at hn
    cases hn
  · cases includeItem with
    | false => exact False.elim he
    | true =>
      have hx : x = oSing true := hd
      have hx' : x = oItem := he
      have hEq : oSing true = oItem := hx.symm.trans hx'
      simp [oSing, oItem] at hEq
  · cases includeItem with
    | false => exact False.elim he
    | true =>
      have hx : x = oSing true := hd
      have hx' : x = oItem := he
      have hEq : oSing true = oItem := hx.symm.trans hx'
      simp [oSing, oItem] at hEq
  · have hx : x = oSing includeItem := he
    subst hx
    rcases hd with ⟨n, hn⟩
    change Sum.inr n = oSing includeItem at hn
    cases hn
  · exact Or.inl .refl
  · cases includeItem with
    | false => exact False.elim he
    | true =>
      have hx : x = oItem := he
      subst hx
      rcases hd with ⟨n, hn⟩
      change Sum.inr n = oItem at hn
      cases hn
  · cases includeItem with
    | false => exact False.elim he
    | true =>
      have hx : x = oItem := he
      subst hx
      rcases hd with ⟨n, hn⟩
      change Sum.inr n = oItem at hn
      cases hn
  · cases includeItem with
    | false => exact False.elim hd
    | true =>
      have hx : x = oItem := hd
      have hx' : x = oSing true := he
      have hEq : oItem = oSing true := hx.symm.trans hx'
      simp [oSing, oItem] at hEq
  · cases includeItem with
    | false => exact False.elim hd
    | true =>
      have hx : x = oItem := hd
      subst hx
      rcases he with ⟨n, hn⟩
      change Sum.inr n = oItem at hn
      cases hn
  · exact Or.inl .refl
  · exact Or.inl (.tail .refl (by change realCore.family.super dItem = some dBase; rw [family_eq]; rfl))
  · cases includeItem with
    | false => exact False.elim hd
    | true =>
      have hx : x = oItem := hd
      have hx' : x = oSing true := he
      have hEq : oItem = oSing true := hx.symm.trans hx'
      simp [oSing, oItem] at hEq
  · cases includeItem with
    | false => exact False.elim hd
    | true =>
      have hx : x = oItem := hd
      subst hx
      rcases he with ⟨n, hn⟩
      change Sum.inr n = oItem at hn
      cases hn
  · exact Or.inr (.tail .refl (by change realCore.family.super dItem = some dBase; rw [family_eq]; rfl))
  · exact Or.inl .refl

theorem config_satisfies (includeItem : Bool) :
    Semantics.Realization.Satisfies realCore (config includeItem) :=
  ⟨config_typed includeItem, config_rooted includeItem, config_localConditions includeItem,
   config_abstracts includeItem, config_groups includeItem, config_declarationDisjoint includeItem⟩

theorem config_bendAdmissible (includeItem : Bool) :
    BendAdmissible input (integers includeItem)
      ((config includeItem).interpret (EffectiveCore.erase input)) := by
  apply admissible_of_local_eq input (integers includeItem)
  · exact Semantics.Realization.local_model realCore (config includeItem)
      realCore_selected (config_typed includeItem) (config_localConditions includeItem)
  · intro c hc
    change Fin 4 at c
    fin_cases c <;> try { cases hc }
    rfl

/-! ## 4. Support-Binding & Denotation Helpers for `q0` -/

private theorem e0_boundArrow_val :
    (Compile.boundArrow input q0 e0).val =
      Family.MapId.ordinary dItem
        ⟨.head, by
          change Clafer.Roles.mapPresent ((Compile.family input).shape dItem).kind
            ((Compile.family input).shape dItem).hasParent .head = true
          have hp : (Compile.family input).parent dItem = some dSing := by
            change realCore.family.parent dItem = some dSing
            rw [family_eq]; rfl
          simp only [Clafer.Roles.mapPresent, Family.shape, hp]; rfl⟩ := by
  unfold Compile.boundArrow
  have hown : Compile.mapOwner input q0 e0 = dItem := resolve_ast_eq ⟨3⟩ dItem rfl
  have hcast : ∀ {c₁ c₂ : Fin 4} (hc : c₁ = c₂)
      (p₁ : Clafer.Roles.mapPresent ((Compile.family input).shape c₁).kind
              ((Compile.family input).shape c₁).hasParent .head = true)
      (p₂ : Clafer.Roles.mapPresent ((Compile.family input).shape c₂).kind
              ((Compile.family input).shape c₂).hasParent .head = true),
      Family.MapId.ordinary c₁ ⟨.head, p₁⟩ = Family.MapId.ordinary c₂ ⟨.head, p₂⟩ := by
    rintro _ _ rfl _ _; rfl
  exact hcast hown _ _

private theorem e0_ambientRelation (includeItem : Bool) :
    ambientRelation
        ((BendCompileConstraintMeaning.supportModel input (integers includeItem)
          ((config includeItem).interpret (EffectiveCore.erase input))
          (config_bendAdmissible includeItem) q0).model.map
          ((Compile.support input q0).arrow e0)) =
      match includeItem with
      | true => {(oSing true, oItem)}
      | false => ∅ := by
  have hmap : ∀ {x y x' y' : (Compile.roles input).graph}
      (e : (Compile.roles input).Arrow x y) (f : (Compile.roles input).Arrow x' y'),
      e.val = f.val →
      ambientRelation (((config includeItem).interpret (EffectiveCore.erase input)).map e) =
        ambientRelation (((config includeItem).interpret (EffectiveCore.erase input)).map f) := by
    rintro _ _ _ _ ⟨e, rfl, rfl⟩ ⟨f, rfl, rfl⟩ rfl
    rfl
  have hp : (Compile.family input).parent dItem = some dSing := by
    change realCore.family.parent dItem = some dSing
    rw [family_eq]; rfl
  have hpres : Clafer.Roles.mapPresent ((Compile.family input).shape dItem).kind
      ((Compile.family input).shape dItem).hasParent .head = true := by
    simp only [Clafer.Roles.mapPresent, Family.shape, hp]; rfl
  let f : (Compile.roles input).Arrow dSing dItem :=
    ⟨Family.MapId.ordinary dItem ⟨.head, hpres⟩,
     by simp only [Compile.roles, MCS.Roles.source, Family.canonicalRoles, Family.canonicalVertex,
          Clafer.Roles.mapSource, Clafer.Roles.source, hp]; rfl,
     rfl⟩
  have hEq := hmap ((Compile.binding input q0).map ((Compile.support input q0).arrow e0)) f e0_boundArrow_val
  change ambientRelation (((config includeItem).interpret (EffectiveCore.erase input)).map
      ((Compile.binding input q0).map ((Compile.support input q0).arrow e0))) = _
  rw [hEq]
  ext ⟨a, b⟩
  cases includeItem with
  | true =>
    constructor
    · rintro ⟨⟨⟨u, v⟩, huv⟩, hs, ht⟩
      have hu : u.val = a := hs
      have hv : v.val = b := ht
      rcases huv with ⟨h1, h2⟩
      exact Prod.ext (hu.symm.trans h1) (hv.symm.trans h2)
    · intro hmem
      have ha : a = oSing true := congrArg Prod.fst hmem
      have hb : b = oItem := congrArg Prod.snd hmem
      subst ha; subst hb
      exact ⟨⟨(⟨oSing true, rfl⟩, ⟨oItem, rfl⟩), ⟨rfl, rfl⟩⟩, rfl, rfl⟩
  | false =>
    constructor
    · rintro ⟨⟨⟨u, v⟩, huv⟩, _, _⟩
      exact False.elim huv
    · intro hmem
      exact False.elim hmem

private theorem q0_image_denotes (includeItem : Bool) :
    (Constraints.Expr.image (.this (s := q0Support)) (.map (s := q0Support) e0) :
        Constraints.Expr q0Support [] (.collection (.objects vItem))).denote
      (BendCompileConstraintMeaning.supportModel input (integers includeItem)
        ((config includeItem).interpret (EffectiveCore.erase input))
        (config_bendAdmissible includeItem) q0)
      (.closed (oSing includeItem)) =
    Option.some (match includeItem with | true => {oItem} | false => ∅) := by
  change Option.some (relationalImage {oSing includeItem}
      (ambientRelation
        ((BendCompileConstraintMeaning.supportModel input (integers includeItem)
          ((config includeItem).interpret (EffectiveCore.erase input))
          (config_bendAdmissible includeItem) q0).model.map
          ((Compile.support input q0).arrow e0)))) = _
  rw [e0_ambientRelation includeItem]
  congr 1
  cases includeItem with
  | true =>
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact congrArg Prod.snd hxy
    · intro hy
      exact ⟨oSing true, rfl, Prod.ext rfl hy⟩
  | false =>
    ext y
    constructor
    · rintro ⟨_, _, hxy⟩
      exact False.elim hxy
    · intro hy
      exact False.elim hy

/-! ## 5. The 12 Verified Witnesses (`[1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1]`) -/

-- [proof->req~clafer-constraint-preservation~1]
/-- Witness 0 (`1`): Repeated support maps `e0` and `e2` on `q0` (with distinct
display names `"Item"` and `"Item_dup"`) resolve to the exact same allocated
compiled map via `boundArrow_same_id`. -/
theorem q0_repeated_maps_same_boundArrow :
    (e0 : (Compile.support input q0).Edge) ≠ e2 ∧
    (Compile.boundArrow input q0 e0).val = (Compile.boundArrow input q0 e2).val :=
  ⟨by decide, BendCompileConstraintMeaning.boundArrow_same_id input q0 e0 e2 rfl rfl⟩

-- [proof->req~clafer-constraint-preservation~1]
/-- Witness 1 (`1`): Isolated integer-annotated vertex `vInt` resolves to the
actual `.primitive .int` declaration `dInt`. -/
theorem v1_resolves_to_primitive_int :
    (ast.at (Compile.vertex input q0 vInt)).declaration.origin = .primitive .int ∧
    Compile.vertex input q0 vInt = dInt :=
  ⟨BendCompileConstraintMeaning.vertex_integer input q0 vInt rfl,
   resolve_ast_eq ⟨1⟩ dInt rfl⟩

-- [proof->req~clafer-constraint-preservation~1]
/-- Witness 2 (`1`): `q0`'s support context vertex resolves to `dSing`. -/
theorem q0_context_resolves_to_dSing :
    Compile.vertex input q0 (Compile.support input q0).context = dSing ∧
    (Compile.binding input q0).obj (Compile.support input q0).context = q0.1 :=
  ⟨resolve_ast_eq ⟨0⟩ dSing rfl, Compile.binding_context input q0⟩

-- [proof->req~clafer-constraint-preservation~1]
/-- Witness 3 (`1`): `q0`'s promoted and translated occurrence is declared in
both `BendCompileRealization.glued input explicitEnums` and canonical
`Compile.Realization.glued input`. -/
theorem q0_declared_in_glued :
    (BendCompileRealization.promote input
      (Compile.promote input (Compile.formula input (.inr q0)))).translate
        (Compile.groupLabel input) ∈
      (BendCompileRealization.glued input explicitEnums).declarations ∧
    (Compile.Realization.promote input
      (Compile.promote input (Compile.formula input (.inr q0)))).translate
        (Compile.groupLabel input) ∈
      (Compile.Realization.glued input).declarations :=
  ⟨BendCompileConstraintMeaning.glued_constraint_declared input explicitEnums q0,
   Compile.ConstraintMeaning.glued_constraint_declared input q0⟩

-- [proof->req~clafer-constraint-preservation~1]
/-- Witness 4 (`1`): `config true` satisfies both `BendAdmissible` and canonical
`Compile.ConstraintMeaning.Admissible`. -/
theorem config_true_admissible :
    BendAdmissible input (integers true)
      ((config true).interpret (EffectiveCore.erase input)) ∧
    Compile.ConstraintMeaning.Admissible input (integers true)
      ((config true).interpret (EffectiveCore.erase input)) :=
  ⟨config_bendAdmissible true,
   (bendAdmissible_iff input (integers true) _).mp (config_bendAdmissible true)⟩

-- [proof->req~clafer-constraint-preservation~1]
/-- Witness 5 (`1`): `config true` satisfies `SourceHolds` (because `this . e0`
at `oSing` has cardinality 1 > 0). -/
theorem config_true_sourceHolds :
    BendCompileConstraintMeaning.SourceHolds input domains (integers true)
      ((config true).interpret (EffectiveCore.erase input))
      config_true_admissible.1 := by
  intro q
  rw [constraintId_unique q]
  intro x hx
  have hctx :
      ((BendCompileConstraintMeaning.supportModel input (integers true)
        ((config true).interpret (EffectiveCore.erase input))
        config_true_admissible.1 q0).model.obj q0Support.context : Set (U true)) =
      ({oSing true} : Set (U true)) :=
    BendCompileConstraintMeaning.context_binding input (integers true) _ _ q0
  have hxs : x = oSing true := Set.mem_singleton_iff.mp (hctx ▸ hx)
  subst hxs
  change lift₂ (fun p q : ULift.{0} Int => ULift.up (p.down < q.down)) (Option.some (ULift.up (0 : Int)))
      (((Constraints.Expr.image (.this (s := q0Support)) (.map (s := q0Support) e0) :
          Constraints.Expr q0Support [] (.collection (.objects vItem))).denote
        (BendCompileConstraintMeaning.supportModel input (integers true)
          ((config true).interpret (EffectiveCore.erase input))
          config_true_admissible.1 q0)
        (.closed (oSing true))).bind finiteCard) = Option.some (ULift.up True)
  rw [q0_image_denotes true]
  have hcard : finiteCard ({oItem} : Set (U true)) = Option.some (ULift.up (1 : Int)) := by
    simp [finiteCard, Set.finite_singleton, Set.ncard_singleton]
  change lift₂ (fun p q : ULift.{0} Int => ULift.up (p.down < q.down))
      (Option.some (ULift.up (0 : Int))) (finiteCard ({oItem} : Set (U true))) =
    Option.some (ULift.up True)
  rw [hcard]
  exact congrArg Option.some (congrArg ULift.up (propext ⟨fun _ => trivial, fun _ => by decide⟩))

-- [proof->req~clafer-constraint-preservation~1]
/-- Witness 6 (`1`): `config true` satisfies `GluedRealizedIsModel` via
`BendCompileConstraintMeaning.whole_model` (on `explicitEnums` and canonically). -/
theorem config_true_glued_model :
    (config true).Typed (EffectiveCore.erase input) ∧
    (config true).Rooted (EffectiveCore.erase input) ∧
    (config true).DeclarationDisjoint (EffectiveCore.erase input) ∧
    (BendCompileRealization.interpretation input (U true)
        (bendAuthored input domains (integers true))).IsModel
      (BendCompileRealization.glued input explicitEnums).toDPGraph
      (BendCompileRealization.descend input explicitEnums (config true)) :=
  (BendCompileConstraintMeaning.whole_model input domains explicitEnums (integers true)
      realCore_selected (config true) config_true_admissible.1).mpr
    ⟨config_satisfies true, config_true_sourceHolds⟩

-- [proof->req~clafer-constraint-preservation~1]
/-- Witness 7 (`1`): `config false` still satisfies `Realization.Satisfies` and
`BendAdmissible` (because `Item` is optional `0..1`). -/
theorem config_false_satisfies_and_admissible :
    Semantics.Realization.Satisfies realCore (config false) ∧
    BendAdmissible input (integers false)
      ((config false).interpret (EffectiveCore.erase input)) :=
  ⟨config_satisfies false, config_bendAdmissible false⟩

-- [proof->req~clafer-constraint-preservation~1]
/-- Witness 8 (`0`): `config false` violates `SourceHolds` (because `this . e0`
at `oSing` is empty, giving cardinality 0, not > 0). -/
theorem config_false_sourceHolds_rejected :
    ¬ BendCompileConstraintMeaning.SourceHolds input domains (integers false)
        ((config false).interpret (EffectiveCore.erase input))
        config_false_satisfies_and_admissible.2 := by
  intro h
  have hq0 := h q0
  have hctx :
      ((BendCompileConstraintMeaning.supportModel input (integers false)
        ((config false).interpret (EffectiveCore.erase input))
        config_false_satisfies_and_admissible.2 q0).model.obj q0Support.context : Set (U false)) =
      ({oSing false} : Set (U false)) :=
    BendCompileConstraintMeaning.context_binding input (integers false) _ _ q0
  have hx : Set.Mem ((BendCompileConstraintMeaning.supportModel input (integers false)
      ((config false).interpret (EffectiveCore.erase input))
      config_false_satisfies_and_admissible.2 q0).model.obj q0Support.context) (oSing false) := by
    rw [hctx]; rfl
  have hholds := hq0 (oSing false) hx
  change lift₂ (fun p q : ULift.{0} Int => ULift.up (p.down < q.down)) (Option.some (ULift.up (0 : Int)))
      (((Constraints.Expr.image (.this (s := q0Support)) (.map (s := q0Support) e0) :
          Constraints.Expr q0Support [] (.collection (.objects vItem))).denote
        (BendCompileConstraintMeaning.supportModel input (integers false)
          ((config false).interpret (EffectiveCore.erase input))
          config_false_satisfies_and_admissible.2 q0)
        (.closed (oSing false))).bind finiteCard) = Option.some (ULift.up True) at hholds
  rw [q0_image_denotes false] at hholds
  have hcard : finiteCard (∅ : Set (U false)) = Option.some (ULift.up (0 : Int)) := by
    simp [finiteCard, Set.finite_empty, Set.ncard_empty]
  change lift₂ (fun p q : ULift.{0} Int => ULift.up (p.down < q.down))
      (Option.some (ULift.up (0 : Int))) (finiteCard (∅ : Set (U false))) =
    Option.some (ULift.up True) at hholds
  rw [hcard] at hholds
  have hprop : ((0 : Int) < 0) = True := congrArg ULift.down (Option.some.inj hholds)
  exact lt_irrefl (0 : Int) (hprop.mpr trivial)

-- [proof->req~clafer-constraint-preservation~1]
/-- Witness 9 (`0`): `config false` fails glued realized modelhood via
`BendCompileConstraintMeaning.whole_model`. -/
theorem config_false_glued_model_rejected :
    ¬ (BendCompileRealization.interpretation input (U false)
        (bendAuthored input domains (integers false))).IsModel
      (BendCompileRealization.glued input explicitEnums).toDPGraph
      (BendCompileRealization.descend input explicitEnums (config false)) := by
  intro hm
  have hwm := (BendCompileConstraintMeaning.whole_model input domains explicitEnums (integers false)
      realCore_selected (config false) config_false_satisfies_and_admissible.2).mp
    ⟨config_typed false, config_rooted false, config_declarationDisjoint false, hm⟩
  exact config_false_sourceHolds_rejected hwm.2

-- [proof->req~clafer-constraint-preservation~1]
/-- Witness 10 (`0`): `badIntConfig` (empty `dInt`) is rejected by
`BendAdmissible` (and canonical `Admissible`) because `∅ ≠ R.domain`. -/
theorem badIntConfig_admissible_rejected :
    ¬ BendAdmissible input (integers true)
        (badIntConfig.interpret (EffectiveCore.erase input)) := by
  intro h
  have hcan := (bendAdmissible_iff input (integers true) _).mp h
  have hint : (∅ : Set (U true)) = (integers true).domain := hcan.integers dInt rfl
  have hmem : (integers true).encode 0 ∈ (integers true).domain := ⟨0, rfl⟩
  have hmem' : (integers true).encode 0 ∈ (∅ : Set (U true)) := hint ▸ hmem
  exact hmem'

/-! ## 6. Single-Site Selected Candidate & 12-Element Observation Vector -/

def includeItem : Bool := true

def selectedConfig : Configuration (Fin 4) (U includeItem) :=
  config includeItem

-- [proof->req~clafer-constraint-preservation~1]
/-- Witness 11 (`1`): `selectedConfig = config true` satisfies glued realized
modelhood. -/
theorem selectedConfig_glued_model :
    (BendCompileRealization.interpretation input (U includeItem)
        (bendAuthored input domains (integers includeItem))).IsModel
      (BendCompileRealization.glued input explicitEnums).toDPGraph
      (BendCompileRealization.descend input explicitEnums selectedConfig) :=
  config_true_glued_model.2.2.2

def accept {P : Prop} (_ : P) : Nat := 1
def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [itest->req~clafer-compile-groups~1]
def observations : List Nat :=
  [accept q0_repeated_maps_same_boundArrow,
   accept v1_resolves_to_primitive_int,
   accept q0_context_resolves_to_dSing,
   accept q0_declared_in_glued,
   accept config_true_admissible,
   accept config_true_sourceHolds,
   accept config_true_glued_model,
   accept config_false_satisfies_and_admissible,
   reject config_false_sourceHolds_rejected,
   reject config_false_glued_model_rejected,
   reject badIntConfig_admissible_rejected,
   accept selectedConfig_glued_model]

theorem observations_exact :
    observations = [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1] := rfl

end Clafer.BendCompileConstraintMeaningExamples
