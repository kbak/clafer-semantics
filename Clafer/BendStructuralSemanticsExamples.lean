module

public import Clafer.BendStructuralSemantics

/-!
# Structural effective core, relational satisfaction & normalization witnesses

Independent Lean witnesses mirroring `bend/Clafer/structural_semantics/`:
the 6-declaration constraint-free model (`Sing`, `Book : Item`, `Chapter -> Book`,
`Extra`, `Item`, `Dead`) over `Fin 3 = {oRoot, oBook, oChap}`, equal-erasure
transfer across authored-metadata variation (`ast` vs `astAlt`), unrelated-class
overlap accepted by compiled local formulas (`config false`) and rejected by
`DeclarationDisjoint` / `StructuralSatisfies` / `SatisfiesAST`, aggregate
abstract multiplicity acceptance and tight-range rejection (`#193`), root
containment reachability, ambient object renaming, and `SpanModel` normalization.
-/

@[expose] public section

namespace Clafer.BendStructuralSemanticsExamples
open CategoryTheory DPGraph DPGraph.Predicates
open Clafer.MCS Clafer.Compile Clafer.Semantics
open Clafer.BendCompileStructure Clafer.BendStructuralSemantics

/-! ## 6-declaration source AST & equal-erasure variant (`Source.bend`) -/

def singDecl : Declaration :=
  { id := ⟨0⟩, name := "Sing", origin := .syntheticRoot,
    multiplicity := ⟨none, Clafer.one⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def singDeclAlt : Declaration :=
  { id := ⟨0⟩, name := "Sing", origin := .syntheticRoot,
    authoredAbstract := true,
    multiplicity := ⟨some Clafer.one, Clafer.one⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def range12 : Range := ⟨1, .finite 2⟩
def range02 : Range := ⟨0, .finite 2⟩
def range00 : Range := ⟨0, .finite 0⟩
def range22 : Range := ⟨2, .finite 2⟩

def bookDecl : Declaration :=
  { id := ⟨1⟩, name := "Book", super := some ⟨4⟩,
    multiplicity := ⟨some range12, range12⟩,
    group := ⟨some (.bounds range12), .bounds range12⟩ }

def chapterDecl : Declaration :=
  { id := ⟨2⟩, name := "Chapter", reference := .set ⟨1⟩,
    multiplicity := ⟨some range12, range12⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def extraDecl : Declaration :=
  { id := ⟨3⟩, name := "Extra",
    multiplicity := ⟨some range02, range02⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def itemDecl : Declaration :=
  { id := ⟨4⟩, name := "Item", authoredAbstract := true, isAbstract := true,
    multiplicity := ⟨some unrestricted, unrestricted⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def deadDecl : Declaration :=
  { id := ⟨5⟩, name := "Dead", authoredAbstract := true, isAbstract := true,
    multiplicity := ⟨some range00, range00⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def ast : Clafer.AST :=
  ⟨⟨0⟩,
    [.branch singDecl [.branch bookDecl [.branch chapterDecl [], .branch extraDecl []]],
     .branch itemDecl [],
     .branch deadDecl []]⟩

def astAlt : Clafer.AST :=
  ⟨⟨0⟩,
    [.branch singDeclAlt [.branch bookDecl [.branch chapterDecl [], .branch extraDecl []]],
     .branch itemDecl [],
     .branch deadDecl []]⟩

theorem entries_eq : ast.entries =
    [⟨singDecl, none, 0⟩, ⟨bookDecl, some ⟨0⟩, 1⟩, ⟨chapterDecl, some ⟨1⟩, 2⟩,
     ⟨extraDecl, some ⟨1⟩, 2⟩, ⟨itemDecl, none, 0⟩, ⟨deadDecl, none, 0⟩] := rfl

theorem entriesAlt_eq : astAlt.entries =
    [⟨singDeclAlt, none, 0⟩, ⟨bookDecl, some ⟨0⟩, 1⟩, ⟨chapterDecl, some ⟨1⟩, 2⟩,
     ⟨extraDecl, some ⟨1⟩, 2⟩, ⟨itemDecl, none, 0⟩, ⟨deadDecl, none, 0⟩] := rfl

@[simp] theorem ast_root : ast.root = ⟨0⟩ := rfl
@[simp] theorem astAlt_root : astAlt.root = ⟨0⟩ := rfl
@[simp] theorem entries_length : ast.entries.length = 6 := rfl
@[simp] theorem entriesAlt_length : astAlt.entries.length = 6 := rfl

abbrev c0 : Fin 6 := ⟨0, by decide⟩
abbrev c1 : Fin 6 := ⟨1, by decide⟩
abbrev c2 : Fin 6 := ⟨2, by decide⟩
abbrev c3 : Fin 6 := ⟨3, by decide⟩
abbrev c4 : Fin 6 := ⟨4, by decide⟩
abbrev c5 : Fin 6 := ⟨5, by decide⟩

theorem constraintFree : ConstraintFree ast := by
  intro d hd
  simp only [entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem constraintFreeAlt : ConstraintFree astAlt := by
  intro d hd
  simp only [entriesAlt_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ast_wellFormed : ast.WellFormed := by
  constructor
  all_goals try { simp [AST.Known, entries_eq, singDecl, bookDecl, chapterDecl,
    extraDecl, itemDecl, deadDecl, range12, range02, range00,
    Reference.kind, Reference.target, Kind.CanExtend, ValidRange,
    GroupCard.range, Clafer.one, unrestricted] }
  · refine ⟨fun i : DeclId => if i = ⟨4⟩ ∨ i = ⟨5⟩ then 0 else 1, ?_⟩
    simp [entries_eq, singDecl, bookDecl, chapterDecl, extraDecl, itemDecl, deadDecl]
  · intro d hd hu p s hp hpm hs hsm
    simp only [entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals cases p <;> cases s <;>
      simp_all [entries_eq, singDecl, bookDecl, chapterDecl, extraDecl, itemDecl, deadDecl,
        Defaults, GroupCard.childDefault, range12, range02, range00, Clafer.one, unrestricted]
    all_goals aesop

theorem astAlt_wellFormed : astAlt.WellFormed := by
  constructor
  all_goals try { simp [AST.Known, entriesAlt_eq, singDeclAlt, bookDecl, chapterDecl,
    extraDecl, itemDecl, deadDecl, range12, range02, range00,
    Reference.kind, Reference.target, Kind.CanExtend, ValidRange,
    GroupCard.range, Clafer.one, unrestricted] }
  · refine ⟨fun i : DeclId => if i = ⟨4⟩ ∨ i = ⟨5⟩ then 0 else 1, ?_⟩
    simp [entriesAlt_eq, singDeclAlt, bookDecl, chapterDecl, extraDecl, itemDecl, deadDecl]
  · intro d hd hu p s hp hpm hs hsm
    simp only [entriesAlt_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals cases p <;> cases s <;>
      simp_all [entriesAlt_eq, singDeclAlt, bookDecl, chapterDecl, extraDecl, itemDecl, deadDecl,
        Defaults, GroupCard.childDefault, range12, range02, range00, Clafer.one, unrestricted]
    all_goals aesop

noncomputable def input : Clafer.Compile.Input ast where
  ast := ast_wellFormed
  root_name := by
    intro d hd
    simp only [entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  user_names := by
    intro d hd
    simp only [entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [singDecl, bookDecl, chapterDecl, extraDecl, itemDecl, deadDecl,
      MCS.predefinedStrings]
    all_goals intro dom; cases dom <;> decide
  constraint q := (constraintId_empty constraintFree).false q |>.elim
  typed q := (constraintId_empty constraintFree).false q |>.elim
  positive_support q := (constraintId_empty constraintFree).false q |>.elim

noncomputable def inputAlt : Clafer.Compile.Input astAlt where
  ast := astAlt_wellFormed
  root_name := by
    intro d hd
    simp only [entriesAlt_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  user_names := by
    intro d hd
    simp only [entriesAlt_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [singDeclAlt, bookDecl, chapterDecl, extraDecl, itemDecl, deadDecl,
      MCS.predefinedStrings]
    all_goals intro dom; cases dom <;> decide
  constraint q := (constraintId_empty constraintFreeAlt).false q |>.elim
  typed q := (constraintId_empty constraintFreeAlt).false q |>.elim
  positive_support q := (constraintId_empty constraintFreeAlt).false q |>.elim

noncomputable abbrev core : EffectiveCore 6 := EffectiveCore.erase input
noncomputable abbrev coreAlt : EffectiveCore 6 := EffectiveCore.erase inputAlt

private theorem resolve_ast_eq (k : Fin 6) {h : ast.Known ⟨k.val⟩} :
    Clafer.Compile.resolve ast ⟨k.val⟩ h = k := by
  have hspec : (ast.entries.get (Clafer.Compile.resolve ast ⟨k.val⟩ h)).declaration.id = ⟨k.val⟩ :=
    Clafer.Compile.find_spec ast.entries ⟨k.val⟩ h
  generalize hidx : Clafer.Compile.resolve ast ⟨k.val⟩ h = idx
  rw [hidx] at hspec
  fin_cases idx <;> fin_cases k <;> cases hspec <;> rfl

private theorem resolve_astAlt_eq (k : Fin 6) {h : astAlt.Known ⟨k.val⟩} :
    Clafer.Compile.resolve astAlt ⟨k.val⟩ h = k := by
  have hspec : (astAlt.entries.get (Clafer.Compile.resolve astAlt ⟨k.val⟩ h)).declaration.id = ⟨k.val⟩ :=
    Clafer.Compile.find_spec astAlt.entries ⟨k.val⟩ h
  generalize hidx : Clafer.Compile.resolve astAlt ⟨k.val⟩ h = idx
  rw [hidx] at hspec
  fin_cases idx <;> fin_cases k <;> cases hspec <;> rfl

def explicitFamily : MCS.Family (Fin 6) where
  root := c0
  parent
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some c0
    | ⟨2, _⟩ => some c1
    | ⟨3, _⟩ => some c1
    | ⟨4, _⟩ => none
    | ⟨5, _⟩ => none
  reference
    | ⟨0, _⟩ => .basic
    | ⟨1, _⟩ => .basic
    | ⟨2, _⟩ => .set c1
    | ⟨3, _⟩ => .basic
    | ⟨4, _⟩ => .basic
    | ⟨5, _⟩ => .basic
  super
    | ⟨0, _⟩ => none
    | ⟨1, _⟩ => some c4
    | ⟨2, _⟩ => none
    | ⟨3, _⟩ => none
    | ⟨4, _⟩ => none
    | ⟨5, _⟩ => none
  origin
    | ⟨0, _⟩ => .syntheticRoot
    | ⟨1, _⟩ => .user
    | ⟨2, _⟩ => .user
    | ⟨3, _⟩ => .user
    | ⟨4, _⟩ => .user
    | ⟨5, _⟩ => .user
  isAbstract
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => false
    | ⟨2, _⟩ => false
    | ⟨3, _⟩ => false
    | ⟨4, _⟩ => true
    | ⟨5, _⟩ => true
  name
    | ⟨0, _⟩ => "Sing"
    | ⟨1, _⟩ => "Book"
    | ⟨2, _⟩ => "Chapter"
    | ⟨3, _⟩ => "Extra"
    | ⟨4, _⟩ => "Item"
    | ⟨5, _⟩ => "Dead"
  multiplicity
    | ⟨0, _⟩ => Clafer.one
    | ⟨1, _⟩ => range12
    | ⟨2, _⟩ => range12
    | ⟨3, _⟩ => range02
    | ⟨4, _⟩ => unrestricted
    | ⟨5, _⟩ => range00
  group
    | ⟨0, _⟩ => ⟨none, .bounds unrestricted⟩
    | ⟨1, _⟩ => ⟨some (.bounds range12), .bounds range12⟩
    | ⟨2, _⟩ => ⟨none, .bounds unrestricted⟩
    | ⟨3, _⟩ => ⟨none, .bounds unrestricted⟩
    | ⟨4, _⟩ => ⟨none, .bounds unrestricted⟩
    | ⟨5, _⟩ => ⟨none, .bounds unrestricted⟩

theorem core_family_eq : core.family = explicitFamily := by
  apply family_ext
  · funext d; fin_cases d
    · rfl
    · exact congrArg some (resolve_ast_eq c0)
    · exact congrArg some (resolve_ast_eq c1)
    · exact congrArg some (resolve_ast_eq c1)
    · rfl
    · rfl
  · funext d; fin_cases d
    · rfl
    · rfl
    · exact congrArg MCS.ReferenceTo.set (resolve_ast_eq c1)
    · rfl
    · rfl
    · rfl
  · funext d; fin_cases d
    · rfl
    · exact congrArg some (resolve_ast_eq c4)
    · rfl
    · rfl
    · rfl
    · rfl
  · funext d; fin_cases d <;> rfl
  · funext d; fin_cases d <;> rfl
  · funext d; fin_cases d <;> rfl
  · funext d; fin_cases d <;> rfl
  · exact @resolve_ast_eq c0 ast_wellFormed.root_exists
  · funext d; fin_cases d <;> rfl

theorem coreAlt_family_eq : coreAlt.family = explicitFamily := by
  apply family_ext
  · funext d; fin_cases d
    · rfl
    · exact congrArg some (resolve_astAlt_eq c0)
    · exact congrArg some (resolve_astAlt_eq c1)
    · exact congrArg some (resolve_astAlt_eq c1)
    · rfl
    · rfl
  · funext d; fin_cases d
    · rfl
    · rfl
    · exact congrArg MCS.ReferenceTo.set (resolve_astAlt_eq c1)
    · rfl
    · rfl
    · rfl
  · funext d; fin_cases d
    · rfl
    · exact congrArg some (resolve_astAlt_eq c4)
    · rfl
    · rfl
    · rfl
    · rfl
  · funext d; fin_cases d <;> rfl
  · funext d; fin_cases d <;> rfl
  · funext d; fin_cases d <;> rfl
  · funext d; fin_cases d <;> rfl
  · exact @resolve_astAlt_eq c0 astAlt_wellFormed.root_exists
  · funext d; fin_cases d <;> rfl

theorem core_eq_coreAlt : core = coreAlt := by
  have hfam : core.family = coreAlt.family := core_family_eq.trans coreAlt_family_eq.symm
  have hid : core.id = coreAlt.id := by
    funext d; fin_cases d <;> rfl
  have hgrp : core.group = coreAlt.group := by
    funext d; fin_cases d <;> rfl
  cases h1 : core
  cases h2 : coreAlt
  simp_all

-- [proof->req~clafer-effective-core~1]
theorem same_erasure :
    (⟨ast.entries.length, core⟩ : Σ n, EffectiveCore n) =
      ⟨astAlt.entries.length, coreAlt⟩ := by
  change (⟨6, core⟩ : Σ n, EffectiveCore n) = ⟨6, coreAlt⟩
  rw [core_eq_coreAlt]

theorem core_wf : core.WellFormed := EffectiveCore.erase_wellFormed input

theorem core_supported : core.Supported := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d; rw [core_family_eq]; fin_cases d <;> simp [explicitFamily]
  · intro d habs
    rw [core_family_eq] at habs ⊢
    fin_cases d <;> simp [explicitFamily] at habs
    · refine ⟨rfl, rfl, ?_, rfl, Or.inl rfl⟩
      intro c; fin_cases c <;> decide
    · refine ⟨rfl, rfl, ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩
      · intro c; fin_cases c <;> decide
      · rfl
      · intro c hconc htr
        have no_sup_5 : ∀ x : Fin 6, explicitFamily.super x ≠ some c5 := by
          intro x; fin_cases x <;> decide
        cases htr with
        | single h1 => exact no_sup_5 c h1
        | tail _ hlast => exact no_sup_5 _ hlast
  · intro d s hsup
    rw [core_family_eq] at hsup ⊢
    fin_cases d <;> fin_cases s <;> cases hsup; simp [explicitFamily]
  · intro d t htgt
    rw [core_family_eq] at htgt ⊢
    fin_cases d <;> fin_cases t <;> cases htgt; simp [explicitFamily]
  · intro d hpos
    fin_cases d
    · exact absurd hpos (by decide)
    · refine ⟨c2, ?_⟩
      rw [core_family_eq]; rfl
    · exact absurd hpos (by decide)
    · exact absurd hpos (by decide)
    · exact absurd hpos (by decide)
    · exact absurd hpos (by decide)

theorem coreAlt_supported : coreAlt.Supported := by
  rw [← core_eq_coreAlt]
  exact core_supported

/-! ## Candidate configurations over `Fin 3` (`Candidate.bend`) -/

abbrev oRoot : Fin 3 := ⟨0, by decide⟩
abbrev oBook : Fin 3 := ⟨1, by decide⟩
abbrev oChap : Fin 3 := ⟨2, by decide⟩

def config (keepDisjoint : Bool) : Configuration (Fin 6) (Fin 3) where
  root := oRoot
  head
    | ⟨0, _⟩ => {oRoot}
    | ⟨1, _⟩ => {oBook}
    | ⟨2, _⟩ => {oChap}
    | ⟨3, _⟩ => if keepDisjoint then ∅ else {oBook}
    | ⟨4, _⟩ => {oBook}
    | ⟨5, _⟩ => ∅
  contains
    | ⟨0, _⟩, _, _ => False
    | ⟨1, _⟩, p, x => p = oRoot ∧ x = oBook
    | ⟨2, _⟩, p, x => p = oBook ∧ x = oChap
    | ⟨3, _⟩, p, x => keepDisjoint = false ∧ p = oBook ∧ x = oBook
    | ⟨4, _⟩, _, _ => False
    | ⟨5, _⟩, _, _ => False
  deref
    | ⟨0, _⟩, _, _ => False
    | ⟨1, _⟩, _, _ => False
    | ⟨2, _⟩, x, t => x = oChap ∧ t = oBook
    | ⟨3, _⟩, _, _ => False
    | ⟨4, _⟩, _, _ => False
    | ⟨5, _⟩, _, _ => False

def rawDeclConfig : Configuration DeclId (Fin 3) where
  root := oRoot
  head id :=
    if id = ⟨0⟩ then {oRoot}
    else if id = ⟨1⟩ then {oBook}
    else if id = ⟨2⟩ then {oChap}
    else if id = ⟨4⟩ then {oBook}
    else ∅
  contains id p x :=
    if id = ⟨1⟩ then p = oRoot ∧ x = oBook
    else if id = ⟨2⟩ then p = oBook ∧ x = oChap
    else False
  deref id x t :=
    if id = ⟨2⟩ then x = oChap ∧ t = oBook
    else False

theorem pullback_core_eq : rawDeclConfig.pullback core.id = config true := by
  have hh : rawDeclConfig.head ∘ core.id = (config true).head := by
    funext d; fin_cases d <;> rfl
  have hc : rawDeclConfig.contains ∘ core.id = (config true).contains := by
    funext d p x; fin_cases d
    · rfl
    · rfl
    · rfl
    · apply propext
      change (if (core.id c3) = ⟨1⟩ then p = oRoot ∧ x = oBook
        else if (core.id c3) = ⟨2⟩ then p = oBook ∧ x = oChap else False) ↔
        (true = false ∧ p = oBook ∧ x = oBook)
      have hid3 : core.id c3 = ⟨3⟩ := rfl
      rw [hid3]
      decide +revert
    · rfl
    · rfl
  have hd : rawDeclConfig.deref ∘ core.id = (config true).deref := by
    funext d x t; fin_cases d <;> rfl
  change Configuration.mk oRoot (rawDeclConfig.head ∘ core.id)
    (rawDeclConfig.contains ∘ core.id) (rawDeclConfig.deref ∘ core.id) =
    Configuration.mk oRoot (config true).head (config true).contains (config true).deref
  rw [hh, hc, hd]

private theorem singleton_sub_inRange {U : Type} {P : U → Prop} (u₀ : U)
    (h₀ : P u₀) (honly : ∀ u, P u → u = u₀) (r : Range)
    (hc : CountInRange r 1) : InRange r {u : U // P u} := by
  have e : {u : U // P u} ≃ Fin 1 :=
    { toFun := fun _ => ⟨0, by decide⟩
      invFun := fun _ => ⟨u₀, h₀⟩
      left_inv := fun ⟨u, hu⟩ => Subtype.ext (honly u hu).symm
      right_inv := fun i => Fin.ext (by omega) }
  rw [inRange_iff r e, inRange_card]
  simpa using hc

private theorem empty_sub_inRange {U : Type} {P : U → Prop}
    (hempty : ∀ u, ¬ P u) (r : Range) (hc : CountInRange r 0) :
    InRange r {u : U // P u} := by
  have e : {u : U // P u} ≃ Fin 0 :=
    { toFun := fun ⟨u, hu⟩ => (hempty u hu).elim
      invFun := fun i => Fin.elim0 i
      left_inv := fun ⟨u, hu⟩ => (hempty u hu).elim
      right_inv := fun i => Fin.elim0 i }
  rw [inRange_iff r e, inRange_card]
  simpa using hc

theorem typed_any (keep : Bool) : (config keep).Typed core := by
  constructor
  · intro d p x hpx
    rw [core_family_eq]
    fin_cases d <;> simp [config, explicitFamily] at hpx ⊢
    · rcases hpx with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rcases hpx with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rcases hpx with ⟨rfl, rfl, rfl⟩; simp
  · intro d x t hxt
    rw [core_family_eq]
    fin_cases d <;> simp [config, explicitFamily, MCS.ReferenceTo.target] at hxt ⊢
    rcases hxt with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem localConditions_any (keep : Bool) : (config keep).LocalConditions core := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d c hsup x hx
    rw [core_family_eq] at hsup
    fin_cases d <;> cases hsup
    exact hx
  · intro d c hpar x hx
    rw [core_family_eq] at hpar
    fin_cases d <;> cases hpar
    · simp [config] at hx; subst hx
      exact ⟨oRoot, ⟨rfl, rfl⟩, fun _ h => h.1⟩
    · simp [config] at hx; subst hx
      exact ⟨oBook, ⟨rfl, rfl⟩, fun _ h => h.1⟩
    · cases keep
      · simp [config] at hx; subst hx
        exact ⟨oBook, ⟨rfl, rfl, rfl⟩, fun _ h => h.2.1⟩
      · simp [config] at hx
  · intro d c htgt x hx
    rw [core_family_eq] at htgt
    fin_cases d <;> cases htgt
    simp [config] at hx; subst hx
    exact ⟨oBook, ⟨rfl, rfl⟩, fun _ h => h.2⟩
  · intro d hk p t x y hpx _ hpy _
    rw [core_family_eq] at hk
    fin_cases d <;> cases hk
    exact hpx.2.trans hpy.2.symm
  · intro d c hpar p hp
    rw [core_family_eq] at hpar ⊢
    fin_cases d <;> cases hpar
    · simp [config] at hp; subst hp
      exact singleton_sub_inRange oBook ⟨rfl, rfl⟩ (fun _ h => h.2) range12 (by decide)
    · simp [config] at hp; subst hp
      exact singleton_sub_inRange oChap ⟨rfl, rfl⟩ (fun _ h => h.2) range12 (by decide)
    · simp [config] at hp; subst hp
      cases keep
      · exact singleton_sub_inRange oBook ⟨rfl, rfl, rfl⟩ (fun _ h => h.2.2) range02 (by decide)
      · exact empty_sub_inRange (fun _ h => by simp [config] at h) range02 (by decide)

theorem compiled_is_model (keep : Bool) :
    (structuralInterpretation input constraintFree (Fin 3)).IsModel
      (compile input).formulas.diagram ((config keep).interpret core) :=
  (compiled_bank_iff input constraintFree (config keep)).mpr
    ((config keep).local_model core core_supported (typed_any keep) (localConditions_any keep))

theorem globalConditions_true : (config true).GlobalConditions core := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x; rw [core_family_eq]; simp [explicitFamily, config]
    · intro d hne
      rw [core_family_eq] at hne
      fin_cases d <;> simp [explicitFamily, config, oRoot, oBook, oChap] at hne ⊢
    · intro x
      rw [core_family_eq]
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr ⟨c1, by decide, rfl⟩
      · exact Or.inr ⟨c2, by decide, rfl⟩
  · intro d habs
    rw [core_family_eq] at habs ⊢
    fin_cases d <;> simp [explicitFamily] at habs
    · refine ⟨?_, ?_⟩
      · intro x hx
        simp [config] at hx; subst hx
        exact ⟨c1, rfl, by simp [config]⟩
      · intro c e hc he hne x _
        have hc1 : c = c1 := by fin_cases c <;> cases hc; rfl
        have he1 : e = c1 := by fin_cases e <;> cases he; rfl
        exact hne (hc1.trans he1.symm)
    · refine ⟨?_, ?_⟩
      · intro x hx; simp [config] at hx
      · intro c _ hc _ _ _; fin_cases c <;> cases hc
  · intro d hconc p hp
    rw [core_family_eq] at hconc
    fin_cases d <;> simp [explicitFamily] at hconc
    · exact ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, trivial⟩
    · simp [config] at hp; subst hp
      apply singleton_sub_inRange oChap
      · refine ⟨c2, ?_, ?_⟩
        · rw [core_family_eq]; rfl
        · exact ⟨rfl, rfl⟩
      · rintro u ⟨cd, hcd, hmem⟩
        rw [core_family_eq] at hcd
        fin_cases cd <;> simp [explicitFamily, config] at hcd hmem
        exact hmem
      · decide
    · exact ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, trivial⟩
    · exact ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, trivial⟩
  · intro d e x hd he
    fin_cases d <;> fin_cases e <;>
      simp [config, oRoot, oBook, oChap] at hd he
    all_goals try { subst hd; simp at he }
    all_goals try exact Or.inl .refl
    · exact Or.inl (Relation.ReflTransGen.single (by rw [core_family_eq]; rfl))
    · exact Or.inr (Relation.ReflTransGen.single (by rw [core_family_eq]; rfl))

-- [proof->req~clafer-structural-satisfaction~1]
theorem satisfies_true : BendStructuralSatisfies core (config true) :=
  (bendStructuralSatisfies_iff core (config true)).mpr
    (((config true).structural_split core).mpr
      ⟨typed_any true, globalConditions_true, localConditions_any true⟩)

-- [itest->req~clafer-effective-core~1]
theorem satisfies_ast_true : SatisfiesAST input constraintFree (config true) :=
  (erasure_correspondence input constraintFree core_supported (config true)).mpr
    ((bendStructuralSatisfies_iff core (config true)).mp satisfies_true)

-- [itest->req~clafer-effective-core~1]
theorem equal_erasure_alt_satisfies :
    SatisfiesAST inputAlt constraintFreeAlt (rawDeclConfig.pullback coreAlt.id) := by
  apply (equal_erasure_satisfaction input inputAlt constraintFree constraintFreeAlt
    core_supported coreAlt_supported same_erasure rawDeclConfig).mp
  have hp : rawDeclConfig.pullback (EffectiveCore.erase input).id = config true :=
    pullback_core_eq
  rw [hp]
  exact satisfies_ast_true

-- [itest->req~clafer-effective-core~1]
theorem overlap_compiled_model_accepted :
    (structuralInterpretation input constraintFree (Fin 3)).IsModel
      (compile input).formulas.diagram ((config false).interpret core) :=
  compiled_is_model false

private theorem not_ancestor_c1_c3 : ¬ core.Ancestor c1 c3 := by
  intro h
  obtain ⟨k, hk⟩ := (BendCore.ancestor_iff_bounded core c1 c3).mp h
  have hnext1 : core.next c1 = c4 := by
    unfold EffectiveCore.next; rw [core_family_eq]; rfl
  have hnext4 : core.next c4 = c4 := by
    unfold EffectiveCore.next; rw [core_family_eq]; rfl
  have hiter : ∀ m : Nat, (core.next^[m]) c1 = c1 ∨ (core.next^[m]) c1 = c4 := by
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h1 | h4
      · rw [h1, hnext1]; exact Or.inr rfl
      · rw [h4, hnext4]; exact Or.inr rfl
  rcases hiter k.val with h1 | h4 <;> rw [hk] at * <;> simp [c1, c3, c4] at *

private theorem not_ancestor_c3_c1 : ¬ core.Ancestor c3 c1 := by
  intro h
  obtain ⟨k, hk⟩ := (BendCore.ancestor_iff_bounded core c3 c1).mp h
  have hnext3 : core.next c3 = c3 := by
    unfold EffectiveCore.next; rw [core_family_eq]; rfl
  have hiter : ∀ m : Nat, (core.next^[m]) c3 = c3 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hnext3]
  have h31 := (hiter k.val).symm.trans hk
  simp [c1, c3] at h31

-- [proof->req~clafer-structural-satisfaction~1]
theorem overlap_disjoint_rejected : ¬ (config false).DeclarationDisjoint core := by
  intro hdd
  have hcmp := hdd c1 c3 oBook (by simp [config]) (by simp [config])
  exact hcmp.elim not_ancestor_c1_c3 not_ancestor_c3_c1

-- [proof->req~clafer-structural-satisfaction~1]
theorem overlap_satisfies_rejected : ¬ BendStructuralSatisfies core (config false) := by
  intro hsat
  have hstd := (bendStructuralSatisfies_iff core (config false)).mp hsat
  exact overlap_disjoint_rejected hstd.2.2.2.2.2.2.2.2.2

-- [itest->req~clafer-effective-core~1]
theorem overlap_satisfies_ast_rejected :
    ¬ SatisfiesAST input constraintFree (config false) := by
  intro hsat
  exact overlap_disjoint_rejected hsat.2.1.2.2.2

/-! ## Aggregate abstract multiplicity witnesses (`#193`) -/

def authoredAbstractOk : Fin 6 → Option Range
  | ⟨4, _⟩ => some Clafer.one
  | ⟨5, _⟩ => some range00
  | _ => none

def authoredAbstractBad : Fin 6 → Option Range
  | ⟨4, _⟩ => some range22
  | ⟨5, _⟩ => some range00
  | _ => none

-- [utest->req~abstract-multiplicity~1]
theorem abstract_mult_omitted_holds :
    AbstractMultiplicity.Holds core.family.parent core.family.isAbstract
      (fun _ => none) (config true) :=
  AbstractMultiplicity.omitted _ _ _

private def headC4Equiv : {x : Fin 3 // x ∈ (config true).head c4} ≃ Fin 1 where
  toFun _ := ⟨0, by decide⟩
  invFun _ := ⟨oBook, by simp [config, c4]⟩
  left_inv x := Subtype.ext (by have hx := x.property; simp [config, c4] at hx; exact hx.symm)
  right_inv i := Fin.ext (by omega)

private def headC5Equiv : {x : Fin 3 // x ∈ (config true).head c5} ≃ Fin 0 where
  toFun x := by have hx := x.property; simp [config, c5] at hx
  invFun i := Fin.elim0 i
  left_inv x := by have hx := x.property; simp [config, c5] at hx
  right_inv i := Fin.elim0 i

-- [utest->req~abstract-multiplicity~1]
theorem abstract_mult_exact_holds :
    AbstractMultiplicity.Holds core.family.parent core.family.isAbstract
      authoredAbstractOk (config true) := by
  intro d habs
  rw [core_family_eq] at habs ⊢
  fin_cases d <;> simp [explicitFamily] at habs
  · change AbstractMultiplicity.Global (config true) c4 Clafer.one
    rw [AbstractMultiplicity.global_fin_iff (config true) c4 Clafer.one headC4Equiv]
    decide
  · change AbstractMultiplicity.Global (config true) c5 range00
    rw [AbstractMultiplicity.global_fin_iff (config true) c5 range00 headC5Equiv]
    decide

-- [utest->req~abstract-multiplicity~1]
theorem abstract_mult_tight_rejected :
    ¬ AbstractMultiplicity.Holds core.family.parent core.family.isAbstract
      authoredAbstractBad (config true) := by
  intro h
  have h4 := h c4 (by rw [core_family_eq]; rfl)
  have hpar4 : core.family.parent c4 = none := by rw [core_family_eq]; rfl
  rw [hpar4] at h4
  have hcnt := (AbstractMultiplicity.global_fin_iff (config true) c4 range22 headC4Equiv).mp h4
  simp [CountInRange, range22] at hcnt

/-! ## Reachability, ambient renaming & `SpanModel` normalization -/

-- [proof->req~clafer-structural-satisfaction~1]
theorem all_objects_reachable (u : Fin 3) : (config true).Reaches u :=
  structural_reaches core_wf core_supported
    ((bendStructuralSatisfies_iff core (config true)).mp satisfies_true) u

def permObj : Fin 3 → Fin 3
  | ⟨0, _⟩ => oRoot
  | ⟨1, _⟩ => oChap
  | ⟨2, _⟩ => oBook

def swapBijection : AmbientBijection (Fin 3) (Fin 3) :=
  ⟨permObj, permObj⟩

theorem swapBijection_valid : swapBijection.Valid := by
  rw [AmbientBijection.valid_iff]
  constructor <;> (intro u; fin_cases u <;> rfl)

-- [proof->req~clafer-structural-satisfaction~1]
theorem renamed_satisfies :
    BendStructuralSatisfies core
      ((config true).rename (swapBijection.toEquiv swapBijection_valid)) := by
  rw [bendStructuralSatisfies_iff]
  exact ((structural_rename_correspondence core (config true) swapBijection
    (copies_of 18 swapBijection_valid)).mpr
      ((bendStructuralSatisfies_iff core (config true)).mp satisfies_true))

private theorem normalized_eq_config_true :
    SpanModel.normalize core ((config true).interpret core) oRoot = config true := by
  have hh (d : Fin 6) :
      SpanModel.ambient (SpanModel.head core ((config true).interpret core) d) =
        (config true).contains d := by
    funext p x
    fin_cases d
    · have hinact : ¬ (core.family.shape c0).hasParent = true := by
        rw [core_family_eq]; decide
      change SpanModel.ambient (SpanModel.head core ((config true).interpret core) c0) p x = False
      rw [SpanModel.head_inactive core _ c0 hinact]
      simp [SpanModel.ambient, Span.red_ofRelation]
    · have hact : (core.family.shape c1).hasParent = true := by
        rw [core_family_eq]; decide
      change SpanModel.ambient (SpanModel.head core ((config true).interpret core) c1) p x =
        (p = oRoot ∧ x = oBook)
      rw [SpanModel.head_active core _ c1 hact]
      have hmap : SpanModel.map core ((config true).interpret core) c1 ⟨.head, hact⟩ =
          (config true).headMap core c1 := rfl
      rw [hmap]
      have hpar : (core.family.parent c1).getD c1 = c0 := by rw [core_family_eq]; rfl
      apply propext
      constructor
      · rintro ⟨hp, hx, ⟨⟨⟨_, _⟩, hrel⟩, h1, h2⟩⟩
        have hp_eq := congrArg Subtype.val h1
        have hx_eq := congrArg Subtype.val h2
        exact ⟨hp_eq.symm.trans hrel.1, hx_eq.symm.trans hrel.2⟩
      · rintro ⟨rfl, rfl⟩
        have hp : oRoot ∈ (config true).head ((core.family.parent c1).getD c1) := by
          rw [hpar]; simp [config]
        have hx : oBook ∈ (config true).head c1 := by simp [config]
        exact ⟨hp, hx, ⟨⟨(⟨oRoot, hp⟩, ⟨oBook, hx⟩), ⟨rfl, rfl⟩⟩, rfl, rfl⟩⟩
    · have hact : (core.family.shape c2).hasParent = true := by
        rw [core_family_eq]; decide
      change SpanModel.ambient (SpanModel.head core ((config true).interpret core) c2) p x =
        (p = oBook ∧ x = oChap)
      rw [SpanModel.head_active core _ c2 hact]
      have hmap : SpanModel.map core ((config true).interpret core) c2 ⟨.head, hact⟩ =
          (config true).headMap core c2 := rfl
      rw [hmap]
      have hpar : (core.family.parent c2).getD c2 = c1 := by rw [core_family_eq]; rfl
      apply propext
      constructor
      · rintro ⟨hp, hx, ⟨⟨⟨_, _⟩, hrel⟩, h1, h2⟩⟩
        have hp_eq := congrArg Subtype.val h1
        have hx_eq := congrArg Subtype.val h2
        exact ⟨hp_eq.symm.trans hrel.1, hx_eq.symm.trans hrel.2⟩
      · rintro ⟨rfl, rfl⟩
        have hp : oBook ∈ (config true).head ((core.family.parent c2).getD c2) := by
          rw [hpar]; simp [config]
        have hx : oChap ∈ (config true).head c2 := by simp [config]
        exact ⟨hp, hx, ⟨⟨(⟨oBook, hp⟩, ⟨oChap, hx⟩), ⟨rfl, rfl⟩⟩, rfl, rfl⟩⟩
    · have hact : (core.family.shape c3).hasParent = true := by
        rw [core_family_eq]; decide
      change SpanModel.ambient (SpanModel.head core ((config true).interpret core) c3) p x =
        (true = false ∧ p = oBook ∧ x = oBook)
      rw [SpanModel.head_active core _ c3 hact]
      apply propext
      constructor
      · rintro ⟨_, hx, _⟩
        simp [SpanModel.extent, Configuration.interpret, config] at hx
      · rintro ⟨hfalse, _, _⟩
        cases hfalse
    · have hinact : ¬ (core.family.shape c4).hasParent = true := by
        rw [core_family_eq]; decide
      change SpanModel.ambient (SpanModel.head core ((config true).interpret core) c4) p x = False
      rw [SpanModel.head_inactive core _ c4 hinact]
      simp [SpanModel.ambient, Span.red_ofRelation]
    · have hinact : ¬ (core.family.shape c5).hasParent = true := by
        rw [core_family_eq]; decide
      change SpanModel.ambient (SpanModel.head core ((config true).interpret core) c5) p x = False
      rw [SpanModel.head_inactive core _ c5 hinact]
      simp [SpanModel.ambient, Span.red_ofRelation]
  have hd (d : Fin 6) :
      SpanModel.ambient (SpanModel.deref core ((config true).interpret core) d) =
        (config true).deref d := by
    funext x t
    fin_cases d
    · have hinact : ¬ (core.family.shape c0).kind ≠ .basic := by rw [core_family_eq]; decide
      change SpanModel.ambient (SpanModel.deref core ((config true).interpret core) c0) x t = False
      rw [SpanModel.deref_inactive core _ c0 hinact]
      simp [SpanModel.ambient, Span.red_ofRelation]
    · have hinact : ¬ (core.family.shape c1).kind ≠ .basic := by rw [core_family_eq]; decide
      change SpanModel.ambient (SpanModel.deref core ((config true).interpret core) c1) x t = False
      rw [SpanModel.deref_inactive core _ c1 hinact]
      simp [SpanModel.ambient, Span.red_ofRelation]
    · have hact : (core.family.shape c2).kind ≠ .basic := by rw [core_family_eq]; decide
      change SpanModel.ambient (SpanModel.deref core ((config true).interpret core) c2) x t =
        (x = oChap ∧ t = oBook)
      rw [SpanModel.deref_active core _ c2 hact]
      have hmap : SpanModel.map core ((config true).interpret core) c2
          ⟨.dereference, by simpa [Clafer.Roles.mapPresent] using hact⟩ =
          (config true).derefMap core c2 := rfl
      rw [hmap]
      have htgt : (core.family.reference c2).target.getD c2 = c1 := by rw [core_family_eq]; rfl
      apply propext
      constructor
      · rintro ⟨hx, ht, ⟨⟨⟨_, _⟩, hrel⟩, h1, h2⟩⟩
        have hx_eq := congrArg Subtype.val h1
        have ht_eq := congrArg Subtype.val h2
        exact ⟨hx_eq.symm.trans hrel.1, ht_eq.symm.trans hrel.2⟩
      · rintro ⟨rfl, rfl⟩
        have hx : oChap ∈ (config true).head c2 := by simp [config]
        have ht : oBook ∈ (config true).head ((core.family.reference c2).target.getD c2) := by
          rw [htgt]; simp [config]
        exact ⟨hx, ht, ⟨⟨(⟨oChap, hx⟩, ⟨oBook, ht⟩), ⟨rfl, rfl⟩⟩, rfl, rfl⟩⟩
    · have hinact : ¬ (core.family.shape c3).kind ≠ .basic := by rw [core_family_eq]; decide
      change SpanModel.ambient (SpanModel.deref core ((config true).interpret core) c3) x t = False
      rw [SpanModel.deref_inactive core _ c3 hinact]
      simp [SpanModel.ambient, Span.red_ofRelation]
    · have hinact : ¬ (core.family.shape c4).kind ≠ .basic := by rw [core_family_eq]; decide
      change SpanModel.ambient (SpanModel.deref core ((config true).interpret core) c4) x t = False
      rw [SpanModel.deref_inactive core _ c4 hinact]
      simp [SpanModel.ambient, Span.red_ofRelation]
    · have hinact : ¬ (core.family.shape c5).kind ≠ .basic := by rw [core_family_eq]; decide
      change SpanModel.ambient (SpanModel.deref core ((config true).interpret core) c5) x t = False
      rw [SpanModel.deref_inactive core _ c5 hinact]
      simp [SpanModel.ambient, Span.red_ofRelation]
  have hcont : (fun d => SpanModel.ambient (SpanModel.head core ((config true).interpret core) d)) =
      (config true).contains := funext hh
  have hderef : (fun d => SpanModel.ambient (SpanModel.deref core ((config true).interpret core) d)) =
      (config true).deref := funext hd
  change Configuration.mk oRoot (config true).head
    (fun d => SpanModel.ambient (SpanModel.head core ((config true).interpret core) d))
    (fun d => SpanModel.ambient (SpanModel.deref core ((config true).interpret core) d)) =
    Configuration.mk oRoot (config true).head (config true).contains (config true).deref
  rw [hcont, hderef]

-- [proof->req~clafer-structural-satisfaction~1]
theorem normalized_satisfies :
    BendStructuralSatisfies core
      (normalizeTable (canonicalModelTable core ((config true).interpret core)) oRoot) := by
  have hmodel := (config true).local_model core core_supported (typed_any true) (localConditions_any true)
  have hglob : (normalizeTable (canonicalModelTable core ((config true).interpret core)) oRoot).GlobalConditions core := by
    rw [normalizeTable_eq _ _ _ _ (canonicalModelTable_aligned core _), normalized_eq_config_true]
    exact globalConditions_true
  exact normalize_satisfies_bend core core_wf core_supported
    ((config true).interpret core)
    (canonicalModelTable core ((config true).interpret core))
    oRoot
    (canonicalModelTable_aligned core ((config true).interpret core))
    hglob
    (copies_of 63 hmodel)
    (copies_of 16 (localInverseWitnesses_of_model core _ hmodel))

/-! ## Executable comparison vector (`Comparison.bend`) -/

def accept {P : Prop} (_ : P) : Nat := 1
def reject {P : Prop} (_ : ¬ P) : Nat := 0

def preserveDisjointness : Bool := true

-- [itest->req~clafer-effective-core~1]
def observations : List Nat :=
  [accept satisfies_true,
   accept satisfies_ast_true,
   accept equal_erasure_alt_satisfies,
   accept overlap_compiled_model_accepted,
   reject overlap_disjoint_rejected,
   reject overlap_satisfies_rejected,
   reject overlap_satisfies_ast_rejected,
   accept abstract_mult_omitted_holds,
   accept abstract_mult_exact_holds,
   reject abstract_mult_tight_rejected,
   accept (all_objects_reachable oRoot),
   accept (all_objects_reachable oBook),
   accept (all_objects_reachable oChap),
   accept renamed_satisfies,
   accept normalized_satisfies,
   accept (compiled_is_model preserveDisjointness),
   if preserveDisjointness then 1 else 0]

theorem observations_exact :
    observations = [1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1] := rfl

end Clafer.BendStructuralSemanticsExamples
