module

public import Clafer.Semantics.Realization
public import Clafer.Semantics.RealizationLocal
public import Clafer.Semantics.RealizationCompatibility
public import Mathlib.Tactic.FinCases

/-!
# Selected inherited realization, local-bank model & compatibility witnesses

Independent Lean oracle mirroring `bend/Clafer/inherited_realization/`:
the 5-declaration selected AST (`Sing`, `disp : Opt`, `Opt`, `sz` with `xor`
group and `authoredAbstract = false` / `isAbstract = true`, `sm` optional),
its parametric candidate `config includeSm` over `Fin 4`, the 3-declaration
guarded compatibility AST (`Sing`, `Sub : Abs`, `Abs`) over `Fin 2`, and the
2-declaration explicit abstract leaf AST (`Sing`, `Leaf`) over `Fin 2`.
-/

@[expose] public section

namespace Clafer.BendInheritedRealizationExamples
open CategoryTheory DPGraph DPGraph.Predicates
open Clafer.MCS Clafer.Compile Clafer.Semantics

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

/-! ## 1. Main 5-declaration Selected AST (`Source.bend`) -/

def singDecl : Declaration :=
  { id := ⟨0⟩, name := "Sing", origin := .syntheticRoot,
    multiplicity := ⟨none, Clafer.one⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def optDecl : Declaration :=
  { id := ⟨1⟩, name := "Opt", authoredAbstract := true, isAbstract := true,
    multiplicity := ⟨some unrestricted, unrestricted⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def szDecl : Declaration :=
  { id := ⟨2⟩, name := "sz", authoredAbstract := false, isAbstract := true,
    multiplicity := ⟨none, Clafer.one⟩,
    group := ⟨some .xor, .xor⟩ }

def smDecl : Declaration :=
  { id := ⟨3⟩, name := "sm", authoredAbstract := false, isAbstract := true,
    multiplicity := ⟨some optional, optional⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def dispDecl : Declaration :=
  { id := ⟨4⟩, name := "disp", super := some ⟨1⟩,
    authoredAbstract := false, isAbstract := false,
    multiplicity := ⟨none, Clafer.one⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def ast : Clafer.AST :=
  ⟨⟨0⟩,
    [.branch singDecl [.branch dispDecl []],
     .branch optDecl [.branch szDecl [.branch smDecl []]]]⟩

theorem entries_eq : ast.entries =
    [⟨singDecl, none, 0⟩, ⟨dispDecl, some ⟨0⟩, 1⟩, ⟨optDecl, none, 0⟩,
     ⟨szDecl, some ⟨1⟩, 1⟩, ⟨smDecl, some ⟨2⟩, 2⟩] := rfl

@[simp] theorem ast_root : ast.root = ⟨0⟩ := rfl
@[simp] theorem entries_length : ast.entries.length = 5 := rfl

abbrev dSing : Fin 5 := 0
abbrev dDisp : Fin 5 := 1
abbrev dOpt  : Fin 5 := 2
abbrev dSz   : Fin 5 := 3
abbrev dSm   : Fin 5 := 4

theorem ast_wellFormed : ast.WellFormed := by
  constructor
  all_goals try { simp [AST.Known, entries_eq, singDecl, optDecl, szDecl, smDecl, dispDecl,
    Reference.kind, Reference.target, Kind.CanExtend, ValidRange,
    GroupCard.range, Clafer.one, optional, unrestricted] }
  · refine ⟨fun i : DeclId => if i = ⟨4⟩ then 1 else 0, ?_⟩
    simp [entries_eq, singDecl, optDecl, szDecl, smDecl, dispDecl]
  · intro d hd hu p s hp hpm hs hsm
    simp only [entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    all_goals cases p <;> cases s <;>
      simp_all [entries_eq, singDecl, optDecl, szDecl, smDecl, dispDecl,
        Defaults, GroupCard.childDefault, Clafer.one, optional, unrestricted]
    all_goals aesop

theorem constraintId_empty_ast (q : ConstraintId ast) : False := by
  rcases q with ⟨c, j⟩
  have hlen : (ast.at c).declaration.constraints.length = 0 := by fin_cases c <;> rfl
  exact absurd j.isLt (by omega)

noncomputable def input : Clafer.Compile.Input ast where
  ast := ast_wellFormed
  root_name := by
    intro d hd
    simp only [entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  user_names := by
    intro d hd
    simp only [entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    all_goals simp [singDecl, optDecl, szDecl, smDecl, dispDecl, MCS.predefinedStrings]
    all_goals intro dom; cases dom <;> decide
  constraint q := (constraintId_empty_ast q).elim
  typed q := (constraintId_empty_ast q).elim
  positive_support q := (constraintId_empty_ast q).elim

noncomputable abbrev realCore : Realization.Core 5 := Realization.Core.ofInput input

private theorem resolve_ast_eq (id : DeclId) (k : Fin 5)
    (hk : (ast.entries.get k).declaration.id = id) {h : ast.Known id} :
    Clafer.Compile.resolve ast id h = k := by
  have hspec : (ast.entries.get (Clafer.Compile.resolve ast id h)).declaration.id = id :=
    Clafer.Compile.find_spec ast.entries id h
  generalize hidx : Clafer.Compile.resolve ast id h = idx
  rw [hidx] at hspec
  fin_cases idx <;> fin_cases k <;>
    simp [entries_eq, singDecl, optDecl, szDecl, smDecl, dispDecl] at hk hspec <;>
    subst hk <;> cases hspec <;> rfl

def explicitFamily : MCS.Family (Fin 5) where
  root := dSing
  parent c :=
    match c.val with
    | 0 => none
    | 1 => some dSing
    | 2 => none
    | 3 => some dOpt
    | _ => some dSz
  reference _ := .basic
  super c :=
    match c.val with
    | 1 => some dOpt
    | _ => none
  origin c :=
    match c.val with
    | 0 => .syntheticRoot
    | _ => .user
  isAbstract c :=
    match c.val with
    | 0 => false
    | 1 => false
    | _ => true
  name c :=
    match c.val with
    | 0 => "Sing"
    | 1 => "disp"
    | 2 => "Opt"
    | 3 => "sz"
    | _ => "sm"
  multiplicity c :=
    match c.val with
    | 0 => Clafer.one
    | 1 => Clafer.one
    | 2 => unrestricted
    | 3 => Clafer.one
    | _ => optional
  group c :=
    match c.val with
    | 3 => ⟨some .xor, .xor⟩
    | _ => ⟨none, .bounds unrestricted⟩

theorem family_eq : realCore.family = explicitFamily := by
  have hroot : realCore.family.root = dSing :=
    @resolve_ast_eq ⟨0⟩ dSing rfl ast_wellFormed.root_exists
  have hparent : realCore.family.parent = explicitFamily.parent := by
    funext c
    fin_cases c
    · rfl
    · exact congrArg some (resolve_ast_eq ⟨0⟩ dSing rfl)
    · rfl
    · exact congrArg some (resolve_ast_eq ⟨1⟩ dOpt rfl)
    · exact congrArg some (resolve_ast_eq ⟨2⟩ dSz rfl)
  have href : realCore.family.reference = explicitFamily.reference := by
    funext c; fin_cases c <;> rfl
  have hsuper : realCore.family.super = explicitFamily.super := by
    funext c
    fin_cases c
    · rfl
    · exact congrArg some (resolve_ast_eq ⟨1⟩ dOpt rfl)
    · rfl
    · rfl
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

theorem explicitAbstract_eq (d : Fin 5) :
    realCore.explicitAbstract d = (d == dOpt) := by
  fin_cases d <;> rfl

theorem realCore_forget : realCore.toEffectiveCore = EffectiveCore.erase input :=
  Realization.Core.forget_input input

theorem realCore_wf : realCore.toEffectiveCore.WellFormed :=
  EffectiveCore.erase_wellFormed input

-- [proof->req~clafer-inherited-realization~1]
theorem realCore_selected : realCore.Selected := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [explicitAbstract_eq] at hd
    rw [family_eq]
    fin_cases d <;> simp [explicitFamily, dOpt] at hd ⊢
  · intro d hp ha
    rw [family_eq] at hp ha
    rw [explicitAbstract_eq]
    fin_cases d <;> simp [explicitFamily, dOpt] at hp ha ⊢
  · intro d c hs
    rw [family_eq] at hs ⊢
    rw [explicitAbstract_eq]
    fin_cases d <;> simp [explicitFamily] at hs
    subst hs
    simp [explicitFamily]
  · intro d t ht
    rw [family_eq] at ht
    simp [explicitFamily, ReferenceTo.target] at ht
  · refine ⟨fun d => d.val, ?_, ?_⟩
    · intro d c hd hs
      rw [explicitAbstract_eq] at hd
      rw [family_eq] at hs
      fin_cases d <;> fin_cases c <;> simp [explicitFamily, dOpt] at hd hs ⊢
    · intro d p hd hp
      rw [explicitAbstract_eq] at hd
      rw [family_eq] at hp
      fin_cases d <;> fin_cases p <;> simp [explicitFamily, dSing, dOpt, dSz] at hd hp ⊢

/-! ## 2. Main Candidate over `Fin 4` (`Candidate.bend`) -/

abbrev o0 : Fin 4 := 0
abbrev o1 : Fin 4 := 1
abbrev o2 : Fin 4 := 2
abbrev o3 : Fin 4 := 3

def config (includeSm : Bool) : Configuration (Fin 5) (Fin 4) where
  root := o0
  head c :=
    match c.val with
    | 0 => {o0}
    | 1 => {o1}
    | 2 => {o1}
    | 3 => {o2}
    | _ => if includeSm then {o3} else ∅
  contains c p x :=
    match c.val with
    | 1 => p = o0 ∧ x = o1
    | 3 => p = o1 ∧ x = o2
    | 4 => includeSm = true ∧ p = o2 ∧ x = o3
    | _ => False
  deref _ _ _ := False

def includeChild : Bool := true

def selectedConfig : Configuration (Fin 5) (Fin 4) :=
  config includeChild

theorem config_typed (includeSm : Bool) :
    (config includeSm).Typed realCore.toEffectiveCore := by
  constructor
  · intro d p x h
    change (config includeSm).contains d p x at h
    fin_cases d <;> simp [config] at h
    · rcases h with ⟨rfl, rfl⟩
      refine ⟨by simp [config], dSing, ?_, by simp [config]⟩
      change realCore.family.parent dDisp = some dSing
      rw [family_eq]; rfl
    · rcases h with ⟨rfl, rfl⟩
      refine ⟨by simp [config], dOpt, ?_, by simp [config]⟩
      change realCore.family.parent dSz = some dOpt
      rw [family_eq]; rfl
    · rcases h with ⟨hs, rfl, rfl⟩
      refine ⟨by simp [config, hs], dSz, ?_, by simp [config]⟩
      change realCore.family.parent dSm = some dSz
      rw [family_eq]; rfl
  · intro d x t h
    simp [config] at h

theorem config_true_rooted : (config true).Rooted realCore.toEffectiveCore := by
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
    all_goals simp [config, o0, o1, o2, o3] at hmem
  · intro x
    rw [hroot]
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr ⟨dDisp, by decide, by simp [config]⟩
    · exact Or.inr ⟨dSz, by decide, by simp [config]⟩
    · exact Or.inr ⟨dSm, by decide, by simp [config]⟩

theorem config_localConditions (includeSm : Bool) :
    (config includeSm).LocalConditions realCore.toEffectiveCore := by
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
      have hx' : x = o1 := by simpa [config] using hx
      subst hx'
      exact ⟨o0, ⟨rfl, rfl⟩, fun p hp' => hp'.1⟩
    · subst hp
      have hx' : x = o2 := by simpa [config] using hx
      subst hx'
      exact ⟨o1, ⟨rfl, rfl⟩, fun p hp' => hp'.1⟩
    · subst hp
      cases includeSm with
      | false => simp [config] at hx
      | true =>
        have hx' : x = o3 := by simpa [config] using hx
        subst hx'
        exact ⟨o2, ⟨rfl, rfl, rfl⟩, fun p hp' => hp'.2.1⟩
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
      have hp' : p = o0 := by simpa [config] using hpm
      subst hp'
      have e : {x : Fin 4 // (config includeSm).contains dDisp o0 x} ≃ Fin 1 :=
        { toFun := fun _ => ⟨0, by decide⟩
          invFun := fun _ => ⟨o1, ⟨rfl, rfl⟩⟩
          left_inv := fun ⟨x, hx⟩ => Subtype.ext hx.2.symm
          right_inv := fun i => Fin.ext (by omega) }
      change InRange Clafer.one {x : Fin 4 // (config includeSm).contains dDisp o0 x}
      rw [inRange_iff _ e, inRange_card]
      decide
    · subst hp
      have hp' : p = o1 := by simpa [config] using hpm
      subst hp'
      have e : {x : Fin 4 // (config includeSm).contains dSz o1 x} ≃ Fin 1 :=
        { toFun := fun _ => ⟨0, by decide⟩
          invFun := fun _ => ⟨o2, ⟨rfl, rfl⟩⟩
          left_inv := fun ⟨x, hx⟩ => Subtype.ext hx.2.symm
          right_inv := fun i => Fin.ext (by omega) }
      change InRange Clafer.one {x : Fin 4 // (config includeSm).contains dSz o1 x}
      rw [inRange_iff _ e, inRange_card]
      decide
    · subst hp
      have hp' : p = o2 := by simpa [config] using hpm
      subst hp'
      cases includeSm with
      | false =>
        have e : {x : Fin 4 // (config false).contains dSm o2 x} ≃ Fin 0 :=
          { toFun := fun ⟨_, hx⟩ => False.elim (by simp [config] at hx)
            invFun := fun i => Fin.elim0 i
            left_inv := fun ⟨_, hx⟩ => False.elim (by simp [config] at hx)
            right_inv := fun i => Fin.elim0 i }
        change InRange optional {x : Fin 4 // (config false).contains dSm o2 x}
        rw [inRange_iff _ e, inRange_card]
        decide
      | true =>
        have e : {x : Fin 4 // (config true).contains dSm o2 x} ≃ Fin 1 :=
          { toFun := fun _ => ⟨0, by decide⟩
            invFun := fun _ => ⟨o3, ⟨rfl, rfl, rfl⟩⟩
            left_inv := fun ⟨x, hx⟩ => Subtype.ext hx.2.2.symm
            right_inv := fun i => Fin.ext (by omega) }
        change InRange optional {x : Fin 4 // (config true).contains dSm o2 x}
        rw [inRange_iff _ e, inRange_card]
        decide

theorem config_abstracts (includeSm : Bool) :
    Realization.Abstracts realCore (config includeSm) := by
  intro d hd
  rw [explicitAbstract_eq] at hd
  fin_cases d <;> simp [dOpt] at hd
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx' : x = o1 := by simpa [config] using hx
    subst hx'
    refine ⟨dDisp, ?_, by simp [config]⟩
    rw [family_eq]; rfl
  · intro c e hc he hne
    rw [family_eq] at hc he
    fin_cases c <;> fin_cases e <;> simp [explicitFamily] at hc he
    exact (hne rfl).elim

theorem config_localModel (includeSm : Bool) :
    (DPGraph.Predicates.interpretation (Fin 4)).IsModel
      (localFormulas realCore.family).diagram
      ((config includeSm).interpret realCore.toEffectiveCore) :=
  Realization.local_model realCore (config includeSm) realCore_selected
    (config_typed includeSm) (config_localConditions includeSm)

private theorem sz_ancestor_eq (a : Fin 5)
    (path : Compile.Groups.Ancestor explicitFamily dSz a) : a = dSz := by
  induction path with
  | refl => rfl
  | @tail b c _ edge ih =>
    subst ih
    simp [explicitFamily] at edge

private theorem sz_childObjects_iff (includeSm : Bool) (y : Fin 4) :
    Compile.Groups.ChildObjects explicitFamily (config includeSm) dSz o2 y ↔
      includeSm = true ∧ y = o3 := by
  constructor
  · rintro ⟨a, path, c, hc, hcont⟩
    have ha := sz_ancestor_eq a path
    subst ha
    fin_cases c <;> simp [explicitFamily, dSing, dOpt, dSz] at hc
    simpa [config] using hcont
  · rintro ⟨hs, rfl⟩
    exact ⟨dSz, .refl, dSm, rfl, ⟨hs, rfl, rfl⟩⟩

theorem config_true_groups : Realization.Groups realCore (config true) := by
  intro d hd x
  rw [explicitAbstract_eq] at hd
  rw [family_eq]
  fin_cases d
  · exact inRange_unrestricted
  · exact inRange_unrestricted
  · simp [dOpt] at hd
  · have hx : x.val = o2 := by simpa [config] using x.property
    change InRange Clafer.one {y : Fin 4 // Compile.Groups.ChildObjects explicitFamily (config true) dSz x.val y}
    have e : {y : Fin 4 // Compile.Groups.ChildObjects explicitFamily (config true) dSz x.val y} ≃ Fin 1 :=
      { toFun := fun _ => ⟨0, by decide⟩
        invFun := fun _ => ⟨o3, hx.symm ▸ (sz_childObjects_iff true o3).mpr ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨y, hy⟩ => Subtype.ext (((sz_childObjects_iff true y).mp (hx ▸ hy)).2.symm)
        right_inv := fun i => Fin.ext (by omega) }
    rw [inRange_iff _ e, inRange_card]
    decide
  · exact inRange_unrestricted

theorem config_false_groups_sz_rejected :
    ¬ Compile.Groups.Holds realCore.family (config false) dSz := by
  intro h
  have hsz := h ⟨o2, by simp [config]⟩
  change InRange ((realCore.family.group dSz).effective.range) _ at hsz
  rw [family_eq] at hsz
  change InRange Clafer.one {y : Fin 4 // Compile.Groups.ChildObjects explicitFamily (config false) dSz o2 y} at hsz
  have e : {y : Fin 4 // Compile.Groups.ChildObjects explicitFamily (config false) dSz o2 y} ≃ Fin 0 :=
    { toFun := fun ⟨y, hy⟩ => False.elim (by
        have hfalse := ((sz_childObjects_iff false y).mp hy).1
        exact Bool.noConfusion hfalse)
      invFun := fun i => Fin.elim0 i
      left_inv := fun ⟨y, hy⟩ => False.elim (by
        have hfalse := ((sz_childObjects_iff false y).mp hy).1
        exact Bool.noConfusion hfalse)
      right_inv := fun i => Fin.elim0 i }
  rw [inRange_iff _ e, inRange_card] at hsz
  simp [CountInRange, Clafer.one] at hsz

theorem config_false_groups_rejected :
    ¬ Realization.Groups realCore (config false) := by
  intro hg
  exact config_false_groups_sz_rejected (hg dSz (by rw [explicitAbstract_eq]; rfl))

theorem config_true_disjoint :
    (config true).DeclarationDisjoint realCore.toEffectiveCore := by
  intro d e x hxd hxe
  have hdisp_opt : realCore.toEffectiveCore.Ancestor dDisp dOpt :=
    Relation.ReflTransGen.single (show realCore.family.super dDisp = some dOpt by rw [family_eq]; rfl)
  fin_cases d <;> fin_cases e <;> simp [config] at hxd hxe
  all_goals try { exact Or.inl Relation.ReflTransGen.refl }
  all_goals try { exact Or.inl hdisp_opt }
  all_goals try { exact Or.inr hdisp_opt }
  all_goals (subst hxd; exact absurd hxe (by decide))

-- [proof->req~clafer-inherited-realization~1]
theorem config_true_satisfies : Realization.Satisfies realCore (config true) :=
  ⟨config_typed true, config_true_rooted, config_localConditions true,
   config_abstracts true, config_true_groups, config_true_disjoint⟩

theorem config_false_satisfies_rejected :
    ¬ Realization.Satisfies realCore (config false) :=
  fun h => config_false_groups_rejected h.2.2.2.2.1

theorem config_true_reaches_o3 : (config true).Reaches o3 :=
  Realization.reaches realCore (config true) realCore_wf realCore_selected config_true_satisfies o3

-- [proof->req~clafer-inherited-realization~1]
theorem config_true_o2_in_view_sz_disp :
    o2 ∈ Realization.View (config true) dSz dDisp := by
  have hparent : realCore.family.parent dSz = some dOpt := by rw [family_eq]; rfl
  have hexpl : realCore.explicitAbstract dOpt = true := by rw [explicitAbstract_eq]; rfl
  obtain ⟨c, hsuper, hview⟩ :=
    Realization.abstract_parent_cover realCore (config true)
      (config_typed true) (config_localConditions true).2.1 (config_abstracts true)
      hparent hexpl o2 (by simp [config])
  rw [family_eq] at hsuper
  fin_cases c <;> simp [explicitFamily] at hsuper
  exact hview

theorem selectedConfig_local_and_abstracts :
    selectedConfig.LocalConditions realCore.toEffectiveCore ∧
    Realization.Abstracts realCore selectedConfig :=
  ⟨config_localConditions includeChild, config_abstracts includeChild⟩

theorem selectedConfig_satisfies : Realization.Satisfies realCore selectedConfig :=
  config_true_satisfies

/-! ## 3. Guarded 3-declaration Compatibility AST (`Source.bend`, `Candidate.bend`) -/

def gSingDecl : Declaration :=
  { id := ⟨0⟩, name := "Sing", origin := .syntheticRoot,
    multiplicity := ⟨none, Clafer.one⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def gAbsDecl : Declaration :=
  { id := ⟨1⟩, name := "Abs", authoredAbstract := true, isAbstract := true,
    multiplicity := ⟨some unrestricted, unrestricted⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def gSubDecl : Declaration :=
  { id := ⟨2⟩, name := "Sub", super := some ⟨1⟩,
    authoredAbstract := false, isAbstract := false,
    multiplicity := ⟨none, Clafer.one⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def guardedAst : Clafer.AST :=
  ⟨⟨0⟩,
    [.branch gSingDecl [.branch gSubDecl []],
     .branch gAbsDecl []]⟩

theorem guarded_entries_eq : guardedAst.entries =
    [⟨gSingDecl, none, 0⟩, ⟨gSubDecl, some ⟨0⟩, 1⟩, ⟨gAbsDecl, none, 0⟩] := rfl

@[simp] theorem guardedAst_root : guardedAst.root = ⟨0⟩ := rfl
@[simp] theorem guarded_entries_length : guardedAst.entries.length = 3 := rfl

abbrev gSing : Fin 3 := 0
abbrev gSub  : Fin 3 := 1
abbrev gAbs  : Fin 3 := 2

theorem guardedAst_wellFormed : guardedAst.WellFormed := by
  constructor
  all_goals try { simp [AST.Known, guarded_entries_eq, gSingDecl, gAbsDecl, gSubDecl,
    Reference.kind, Reference.target, Kind.CanExtend, ValidRange,
    GroupCard.range, Clafer.one, unrestricted] }
  · refine ⟨fun i : DeclId => if i = ⟨2⟩ then 1 else 0, ?_⟩
    simp [guarded_entries_eq, gSingDecl, gAbsDecl, gSubDecl]
  · intro d hd hu p s hp hpm hs hsm
    simp only [guarded_entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    all_goals cases p <;> cases s <;>
      simp_all [guarded_entries_eq, gSingDecl, gAbsDecl, gSubDecl,
        Defaults, GroupCard.childDefault, Clafer.one, unrestricted]
    aesop

theorem constraintId_empty_guarded (q : ConstraintId guardedAst) : False := by
  rcases q with ⟨c, j⟩
  have hlen : (guardedAst.at c).declaration.constraints.length = 0 := by fin_cases c <;> rfl
  exact absurd j.isLt (by omega)

noncomputable def guardedInput : Clafer.Compile.Input guardedAst where
  ast := guardedAst_wellFormed
  root_name := by
    intro d hd
    simp only [guarded_entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide
  user_names := by
    intro d hd
    simp only [guarded_entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    all_goals simp [gSingDecl, gAbsDecl, gSubDecl, MCS.predefinedStrings]
    all_goals intro dom; cases dom <;> decide
  constraint q := (constraintId_empty_guarded q).elim
  typed q := (constraintId_empty_guarded q).elim
  positive_support q := (constraintId_empty_guarded q).elim

noncomputable abbrev guardedCore : Realization.Core 3 := Realization.Core.ofInput guardedInput

private theorem resolve_guarded_eq (id : DeclId) (k : Fin 3)
    (hk : (guardedAst.entries.get k).declaration.id = id) {h : guardedAst.Known id} :
    Clafer.Compile.resolve guardedAst id h = k := by
  have hspec : (guardedAst.entries.get (Clafer.Compile.resolve guardedAst id h)).declaration.id = id :=
    Clafer.Compile.find_spec guardedAst.entries id h
  generalize hidx : Clafer.Compile.resolve guardedAst id h = idx
  rw [hidx] at hspec
  fin_cases idx <;> fin_cases k <;>
    simp [guarded_entries_eq, gSingDecl, gAbsDecl, gSubDecl] at hk hspec <;>
    subst hk <;> cases hspec <;> rfl

def guardedFamily : MCS.Family (Fin 3) where
  root := gSing
  parent c :=
    match c.val with
    | 1 => some gSing
    | _ => none
  reference _ := .basic
  super c :=
    match c.val with
    | 1 => some gAbs
    | _ => none
  origin c :=
    match c.val with
    | 0 => .syntheticRoot
    | _ => .user
  isAbstract c :=
    match c.val with
    | 2 => true
    | _ => false
  name c :=
    match c.val with
    | 0 => "Sing"
    | 1 => "Sub"
    | _ => "Abs"
  multiplicity c :=
    match c.val with
    | 2 => unrestricted
    | _ => Clafer.one
  group _ := ⟨none, .bounds unrestricted⟩

theorem guarded_family_eq : guardedCore.family = guardedFamily := by
  have hroot : guardedCore.family.root = gSing :=
    @resolve_guarded_eq ⟨0⟩ gSing rfl guardedAst_wellFormed.root_exists
  have hparent : guardedCore.family.parent = guardedFamily.parent := by
    funext c; fin_cases c
    · rfl
    · exact congrArg some (resolve_guarded_eq ⟨0⟩ gSing rfl)
    · rfl
  have href : guardedCore.family.reference = guardedFamily.reference := by
    funext c; fin_cases c <;> rfl
  have hsuper : guardedCore.family.super = guardedFamily.super := by
    funext c; fin_cases c
    · rfl
    · exact congrArg some (resolve_guarded_eq ⟨1⟩ gAbs rfl)
    · rfl
  have horigin : guardedCore.family.origin = guardedFamily.origin := by
    funext c; fin_cases c <;> rfl
  have habs : guardedCore.family.isAbstract = guardedFamily.isAbstract := by
    funext c; fin_cases c <;> rfl
  have hname : guardedCore.family.name = guardedFamily.name := by
    funext c; fin_cases c <;> rfl
  have hmult : guardedCore.family.multiplicity = guardedFamily.multiplicity := by
    funext c; fin_cases c <;> rfl
  have hgrp : guardedCore.family.group = guardedFamily.group := by
    funext c; fin_cases c <;> rfl
  exact family_ext hparent href hsuper horigin habs hname hmult hroot hgrp

theorem guarded_explicitAbstract_eq (d : Fin 3) :
    guardedCore.explicitAbstract d = (d == gAbs) := by
  fin_cases d <;> rfl

theorem guardedCore_selected : guardedCore.Selected := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [guarded_explicitAbstract_eq] at hd
    rw [guarded_family_eq]
    fin_cases d <;> simp [guardedFamily, gAbs] at hd ⊢
  · intro d hp ha
    rw [guarded_family_eq] at hp ha
    rw [guarded_explicitAbstract_eq]
    fin_cases d <;> simp [guardedFamily, gAbs] at hp ha ⊢
  · intro d c hs
    rw [guarded_family_eq] at hs ⊢
    rw [guarded_explicitAbstract_eq]
    fin_cases d <;> simp [guardedFamily] at hs
    subst hs
    simp [guardedFamily]
  · intro d t ht
    rw [guarded_family_eq] at ht
    simp [guardedFamily, ReferenceTo.target] at ht
  · refine ⟨fun d => d.val, ?_, ?_⟩
    · intro d c hd hs
      rw [guarded_explicitAbstract_eq] at hd
      rw [guarded_family_eq] at hs
      fin_cases d <;> fin_cases c <;> simp [guardedFamily, gAbs] at hd hs ⊢
    · intro d p hd hp
      rw [guarded_explicitAbstract_eq] at hd
      rw [guarded_family_eq] at hp
      fin_cases d <;> fin_cases p <;> simp [guardedFamily, gSing, gAbs] at hd hp ⊢

theorem guardedCore_supported : (EffectiveCore.erase guardedInput).Supported := by
  have hf : (EffectiveCore.erase guardedInput).family = guardedFamily := guarded_family_eq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d; rw [hf]; fin_cases d <;> simp [guardedFamily]
  · intro d ha
    rw [hf] at ha
    fin_cases d <;> simp [guardedFamily] at ha
    refine ⟨by rw [hf]; rfl, by rw [hf]; rfl, ?_, ?_, Or.inl (by rw [hf]; rfl)⟩
    · intro c hc; rw [hf] at hc; fin_cases c <;> simp [guardedFamily, gSing] at hc
    · change ((EffectiveCore.erase guardedInput).family.group gAbs).effective.range = unrestricted
      rw [hf]; rfl
  · intro d s hs
    rw [hf] at hs ⊢
    fin_cases d <;> simp [guardedFamily] at hs
    have hs' : gAbs = s := Option.some.inj hs
    subst hs'
    simp [guardedFamily]
  · intro d t ht
    rw [hf] at ht
    simp [guardedFamily, ReferenceTo.target] at ht
  · intro d hlo
    change 0 < (((EffectiveCore.erase guardedInput).family.group d).effective.range).lower at hlo
    rw [hf] at hlo
    simp [guardedFamily, GroupCard.range, unrestricted] at hlo

theorem guardedCore_flags : guardedCore.explicitAbstract = guardedCore.family.isAbstract :=
  Realization.guarded_flags guardedCore guardedCore_selected guardedCore_supported

abbrev g0 : Fin 2 := 0
abbrev g1 : Fin 2 := 1

def guardedConfig : Configuration (Fin 3) (Fin 2) where
  root := g0
  head c :=
    match c.val with
    | 0 => {g0}
    | _ => {g1}
  contains c p x :=
    match c.val with
    | 1 => p = g0 ∧ x = g1
    | _ => False
  deref _ _ _ := False

theorem guardedConfig_satisfies : Realization.Satisfies guardedCore guardedConfig := by
  have hroot : guardedCore.toEffectiveCore.family.root = gSing := by
    rw [guarded_family_eq]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro d p x h
      fin_cases d <;> simp [guardedConfig] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by simp [guardedConfig], gSing, ?_, by simp [guardedConfig]⟩
      change guardedCore.family.parent gSub = some gSing
      rw [guarded_family_eq]; rfl
    · intro d x t h; simp [guardedConfig] at h
  · refine ⟨?_, ?_, ?_⟩
    · intro x; rw [hroot]; simp [guardedConfig]
    · intro d hne hmem
      rw [hroot] at hne
      fin_cases d
      · exact hne rfl
      all_goals simp [guardedConfig, g0, g1] at hmem
    · intro x; rw [hroot]
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr ⟨gSub, by decide, by simp [guardedConfig]⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro d c hs x hx
      change guardedCore.family.super d = some c at hs
      rw [guarded_family_eq] at hs
      fin_cases d <;> simp [guardedFamily] at hs
      subst hs; simpa [guardedConfig] using hx
    · intro d c hp x hx
      change guardedCore.family.parent d = some c at hp
      rw [guarded_family_eq] at hp
      fin_cases d <;> simp [guardedFamily] at hp
      subst hp
      have hx' : x = g1 := by simpa [guardedConfig] using hx
      subst hx'
      exact ⟨g0, ⟨rfl, rfl⟩, fun p hp' => hp'.1⟩
    · intro d c ht
      change (guardedCore.family.reference d).target = some c at ht
      rw [guarded_family_eq] at ht
      simp [guardedFamily, ReferenceTo.target] at ht
    · intro d hk
      change (guardedCore.family.reference d).kind = .referenceSet at hk
      rw [guarded_family_eq] at hk
      simp [guardedFamily, ReferenceTo.kind] at hk
    · intro d c hp p hpm
      change guardedCore.family.parent d = some c at hp
      rw [guarded_family_eq] at hp ⊢
      fin_cases d <;> simp [guardedFamily] at hp
      subst hp
      have hp' : p = g0 := by simpa [guardedConfig] using hpm
      subst hp'
      have e : {x : Fin 2 // guardedConfig.contains gSub g0 x} ≃ Fin 1 :=
        { toFun := fun _ => ⟨0, by decide⟩
          invFun := fun _ => ⟨g1, ⟨rfl, rfl⟩⟩
          left_inv := fun ⟨x, hx⟩ => Subtype.ext hx.2.symm
          right_inv := fun i => Fin.ext (by omega) }
      change InRange Clafer.one {x : Fin 2 // guardedConfig.contains gSub g0 x}
      rw [inRange_iff _ e, inRange_card]
      decide
  · intro d hd
    rw [guarded_explicitAbstract_eq] at hd
    fin_cases d <;> simp [gAbs] at hd
    refine ⟨?_, ?_⟩
    · intro x hx
      have hx' : x = g1 := by simpa [guardedConfig] using hx
      subst hx'
      exact ⟨gSub, by rw [guarded_family_eq]; rfl, by simp [guardedConfig]⟩
    · intro c e hc he hne
      rw [guarded_family_eq] at hc he
      fin_cases c <;> fin_cases e <;> simp [guardedFamily] at hc he
      exact (hne rfl).elim
  · intro d _ _
    rw [guarded_family_eq]
    exact inRange_unrestricted
  · intro d e x hxd hxe
    have hsub_abs : guardedCore.toEffectiveCore.Ancestor gSub gAbs :=
      Relation.ReflTransGen.single
        (show guardedCore.family.super gSub = some gAbs by rw [guarded_family_eq]; rfl)
    fin_cases d <;> fin_cases e <;> simp [guardedConfig] at hxd hxe
    all_goals try { exact Or.inl Relation.ReflTransGen.refl }
    all_goals try { exact Or.inl hsub_abs }
    all_goals try { exact Or.inr hsub_abs }
    all_goals (subst hxd; exact absurd hxe (by decide))

theorem guardedConfig_structuralSatisfies :
    StructuralSatisfies (EffectiveCore.erase guardedInput) guardedConfig :=
  (Realization.guarded_compatibility guardedCore guardedConfig
      guardedCore_supported guardedCore_flags (fun _ => rfl)).mp
    guardedConfig_satisfies

-- [proof->req~clafer-inherited-realization~1]
theorem guarded_compat_witness :
    guardedCore.explicitAbstract = guardedCore.family.isAbstract ∧
    Realization.Satisfies guardedCore guardedConfig ∧
    StructuralSatisfies (EffectiveCore.erase guardedInput) guardedConfig :=
  ⟨guardedCore_flags, guardedConfig_satisfies, guardedConfig_structuralSatisfies⟩

/-! ## 4. Explicit Abstract Leaf AST (`Source.bend`, `Candidate.bend`) -/

def lSingDecl : Declaration :=
  { id := ⟨0⟩, name := "Sing", origin := .syntheticRoot,
    multiplicity := ⟨none, Clafer.one⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def lLeafDecl : Declaration :=
  { id := ⟨1⟩, name := "Leaf", authoredAbstract := true, isAbstract := true,
    multiplicity := ⟨some unrestricted, unrestricted⟩,
    group := ⟨none, .bounds unrestricted⟩ }

def leafAst : Clafer.AST :=
  ⟨⟨0⟩, [.branch lSingDecl [], .branch lLeafDecl []]⟩

theorem leaf_entries_eq : leafAst.entries =
    [⟨lSingDecl, none, 0⟩, ⟨lLeafDecl, none, 0⟩] := rfl

@[simp] theorem leafAst_root : leafAst.root = ⟨0⟩ := rfl
@[simp] theorem leaf_entries_length : leafAst.entries.length = 2 := rfl

abbrev lSing : Fin 2 := 0
abbrev lLeaf : Fin 2 := 1

theorem leafAst_wellFormed : leafAst.WellFormed := by
  constructor
  all_goals try { simp [AST.Known, leaf_entries_eq, lSingDecl, lLeafDecl,
    Reference.kind, Reference.target, Kind.CanExtend, ValidRange,
    GroupCard.range, Clafer.one, unrestricted] }
  intro d hd hu p s hp hpm hs hsm
  simp only [leaf_entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · cases hu
  · cases p <;> cases s <;>
      simp_all [lLeafDecl, Defaults, unrestricted]

theorem constraintId_empty_leaf (q : ConstraintId leafAst) : False := by
  rcases q with ⟨c, j⟩
  have hlen : (leafAst.at c).declaration.constraints.length = 0 := by fin_cases c <;> rfl
  exact absurd j.isLt (by omega)

noncomputable def leafInput : Clafer.Compile.Input leafAst where
  ast := leafAst_wellFormed
  root_name := by
    intro d hd
    simp only [leaf_entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> decide
  user_names := by
    intro d hd
    simp only [leaf_entries_eq, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · simp [lSingDecl]
    · simp [lLeafDecl, MCS.predefinedStrings]
      intro dom; cases dom <;> decide
  constraint q := (constraintId_empty_leaf q).elim
  typed q := (constraintId_empty_leaf q).elim
  positive_support q := (constraintId_empty_leaf q).elim

noncomputable abbrev leafCore : Realization.Core 2 := Realization.Core.ofInput leafInput

def leafNonemptyConfig : Configuration (Fin 2) (Fin 2) where
  root := g0
  head c :=
    match c.val with
    | 0 => {g0}
    | _ => {g1}
  contains _ _ _ := False
  deref _ _ _ := False

-- [proof->req~clafer-inherited-realization~1]
theorem leaf_nonempty_abstracts_rejected :
    ¬ Realization.Abstracts leafCore leafNonemptyConfig := by
  intro habs
  have hleaf : ∀ c : Fin 2, leafCore.family.super c ≠ some lLeaf := by
    intro c hsup
    have hids := congrArg (Option.map (Compile.sourceId leafAst)) hsup
    change Option.map (Compile.sourceId leafAst)
      (Compile.resolveOption leafAst (leafAst.at c).declaration.super _) = _ at hids
    rw [Compile.resolveOption_ids] at hids
    fin_cases c <;> cases hids
  have hempty : leafNonemptyConfig.head lLeaf = ∅ :=
    Realization.explicit_leaf_empty leafCore leafNonemptyConfig habs lLeaf rfl hleaf
  have hmem : g1 ∈ leafNonemptyConfig.head lLeaf := by simp [leafNonemptyConfig]
  rw [hempty] at hmem
  exact hmem

/-! ## 5. Executable 12-Element Observation Vector (`Comparison.bend`) -/

def accept {P : Prop} (_ : P) : Nat := 1
def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [itest->req~clafer-effective-core~1]
def observations : List Nat :=
  [accept (And.intro realCore_selected realCore_forget),
   accept config_true_satisfies,
   accept (config_localModel true),
   accept config_true_reaches_o3,
   accept config_true_o2_in_view_sz_disp,
   accept (And.intro (config_localConditions false)
     (And.intro (config_abstracts false) (config_localModel false))),
   reject config_false_groups_sz_rejected,
   reject config_false_satisfies_rejected,
   accept guarded_compat_witness,
   reject leaf_nonempty_abstracts_rejected,
   accept selectedConfig_local_and_abstracts,
   accept selectedConfig_satisfies]

theorem observations_exact :
    observations = [1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1] := rfl

end Clafer.BendInheritedRealizationExamples
