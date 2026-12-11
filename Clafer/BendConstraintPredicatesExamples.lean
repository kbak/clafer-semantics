module

public import Clafer.BendConstraintPredicates
public import Clafer.Constraints.DenotationExamples

/-!
# Constraint invariance, renaming, repeated denotation and predicate meaning witnesses for Bend

Independent Lean oracle mirroring `bend/Clafer/constraint_predicates/` for `#387`:
reuses `Clafer.Constraints.{IntegerExamples, DenotationExamples, RepeatedDenotation,
DenotationInvariance, DenotationRenaming, DenotationSupport, Predicate}` and
`Clafer.BendConstraintPredicates` to prove all 14 pinned observations:
1. repeated support occurrences are distinct with equal resolved map identity (`1`),
2. repeated map occurrences share equivalent links, equal denotation, and idempotent union (`1`),
3. lexical display-name renaming preserves nested shadowing satisfaction (`1`),
4. support-footprint congruence ignores unobserved extent and map changes on `displayVersion` (`1`),
5. distinct inheritance widening paths yield identical denotation (`1`),
6. derived predicate interpretation holds on `model 2 3` (`1`),
7. derived predicate interpretation holds on `model 2 2` (`1`),
8. derived predicate interpretation rejects `model 3 2` (`0`),
9. externally bound false body with empty domain `comp \ comp` holds vacuously (`1`),
10. externally bound false body with live domain `comp` is rejected (`0`),
11. derived predicate satisfaction respects `Graph.Same` / diagram extensionality (`1`),
12. coherent `model 2 3` satisfies predicate interpretation iff source constraint holds (`1`),
13. both external-domain mutation candidates (`true` empty, `false` live) are well-typed `Domains` (`1`),
14. external-domain mutation separates `candidateDomains true` (holds) from `candidateDomains false` (rejected) (`1`).
-/

@[expose] public section

namespace Clafer.BendConstraintPredicatesExamples

open CategoryTheory DPGraph DPGraph.Predicates
open DPGraph.BendMorphism DPGraph.BendAmbientGraph
open FormalCD.BendName
open Clafer.Constraints Clafer.Constraints.VersionNavigation
open Clafer.Constraints.IntegerExamples Clafer.Constraints.DenotationExamples
open Clafer.Constraints.RepeatedDenotation
open Clafer.BendConstraintSupport Clafer.BendConstraintTyping
open Clafer.BendConstraintInteger Clafer.BendConstraintDenotation
open Clafer.BendConstraintPredicates

/-! ## Shared Fixtures on `IntegerExamples.model` -/

abbrev m23 : Clafer.Constraints.IntegerBinding VersionNavigation.support IntegerExamples.U :=
  (IntegerExamples.model 2 3).toIntegerBinding

abbrev envDisplay : Clafer.Constraints.Environment VersionNavigation.support IntegerExamples.U [] :=
  .closed IntegerExamples.display.val

theorem version_model_coherent (e d : Int) :
    (IntegerExamples.model e d).toIntegerBinding.Coherent := by
  intro i j ho hk
  have hij : i = j := by
    fin_cases i <;> fin_cases j <;> simp_all [VersionNavigation.support]
  subst hij
  exact ⟨⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩⟩

abbrev versionFamily : Unit → Clafer.Constraints.Constraint :=
  fun _ => VersionNavigation.constraint

abbrev versionDomains : ∀ q : Unit,
    Clafer.Constraints.Domains (versionFamily q).support (versionFamily q).locals :=
  fun _ => .nil

noncomputable abbrev bendVersionFamily : Unit → BendConstraintTyping.Constraint :=
  fun _ => Fragment.constraint

noncomputable abbrev bendVersionDomains : ∀ q : Unit,
    BendConstraintTyping.Domains (bendVersionFamily q).support (bendVersionFamily q).locals :=
  fun _ => .nil

theorem version_constraint_holds_iff (e d : Int) :
    VersionNavigation.constraint.Holds .nil (IntegerExamples.model e d).toIntegerBinding ↔
      e ≤ d := by
  change (∀ x, Set.Mem (IntegerExamples.objects 0) x →
      VersionNavigation.comparison.Holds (IntegerExamples.model e d).toIntegerBinding (.closed x)) ↔
    e ≤ d
  constructor
  · intro h
    have hd := h IntegerExamples.display.val rfl
    have hag := Clafer.Constraints.VersionNavigation.comparison_agrees
      (IntegerExamples.model e d) IntegerExamples.display d e
      (IntegerExamples.display_objects e d) (IntegerExamples.server_version_objects e d)
    unfold Clafer.Constraints.Expr.Holds at hd
    rw [hag] at hd
    have hprop : (e ≤ d) = True := congrArg ULift.down (Option.some.inj hd)
    exact hprop.mpr trivial
  · intro hle x hx
    have hxd : x = IntegerExamples.display.val := Set.mem_singleton_iff.mp hx
    subst hxd
    have hag := Clafer.Constraints.VersionNavigation.comparison_agrees
      (IntegerExamples.model e d) IntegerExamples.display d e
      (IntegerExamples.display_objects e d) (IntegerExamples.server_version_objects e d)
    unfold Clafer.Constraints.Expr.Holds
    rw [hag]
    exact congrArg Option.some (congrArg ULift.up (propext ⟨fun _ => trivial, fun _ => hle⟩))

/-! ## 1. Repeated Support Occurrences (Witnesses 1–2) -/

-- [proof->req~clafer-constraint-environments~1]
theorem repeated_distinct_and_same_id :
    ((0 : RepeatedDenotation.duplicatedSupport.Edge) ≠ 1 ∧
      RepeatedDenotation.duplicatedSupport.mapRef 0 =
        RepeatedDenotation.duplicatedSupport.mapRef 1) ∧
    (BendRepeatedDenotation.e0 ≠ BendRepeatedDenotation.e1 ∧
      BendRepeatedDenotation.duplicated_support.mapRef BendRepeatedDenotation.e0 =
        BendRepeatedDenotation.duplicated_support.mapRef BendRepeatedDenotation.e1) :=
  ⟨⟨RepeatedDenotation.distinct_occurrences, RepeatedDenotation.same_resolved_identity⟩,
   ⟨BendRepeatedDenotation.distinct_occurrences.1,
    BendRepeatedDenotation.same_resolved_identity.1⟩⟩

-- [proof->req~clafer-appendix-f-expressions~1]
-- [proof->req~clafer-constraint-semantic-laws~1]
theorem repeated_same_links_and_meaning :
    Nonempty (Clafer.Constraints.LinkEquivalence
      (RepeatedDenotation.model.model.map (RepeatedDenotation.duplicatedSupport.arrow 0))
      (RepeatedDenotation.model.model.map (RepeatedDenotation.duplicatedSupport.arrow 1))) ∧
    ((Clafer.Constraints.Expr.map 0 :
        Clafer.Constraints.Expr RepeatedDenotation.duplicatedSupport [] _).denote
        RepeatedDenotation.model (.closed IntegerExamples.display.val) =
      (Clafer.Constraints.Expr.map 1 :
        Clafer.Constraints.Expr RepeatedDenotation.duplicatedSupport [] _).denote
        RepeatedDenotation.model (.closed IntegerExamples.display.val)) ∧
    ((Clafer.Constraints.Expr.setOp .union
        (Clafer.Constraints.Expr.map 0 :
          Clafer.Constraints.Expr RepeatedDenotation.duplicatedSupport []
            (.collection (.relation 0 4)))
        (Clafer.Constraints.Expr.map 1 :
          Clafer.Constraints.Expr RepeatedDenotation.duplicatedSupport []
            (.collection (.relation 0 4)))).denote
        RepeatedDenotation.model (.closed IntegerExamples.display.val) =
      (Clafer.Constraints.Expr.map 0 :
        Clafer.Constraints.Expr RepeatedDenotation.duplicatedSupport [] _).denote
        RepeatedDenotation.model (.closed IntegerExamples.display.val)) :=
  ⟨RepeatedDenotation.same_links,
   RepeatedDenotation.repeated_meaning,
   RepeatedDenotation.repeated_union⟩

/-! ## 2. Lexical Alpha-Renaming on Nested Shadowing (Witness 3) -/

def shadowingRenamer : String → String := fun _ => "renamed_x"

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem renaming_preserves_nested_shadowing :
    (DenotationExamples.shadow.rename shadowingRenamer).Holds
      m23 (envDisplay.rename shadowingRenamer) ∧
    (DenotationExamples.shadow.rename shadowingRenamer).denote
      m23 (envDisplay.rename shadowingRenamer) =
      DenotationExamples.shadow.denote m23 envDisplay := by
  have hren := Clafer.Constraints.Expr.denote_rename shadowingRenamer
    DenotationExamples.shadow m23 envDisplay
  refine ⟨?_, hren⟩
  unfold Clafer.Constraints.Expr.Holds
  rw [hren]
  exact DenotationExamples.nested_shadowing

noncomputable def bOuter : BendConstraintTyping.Local Fragment.support :=
  ⟨⟨1⟩, FormalCD.BendName.encode "x", Fragment.vComp⟩

noncomputable def bInner : BendConstraintTyping.Local Fragment.support :=
  ⟨⟨2⟩, FormalCD.BendName.encode "x", Fragment.vComp⟩

noncomputable def bShadow : BendConstraintTyping.Expr Fragment.support [] .boolean :=
  .all bOuter rfl (BendConstraintTyping.Expr.extent (s := Fragment.support) Fragment.vComp)
    (.all bInner rfl (.var .here) (.equal (.var .here) (.var (.there .here))))

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem bend_renaming_preserves_nested_shadowing :
    let f : BendRenaming.Renamer := BendRenaming.Renamer.encode shadowingRenamer
    let bModel := (BendVersionModel.ofOrdinary (IntegerExamples.model 2 3)).toBendIntegerBinding
    BendHolds bModel (BendRenaming.renameEnv f (.closed IntegerExamples.display.val))
      (BendRenaming.renameExpr f bShadow) ↔
    BendHolds bModel (.closed IntegerExamples.display.val) bShadow := by
  intro f bModel
  exact BendRenaming.holds_rename_exact f bShadow bModel (.closed IntegerExamples.display.val)

/-! ## 3. Support-Footprint Congruence on `displayVersion` (Witness 4) -/

def altObjects : Fin 6 → Set IntegerExamples.U
  | 4 => ∅
  | v => IntegerExamples.objects v

def emptySpan {A B : Set IntegerExamples.U} : DPGraph.Span.{0,0,0} A B where
  Link := PEmpty
  source := PEmpty.elim
  target := PEmpty.elim

def altMaps (i : VersionNavigation.support.Edge) :
    DPGraph.Span.{0,0,0}
      (altObjects (VersionNavigation.support.mapRef i).source)
      (altObjects (VersionNavigation.support.mapRef i).target) :=
  match i with
  | 0 => IntegerExamples.maps 2 3 0
  | 1 => IntegerExamples.maps 2 3 1
  | 2 => IntegerExamples.maps 2 3 2
  | 3 => IntegerExamples.maps 2 3 3
  | 4 => emptySpan
  | 5 => emptySpan

def altModelMap : VersionNavigation.support.graph ⥤q semanticGraph.{0,0} IntegerExamples.U where
  obj := altObjects
  map {x y} a := by
    obtain ⟨i, hs, ht⟩ := a
    subst x; subst y
    exact altMaps i

def altModel : Clafer.Constraints.IntegerBinding.{0,0} VersionNavigation.support IntegerExamples.U where
  realization := IntegerExamples.integers
  model := altModelMap
  same_id := by
    intro x y h
    have he : x = y := by fin_cases x <;> fin_cases y <;> simp_all [VersionNavigation.support]
    subst y; rfl
  inclusion := by
    intro i hi
    fin_cases i
    · exact ⟨Function.bijective_id, fun _ => rfl⟩
    · exact ⟨Function.bijective_id, fun _ => rfl⟩
    all_goals cases hi
  integer_domain := by
    intro x hx
    fin_cases x <;> simp_all [VersionNavigation.support]
    rfl

private theorem displayVersion_extents_empty :
    (VersionNavigation.displayVersion :
      Clafer.Constraints.Expr VersionNavigation.support [] .integer).extents = ∅ := by
  simp [VersionNavigation.displayVersion, VersionNavigation.version, Clafer.Constraints.Expr.extents]

private theorem displayVersion_maps_subset (f : VersionNavigation.support.Edge)
    (hf : f ∈ (VersionNavigation.displayVersion :
      Clafer.Constraints.Expr VersionNavigation.support [] .integer).maps) :
    f = 2 ∨ f = 3 := by
  simp [VersionNavigation.displayVersion, VersionNavigation.version, Clafer.Constraints.Expr.maps] at hf
  exact hf.symm

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem support_congr_ignores_unobserved_extent :
    m23.model.obj (4 : VersionNavigation.support.Vertex) ≠
      altModel.model.obj (4 : VersionNavigation.support.Vertex) ∧
    ambientRelation (m23.model.map (VersionNavigation.support.arrow 4)) ≠
      ambientRelation (altModel.model.map (VersionNavigation.support.arrow 4)) ∧
    VersionNavigation.displayVersion.denote m23 envDisplay =
      VersionNavigation.displayVersion.denote altModel envDisplay := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hmem : Set.Mem (altModel.model.obj (4 : VersionNavigation.support.Vertex))
        (IntegerExamples.atom 4) := heq ▸ rfl
    exact hmem
  · intro heq
    have hmem : (IntegerExamples.display.val, IntegerExamples.serverRef.val) ∈
        ambientRelation (m23.model.map (VersionNavigation.support.arrow 4)) :=
      ⟨IntegerExamples.display, rfl, rfl⟩
    rw [heq] at hmem
    obtain ⟨l, _, _⟩ := hmem
    exact PEmpty.elim l
  · apply Clafer.Constraints.Expr.denote_support_congr VersionNavigation.displayVersion
      m23 altModel rfl
    · intro x hx
      rw [displayVersion_extents_empty] at hx
      exact False.elim hx
    · intro f hf
      rcases displayVersion_maps_subset f hf with rfl | rfl <;> rfl

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem bend_support_congr_displayVersion :
    let bM := BendIntegerBinding.ofOrdinary
      (BendVersionModel.castIntegerBinding Fragment.support_decode.symm m23)
    let bAlt := BendIntegerBinding.ofOrdinary
      (BendVersionModel.castIntegerBinding Fragment.support_decode.symm altModel)
    BendSupportCongr.SupportAgree (Fragment.displayVersion (Γ := [])) bM bAlt ∧
    ∀ out, Nonempty (BendDenotes bM (.closed IntegerExamples.display.val)
        (Fragment.displayVersion (Γ := [])) out) ↔
      Nonempty (BendDenotes bAlt (.closed IntegerExamples.display.val)
        (Fragment.displayVersion (Γ := [])) out) := by
  intro bM bAlt
  have hobsV : ∀ v : Fragment.support.Vertex,
      BendFootprint.observesExtent v (Fragment.displayVersion (Γ := [])) = false := fun _ => rfl
  have hobsE : ∀ edge : Fragment.support.Edge,
      BendFootprint.observesMap edge (Fragment.displayVersion (Γ := [])) = true →
        edge = Fragment.eVersionHead ∨ edge = Fragment.eVersionDref := by
    intro edge hedge
    cases edge with
    | zero => cases hedge
    | next e1 =>
      cases e1 with
      | zero => cases hedge
      | next e2 =>
        cases e2 with
        | zero => exact Or.inl rfl
        | next e3 =>
          cases e3 with
          | zero => exact Or.inr rfl
          | next e4 =>
            cases e4 with
            | zero => cases hedge
            | next e5 =>
              cases e5 with
              | zero => cases hedge
              | next e6 => exact nomatch e6
  have hagree : BendSupportCongr.SupportAgree (Fragment.displayVersion (Γ := [])) bM bAlt := by
    refine ⟨?_, ?_, ?_⟩
    · exact congrArg FormalCD.BendInteger.Code.fromOrdinary
        ((BendVersionModel.castIntegerBinding_realization Fragment.support_decode.symm m23).trans
          (BendVersionModel.castIntegerBinding_realization Fragment.support_decode.symm altModel).symm)
    · intro v hv
      rw [hobsV v] at hv
      cases hv
    · intro edge hedge
      have hcastRel : ∀ (b₁ b₂ : Clafer.Constraints.IntegerBinding.{0,0} VersionNavigation.support IntegerExamples.U)
          (e : Fragment.support.Edge),
          ambientRelation (b₁.model.map (VersionNavigation.support.arrow (decodeEdge e))) =
            ambientRelation (b₂.model.map (VersionNavigation.support.arrow (decodeEdge e))) →
          BendCollection.edgeRelation
            (BendIntegerBinding.ofOrdinary (BendVersionModel.castIntegerBinding Fragment.support_decode.symm b₁)) e =
          BendCollection.edgeRelation
            (BendIntegerBinding.ofOrdinary (BendVersionModel.castIntegerBinding Fragment.support_decode.symm b₂)) e := by
        intro b₁ b₂ e hrel
        rw [BendCollection.edgeRelation_exact, BendCollection.edgeRelation_exact]
        have hiso₁ := BendIntegerBinding.ofOrdinary_toOrdinary_map_iso
          (BendVersionModel.castIntegerBinding Fragment.support_decode.symm b₁)
          (Fragment.support.decode.arrow (decodeEdge e))
        have hiso₂ := BendIntegerBinding.ofOrdinary_toOrdinary_map_iso
          (BendVersionModel.castIntegerBinding Fragment.support_decode.symm b₂)
          (Fragment.support.decode.arrow (decodeEdge e))
        have hr₁ : ambientRelation
            ((BendIntegerBinding.ofOrdinary (BendVersionModel.castIntegerBinding Fragment.support_decode.symm b₁)).toOrdinary.model.map
              (Fragment.support.decode.arrow (decodeEdge e))) =
            ambientRelation ((BendVersionModel.castIntegerBinding Fragment.support_decode.symm b₁).model.map
              (Fragment.support.decode.arrow (decodeEdge e))) := by
          ext p; constructor
          · rintro ⟨l, hs, ht⟩; exact ⟨hiso₁.equiv l, (hiso₁.source_eq l).trans hs, (hiso₁.target_eq l).trans ht⟩
          · rintro ⟨l, hs, ht⟩; exact ⟨hiso₁.equiv.symm l, (hiso₁.symm.source_eq l).trans hs, (hiso₁.symm.target_eq l).trans ht⟩
        have hr₂ : ambientRelation
            ((BendIntegerBinding.ofOrdinary (BendVersionModel.castIntegerBinding Fragment.support_decode.symm b₂)).toOrdinary.model.map
              (Fragment.support.decode.arrow (decodeEdge e))) =
            ambientRelation ((BendVersionModel.castIntegerBinding Fragment.support_decode.symm b₂).model.map
              (Fragment.support.decode.arrow (decodeEdge e))) := by
          ext p; constructor
          · rintro ⟨l, hs, ht⟩; exact ⟨hiso₂.equiv l, (hiso₂.source_eq l).trans hs, (hiso₂.target_eq l).trans ht⟩
          · rintro ⟨l, hs, ht⟩; exact ⟨hiso₂.equiv.symm l, (hiso₂.symm.source_eq l).trans hs, (hiso₂.symm.target_eq l).trans ht⟩
        rw [hr₁, hr₂]
        have hcastMap : ∀ {s₁ s₂ : Clafer.Constraints.Support} (hs : s₁ = s₂)
            (hm₁ : s₁.mapCount = 6) (hm₂ : s₂.mapCount = 6)
            (c₁ c₂ : Clafer.Constraints.IntegerBinding.{0,0} s₂ IntegerExamples.U) (i : Fin 6),
            ambientRelation (c₁.model.map (s₂.arrow (i.cast hm₂.symm))) =
              ambientRelation (c₂.model.map (s₂.arrow (i.cast hm₂.symm))) →
            ambientRelation ((BendVersionModel.castIntegerBinding hs.symm c₁).model.map
              (s₁.arrow (i.cast hm₁.symm))) =
            ambientRelation ((BendVersionModel.castIntegerBinding hs.symm c₂).model.map
              (s₁.arrow (i.cast hm₁.symm))) := by
          rintro _ _ rfl _ _ _ _ _ h; exact h
        exact hcastMap Fragment.support_decode rfl rfl b₁ b₂ (decodeEdge e) hrel
      rcases hobsE edge hedge with rfl | rfl
      · exact hcastRel m23 altModel Fragment.eVersionHead rfl
      · exact hcastRel m23 altModel Fragment.eVersionDref rfl
  exact ⟨hagree, fun out =>
    (BendSupportCongr.denote_support_congr_exact Fragment.displayVersion hagree
      (.closed IntegerExamples.display.val) out).1⟩

/-! ## 4. Widening-Path Irrelevance (Witness 5) -/

def widenDirect : Clafer.Constraints.Widen VersionNavigation.support 0 2 :=
  VersionNavigation.displayWiden

def widenViaRefl : Clafer.Constraints.Widen VersionNavigation.support 0 2 :=
  .trans (.refl 0) VersionNavigation.displayWiden

-- [proof->req~clafer-constraint-semantic-laws~1]
theorem widening_path_irrelevant_agrees :
    widenDirect ≠ widenViaRefl ∧
    (Clafer.Constraints.Expr.widenObjects widenDirect .this :
      Clafer.Constraints.Expr VersionNavigation.support [] (.collection (.objects 2))).denote
      m23 envDisplay =
    (Clafer.Constraints.Expr.widenObjects widenViaRefl .this :
      Clafer.Constraints.Expr VersionNavigation.support [] (.collection (.objects 2))).denote
      m23 envDisplay :=
  ⟨(fun h => nomatch h),
   Clafer.Constraints.widening_path_irrelevant m23 envDisplay widenDirect widenViaRefl .this⟩

/-! ## 5. Derived Closed-Version Predicate Meaning (Witnesses 6–8) -/

-- [proof->req~clafer-constraint-predicates~1]
theorem closed_version_predicate_greater_holds :
    (IntegerExamples.model 2 3).toIntegerBinding.model ∈
      (Clafer.Constraints.predicateInterpretation versionFamily versionDomains
        IntegerExamples.integers).meaning () :=
  (Clafer.Constraints.predicate_meaning_iff versionFamily versionDomains
    IntegerExamples.integers () (IntegerExamples.model 2 3).toIntegerBinding
    rfl (version_model_coherent 2 3)).mpr
    ((version_constraint_holds_iff 2 3).mpr (by decide))

-- [proof->req~clafer-constraint-predicates~1]
theorem closed_version_predicate_equal_holds :
    (IntegerExamples.model 2 2).toIntegerBinding.model ∈
      (Clafer.Constraints.predicateInterpretation versionFamily versionDomains
        IntegerExamples.integers).meaning () :=
  (Clafer.Constraints.predicate_meaning_iff versionFamily versionDomains
    IntegerExamples.integers () (IntegerExamples.model 2 2).toIntegerBinding
    rfl (version_model_coherent 2 2)).mpr
    ((version_constraint_holds_iff 2 2).mpr (by decide))

-- [proof->req~clafer-constraint-predicates~1]
theorem closed_version_predicate_lower_rejected :
    (IntegerExamples.model 3 2).toIntegerBinding.model ∉
      (Clafer.Constraints.predicateInterpretation versionFamily versionDomains
        IntegerExamples.integers).meaning () := by
  intro hmem
  have hholds := (Clafer.Constraints.predicate_meaning_iff versionFamily versionDomains
    IntegerExamples.integers () (IntegerExamples.model 3 2).toIntegerBinding
    rfl (version_model_coherent 3 2)).mp hmem
  have hle : (3 : Int) ≤ 2 := (version_constraint_holds_iff 3 2).mp hholds
  omega

/-! ## 6. External-Binder Closure: Empty vs. Live Domain (Witnesses 9–10) -/

def extLocal : Clafer.Constraints.Local VersionNavigation.support :=
  ⟨⟨10⟩, "ext", 2⟩

def extConstraint : Clafer.Constraints.Constraint :=
  ⟨VersionNavigation.support, [extLocal], .boolean false⟩

def emptyDomains : Clafer.Constraints.Domains VersionNavigation.support [extLocal] :=
  .cons extLocal .nil (by simp) DenotationExamples.empty

def liveDomains : Clafer.Constraints.Domains VersionNavigation.support [extLocal] :=
  .cons extLocal .nil (by simp) DenotationExamples.comp

-- [proof->req~clafer-constraint-predicates~1]
theorem external_empty_domain_predicate_holds :
    extConstraint.Holds emptyDomains m23 := by
  intro x hx
  have hxd : x = IntegerExamples.display.val := Set.mem_singleton_iff.mp hx
  subst hxd
  change (DenotationExamples.empty.denote m23 envDisplay).bind
    (fun S => universal S (fun _ => Option.some ⟨(false : Bool) = true⟩)) = Option.some ⟨True⟩
  rw [DenotationExamples.empty_denotes]
  exact universal_empty _

-- [proof->req~clafer-constraint-predicates~1]
theorem external_live_domain_predicate_rejected :
    ¬ extConstraint.Holds liveDomains m23 := by
  intro h
  have hdisp := h IntegerExamples.display.val rfl
  change universal (IntegerExamples.objects 2)
    (fun _ => Option.some ⟨(false : Bool) = true⟩) = Option.some ⟨True⟩ at hdisp
  have hdef : ∀ y ∈ IntegerExamples.objects 2,
      ∃ p : ULift.{0} Prop, Option.some ⟨(false : Bool) = true⟩ = Option.some p :=
    fun _ _ => ⟨_, rfl⟩
  rw [universal_defined _ _ hdef] at hdisp
  have hprop : (∀ y ∈ IntegerExamples.objects 2,
      Option.some (ULift.up ((false : Bool) = true)) = Option.some ⟨True⟩) = True :=
    congrArg ULift.down (Option.some.inj hdisp)
  have hall := hprop.mpr trivial (IntegerExamples.atom 0) (Or.inl rfl)
  have hf : ((false : Bool) = true) = True := congrArg ULift.down (Option.some.inj hall)
  cases hf.mpr trivial

/-! ## 7. Predicate Respects `Graph.Same` & Coherent Satisfaction Equivalence (Witnesses 11–12) -/

-- [proof->req~clafer-constraint-predicates~1]
theorem predicate_respects_graph_same :
    let bM := (BendVersionModel.ofOrdinary (IntegerExamples.model 2 3)).toBendIntegerBinding
    let altCode : BendMorphism.Code (BendConstraintTyping.sigArity bendVersionFamily ())
        (BendAmbientGraph.rawGraph.{0,0} IntegerExamples.U) :=
      ⟨fun v => bM.model.vertex v, fun e => bM.model.edge e⟩
    (Nonempty (BendPredicateMeaning.Witness.Evidence bendVersionFamily bendVersionDomains
        bM.realization () bM.model.toCode) ↔
      Nonempty (BendPredicateMeaning.Witness.Evidence bendVersionFamily bendVersionDomains
        bM.realization () altCode)) ∧
    Nonempty (BendPredicateMeaning.Witness.Evidence bendVersionFamily bendVersionDomains
      bM.realization () altCode) := by
  intro bM altCode
  have hsame : bM.model.toCode.Same altCode := ⟨fun _ => rfl, fun _ => rfl⟩
  have hresp := BendPredicateMeaning.predicate_respects_exact
    bendVersionFamily bendVersionDomains bM.realization () hsame
  refine ⟨hresp, hresp.mp ?_⟩
  have hcohOrd : (BendVersionModel.castIntegerBinding Fragment.support_decode.symm m23).Coherent := by
    have hcast : ∀ {s₁ s₂ : Clafer.Constraints.Support} (hs : s₁ = s₂)
        (b : Clafer.Constraints.IntegerBinding.{0,0} s₂ IntegerExamples.U),
        b.Coherent → (BendVersionModel.castIntegerBinding hs.symm b).Coherent := by
      rintro _ _ rfl _ hc; exact hc
    exact hcast Fragment.support_decode m23 (version_model_coherent 2 3)
  have hcoh : BendCoherent bM :=
    Classical.choice ((ofOrdinary_coherent_exact
      (BendVersionModel.castIntegerBinding Fragment.support_decode.symm m23)).mpr hcohOrd)
  have hholdsOrd : Fragment.constraint.decode.Holds
      BendConstraintTyping.Domains.nil.decode
      (BendVersionModel.castIntegerBinding Fragment.support_decode.symm m23) := by
    have hcast : ∀ {s₁ s₂ : Clafer.Constraints.Support} (hs : s₁ = s₂)
        (b₁ : Clafer.Constraints.Expr s₁ [] .boolean)
        (b₂ : Clafer.Constraints.Expr s₂ [] .boolean)
        (hq : (⟨s₁, [], b₁⟩ : Clafer.Constraints.Constraint) = ⟨s₂, [], b₂⟩)
        (m : Clafer.Constraints.IntegerBinding.{0,0} s₂ IntegerExamples.U),
        (⟨s₂, [], b₂⟩ : Clafer.Constraints.Constraint).Holds .nil m →
        (⟨s₁, [], b₁⟩ : Clafer.Constraints.Constraint).Holds .nil
          (BendVersionModel.castIntegerBinding hs.symm m) := by
      rintro _ _ rfl _ _ hq _ h
      cases hq
      exact h
    exact hcast Fragment.support_decode Fragment.comparison.decode
      VersionNavigation.comparison Fragment.constraint_decode m23
      ((version_constraint_holds_iff 2 3).mpr (by decide))
  have hholds : BendConstraintHolds Fragment.constraint .nil bM :=
    (constraintHolds_ofOrdinary Fragment.constraint .nil
      (BendVersionModel.castIntegerBinding Fragment.support_decode.symm m23)).mpr hholdsOrd
  exact ⟨BendPredicateMeaning.Witness.Evidence.introduce
    (qs := bendVersionFamily) (domains := bendVersionDomains) (q := ()) bM rfl hcoh hholds⟩

-- [proof->req~clafer-constraint-predicates~1]
theorem coherent_model_satisfies_iff_holds :
    m23.Coherent ∧
    (m23.model ∈
      (Clafer.Constraints.predicateInterpretation versionFamily versionDomains
        IntegerExamples.integers).meaning () ↔
      VersionNavigation.constraint.Holds .nil m23) :=
  ⟨version_model_coherent 2 3,
   Clafer.Constraints.predicate_meaning_iff versionFamily versionDomains
     IntegerExamples.integers () m23 rfl (version_model_coherent 2 3)⟩

/-! ## 8. Single-Site External-Domain Mutation Candidate (Witnesses 13–14) -/

-- [impl->req~clafer-constraint-predicates~1]
/-- Single-site external-domain candidate mutation: `true` supplies the empty
domain `comp \ comp` (vacuously holding); `false` supplies the live extent
`comp` (falsifying the constant-false body). -/
def candidateDomains (useEmpty : Bool) :
    Clafer.Constraints.Domains VersionNavigation.support [extLocal] :=
  if useEmpty then emptyDomains else liveDomains

-- [proof->req~clafer-constraint-predicates~1]
/-- Both external-domain mutation candidates are well-typed `Domains` chains
whose closed Boolean bodies are defined on `(m23, envDisplay)`. -/
theorem candidate_domains_well_typed :
    (∃ d : Clafer.Constraints.Domains VersionNavigation.support [extLocal],
      d = candidateDomains true ∧
      (d.close extConstraint.body).Defined m23 envDisplay) ∧
    (∃ d : Clafer.Constraints.Domains VersionNavigation.support [extLocal],
      d = candidateDomains false ∧
      (d.close extConstraint.body).Defined m23 envDisplay) := by
  refine ⟨⟨emptyDomains, rfl, ⟨⟨True⟩, external_empty_domain_predicate_holds IntegerExamples.display.val rfl⟩⟩,
    ⟨liveDomains, rfl, ?_⟩⟩
  refine ⟨⟨∀ y ∈ IntegerExamples.objects 2,
      Option.some (ULift.up ((false : Bool) = true)) = Option.some ⟨True⟩⟩, ?_⟩
  change universal (IntegerExamples.objects 2)
    (fun _ => Option.some ⟨(false : Bool) = true⟩) = _
  exact universal_defined _ _ (fun _ _ => ⟨_, rfl⟩)

-- [proof->req~clafer-constraint-predicates~1]
/-- Exact external-domain separation: `extConstraint` holds under
`candidateDomains true` (empty domain) and fails under `candidateDomains false`
(live `comp` domain). -/
theorem candidate_predicate_holds :
    extConstraint.Holds (candidateDomains true) m23 ∧
    ¬ extConstraint.Holds (candidateDomains false) m23 :=
  ⟨external_empty_domain_predicate_holds, external_live_domain_predicate_rejected⟩

/-! ## 9. Executable 14-Element Observation Vector (`Comparison.bend`) -/

def accept {P : Prop} (_ : P) : Nat := 1
def reject {P : Prop} (_ : ¬ P) : Nat := 0

-- [itest->req~clafer-integer-extraction~1]
def observations : List Nat :=
  [accept repeated_distinct_and_same_id,
   accept repeated_same_links_and_meaning,
   accept renaming_preserves_nested_shadowing,
   accept support_congr_ignores_unobserved_extent,
   accept widening_path_irrelevant_agrees,
   accept closed_version_predicate_greater_holds,
   accept closed_version_predicate_equal_holds,
   reject closed_version_predicate_lower_rejected,
   accept external_empty_domain_predicate_holds,
   reject external_live_domain_predicate_rejected,
   accept predicate_respects_graph_same,
   accept coherent_model_satisfies_iff_holds,
   accept candidate_domains_well_typed,
   accept candidate_predicate_holds]

-- [proof->req~clafer-integer-extraction~1]
theorem observations_exact :
    observations = [1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1] := rfl

end Clafer.BendConstraintPredicatesExamples
