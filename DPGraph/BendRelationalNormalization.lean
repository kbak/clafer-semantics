module

public import DPGraph.BendInclusion
public import DPGraph.BendFunctionalKey
public import DPGraph.Predicates.Relational

/-!
SoSyM Appendix 2 mappings and Table 3: literal identity normalization and the
two-component functional key criterion. Native packets repeat evidence about
fixed descriptions; their exactness adds no semantic premise. Paired bags have
precisely the ordinary indexed-key meaning, without native callback duplication.
-/

@[expose] public section
universe u v v' w w' i j z
namespace DPGraph.BendRelationalNormalization
open BendSupport
variable {A : Type u} {B : Type v} {C : Type v'} {U : Type z}
variable {q : Span.{u,v,w} A B} {r : Span.{u,v',w'} A C} {I : Type i} {J : Type j}

structure IdentityLink (fa : A → U) (fb : B → U) where
  source : A
  target : B
  literal : fb target = fa source

def identitySpan (fa : A → U) (fb : B → U) : Span A B where
  Link := IdentityLink fa fb
  source := IdentityLink.source
  target := IdentityLink.target

-- [impl->req~reusable-span-laws~1]
def identityPresentation (fa : A → U) (fb : B → U) : Presentation (identitySpan fa fb) (A × B) where
  key l := (l.source,l.target)
  source_respects _ _ h := congrArg Prod.fst h
  target_respects _ _ h := congrArg Prod.snd h

-- [proof->req~reusable-span-laws~1]
noncomputable def identityRelationIso (fa : A → U) (fb : B → U) :
    Span.Iso (identityPresentation fa fb).toSpan (Span.ofRelation (fun a b => fa a = fb b)) :=
  (Presentation.isoOfKeyInjective (identityPresentation fa fb) (by
    intro x y h
    cases x with
    | mk a b literal =>
      cases y with
      | mk c d literal2 =>
        have ha : a = c := congrArg Prod.fst h
        have hb : b = d := congrArg Prod.snd h
        cases ha; cases hb
        rfl)).trans
  { equiv :=
      { toFun l := ⟨(l.source,l.target),l.literal.symm⟩
        invFun l := ⟨l.val.1,l.val.2,l.property.symm⟩
        left_inv l := by cases l; rfl
        right_inv l := by cases l; rfl }
    source_eq _ := rfl
    target_eq _ := rfl }

-- [proof->req~reusable-span-laws~1]
theorem identity_inclusion_iff (fa : A → U) (fb : B → U) (hb : Function.Injective fb) :
    Nonempty (BendInclusion.Inclusion (identityPresentation fa fb) fa fb) ↔ ∀ a, ∃ b, fb b = fa a := by
  constructor
  · rintro ⟨h⟩ a
    exact h.target_exists a
  · intro h
    classical
    refine ⟨fun a => ?_⟩
    let b := Classical.choose (h a)
    have hb' := Classical.choose_spec (h a)
    refine ⟨⟨a,b,hb'⟩,b,rfl,rfl,hb',?_⟩
    intro x y hx hy
    exact Prod.ext (hx.trans hy.symm)
      (hb (x.literal.trans ((congrArg fa (hx.trans hy.symm)).trans y.literal.symm)))

-- [proof->req~reusable-span-laws~1]
theorem identity_subset_exact (S T : Set U) :
    Nonempty (BendInclusion.Inclusion
      (identityPresentation (BendInclusion.subsetEmbedding S) (BendInclusion.subsetEmbedding T))
      (BendInclusion.subsetEmbedding S) (BendInclusion.subsetEmbedding T)) ↔ S ⊆ T := by
  change Nonempty (BendInclusion.Inclusion (identityPresentation (Subtype.val : S → U) (Subtype.val : T → U)) Subtype.val Subtype.val) ↔ S ⊆ T
  rw [identity_inclusion_iff _ _ Subtype.val_injective]
  constructor
  · intro h x hx
    obtain ⟨b,hb⟩ := h ⟨x,hx⟩
    have hb' : b.val = x := hb
    simpa only [hb'] using b.property
  · intro h a
    exact ⟨⟨a.val,h a.property⟩,rfl⟩

def Endpoints (q : Span.{u,v,w} A B) :=
  (∀ h, { a : A // a = q.source h }) × (∀ h, { b : B // b = q.target h })

def endpoints (q : Span.{u,v,w} A B) : Endpoints q :=
  ⟨fun h => ⟨q.source h,rfl⟩,fun h => ⟨q.target h,rfl⟩⟩

def Respects (p : Presentation q I) : Prop :=
  ∀ x y, p.key x = p.key y → q.source x = q.source y ∧ q.target x = q.target y

theorem respects (p : Presentation q I) : Respects p :=
  fun x y h => ⟨p.source_respects x y h,p.target_respects x y h⟩

-- [impl->req~reusable-span-laws~1]
structure InclusionInputs (p : Presentation q I) (fa : A → U) (fb : B → U) where
  first_valid : Endpoints q
  second_valid : Endpoints q
  first_literal : BendInclusion.Literal q fa fb
  second_literal : BendInclusion.Literal q fa fb
  first_inclusion : BendInclusion.Inclusion p fa fb
  second_inclusion : BendInclusion.Inclusion p fa fb
  first_injective : Function.Injective fb
  second_injective : Function.Injective fb
  respect : Respects p
  single : BendUnary.SingleValued p

-- [proof->req~reusable-span-laws~1]
theorem inclusion_inputs_exact (p : Presentation q I) (fa : A → U) (fb : B → U) (hb : Function.Injective fb) :
    Nonempty (InclusionInputs p fa fb) ↔ Nonempty (BendInclusion.Inclusion p fa fb) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.first_inclusion⟩
  · rintro ⟨h⟩
    exact ⟨⟨endpoints q,endpoints q,h.literal,h.literal,h,h,hb,hb,respects p,h.singleValued⟩⟩

-- [proof->req~reusable-span-laws~1]
def normalize (p : Presentation q I) (fa : A → U) (fb : B → U)
    (inputs : InclusionInputs p fa fb) : BendIsomorphism.Iso p (identityPresentation fa fb) where
  relation x y := q.source x = y.source ∧ q.target x = y.target
  forth x x' := ⟨(⟨q.source x,q.target x,inputs.first_literal x⟩,
    ⟨q.source x',q.target x',inputs.second_literal x'⟩),⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  back y y' :=
    let l := inputs.first_inclusion y.source
    let r := inputs.second_inclusion y'.source
    ⟨(l.support,r.support),
      ⟨l.source_eq,l.target_eq.trans (inputs.first_injective (l.literal.trans y.literal.symm))⟩,
      ⟨r.source_eq,r.target_eq.trans (inputs.second_injective (r.literal.trans y'.literal.symm))⟩⟩
  source_eq _ _ h := h.1
  target_eq _ _ h := h.2
  same_out x x' _y _y' hx hy h :=
    Prod.ext (hx.1.symm.trans ((p.source_respects x x' h).trans hy.1))
      (hx.2.symm.trans ((p.target_respects x x' h).trans hy.2))
  same_in x x' _y _y' hx hy h :=
    inputs.single x x' (hx.1.trans ((congrArg Prod.fst h).trans hy.1.symm))

-- [proof->req~reusable-span-laws~1]
theorem normalize_action (p : Presentation q I) (fa : A → U) (fb : B → U)
    (inputs : InclusionInputs p fa fb) (x : q.Link) :
    (normalize p fa fb inputs).toSpanIso.equiv (p.present x) =
      (identityPresentation fa fb).present ⟨q.source x,q.target x,inputs.first_literal x⟩ :=
  (normalize p fa fb inputs).action ⟨rfl,rfl⟩

/-- Canonical literal relation, preserving original represented link identities. -/
-- [proof->req~reusable-span-laws~1]
noncomputable def inclusionIso (p : Presentation q I) (fa : A → U) (fb : B → U)
    (inputs : InclusionInputs p fa fb) :
    Span.Iso p.toSpan (Span.ofRelation (fun a b => fa a = fb b)) :=
  (normalize p fa fb inputs).toSpanIso.trans (identityRelationIso fa fb)

-- [proof->req~reusable-span-laws~1]
theorem ordinary_inclusionIso (S T : Set U) (q : Span S T) (h : Predicates.Inclusion q) :
    Nonempty (Span.Iso q (Span.ofRelation (fun (a : S) (b : T) => a.val = b.val))) :=
  ⟨Predicates.inclusionIso q h⟩

-- [impl->req~reusable-span-laws~1]
abbrev BagsPair (p : Presentation q I) (t : Presentation r J) (a a' : A) :=
  BendBagKey.BagEquiv p a p a' × BendBagKey.BagEquiv t a t a'

def PairKey (p : Presentation q I) (t : Presentation r J) : Prop :=
  ∀ a a', BagsPair p t a a' → a = a'

def Criterion (q : Span.{u,v,w} A B) (r : Span.{u,v',w'} A C) : Prop :=
  ∀ a a' b c, q.red a b → r.red a c → q.red a' b → r.red a' c → a = a'

-- [proof->req~reusable-span-laws~1]
theorem pairKey_exact (p : Presentation q I) (t : Presentation r J) :
    PairKey p t ↔ ∀ a a', Nonempty (Predicates.BagEquiv p.toSpan a a') →
      Nonempty (Predicates.BagEquiv t.toSpan a a') → a = a' := by
  constructor
  · intro h a a' hq hr
    obtain ⟨eq⟩ := (BendBagKey.bag_exact p a a').mpr hq
    obtain ⟨er⟩ := (BendBagKey.bag_exact t a a').mpr hr
    exact h a a' (eq,er)
  · intro h a a' bags
    exact h a a' ((BendBagKey.bag_exact p a a').mp ⟨bags.1⟩)
      ((BendBagKey.bag_exact t a a').mp ⟨bags.2⟩)

structure PairInputs (p : Presentation q I) where
  forward_first : BendUnary.SingleValued p ∧ Respects p
  forward_second : BendUnary.SingleValued p ∧ Respects p
  back_first : BendUnary.SingleValued p ∧ Respects p
  back_second : BendUnary.SingleValued p ∧ Respects p
  out : BendUnary.SingleValued p
  into : BendUnary.SingleValued p

-- [proof->req~reusable-span-laws~1]
theorem pair_inputs_exact (p : Presentation q I) :
    Nonempty (PairInputs p) ↔ BendUnary.SingleValued p :=
  ⟨fun ⟨h⟩ => h.out,fun h => ⟨⟨⟨h,respects p⟩,⟨h,respects p⟩,⟨h,respects p⟩,⟨h,respects p⟩,h,h⟩⟩⟩

/-- Bag equality between functional spans is precisely their common actual value. -/
theorem bag_value (s : Span.{u,v,w} A B) (ht : Predicates.Total s)
    (hs : Predicates.SingleValued s) (a a' : A) :
    Nonempty (Predicates.BagEquiv s a a') ↔
      Predicates.targetValue s ht hs a = Predicates.targetValue s ht hs a' := by
  let e := Predicates.functionalSpanIso s ht hs
  constructor
  · rintro ⟨bag⟩
    exact (Predicates.bagEquiv_ofFunction_iff _ a a').mp ⟨bag.transport e⟩
  · intro h
    obtain ⟨bag⟩ := (Predicates.bagEquiv_ofFunction_iff _ a a').mpr h
    exact ⟨bag.transport e.symm⟩

-- [proof->req~reusable-span-laws~1]
theorem pair_criterion (p : Presentation q I) (t : Presentation r J)
    (qt : BendUnary.Total p) (qs : BendUnary.SingleValued p)
    (rt : BendUnary.Total t) (rs : BendUnary.SingleValued t) : PairKey p t ↔ Criterion q r := by
  let qt' := (BendUnary.total_exact p).mp qt
  let qs' := (BendUnary.singleValued_exact p).mp qs
  let rt' := (BendUnary.total_exact t).mp rt
  let rs' := (BendUnary.singleValued_exact t).mp rs
  have redq (a b) : q.red a b ↔ Predicates.targetValue p.toSpan qt' qs' a = b := by
    rw [← p.red_eq]
    exact Predicates.red_iff_targetValue_eq _ _ _ _ _
  have redr (a c) : r.red a c ↔ Predicates.targetValue t.toSpan rt' rs' a = c := by
    rw [← t.red_eq]
    exact Predicates.red_iff_targetValue_eq _ _ _ _ _
  rw [pairKey_exact]
  constructor
  · intro key a a' b c hq hr hq' hr'
    exact key a a' ((bag_value _ qt' qs' a a').mpr (((redq a b).mp hq).trans ((redq a' b).mp hq').symm))
      ((bag_value _ rt' rs' a a').mpr (((redr a c).mp hr).trans ((redr a' c).mp hr').symm))
  · intro crit a a' hq hr
    have eq := (bag_value _ qt' qs' a a').mp hq
    have er := (bag_value _ rt' rs' a a').mp hr
    exact crit a a' _ _ ((redq _ _).mpr rfl) ((redr _ _).mpr rfl)
      ((redq _ _).mpr eq.symm) ((redr _ _).mpr er.symm)

/-- Exact correspondence with Fin 2 where the original common universe parameters
apply. The preceding theorem retains independent object and link universes. -/
-- [proof->req~reusable-span-laws~1]
theorem pair_key_ordinary {A : Type u} {B C : Type v} {q : Span.{u,v,w} A B} {r : Span.{u,v,w'} A C}
    {I J : Type i} (p : Presentation q I) (t : Presentation r J) :
    PairKey p t ↔ Predicates.Key (Predicates.pairSpans p.toSpan t.toSpan) := by
  rw [pairKey_exact]
  constructor
  · intro h a a' bags
    exact h a a' (bags 0) (bags 1)
  · intro h a a' hq hr
    apply h a a'
    intro k
    fin_cases k <;> assumption

end DPGraph.BendRelationalNormalization
