module

public import DPGraph.BendInclusion
public import DPGraph.BendFunctionalKey
public import DPGraph.BendMultiplicityBounds
public import DPGraph.Predicates.Navigation

/-!
# Original-link navigation and reusable relational laws

SoSyM Appendix 2 mappings/composition, the accepted Q1 correction, Table 3/A.1
and Appendix 4 navigation. Native traversal records retain the original support
and actual typed/ambient endpoint values. Their existential meaning is a set of
objects, not a count of traversal records. Semantic link keys remain available
for cardinality and composition. Arbitrary input-set evidence is not assumed
copyable. The correspondence below retains independent mathematical universes;
the ordinary ambient specialization uses its existing bounded link universe.
-/

@[expose] public section

universe u v w z h h' i j

namespace DPGraph.BendNavigation

open BendSupport

variable {U : Type u} {A : Type v} {B : Type w} {C : Type z}
  {q : Span.{v,w,h} A B} {r : Span.{w,z,h'} B C}
  {fa : A → U} {fb : B → U} {fc : C → U}

-- [impl->req~reusable-span-laws~1]
structure Traversal (q : Span.{v,w,h} A B) (fa : A → U) (fb : B → U) (x y : U) where
  link : q.Link
  source : A
  target : B
  source_eq : q.source link = source
  target_eq : q.target link = target
  from_eq : fa source = x
  to_eq : fb target = y

-- [proof->req~reusable-span-laws~1]
theorem traversal_exact (x y : U) : Nonempty (Traversal q fa fb x y) ↔
    ∃ l, fa (q.source l) = x ∧ fb (q.target l) = y := by
  constructor
  · rintro ⟨t⟩
    exact ⟨t.link,(congrArg fa t.source_eq).trans t.from_eq,(congrArg fb t.target_eq).trans t.to_eq⟩
  · rintro ⟨l,hl,hr⟩
    exact ⟨l,q.source l,q.target l,rfl,rfl,hl,hr⟩

-- [proof->req~reusable-span-laws~1]
def walk (l : q.Link) : Traversal q fa fb (fa (q.source l)) (fb (q.target l)) :=
  ⟨l,q.source l,q.target l,rfl,rfl,rfl,rfl⟩

-- [impl->req~reusable-span-laws~1]
structure NavigationImage (q : Span.{v,w,h} A B) (fa : A → U) (fb : B → U) (P : Set U) (y : U) where
  source : U
  path : Traversal q fa fb source y
  member : source ∈ P

-- [proof->req~reusable-span-laws~1]
theorem navigation_exact (P : Set U) (y : U) : Nonempty (NavigationImage q fa fb P y) ↔
    ∃ l, fa (q.source l) ∈ P ∧ fb (q.target l) = y := by
  constructor
  · rintro ⟨⟨x,t,hx⟩⟩
    obtain ⟨l,hl,hr⟩ := (traversal_exact x y).mp ⟨t⟩
    exact ⟨l,hl ▸ hx,hr⟩
  · rintro ⟨l,hp,hy⟩
    exact ⟨fa (q.source l),⟨l,q.source l,q.target l,rfl,rfl,rfl,hy⟩,hp⟩

-- [impl->req~reusable-span-laws~1]
def relation (q : Span.{v,w,h} A B) (fa : A → U) (fb : B → U) : Set (U × U) :=
  {xy | Nonempty (Traversal q fa fb xy.1 xy.2)}

-- [proof->req~reusable-span-laws~1]
theorem image_span (P : Set U) (y : U) :
    y ∈ Predicates.relationalImage P (relation q fa fb) ↔ Nonempty (NavigationImage q fa fb P y) := by
  constructor
  · rintro ⟨x,hx,⟨t⟩⟩
    exact ⟨x,t,hx⟩
  · rintro ⟨x,t,hx⟩
    exact ⟨x,hx,⟨t⟩⟩

-- [proof->req~reusable-span-laws~1]
theorem empty (y : U) : ¬ Nonempty (NavigationImage q fa fb ∅ y) := by
  rintro ⟨t⟩
  exact t.member

-- [proof->req~reusable-span-laws~1]
theorem subset {P : Set U} {y : U} (t : NavigationImage q fa fb P y) : y ∈ Set.range fb :=
  ⟨t.path.target,t.path.to_eq⟩

/-- Only semantic single-valuedness and the actual source embedding justify this. -/
-- [proof->req~reusable-span-laws~1]
theorem singleton {I : Type i} (p : Presentation q I) (hs : BendUnary.SingleValued p)
    (ha : Function.Injective fa) (x y : U) (known : Traversal q fa fb x y) (z : U) :
    Nonempty (NavigationImage q fa fb {x} z) ↔ z = y := by
  rw [navigation_exact]
  constructor
  · rintro ⟨l,hl,hz⟩
    have eq : q.source l = q.source known.link := ha (hl.trans
      ((congrArg fa known.source_eq).trans known.from_eq).symm)
    have key := hs l known.link eq
    exact hz.symm.trans ((congrArg fb (p.target_respects _ _ key)).trans
      ((congrArg fb known.target_eq).trans known.to_eq))
  · rintro rfl
    exact ⟨known.link,(congrArg fa known.source_eq).trans known.from_eq,
      (congrArg fb known.target_eq).trans known.to_eq⟩

/-- Exact-one supplies the actual traversed link; the output image is a singleton
of objects even when the surrounding carriers are infinite. -/
-- [proof->req~reusable-span-laws~1]
theorem navigation_one {I : Type i} (p : Presentation q I)
    (one : Nonempty (BendMultiplicityBounds.TargetMultiplicity ⟨1,.finite 1⟩ p))
    (ha : Function.Injective fa) (a : A) :
    ∃ b, ∀ y, Nonempty (NavigationImage q fa fb {fa a} y) ↔ y = fb b := by
  have bounds := (BendMultiplicityBounds.target_exact _ p).mp one
  obtain ⟨ht,hs⟩ := (Predicates.one_iff_total_single _).mp bounds
  obtain ⟨l,hl⟩ := (BendUnary.total_exact p).mpr ht a
  refine ⟨q.target l,fun y => ?_⟩
  exact singleton p ((BendUnary.singleValued_exact p).mpr hs) ha (fa a) _
    ⟨l,a,q.target l,hl,rfl,rfl,rfl⟩ y

-- [proof->req~reusable-span-laws~1]
theorem paired_one_exact {I : Type i} (p : Presentation q I) :
    Nonempty (BendMultiplicityBounds.TargetMultiplicity ⟨1,.finite 1⟩ p ×
      BendMultiplicityBounds.TargetMultiplicity ⟨1,.finite 1⟩ p) ↔
      Predicates.TargetMultiplicity ⟨1,.finite 1⟩ p.toSpan := by
  constructor
  · rintro ⟨x,y⟩
    exact (BendMultiplicityBounds.target_exact _ p).mp ⟨x⟩
  · intro h
    obtain ⟨x⟩ := (BendMultiplicityBounds.target_exact _ p).mpr h
    exact ⟨x,x⟩

-- [proof->req~reusable-span-laws~1]
theorem navigation_function (f : A → B) (ha : Function.Injective fa) (a : A) (y : U) :
    Nonempty (NavigationImage (Span.ofFunction f) fa fb {fa a} y) ↔ y = fb (f a) := by
  rw [navigation_exact]
  constructor
  · rintro ⟨l,hl,hy⟩
    have he : l = a := ha hl
    change fb (f l) = y at hy
    simpa only [he] using hy.symm
  · rintro rfl
    exact ⟨a,rfl,rfl⟩

-- [proof->req~reusable-span-laws~1]
theorem join_span (hb : Function.Injective fb) :
    Predicates.relationalJoin (relation q fa fb) (relation r fb fc) = relation (q.comp r) fa fc := by
  ext p
  constructor
  · rintro ⟨y,hq,hr⟩
    obtain ⟨l,hl,ht⟩ := (traversal_exact p.1 y).mp hq
    obtain ⟨k,ks,kt⟩ := (traversal_exact y p.2).mp hr
    exact (traversal_exact p.1 p.2).mpr ⟨⟨(l,k),hb (ht.trans ks.symm)⟩,hl,kt⟩
  · intro ht
    obtain ⟨⟨⟨l,k⟩,same⟩,hs,ht⟩ := (traversal_exact p.1 p.2).mp ht
    exact ⟨fb (q.target l),(traversal_exact p.1 _).mpr ⟨l,hs,rfl⟩,
      (traversal_exact _ p.2).mpr ⟨k,(congrArg fb same).symm,ht⟩⟩

/-- Duplicate support certificates do not change the represented ambient relation. -/
-- [proof->req~reusable-span-laws~1]
theorem relation_key_image {I : Type i} (p : Presentation q I) :
    relation p.toSpan fa fb = relation q fa fb := by
  ext xy
  constructor
  · intro h
    obtain ⟨l,hl,hr⟩ := (traversal_exact xy.1 xy.2).mp h
    exact (traversal_exact xy.1 xy.2).mpr ⟨p.representative l,hl,hr⟩
  · intro h
    obtain ⟨l,hl,hr⟩ := (traversal_exact xy.1 xy.2).mp h
    exact (traversal_exact xy.1 xy.2).mpr ⟨p.present l,
      (congrArg fa (p.source_present l)).trans hl,(congrArg fb (p.target_present l)).trans hr⟩

-- [proof->req~reusable-span-laws~1]
theorem navigation_key_image {I : Type i} (p : Presentation q I) (P : Set U) (y : U) :
    Nonempty (NavigationImage p.toSpan fa fb P y) ↔ Nonempty (NavigationImage q fa fb P y) := by
  rw [← image_span,← image_span,relation_key_image]

section ExactOne
variable {I : Type i} (p : Presentation q I)

-- [proof->req~reusable-span-laws~1]
theorem one_iff_total_single :
    Nonempty (BendMultiplicityBounds.TargetMultiplicity ⟨1,.finite 1⟩ p) ↔
      BendUnary.Total p ∧ BendUnary.SingleValued p := by
  rw [BendMultiplicityBounds.target_exact,Predicates.one_iff_total_single,
    ← BendUnary.total_exact,← BendUnary.singleValued_exact]

/-- Live target and pairwise reduction uniqueness, as in native Unique.At. -/
-- [impl->req~reusable-span-laws~1]
structure UniqueAt (q : Span.{v,w,h} A B) (a : A) where
  target : B
  witness : q.red a target
  unique : ∀ b c, q.red a b → q.red a c → b = c

def UniqueTargets (q : Span.{v,w,h} A B) := ∀ a, UniqueAt q a

-- [proof->req~reusable-span-laws~1]
theorem unique_exact : Nonempty (UniqueTargets q) ↔ ∀ a, ∃! b, q.red a b := by
  constructor
  · rintro ⟨w⟩ a
    exact ⟨(w a).target,(w a).witness,fun c hc => (w a).unique c _ hc (w a).witness⟩
  · intro h
    classical
    exact ⟨fun a => ⟨Classical.choose (h a),(Classical.choose_spec (h a)).1,
      fun b c hb hc => (ExistsUnique.unique (h a) hb hc)⟩⟩

-- [proof->req~reusable-span-laws~1]
theorem setValued_one_iff (hp : BendUnary.SetValued p) :
    Nonempty (BendMultiplicityBounds.TargetMultiplicity ⟨1,.finite 1⟩ p) ↔
      Nonempty (UniqueTargets q) := by
  rw [BendMultiplicityBounds.target_exact,unique_exact,
    Predicates.setValued_one_iff p.toSpan ((BendUnary.setValued_exact p).mp hp),p.red_eq]

-- [proof->req~reusable-span-laws~1]
theorem relation_one_iff (R : A → B → Prop) :
    Nonempty (BendMultiplicityBounds.TargetMultiplicity ⟨1,.finite 1⟩ (BendSupport.relation R)) ↔
      ∀ a, ∃! b, R a b := by
  rw [BendMultiplicityBounds.target_exact]
  exact (Predicates.targetMultiplicity_iff _ (BendSupport.relationIso R)).trans
    (Predicates.relation_one_iff R)

end ExactOne

-- [proof->req~reusable-span-laws~1]
theorem relation_iso {s : Span.{v,w,h'} A B} (e : Span.Iso q s) :
    relation q fa fb = relation s fa fb := by
  ext xy
  constructor
  · intro h
    obtain ⟨l,hs,ht⟩ := (traversal_exact xy.1 xy.2).mp h
    exact (traversal_exact xy.1 xy.2).mpr ⟨e.equiv l,
      (congrArg fa (e.source_eq l)).trans hs,(congrArg fb (e.target_eq l)).trans ht⟩
  · intro h
    obtain ⟨l,hs,ht⟩ := (traversal_exact xy.1 xy.2).mp h
    exact (traversal_exact xy.1 xy.2).mpr ⟨e.equiv.symm l,
      (congrArg fa (e.symm.source_eq l)).trans hs,(congrArg fb (e.symm.target_eq l)).trans ht⟩

-- [proof->req~reusable-span-laws~1]
theorem semantic_iso {s : Span.{v,w,h'} A B} {I : Type i} {J : Type j}
    {p : Presentation q I} {t : Presentation s J} (e : BendIsomorphism.Iso p t) :
    relation q fa fb = relation s fa fb := by
  rw [← relation_key_image p,← relation_key_image t]
  exact relation_iso e.toSpanIso

-- [proof->req~reusable-span-laws~1]
theorem navigation_iso {s : Span.{v,w,h'} A B} {I : Type i} {J : Type j}
    {p : Presentation q I} {t : Presentation s J} (e : BendIsomorphism.Iso p t)
    (P : Set U) (y : U) :
    Nonempty (NavigationImage q fa fb P y) ↔ Nonempty (NavigationImage s fa fb P y) := by
  rw [← image_span,← image_span,semantic_iso e]

section Composite
variable {I : Type i} {J : Type j} (p : Presentation q I) (t : Presentation r J)

/-- A live batch of actual extensions retaining each first original support. -/
-- [impl->req~reusable-span-laws~1]
def Extensions (q : Span.{v,w,h} A B) (r : Span.{w,z,h'} B C) :=
  ∀ a n (ys : Fin n → q.toFamily.Index a),
    { xs : Fin n → (q.comp r).toFamily.Index a // ∀ i, (xs i).val.val.1 = (ys i).val }

-- [proof->req~reusable-span-laws~1]
noncomputable def extensions (ht : BendUnary.Total t) : Extensions q r := by
  intro a n ys
  let k (i : Fin n) := Classical.choose (ht (q.target (ys i).val))
  have hk (i : Fin n) : r.source (k i) = q.target (ys i).val :=
    Classical.choose_spec (ht (q.target (ys i).val))
  exact ⟨fun i => ⟨⟨((ys i).val,k i),(hk i).symm⟩,(ys i).property⟩,fun _ => rfl⟩

/-- Global totality is explicit; batching alone covers only reachable targets. -/
-- [impl->req~reusable-span-laws~1]
structure Functional (q : Span.{v,w,h} A B) (t : Presentation r J) where
  total : BendUnary.Total t
  single : BendUnary.SingleValued t
  extensions : Extensions q r

-- [proof->req~reusable-span-laws~1]
theorem functional_exact : Nonempty (Functional q t) ↔
    Predicates.Total t.toSpan ∧ Predicates.SingleValued t.toSpan := by
  constructor
  · rintro ⟨f⟩
    exact ⟨(BendUnary.total_exact t).mp f.total,(BendUnary.singleValued_exact t).mp f.single⟩
  · rintro ⟨ht,hs⟩
    have ht' := (BendUnary.total_exact t).mpr ht
    exact ⟨ht',(BendUnary.singleValued_exact t).mpr hs,extensions t ht'⟩

-- [proof->req~reusable-span-laws~1]
theorem paired_functional_exact : Nonempty (Functional q t × Functional q t) ↔
    Predicates.Total t.toSpan ∧ Predicates.SingleValued t.toSpan := by
  constructor
  · rintro ⟨x,y⟩
    exact (functional_exact t).mp ⟨x⟩
  · intro h
    obtain ⟨f⟩ := (functional_exact (q := q) t).mpr h
    exact ⟨f,f⟩

-- [proof->req~reusable-span-laws~1]
noncomputable def compositeFiber (f : Functional q t) (a : A) :
    (p.comp t).toSpan.toFamily.Index a ≃ p.toSpan.toFamily.Index a :=
  ((p.compositionIso t).fiberEquiv a).trans
    (Predicates.compositeFiber p.toSpan t.toSpan
      ((BendUnary.total_exact t).mp f.total) ((BendUnary.singleValued_exact t).mp f.single) a)

/-- The equivalence is the actual first-key projection, not only a cardinal equality. -/
-- [proof->req~reusable-span-laws~1]
theorem compositeFiber_action (f : Functional q t) (a : A) (x : (q.comp r).toFamily.Index a) :
    (compositeFiber p t f a (BendBagKey.presentFiber (p.comp t) a x)).val = p.present x.val.val.1 := by
  change (p.mapPath t ((p.comp t).representative ((p.comp t).present x.val))).val.1 = _
  exact congrArg (fun z => z.val.1)
    ((p.mapPath_eq_iff t _ _).mpr ((p.comp t).key_representative ((p.comp t).present x.val)))

-- [proof->req~reusable-span-laws~1]
theorem composite_multiplicity (f : Functional q t) (range : Predicates.Range) :
    Nonempty (BendMultiplicityBounds.TargetMultiplicity range (p.comp t)) ↔
      Nonempty (BendMultiplicityBounds.TargetMultiplicity range p) := by
  rw [BendMultiplicityBounds.target_exact,BendMultiplicityBounds.target_exact]
  exact forall_congr' (fun a => Predicates.inRange_iff range (compositeFiber p t f a))

end Composite

section Ambient
variable {I : Type (max u i)} (p : Presentation q I) (fa : A ↪ U) (fb : B ↪ U)

-- [proof->req~reusable-span-laws~1]
theorem ambient_relation_exact :
    relation q fa fb = Predicates.ambientRelation (BendInclusion.ambientSpan p fa fb) := by
  ext xy
  constructor
  · intro h
    obtain ⟨l,hl,hr⟩ := (traversal_exact xy.1 xy.2).mp h
    exact ⟨p.present l,(congrArg fa (p.source_present l)).trans hl,
      (congrArg fb (p.target_present l)).trans hr⟩
  · rintro ⟨l,hl,hr⟩
    exact (traversal_exact xy.1 xy.2).mpr ⟨p.representative l,hl,hr⟩

-- [proof->req~reusable-span-laws~1]
theorem ambient_navigation_exact (P : Set U) (y : U) :
    Nonempty (NavigationImage q fa fb P y) ↔
      y ∈ Predicates.navigationImage (BendInclusion.ambientSpan p fa fb) P := by
  rw [← image_span,ambient_relation_exact,Predicates.image_span]

end Ambient

end DPGraph.BendNavigation
