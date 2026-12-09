module

public import FormalCD.Integer
public import DPGraph.BendAmbientGraph

/-! Explicit all-integer realization and the exact graph of partial singleton
extraction. SoSyM §6.1/Figure 21 and the adopted Appendix 4 primitive bridge.
Native extraction is relational; it asserts no decision procedure for arbitrary
set equality. Independent singleton-equality resources concern identical fixed
data and have exactly one ordinary singleton equality as their meaning.
Mathematical ambient universes are arbitrary; native Bend retains one Data
universe. This is a representation model, not a verified source translation.
-/
@[expose] public section
universe u
namespace FormalCD.BendInteger
open DPGraph.BendAmbientGraph

-- [impl->req~formalcd-integer-realization~1]
inductive Integer where
  | nonnegative : Nat → Integer
  | negative : Nat → Integer
  deriving DecidableEq

def toInt : Integer → Int
  | .nonnegative n => .ofNat n
  | .negative n => .negSucc n

def fromInt : Int → Integer
  | .ofNat n => .nonnegative n
  | .negSucc n => .negative n

-- [proof->req~formalcd-integer-realization~1]
def integerEquiv : Integer ≃ Int :=
  ⟨toInt,fromInt,by intro n; cases n <;> rfl,by intro n; cases n <;> rfl⟩

@[simp] theorem to_from (n : Int) : toInt (fromInt n) = n := by cases n <;> rfl
@[simp] theorem from_to (n : Integer) : fromInt (toInt n) = n := by cases n <;> rfl

-- [impl->req~formalcd-integer-realization~1]
structure Code (U : Type u) where
  encode : Integer → U
  decode : U → Integer

namespace Code
variable {U : Type u}

def Valid (r : Code U) : Prop :=
  Function.Injective r.encode ∧ ∀ n, r.decode (r.encode n) = n

structure Live (r : Code U) where
  encode : ∀ n, {x : U // x = r.encode n}
  injective : Function.Injective r.encode
  decode : ∀ x, {n : Integer // n = r.decode x}
  inverse : ∀ n, r.decode (r.encode n) = n

-- [proof->req~formalcd-integer-realization~1]
theorem live_exact (r : Code U) : Nonempty r.Live ↔ r.Valid :=
  ⟨fun ⟨h⟩ => ⟨h.injective,h.inverse⟩,
   fun h => ⟨⟨fun n => ⟨r.encode n,rfl⟩,h.1,fun x => ⟨r.decode x,rfl⟩,h.2⟩⟩⟩

-- [proof->req~formalcd-integer-realization~1]
theorem inverse_injective (r : Code U) (first second : ∀ n, r.decode (r.encode n) = n) :
    Function.Injective r.encode := by
  intro m n h
  exact (first m).symm.trans ((congrArg r.decode h).trans (second n))

-- [impl->req~formalcd-integer-realization~1]
def toOrdinary (r : Code U) (valid : r.Valid) : IntegerRealization U where
  encode := ⟨fun n => r.encode (fromInt n),valid.1.comp integerEquiv.symm.injective⟩
  decode x := toInt (r.decode x)
  decode_encode n := by
    change toInt (r.decode (r.encode (fromInt n))) = n
    rw [valid.2,to_from]

def fromOrdinary (r : IntegerRealization U) : Code U :=
  ⟨fun n => r.encode (toInt n),fun x => fromInt (r.decode x)⟩

-- [proof->req~formalcd-integer-realization~1]
theorem fromOrdinary_valid (r : IntegerRealization U) : (fromOrdinary r).Valid :=
  ⟨r.encode.injective.comp integerEquiv.injective,fun n => by
    change fromInt (r.decode (r.encode (toInt n))) = n
    rw [r.decode_encode]
    exact integerEquiv.symm_apply_apply n⟩

-- [proof->req~formalcd-integer-realization~1]
theorem ordinary_roundtrip (r : IntegerRealization U) :
    (fromOrdinary r).toOrdinary (fromOrdinary_valid r) = r := by
  have ext (a b : IntegerRealization U) (e : a.encode = b.encode) (d : a.decode = b.decode) : a = b := by
    cases a; cases b; cases e; cases d; rfl
  apply ext
  · apply Function.Embedding.ext
    intro n
    change r.encode (toInt (fromInt n)) = r.encode n
    rw [to_from]
  · funext x
    change toInt (fromInt (r.decode x)) = r.decode x
    exact to_from _

-- [proof->req~formalcd-integer-realization~1]
theorem native_roundtrip (r : Code U) (valid : r.Valid) : fromOrdinary (r.toOrdinary valid) = r := by
  cases r with
  | mk enc dec =>
    change Code.mk (fun n => enc (fromInt (toInt n))) (fun x => fromInt (toInt (dec x))) = Code.mk enc dec
    simp only [from_to]

/-- Universe lifting models the same bounded native carrier at arbitrary U. -/
def domain (r : Code U) : Vertex U := ⟨ULift.{u} Integer,fun n => r.encode n.down⟩

def InDomain (r : Code U) (x : U) := {n : Integer // x = r.encode n}

-- [proof->req~formalcd-integer-realization~1]
theorem domain_valid (r : Code U) (valid : r.Valid) : r.domain.Valid := by
  rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ h
  exact congrArg (fun n => (⟨⟨n⟩⟩ : r.domain.Carrier)) (valid.1 h)

-- [proof->req~formalcd-integer-realization~1]
theorem domain_exact (r : Code U) (valid : r.Valid) : r.domain.extent = (r.toOrdinary valid).domain := by
  ext x
  constructor
  · rintro ⟨⟨⟨n⟩⟩,rfl⟩
    exact ⟨toInt n,congrArg r.encode (integerEquiv.symm_apply_apply n)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨⟨⟨fromInt n⟩⟩,rfl⟩

-- [proof->req~formalcd-integer-realization~1]
theorem inDomain_exact (r : Code U) (valid : r.Valid) (x : U) :
    Nonempty (r.InDomain x) ↔ x ∈ (r.toOrdinary valid).domain := by
  rw [← domain_exact r valid]
  constructor
  · rintro ⟨⟨n,h⟩⟩
    exact ⟨⟨⟨n⟩⟩,h.symm⟩
  · rintro ⟨⟨⟨n⟩⟩,h⟩
    exact ⟨⟨n,h.symm⟩⟩

-- [proof->req~formalcd-integer-realization~1]
theorem image_inverse (r : Code U) (valid : r.Valid) {x : U} (h : r.InDomain x) :
    r.encode (r.decode x) = x := by
  rcases h with ⟨n,rfl⟩
  rw [valid.2]

-- [proof->req~formalcd-integer-realization~1]
def domainEquiv (r : Code U) : r.domain.Carrier ≃ Integer :=
  ⟨fun x => x.value.down,fun n => ⟨⟨n⟩⟩,by rintro ⟨⟨n⟩⟩; rfl,fun _ => rfl⟩

-- [proof->req~formalcd-integer-realization~1]
theorem objectEquiv_exact (r : Code U) (valid : r.Valid) (x : r.domain.Carrier) :
    (r.toOrdinary valid).objectEquiv
      ⟨r.domain.embed x,domain_exact r valid ▸ ⟨x,rfl⟩⟩ = toInt (r.domainEquiv x) := by
  change toInt (r.decode (r.encode x.value.down)) = toInt x.value.down
  rw [valid.2]

end Code

variable {U : Type u}

def singleton (x : U) : Vertex U := ⟨PUnit.{u+1},fun _ => x⟩
def encoded (r : Code U) (n : Integer) : Vertex U := singleton (r.encode n)

-- [proof->req~formalcd-integer-realization~1]
theorem singleton_extent (x : U) : (singleton x).extent = {x} := by
  ext y
  constructor
  · rintro ⟨_,rfl⟩; rfl
  · intro h
    exact ⟨⟨PUnit.unit⟩,(Set.mem_singleton_iff.mp h).symm⟩

-- [impl->req~formalcd-integer-realization~1]
structure Extracts (r : Code U) (values : Vertex U) (n : Integer) where
  first : Vertex.SameExtent values (encoded r n)
  second : Vertex.SameExtent values (encoded r n)

-- [proof->req~formalcd-integer-realization~1]
theorem extracts_exact (r : Code U) (values : Vertex U) (n : Integer) :
    Nonempty (Extracts r values n) ↔ values.extent = {r.encode n} := by
  constructor
  · rintro ⟨h⟩
    exact h.first.extent_eq.trans (singleton_extent _)
  · intro h
    let same := Vertex.sameExtentOfEq (h.trans (singleton_extent _).symm)
    exact ⟨⟨same,same⟩⟩

-- [impl->req~formalcd-integer-realization~1]
structure WellDefined (r : Code U) (values : Vertex U) where
  point : U
  first : Vertex.SameExtent values (singleton point)
  second : Vertex.SameExtent values (singleton point)
  domain : r.InDomain point

-- [proof->req~formalcd-integer-realization~1]
theorem wellDefined_exact (r : Code U) (valid : r.Valid) (values : Vertex U) :
    Nonempty (WellDefined r values) ↔ (r.toOrdinary valid).WellDefined values.extent := by
  constructor
  · rintro ⟨h⟩
    exact ⟨h.point,h.first.extent_eq.trans (singleton_extent _),
      (r.inDomain_exact valid h.point).mp ⟨h.domain⟩⟩
  · rintro ⟨x,hx,hd⟩
    let same := Vertex.sameExtentOfEq (hx.trans (singleton_extent _).symm)
    obtain ⟨member⟩ := (r.inDomain_exact valid x).mpr hd
    exact ⟨⟨x,same,same,member⟩⟩

-- [proof->req~formalcd-integer-realization~1]
theorem extracts_ordinary (r : Code U) (valid : r.Valid) (values : Vertex U) (n : Integer) :
    Nonempty (Extracts r values n) ↔ (r.toOrdinary valid).Extracts values.extent (toInt n) := by
  rw [extracts_exact]
  change values.extent = {r.encode n} ↔ values.extent = {r.encode (fromInt (toInt n))}
  rw [from_to]

-- [impl->req~formalcd-integer-realization~1]
def Result (r : Code U) (values : Vertex U) : Option Integer → Type u
  | none => WellDefined r values → Empty
  | some n => Extracts r values n

-- [proof->req~formalcd-integer-realization~1]
theorem result_exact (r : Code U) (valid : r.Valid) (values : Vertex U) (result : Option Integer) :
    Nonempty (Result r values result) ↔ (r.toOrdinary valid).extract values.extent = result.map toInt := by
  cases result with
  | some n => exact (extracts_ordinary r valid values n).trans ((r.toOrdinary valid).extract_eq_some_iff _ _).symm
  | none =>
    rw [Option.map_none,(r.toOrdinary valid).extract_none_iff,← wellDefined_exact r valid values]
    constructor
    · rintro ⟨h⟩ ⟨w⟩
      exact Empty.elim (h w)
    · intro h
      exact ⟨fun w => False.elim (h ⟨w⟩)⟩

-- [proof->req~formalcd-integer-realization~1]
theorem result_unique (r : Code U) (valid : r.Valid) (values : Vertex U)
    {a b : Option Integer} (ha : Result r values a) (hb : Result r values b) : a = b := by
  have same := ((result_exact r valid values a).mp ⟨ha⟩).symm.trans ((result_exact r valid values b).mp ⟨hb⟩)
  cases a <;> cases b <;> simp_all only [Option.map_none,Option.map_some,Option.some.injEq,reduceCtorEq]
  rename_i a b
  exact integerEquiv.injective same

-- [proof->req~formalcd-integer-realization~1]
theorem every_collection (r : Code U) (valid : r.Valid) (values : Set U) :
    ∃ result, Nonempty (Result r (Vertex.ofSubset values) result) := by
  refine ⟨((r.toOrdinary valid).extract values).map fromInt,?_⟩
  rw [result_exact r valid,Vertex.ofSubset_extent,Option.map_map]
  have h : toInt ∘ fromInt = id := funext integerEquiv.apply_symm_apply
  rw [h,Option.map_id]
  rfl

-- [proof->req~formalcd-integer-realization~1]
theorem extracts_unique (r : Code U) (valid : r.Valid) (values : Vertex U)
    {a b : Integer} (ha : Extracts r values a) (hb : Extracts r values b) : a = b :=
  integerEquiv.injective ((r.toOrdinary valid).extracts_unique
    ((extracts_ordinary r valid values a).mp ⟨ha⟩)
    ((extracts_ordinary r valid values b).mp ⟨hb⟩))

-- [proof->req~formalcd-integer-realization~1]
theorem wellDefined_iff (r : Code U) (valid : r.Valid) (values : Vertex U) :
    Nonempty (WellDefined r values) ↔ ∃ n, Nonempty (Extracts r values n) := by
  rw [wellDefined_exact r valid,(r.toOrdinary valid).wellDefined_iff]
  constructor
  · rintro ⟨n,h⟩
    refine ⟨fromInt n,(extracts_ordinary r valid values _).mpr ?_⟩
    simpa only [to_from] using h
  · rintro ⟨n,h⟩
    exact ⟨toInt n,(extracts_ordinary r valid values n).mp h⟩

-- [proof->req~formalcd-integer-realization~1]
theorem encoded_result (r : Code U) (n : Integer) :
    Nonempty (Result r (encoded r n) (some n)) :=
  ⟨⟨Vertex.SameExtent.refl _,Vertex.SameExtent.refl _⟩⟩

-- [proof->req~formalcd-integer-realization~1]
theorem empty_result (r : Code U) (valid : r.Valid) :
    Nonempty (Result r (Vertex.ofSubset ∅) none) := by
  rw [result_exact r valid,Vertex.ofSubset_extent]
  exact (r.toOrdinary valid).extract_empty

-- [proof->req~formalcd-integer-realization~1]
theorem multiple_result (r : Code U) (valid : r.Valid) (values : Vertex U)
    {x y : U} (hx : x ∈ values.extent) (hy : y ∈ values.extent) (hne : x ≠ y) :
    Nonempty (Result r values none) :=
  (result_exact r valid values none).mpr ((r.toOrdinary valid).extract_multiple hx hy hne)

-- [proof->req~formalcd-integer-realization~1]
theorem off_domain_result (r : Code U) (valid : r.Valid) {x : U}
    (absent : ¬ Nonempty (r.InDomain x)) : Nonempty (Result r (singleton x) none) := by
  rw [result_exact r valid,singleton_extent]
  exact (r.toOrdinary valid).extract_wrong_domain
    (fun h => absent ((r.inDomain_exact valid x).mpr h))

-- Public native results retain both admissions and the actual chosen result.
-- [impl->req~formalcd-integer-realization~1]
structure Extraction (r : Code U) (values : Vertex U) where
  realization : r.Live
  collection : values.Valid
  result : Option Integer
  proof : Result r values result

-- [proof->req~formalcd-integer-realization~1]
theorem Extraction.actual_result (r : Code U) (values : Vertex U)
    (value : Extraction r values) :
    (r.toOrdinary ((r.live_exact).mp ⟨value.realization⟩)).extract values.extent = value.result.map toInt :=
  (result_exact r _ values value.result).mp ⟨value.proof⟩

-- Mathematical existence does not assert an executable singleton-set decision.
-- [proof->req~formalcd-integer-realization~1]
theorem extraction_exists (r : Code U) (values : Vertex U) :
    Nonempty (Extraction r values) ↔ r.Valid ∧ values.Valid := by
  constructor
  · rintro ⟨h⟩
    exact ⟨r.live_exact.mp ⟨h.realization⟩,h.collection⟩
  · rintro ⟨valid,collection⟩
    obtain ⟨live⟩ := r.live_exact.mpr valid
    let result := ((r.toOrdinary valid).extract values.extent).map fromInt
    have proof : Nonempty (Result r values result) := by
      rw [result_exact r valid]
      dsimp [result]
      rw [Option.map_map]
      have h : toInt ∘ fromInt = id := funext integerEquiv.apply_symm_apply
      rw [h,Option.map_id]
      rfl
    obtain ⟨proof⟩ := proof
    exact ⟨⟨live,collection,result,proof⟩⟩

end FormalCD.BendInteger
