module

public import FormalCD.BendEffectiveSyntax
public import FormalCD.BendStructure
public import DPGraph.BendReferentImage
public import DPGraph.BendAmbientGraph

/-! Tagged syntax objects and the exact Figure 21c node extents.
SoSyM §6.1.3 and Appendix 2 Definition 8. The mathematical carriers retain
independent universes; native code uses the established single-universe interface.
Boolean certificate uniqueness is proved natively, not postulated as general
proof irrelevance. The reserved-name image is an explicit exact presentation,
whose existence for every registry follows from the existing image construction.
This models the representation, not a verified translation of Bend source. -/

@[expose] public section
universe v e f s p h z av ae
namespace FormalCD.BendTaggedExtents
open CategoryTheory DPGraph DPGraph.Predicates BendAmbientGraph BendReferentImage Metamodel

-- [impl->req~formalcd-metamodel-realization~1]
inductive Tagged (V : Type v) (E : Type e) (F : Type f) (S : Type s) : Type (max v e f s z)
  | vertex : V → Tagged V E F S
  | arrow : E → Tagged V E F S
  | formula : F → Tagged V E F S
  | symbol : S → Tagged V E F S
  | text : BendName.Name → Tagged V E F S

abbrev Ambient (V : Type v) (E : Type e) (F : Type f) (S : Type s) (_Id : Type p) (_H : Type h) :=
  Tagged.{v,e,f,s,max p h} V E F S

-- These are tests of the source's explicit finite metadata tags, not decisions
-- about arbitrary source sets, formula membership or registry-name images.
def annotated {Id : Type p} : Option Id → Bool
  | none => false
  | some _ => true

def inclusion : MapMode → Bool
  | .inclusion => true
  | _ => false

def singleton : PredefinedKind → Bool
  | .singleton => true
  | .primitive => false

def primitive : PredefinedKind → Bool
  | .singleton => false
  | .primitive => true

def kindAt {Id : Type p} (kind : Id → PredefinedKind) (test : PredefinedKind → Bool) : Option Id → Bool
  | none => false
  | some i => test (kind i)

variable {V : Type v} {E : Type e} {F : Type f} {S : Type s} {Id : Type p} {H : Type h}
  (registry : BendStructure.Registry Id) (annotation : V → Option Id) (mode : E → MapMode)
  (image : Image Id BendName.Name H)

-- [impl->req~formalcd-metamodel-realization~1]
def Carrier : Node → Type (max v e f s p h)
  | .class => ULift.{max v e f s p h} V
  | .map => ULift.{max v e f s p h} E
  | .classifier => ULift.{max v e f s p h} (V ⊕ E)
  | .formula => ULift.{max v e f s p h} F
  | .signature => ULift.{max v e f s p h} S
  | .string => ULift.{max v e f s p h} BendName.Name
  | .predefStr => ULift.{max v e f s p h} H
  | .incl => ULift.{max v e f s p h} {e // inclusion (mode e) = true}
  | .predef => ULift.{max v e f s p h} {v // annotated (annotation v) = true}
  | .sing => ULift.{max v e f s p h} {v // kindAt registry.kind singleton (annotation v) = true}
  | .dom => ULift.{max v e f s p h} {v // kindAt registry.kind primitive (annotation v) = true}

-- [impl->req~formalcd-metamodel-realization~1]
def embed : (n : Node) → Carrier (F := F) (S := S) (H := H) registry annotation mode n → Ambient V E F S Id H
  | .class, x => .vertex x.down
  | .map, x => .arrow x.down
  | .classifier, x => match x.down with
    | .inl v => .vertex v
    | .inr e => .arrow e
  | .formula, x => .formula x.down
  | .signature, x => .symbol x.down
  | .string, x => .text x.down
  | .predefStr, x => .text (image.referent x.down)
  | .incl, x => .arrow x.down.val
  | .predef, x => .vertex x.down.val
  | .sing, x => .vertex x.down.val
  | .dom, x => .vertex x.down.val

-- [impl->req~setmap-semantic-graph~1]
def vertex (n : Node) : Vertex (Ambient V E F S Id H) :=
  ⟨Carrier registry annotation mode n,embed registry annotation mode image n⟩

-- [proof->req~setmap-semantic-graph~1]
theorem embed_injective (valid : image.Valid registry.name) (n : Node) :
    Function.Injective (embed (F := F) (S := S) registry annotation mode image n) := by
  cases n <;> rintro ⟨x⟩ ⟨y⟩ same
  case classifier => cases x <;> cases y <;> simp_all [embed] <;> rfl
  case predefStr => exact congrArg ULift.up (valid.injective (Tagged.text.inj same))
  case incl | predef | sing | dom =>
    apply congrArg ULift.up
    apply Subtype.ext
    simpa only [embed, Tagged.vertex.injEq, Tagged.arrow.injEq] using same
  all_goals exact congrArg ULift.up (by simpa only [embed, Tagged.vertex.injEq,
    Tagged.arrow.injEq, Tagged.formula.injEq, Tagged.symbol.injEq, Tagged.text.injEq] using same)

-- [proof->req~setmap-semantic-graph~1]
theorem vertex_valid (valid : image.Valid registry.name) (n : Node) :
    (vertex (F := F) (S := S) registry annotation mode image n).Valid := by
  rintro ⟨x⟩ ⟨y⟩ same
  congr 1
  exact embed_injective registry annotation mode image valid n same

-- A source-based description, independent of the carrier implementation.
def meaning : Node → Set (Ambient V E F S Id H)
  | .class => Set.range Tagged.vertex
  | .map => Set.range Tagged.arrow
  | .classifier => Set.range Tagged.vertex ∪ Set.range Tagged.arrow
  | .formula => Set.range Tagged.formula
  | .signature => Set.range Tagged.symbol
  | .string => Set.range Tagged.text
  | .predefStr => {x | ∃ i, Tagged.text (registry.name i) = x}
  | .incl => {x | ∃ e, mode e = .inclusion ∧ Tagged.arrow e = x}
  | .predef => {x | ∃ v i, annotation v = some i ∧ Tagged.vertex v = x}
  | .sing => {x | ∃ v i, annotation v = some i ∧ registry.kind i = .singleton ∧ Tagged.vertex v = x}
  | .dom => {x | ∃ v i, annotation v = some i ∧ registry.kind i = .primitive ∧ Tagged.vertex v = x}

@[simp] theorem annotated_true (a : Option Id) : annotated a = true ↔ ∃ i, a = some i := by cases a <;> simp [annotated]
@[simp] theorem inclusion_true (m : MapMode) : inclusion m = true ↔ m = .inclusion := by cases m <;> simp [inclusion]
@[simp] theorem singleton_true (k : PredefinedKind) : singleton k = true ↔ k = .singleton := by cases k <;> simp [singleton]
@[simp] theorem primitive_true (k : PredefinedKind) : primitive k = true ↔ k = .primitive := by cases k <;> simp [primitive]
@[simp] theorem singleton_at_true (a : Option Id) : kindAt registry.kind singleton a = true ↔ ∃ i, a = some i ∧ registry.kind i = .singleton := by cases a <;> simp [kindAt]
@[simp] theorem primitive_at_true (a : Option Id) : kindAt registry.kind primitive a = true ↔ ∃ i, a = some i ∧ registry.kind i = .primitive := by cases a <;> simp [kindAt]

-- [proof->req~formalcd-metamodel-realization~1]
theorem extent_exact (valid : image.Valid registry.name) (n : Node) :
    (vertex (F := F) (S := S) registry annotation mode image n).extent = meaning registry annotation mode n := by
  have raw_range : (vertex (F := F) (S := S) registry annotation mode image n).extent =
      Set.range (embed registry annotation mode image n) := by
    ext x
    constructor
    · rintro ⟨⟨a⟩,ha⟩; exact ⟨a,ha⟩
    · rintro ⟨a,ha⟩; exact ⟨⟨a⟩,ha⟩
  rw [raw_range]
  ext x
  cases n
  case classifier =>
    constructor
    · rintro ⟨⟨a | a⟩,rfl⟩
      · exact Or.inl ⟨a,rfl⟩
      · exact Or.inr ⟨a,rfl⟩
    · rintro (⟨a,rfl⟩ | ⟨a,rfl⟩)
      · exact ⟨⟨Sum.inl a⟩,rfl⟩
      · exact ⟨⟨Sum.inr a⟩,rfl⟩
  case incl =>
    constructor
    · rintro ⟨⟨⟨a,ha⟩⟩,rfl⟩
      exact ⟨a,(inclusion_true _).mp ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨⟨a,(inclusion_true _).mpr ha⟩⟩,rfl⟩
  case predef =>
    constructor
    · rintro ⟨⟨⟨a,ha⟩⟩,rfl⟩
      obtain ⟨i,hi⟩ := (annotated_true _).mp ha
      exact ⟨a,i,hi,rfl⟩
    · rintro ⟨a,i,hi,rfl⟩
      exact ⟨⟨⟨a,(annotated_true _).mpr ⟨i,hi⟩⟩⟩,rfl⟩
  case sing =>
    constructor
    · rintro ⟨⟨⟨a,ha⟩⟩,rfl⟩
      obtain ⟨i,hi,hk⟩ := (singleton_at_true registry _).mp ha
      exact ⟨a,i,hi,hk,rfl⟩
    · rintro ⟨a,i,hi,hk,rfl⟩
      exact ⟨⟨⟨a,(singleton_at_true registry _).mpr ⟨i,hi,hk⟩⟩⟩,rfl⟩
  case dom =>
    constructor
    · rintro ⟨⟨⟨a,ha⟩⟩,rfl⟩
      obtain ⟨i,hi,hk⟩ := (primitive_at_true registry _).mp ha
      exact ⟨a,i,hi,hk,rfl⟩
    · rintro ⟨a,i,hi,hk,rfl⟩
      exact ⟨⟨⟨a,(primitive_at_true registry _).mpr ⟨i,hi,hk⟩⟩⟩,rfl⟩
  case predefStr =>
    constructor
    · rintro ⟨⟨a⟩,rfl⟩
      exact ⟨image.representative a,congrArg Tagged.text (Image.representative_spec valid a)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨⟨image.label i⟩,congrArg Tagged.text (valid.factor i)⟩
  all_goals
    constructor
    · rintro ⟨⟨a⟩,rfl⟩; exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩; exact ⟨⟨a⟩,rfl⟩

-- [proof->req~predicate-cover~1]
theorem classifier_cover : meaning (F := F) (S := S) (H := H) registry annotation mode .classifier =
    meaning registry annotation mode .class ∪ meaning registry annotation mode .map := rfl

-- [proof->req~predicate-disjointness~1]
theorem classifier_disjoint : Disjoint (meaning (F := F) (S := S) (H := H) registry annotation mode .class)
    (meaning registry annotation mode .map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨v,rfl⟩ ⟨e,he⟩
  cases he

-- [proof->req~predicate-cover~1]
theorem predefined_cover : meaning (F := F) (S := S) (H := H) registry annotation mode .predef =
    meaning registry annotation mode .sing ∪ meaning registry annotation mode .dom := by
  ext x
  constructor
  · rintro ⟨v,i,hi,rfl⟩
    cases hk : registry.kind i with
    | singleton => exact Or.inl ⟨v,i,hi,hk,rfl⟩
    | primitive => exact Or.inr ⟨v,i,hi,hk,rfl⟩
  · rintro (⟨v,i,hi,_,rfl⟩ | ⟨v,i,hi,_,rfl⟩) <;> exact ⟨v,i,hi,rfl⟩

-- [proof->req~predicate-disjointness~1]
theorem predefined_disjoint : Disjoint (meaning (F := F) (S := S) (H := H) registry annotation mode .sing)
    (meaning registry annotation mode .dom) := by
  rw [Set.disjoint_left]
  rintro _ ⟨v,i,hi,hk,rfl⟩ ⟨w,j,hj,hl,he⟩
  have hw : w = v := Tagged.vertex.inj he
  subst w
  have hij : i = j := Option.some.inj (hi.symm.trans hj)
  subst j
  cases hk.symm.trans hl

-- [proof->req~formalcd-naming~1]
theorem duplicate_names (valid : image.Valid registry.name) (i j : Id) :
    image.label i = image.label j ↔ BendName.Same (registry.name i) (registry.name j) := by
  rw [Image.label_eq_iff valid, BendName.same_exact]
  constructor
  · exact congrArg BendName.decode
  · intro same
    simpa only [BendName.encode_decode] using congrArg BendName.encode same

@[simp] theorem encode_eq_iff (s : String) (n : BendName.Name) :
    BendName.encode s = n ↔ s = BendName.decode n := by
  constructor
  · intro same; rw [← same, BendName.decode_encode]
  · intro same; rw [same, BendName.encode_decode]

section Source
variable {Voc : Vocabulary.{s,av,ae}} {R : Registry.{p}}
  (D : CDOver.{s,av,ae,p,v,e} Voc R)
  {F : Type f} {H : Type h}

abbrev SourceAmbient := Ambient D.carrier (ArrowData D.carrier) F Voc.signature.Symbol R.Id H

def toOriginal (bank : F ≃ Metamodel.Realization.Declared D) :
    SourceAmbient (F := F) (H := H) D → Metamodel.Realization.Ambient D
  | .vertex v => .vertex v
  | .arrow e => .arrow e
  | .formula f => .formula (bank f)
  | .symbol s => .symbol s
  | .text n => .text (BendName.decode n)

def fromOriginal (bank : F ≃ Metamodel.Realization.Declared D) :
    Metamodel.Realization.Ambient D → SourceAmbient (F := F) (H := H) D
  | .vertex v => .vertex v
  | .arrow e => .arrow e
  | .formula f => .formula (bank.symm f)
  | .symbol s => .symbol s
  | .text n => .text (BendName.encode n)

-- [proof->req~formalcd-metamodel-realization~1]
def ambientEquiv (bank : F ≃ Metamodel.Realization.Declared D) :
    SourceAmbient (F := F) (H := H) D ≃ Metamodel.Realization.Ambient D where
  toFun := toOriginal D bank
  invFun := fromOriginal D bank
  left_inv x := by cases x <;> simp [toOriginal,fromOriginal]
  right_inv x := by cases x <;> simp [toOriginal,fromOriginal]

-- [proof->req~formalcd-metamodel-realization~1]
theorem meaning_corresponds (bank : F ≃ Metamodel.Realization.Declared D) (n : Node)
    (x : SourceAmbient (F := F) (H := H) D) :
    x ∈ meaning (BendStructure.Registry.encode R) D.predefined (fun e : ArrowData D.carrier => D.mode e.2.2) n ↔
    toOriginal D bank x ∈ Metamodel.Realization.extent D n := by
  cases n <;> cases x <;>
    simp [meaning,toOriginal,Metamodel.Realization.extent,Metamodel.Realization.names,
      Metamodel.Realization.vertex,Metamodel.Realization.arrow,Metamodel.Realization.formula,
      Metamodel.Realization.symbol,Metamodel.Realization.text,BendStructure.Registry.encode,
      encode_eq_iff]
  case classifier.vertex | class.vertex | string.text | signature.symbol => exact ⟨_,rfl⟩
  case classifier.arrow a | map.arrow a => exact ⟨a.1,a.2.1,a.2.2,rfl⟩
  case incl.arrow =>
    constructor
    · rintro ⟨a,b,e,hm,he⟩
      exact ⟨a,b,e,hm,congrArg Metamodel.Realization.Ambient.arrow he⟩
    · rintro ⟨a,b,e,hm,he⟩
      exact ⟨a,b,e,hm,Metamodel.Realization.Ambient.arrow.inj he⟩
  case predef.vertex => intro i hi; exact ⟨_,rfl⟩
  case sing.vertex | dom.vertex => intro i hi hk; exact ⟨_,rfl⟩
  case formula.formula a => exact ⟨(bank a).val,(bank a).property,rfl⟩
  case predefStr.text a =>
    constructor
    · rintro ⟨i,hi⟩; exact ⟨i,congrArg Metamodel.Realization.Ambient.text hi⟩
    · rintro ⟨i,hi⟩; exact ⟨i,Metamodel.Realization.Ambient.text.inj hi⟩

-- [proof->req~formalcd-metamodel-realization~1]
theorem source_extents (bank : F ≃ Metamodel.Realization.Declared D)
    (image : Image R.Id BendName.Name H) (valid : image.Valid (BendStructure.Registry.encode R).name)
    (n : Node) (x : SourceAmbient (F := F) (H := H) D) :
    x ∈ (vertex (BendStructure.Registry.encode R) D.predefined (fun e : ArrowData D.carrier => D.mode e.2.2) image n).extent ↔
    (ambientEquiv D bank) x ∈ Metamodel.Realization.extent D n := by
  rw [extent_exact _ _ _ _ valid]
  exact meaning_corresponds D bank n x

-- The bank equivalence is derived from exact full-formula admission, not assumed
-- for a quotient that forgets isolated vertices or required effective defaults.
-- [proof->req~formalcd-formula-identity~1]
def exactAmbientEquiv
    {decode : F → BendFormulaIdentity.Original.Raw Voc.signature D.carrier}
    (bank : BendEffectiveSyntax.Exact D.declarations F decode) :
    SourceAmbient (F := F) (H := H) D ≃ Metamodel.Realization.Ambient D :=
  ambientEquiv D (BendEffectiveSyntax.bankEquiv bank)

-- [proof->req~formalcd-metamodel-realization~1]
theorem exact_source_extents
    {decode : F → BendFormulaIdentity.Original.Raw Voc.signature D.carrier}
    (bank : BendEffectiveSyntax.Exact D.declarations F decode)
    (image : Image R.Id BendName.Name H) (valid : image.Valid (BendStructure.Registry.encode R).name)
    (n : Node) (x : SourceAmbient (F := F) (H := H) D) :
    x ∈ (vertex (BendStructure.Registry.encode R) D.predefined
      (fun e : ArrowData D.carrier => D.mode e.2.2) image n).extent ↔
    exactAmbientEquiv D bank x ∈ Metamodel.Realization.extent D n :=
  source_extents D (BendEffectiveSyntax.bankEquiv bank) image valid n x

-- [proof->req~formalcd-realization-boundaries~1]
noncomputable def canonicalImage := Image.canonical (BendStructure.Registry.encode R).name

-- [proof->req~formalcd-metamodel-realization~1]
theorem every_source (n : Node) :
    (vertex (F := Metamodel.Realization.Declared D) (S := Voc.signature.Symbol)
      (BendStructure.Registry.encode R) D.predefined
      (fun e : ArrowData D.carrier => D.mode e.2.2) (canonicalImage (R := R)) n).Valid :=
  vertex_valid _ _ _ _ (Image.canonical_valid _) n

-- Registry images and live source metadata exist without finite, enumerable,
-- decidable-domain or target-model hypotheses; no new choice axiom is introduced.
-- [proof->req~formalcd-realization-boundaries~1]
theorem every_registry : Nonempty (Image.Live (BendStructure.Registry.encode R).name (canonicalImage (R := R))) :=
  Image.every_map _

end Source
end FormalCD.BendTaggedExtents
