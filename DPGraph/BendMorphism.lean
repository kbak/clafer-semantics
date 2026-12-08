module

public import DPGraph.Semantics

/-!
# Semantic equality of total-edge presentations

SoSyM Appendix 2 Definitions 6–10 and satisfaction preceding Theorem 3.
This is a mathematical model of the Bend representation, over arbitrary carrier
universes. It proves that pointwise equality and live realization certificates
retain the ordinary graph-map meaning, and that every declaration/meaning set
can be represented. It is not a verified translation of Bend source into Lean.
-/

@[expose] public section

universe s v e w f u g

namespace DPGraph.BendMorphism
open CategoryTheory

-- [impl->req~dpgraph-core~1]
structure Graph where
  Vertex : Type v
  Edge : Type e
  source : Edge → Vertex
  target : Edge → Vertex

namespace Graph

instance quiver (G : Graph.{v,e}) : Quiver.{e} G.Vertex :=
  ⟨fun x y => {a : G.Edge // G.source a = x ∧ G.target a = y}⟩

def carrier (G : Graph.{v,e}) : Quiv.{e,v} :=
  ⟨G.Vertex, ⟨fun x y => {a : G.Edge // G.source a = x ∧ G.target a = y}⟩⟩

end Graph

structure Code (G : Graph.{v,e}) (H : Graph.{w,f}) where
  vertex : G.Vertex → H.Vertex
  edge : G.Edge → H.Edge

namespace Code

variable {G : Graph.{v,e}} {H : Graph.{w,f}} {K : Graph.{u,g}}

def Same (a b : Code G H) : Prop :=
  (∀ x, a.vertex x = b.vertex x) ∧ (∀ e, a.edge e = b.edge e)

-- [proof->req~dpgraph-morphisms~1]
theorem same_iff_eq (a b : Code G H) : Same a b ↔ a = b := by
  constructor
  · rintro ⟨hv, he⟩
    cases a
    cases b
    cases funext hv
    cases funext he
    rfl
  · rintro rfl
    exact ⟨fun _ => rfl, fun _ => rfl⟩

def Valid (c : Code G H) : Prop :=
  (∀ e, H.source (c.edge e) = c.vertex (G.source e)) ∧
  (∀ e, H.target (c.edge e) = c.vertex (G.target e))

/-- The live evaluator returns actual values and incidence evidence. -/
structure Realization (c : Code G H) where
  vertex : (x : G.Vertex) → {y : H.Vertex // y = c.vertex x}
  edge : (x : G.Edge) → {y : H.Edge // y = c.edge x ∧
    H.source y = c.vertex (G.source x) ∧ H.target y = c.vertex (G.target x)}

-- [proof->req~dpgraph-core~1]
theorem realization_iff_valid (c : Code G H) : Nonempty (Realization c) ↔ Valid c := by
  constructor
  · rintro ⟨r⟩
    constructor
    · intro e
      simpa only [(r.edge e).property.1] using (r.edge e).property.2.1
    · intro e
      simpa only [(r.edge e).property.1] using (r.edge e).property.2.2
  · intro hc
    exact ⟨⟨fun x => ⟨c.vertex x, rfl⟩,
      fun e => ⟨c.edge e, rfl, hc.1 e, hc.2 e⟩⟩⟩

def id (G : Graph.{v,e}) : Code G G := ⟨fun x => x, fun e => e⟩

def comp (a : Code G H) (b : Code H K) : Code G K :=
  ⟨b.vertex ∘ a.vertex, b.edge ∘ a.edge⟩

end Code

structure Map (G : Graph.{v,e}) (H : Graph.{w,f}) where
  code : Code G H
  valid : code.Valid

namespace Map

variable {G : Graph.{v,e}} {H : Graph.{w,f}} {K : Graph.{u,g}}

def Same (a b : Map G H) : Prop := a.code.Same b.code

-- [proof->req~dpgraph-morphisms~1]
theorem same_iff_eq (a b : Map G H) : Same a b ↔ a = b := by
  constructor
  · intro h
    have hc := (Code.same_iff_eq a.code b.code).mp h
    cases a
    cases b
    cases hc
    rfl
  · rintro rfl
    exact (Code.same_iff_eq _ _).mpr rfl

/-- A total-edge map gives the existing endpoint-indexed graph map. -/
def toPrefunctor (m : Map G H) : G.carrier ⥤q H.carrier where
  obj := m.code.vertex
  map e := ⟨m.code.edge e.val,
    (m.valid.1 e.val).trans (congrArg m.code.vertex e.property.1),
    (m.valid.2 e.val).trans (congrArg m.code.vertex e.property.2)⟩

/-- Every graph map supplies actions on all original vertices and edge identities. -/
def fromPrefunctor (m : G.carrier ⥤q H.carrier) : Map G H where
  code.vertex := m.obj
  code.edge e := (m.map (⟨e, rfl, rfl⟩ : (G.source e : G.carrier) ⟶ G.target e)).val
  valid := ⟨fun e => (m.map (⟨e, rfl, rfl⟩ : (G.source e : G.carrier) ⟶ G.target e)).property.1,
    fun e => (m.map (⟨e, rfl, rfl⟩ : (G.source e : G.carrier) ⟶ G.target e)).property.2⟩

-- [proof->req~dpgraph-core~1]
theorem from_to (m : Map G H) : fromPrefunctor m.toPrefunctor = m := by
  cases m
  rfl

theorem to_from (m : G.carrier ⥤q H.carrier) : (fromPrefunctor m).toPrefunctor = m := by
  apply Prefunctor.ext (F := (fromPrefunctor m).toPrefunctor) (G := m) (fun _ => rfl)
  intro x y e
  rcases e with ⟨e, hs, ht⟩
  cases hs
  cases ht
  rfl

/-- The presentation neither loses nor adds graph maps. -/
def equivalence : Map G H ≃ (G.carrier ⥤q H.carrier) where
  toFun := toPrefunctor
  invFun := fromPrefunctor
  left_inv := from_to
  right_inv := to_from

-- [proof->req~dpgraph-morphisms~1]
theorem same_iff_prefunctor (a b : Map G H) : Same a b ↔ a.toPrefunctor = b.toPrefunctor := by
  rw [same_iff_eq]
  exact equivalence.injective.eq_iff.symm

def id (G : Graph.{v,e}) : Map G G := ⟨Code.id G, fun _ => rfl, fun _ => rfl⟩

def comp (a : Map G H) (b : Map H K) : Map G K :=
  ⟨a.code.comp b.code,
   (fun e => (b.valid.1 (a.code.edge e)).trans (congrArg b.code.vertex (a.valid.1 e))),
   (fun e => (b.valid.2 (a.code.edge e)).trans (congrArg b.code.vertex (a.valid.2 e)))⟩

-- [proof->req~dpgraph-category~1]
theorem to_id : (id G).toPrefunctor = Prefunctor.id G.carrier := rfl

theorem to_comp (a : Map G H) (b : Map H K) :
    (a.comp b).toPrefunctor = a.toPrefunctor.comp b.toPrefunctor := rfl

end Map

/-- Respecting semantic equality imposes no extra condition on a mathematical set. -/
-- [proof->req~dpgraph-interpretation~1]
theorem every_predicate_respects {G : Graph.{v,e}} {H : Graph.{w,f}}
    (P : Code G H → Prop) {a b : Code G H} (h : a.Same b) : P a ↔ P b := by
  rw [(Code.same_iff_eq a b).mp h]

/-- An arbitrary set of valid maps has a predicate on descriptions; admission
still requires the separate live validity certificate. -/
def representSet {G : Graph.{v,e}} {H : Graph.{w,f}} (P : Set (Map G H)) : Code G H → Prop :=
  fun c => ∃ h : c.Valid, (⟨c, h⟩ : Map G H) ∈ P

-- [proof->req~dpgraph-core~1]
theorem representSet_exact {G : Graph.{v,e}} {H : Graph.{w,f}}
    (P : Set (Map G H)) (m : Map G H) : representSet P m.code ↔ m ∈ P := by
  constructor
  · rintro ⟨h, hm⟩
    exact hm
  · intro hm
    exact ⟨m.valid, hm⟩

/-- Full bindings and arbitrary meaning sets transport through the graph-map
bijection. This is exact set membership, not a finite comparison. -/
-- [proof->req~dpgraph-interpretation~1]
theorem interpretation_exact {A : Graph.{v,e}} {Ω : Graph.{w,f}}
    (meaning : Set (A.carrier ⥤q Ω.carrier)) (m : Map A Ω) :
    representSet {b | b.toPrefunctor ∈ meaning} m.code ↔ m.toPrefunctor ∈ meaning :=
  representSet_exact _ _

-- [proof->req~dpgraph-morphisms~1]
theorem preservation_exact {S : Type*} {A : S → Graph} {G : Graph} {H : Graph}
    (source : (p : S) → Set (Map (A p) G)) (target : (p : S) → Set (Map (A p) H))
    (m : Map G H) :
    (∀ p c (hc : Code.Valid c), representSet (source p) c →
      representSet (target p) ((⟨c, hc⟩ : Map (A p) G).comp m).code) ↔
    (∀ p b, b ∈ source p → b.comp m ∈ target p) := by
  constructor
  · intro h p b hb
    exact (representSet_exact _ _).mp (h p b.code b.valid ((representSet_exact _ _).mpr hb))
  · intro h p c hc hb
    exact (representSet_exact _ _).mpr (h p ⟨c, hc⟩ ((representSet_exact _ _).mp hb))

/-- The ordinary DPGraph signature on the presented arity graphs. -/
def signatureOf {S : Type s} (A : S → Graph.{v,e}) : Signature.{s,e,v} where
  Symbol := S
  arity p := (A p).carrier

-- [proof->req~dpgraph-interpretation~1]
theorem satisfaction_exact {S : Type s} (A : S → Graph.{v,e})
    {G : Graph.{w,f}} {Ω : Graph.{u,g}}
    (I : Interpretation (signatureOf A) Ω.carrier) (p : S)
    (b : Map (A p) G) (m : Map G Ω) :
    representSet {q : Map (A p) Ω | q.toPrefunctor ∈ I.meaning p} (b.comp m).code ↔
      I.Satisfies m.toPrefunctor ⟨p, b.toPrefunctor⟩ := by
  rw [representSet_exact]
  change (b.comp m).toPrefunctor ∈ I.meaning p ↔
    b.toPrefunctor.comp m.toPrefunctor ∈ I.meaning p
  rw [Map.to_comp]

namespace Fixture

def source : Graph where
  Vertex := Nat
  Edge := Bool
  source _ := 0
  target _ := 1

def target : Graph where
  Vertex := Nat
  Edge := Unit
  source _ := 0
  target _ := 1

def collapse : Map source target :=
  ⟨⟨fun n => n, fun _ => ()⟩, fun _ => rfl, fun _ => rfl⟩

def signature : DPGraph.Signature where
  Symbol := Unit
  arity _ := source.carrier

def sourceFormula : Formula signature source.carrier := ⟨(), Prefunctor.id source.carrier⟩
def targetFormula : Formula signature target.carrier := sourceFormula.translate collapse.toPrefunctor

def sourceDiagram : DPGraph signature := ⟨source.carrier, {sourceFormula}⟩
def destination (present : Bool) : DPGraph signature :=
  ⟨target.carrier, if present then {targetFormula} else ∅⟩

-- [utest->req~dpgraph-examples~1]
def morphism : DPGraph.Hom sourceDiagram (destination true) where
  toPrefunctor := collapse.toPrefunctor
  preserves := by
    intro φ hφ
    have h : φ = sourceFormula := hφ
    subst φ
    exact Set.mem_singleton _

theorem no_missing (m : DPGraph.Hom sourceDiagram (destination false)) : False :=
  m.preserves (f := sourceFormula) (Set.mem_singleton _)

def accepts (present : Bool) : Bool := present

theorem checker_exact (present : Bool) :
    accepts present = true ↔ Nonempty (DPGraph.Hom sourceDiagram (destination present)) := by
  cases present
  · constructor
    · intro h
      cases h
    · rintro ⟨m⟩
      exact (no_missing m).elim
  · exact ⟨fun _ => ⟨morphism⟩, fun _ => rfl⟩

def observations : List Nat :=
  [collapse.code.vertex (2 : Nat),
   (fun _ : Unit => 0) (collapse.code.edge false),
   (fun _ : Unit => 0) (collapse.code.edge true),
   if accepts false then 1 else 0, if accepts true then 1 else 0]

theorem witness : observations = [2, 0, 0, 0, 1] := rfl

theorem infinite_vertices (n : Nat) : collapse.code.vertex n = n := rfl

theorem parallel_distinct : (false : source.Edge) ≠ true := Bool.false_ne_true

theorem parallel_equal_images : collapse.code.edge false = collapse.code.edge true := rfl

end Fixture

namespace Graph

/-- Flatten every endpoint-indexed quiver, without finiteness or equality decisions. -/
def ofQuiver (Q : Quiv.{e,v}) : Graph.{v,max v e} where
  Vertex := Q
  Edge := Σ x : Q, Σ y : Q, x ⟶ y
  source e := e.1
  target e := e.2.1

def toOriginal (Q : Quiv.{e,v}) : (ofQuiver Q).carrier ⥤q Q where
  obj x := x
  map e := by
    rcases e with ⟨⟨x, y, e⟩, hs, ht⟩
    cases hs
    cases ht
    exact e

def fromOriginal (Q : Quiv.{e,v}) : Q ⥤q (ofQuiver Q).carrier where
  obj x := x
  map {x y} e := ⟨⟨x, y, e⟩, rfl, rfl⟩

-- [proof->req~dpgraph-core~1]
theorem original_roundtrip (Q : Quiv.{e,v}) :
    (fromOriginal Q).comp (toOriginal Q) = Prefunctor.id Q := rfl

theorem flattened_roundtrip (Q : Quiv.{e,v}) :
    (toOriginal Q).comp (fromOriginal Q) = Prefunctor.id (ofQuiver Q).carrier := by
  apply Prefunctor.ext
    (F := (toOriginal Q).comp (fromOriginal Q))
    (G := Prefunctor.id (ofQuiver Q).carrier) (fun _ => rfl)
  intro x y e
  rcases e with ⟨⟨a, b, e⟩, hs, ht⟩
  cases hs
  cases ht
  rfl

end Graph

end DPGraph.BendMorphism
