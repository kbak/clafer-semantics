module

public import DPGraph.BendMorphism
public import DPGraph.SemanticsExamples

/-!
# Whole-model restriction in the total-edge presentation

SoSyM Appendix 2 (legacy B.5), satisfaction and Theorem 3, PDF p.31.
These arbitrary-domain correspondence theorems model the Bend representation;
they are not a verified translation of Bend source. Predicate membership and
certificates are ordinary mathematical propositions in this correspondence.
-/

@[expose] public section

universe s v e w f u g

namespace DPGraph.BendRestriction
open CategoryTheory BendMorphism

variable {S : Type s} {A : S → Graph.{v,e}} {G : Graph.{w,f}} {Ω : Graph.{u,g}}

/-- The represented set of declarations contains every full binding in the
supplied arbitrary set, with its original symbol. -/
abbrev diagramOf (P : (p : S) → Set (Map (A p) G)) : DPGraph (signatureOf A) where
  carrier := G.carrier
  declarations := {φ | ∃ b : Map (A φ.symbol) G, b.toPrefunctor = φ.binding ∧ b ∈ P φ.symbol}

-- [proof->req~dpgraph-interpretation~1]
theorem declared_exact (P : (p : S) → Set (Map (A p) G)) (p : S) (b : Map (A p) G) :
    (⟨p, b.toPrefunctor⟩ : Formula (signatureOf A) G.carrier) ∈ (diagramOf P).declarations ↔ b ∈ P p := by
  constructor
  · rintro ⟨c, h, hc⟩
    have hcb : c = b := Map.equivalence.injective h
    simpa only [hcb] using hc
  · intro hb
    exact ⟨b, rfl, hb⟩

/-- The raw-code quantification used by Bend: valid declared bindings must all
satisfy the meaning after composition with the model map. -/
-- [impl->req~dpgraph-interpretation~1]
def IsModel (I : Interpretation (signatureOf A) Ω.carrier)
    (P : (p : S) → Set (Map (A p) G)) (m : Map G Ω) : Prop :=
  ∀ p c (hc : c.Valid), representSet (P p) c →
    representSet {q : Map (A p) Ω | q.toPrefunctor ∈ I.meaning p}
      ((⟨c, hc⟩ : Map (A p) G).comp m).code

-- [proof->req~dpgraph-interpretation~1]
theorem isModel_exact (I : Interpretation (signatureOf A) Ω.carrier)
    (P : (p : S) → Set (Map (A p) G)) (m : Map G Ω) :
    IsModel I P m ↔ I.IsModel (diagramOf P) m.toPrefunctor := by
  constructor
  · intro h φ hφ
    obtain ⟨b, hb, hmem⟩ := hφ
    have hs := (satisfaction_exact A I φ.symbol b m).mp
      (h φ.symbol b.code b.valid ((representSet_exact _ _).mpr hmem))
    cases φ with
    | mk p binding =>
      change I.Satisfies (G := G.carrier) m.toPrefunctor ⟨p, binding⟩
      simpa only [hb] using hs
  · intro h p c hc hmem
    exact (satisfaction_exact A I p ⟨c, hc⟩ m).mpr
      (h ⟨p, Map.toPrefunctor ⟨c, hc⟩⟩
        ((declared_exact P p ⟨c, hc⟩).mpr ((representSet_exact _ _).mp hmem)))

/-- Whole-model satisfaction is independent of equivalent map descriptions. -/
-- [proof->req~dpgraph-interpretation~1]
theorem isModel_respects (I : Interpretation (signatureOf A) Ω.carrier)
    (P : (p : S) → Set (Map (A p) G)) (m n : Map G Ω) (h : Map.Same m n) :
    IsModel I P m ↔ IsModel I P n := by
  rw [(Map.same_iff_eq m n).mp h]

-- [impl->req~dpgraph-model-reduct~1]
abbrev Model (I : Interpretation (signatureOf A) Ω.carrier)
    (P : (p : S) → Set (Map (A p) G)) := {m : Map G Ω // IsModel I P m}

variable {I : Interpretation (signatureOf A) Ω.carrier} {P : (p : S) → Set (Map (A p) G)}

def toModel (m : Model I P) : I.Model (diagramOf P) :=
  ⟨m.val.toPrefunctor, (isModel_exact I P m.val).mp m.property⟩

def fromModel (m : I.Model (diagramOf P)) : Model I P :=
  ⟨Map.fromPrefunctor (G := G) (H := Ω) m.val, (isModel_exact I P _).mpr (by
    rw [Map.to_from (G := G) (H := Ω)]
    exact m.property)⟩

-- [proof->req~dpgraph-model-reduct~1]
def modelEquivalence : Model I P ≃ I.Model (diagramOf P) where
  toFun := toModel
  invFun := fromModel
  left_inv m := Subtype.ext (Map.from_to m.val)
  right_inv m := Subtype.ext (Map.to_from m.val)

theorem model_same_iff_eq (m n : Model I P) : Map.Same m.val n.val ↔ m = n := by
  constructor
  · intro h; exact Subtype.ext ((Map.same_iff_eq m.val n.val).mp h)
  · rintro rfl; exact (Map.same_iff_eq _ _).mpr rfl

variable {H : Graph} {Q : (p : S) → Set (Map (A p) H)}

/-- Restriction retains precisely the precomposed map. -/
def reduct (F : Hom (diagramOf P) (diagramOf Q)) (m : Model I Q) : Model I P :=
  ⟨(Map.fromPrefunctor (G := G) (H := H) F.toPrefunctor).comp m.val,
   (isModel_exact I P _).mpr (by
     rw [Map.to_comp, Map.to_from (G := G) (H := H)]
     exact
       I.isModel_reduct F m.val.toPrefunctor ((isModel_exact I Q m.val).mp m.property))⟩

-- [proof->req~dpgraph-model-reduct~1]
theorem reduct_exact (F : Hom (diagramOf P) (diagramOf Q)) (m : Model I Q) :
    toModel (reduct F m) = I.reduct F (toModel m) := by
  apply Subtype.ext
  change ((Map.fromPrefunctor (G := G) (H := H) F.toPrefunctor).comp m.val).toPrefunctor = _
  rw [Map.to_comp, Map.to_from (G := G) (H := H)]
  rfl

namespace Fixture
open DPGraph.Examples
attribute [local instance 2000] DPGraph.Examples.vertexQuiver

/-- Observe the total arrow identity of the existing dependent-arrow example. -/
def arrowValue {x y : Vertex} (a : x ⟶ y) : Bool := by
  cases x <;> cases y
  all_goals first | exact a | exact PEmpty.elim a

/-- A pointwise illustrative meaning, not the paper's concrete span predicates. -/
def allTrue : Interpretation signature arity where
  meaning _ := {d | ∀ a : Bool, arrowValue (d.map (X := Vertex.source) (Y := Vertex.target) a) = true}

-- [impl->req~dpgraph-semantics-examples~1]
def targetModel : allTrue.Model targetGraph :=
  ⟨swap, by
    intro φ hφ
    have h : φ = targetFormula := hφ
    subst φ
    intro a
    rfl⟩

def finalModel : allTrue.Model finalGraph :=
  ⟨Prefunctor.id arity, by
    intro φ hφ
    have h : φ = finalFormula := hφ
    subst φ
    intro a
    rfl⟩

def restricted := allTrue.reduct collapseHom targetModel

def composed := allTrue.reduct (collapseHom.comp swapHom) finalModel

def twice := allTrue.reduct collapseHom (allTrue.reduct swapHom finalModel)

-- [proof->req~dpgraph-semantics-examples~1]
theorem composition_agrees : composed = twice := allTrue.reduct_comp _ _ _

theorem identity_agrees : allTrue.reduct (Hom.id targetGraph) targetModel = targetModel :=
  allTrue.reduct_id _

theorem identity_fails : ¬ allTrue.IsModel sourceGraph (Prefunctor.id arity) := by
  intro h
  have bad := h sourceFormula source_declared false
  exact Bool.noConfusion bad

theorem bare_graph_map_fails : ¬ allTrue.IsModel sourceGraph ((Prefunctor.id arity).comp swap) := by
  intro h
  have bad := h sourceFormula source_declared true
  exact Bool.noConfusion bad

theorem not_reflected :
    allTrue.IsModel undeclaredGraph (SemanticsExamples.inclusion.toPrefunctor.comp (Prefunctor.id arity)) ∧
      ¬ allTrue.IsModel sourceGraph (Prefunctor.id arity) :=
  ⟨by intro _ h; exact False.elim h, identity_fails⟩

def boolTag (b : Bool) : Nat := if b then 1 else 0
def vertexTag : Vertex → Nat
  | .source => 0
  | .target => 1
  | .isolated => 2

def finiteObservations : List Nat :=
  [boolTag (arrowValue (restricted.val.map firstArrow)), boolTag (arrowValue (restricted.val.map secondArrow)),
   vertexTag (restricted.val.obj .isolated), boolTag (arrowValue (composed.val.map firstArrow)),
   boolTag (arrowValue (twice.val.map secondArrow)), boolTag (arrowValue ((swap.comp collapse).map firstArrow))]

end Fixture

namespace Infinite
open BendMorphism.Fixture

def embed : Map target source :=
  ⟨⟨fun n => n, fun _ => true⟩, fun _ => rfl, fun _ => rfl⟩

def allTrue : Interpretation signature source.carrier where
  meaning _ := {d | ∀ a : Bool,
    (d.map (X := (0 : Nat)) (Y := (1 : Nat)) ⟨a, rfl, rfl⟩).val = true}

def targetModel : allTrue.Model (destination true) :=
  ⟨embed.toPrefunctor, by
    intro φ hφ
    have h : φ = targetFormula := hφ
    subst φ
    intro a
    rfl⟩

def restricted := allTrue.reduct morphism targetModel

-- [proof->req~dpgraph-semantics-examples~1]
theorem infinite_vertices (n : Nat) : restricted.val.obj n = n := rfl

end Infinite
end DPGraph.BendRestriction
