module

public import Clafer.BendConstraintSupport
public import Clafer.Constraints.Examples

/-!
# Resolved constraint support witnesses

Independent Lean witnesses mirroring `bend/Clafer/constraint_support/`:
the 5-vertex, 7-map resolved support over `Clafer.Examples.sample`, zero-map
integer-primitive support resolution, explicit inheritance and equal-ID
widening, repeated scope and binder-domain boundary positions, repeated map
references, negative rejections (non-inclusion widening, unrelated widening,
wrong arrow incidence, malformed integer origin), and the single-site inclusion
target mutation.
-/

@[expose] public section

namespace Clafer.BendConstraintSupportExamples
open DPGraph DPGraph.BendMorphism DPGraph.BendPredicateSignature
open FormalCD Clafer.Examples Clafer.BendConstraintSupport

noncomputable def ast : BendResolvedSyntax.AST :=
  BendResolvedSyntax.AST.encode sample

def v0 : Index 5 := .zero
def v1 : Index 5 := .next .zero
def v2 : Index 5 := .next (.next .zero)
def v3 : Index 5 := .next (.next (.next .zero))
def v4 : Index 5 := .next (.next (.next (.next .zero)))

def e0 : Index 7 := .zero
def e1 : Index 7 := .next .zero
def e2 : Index 7 := .next (.next .zero)
def e3 : Index 7 := .next (.next (.next .zero))
def e6 : Index 7 := .next (.next (.next (.next (.next (.next .zero)))))

def supportClasses : List ClassNode :=
  [⟨⟨0⟩, false⟩,
   ⟨⟨7⟩, false⟩,
   ⟨⟨6⟩, false⟩,
   ⟨⟨2⟩, false⟩,
   ⟨⟨2⟩, false⟩]

def mapsWithInclTarget (inclTarget : Index 5) : List (MapRef 5) :=
  [⟨⟨7⟩, .head, v0, v1, BendName.encode "derived"⟩,
   ⟨⟨7⟩, .dereference, v1, v3, BendName.encode "dref"⟩,
   ⟨⟨6⟩, .dereference, v2, v3, BendName.encode "dref"⟩,
   ⟨⟨7⟩, .inclusion, v1, inclTarget, BendName.encode ""⟩,
   ⟨⟨7⟩, .parent, v1, v0, BendName.encode "parent"⟩,
   ⟨⟨7⟩, .target, v0, v3, BendName.encode "target"⟩,
   ⟨⟨7⟩, .dereference, v1, v3, BendName.encode "dref"⟩]

-- [impl->req~clafer-core-support~1]
def support : Support where
  classes := supportClasses
  maps := mapsWithInclTarget v2
  context := v1

-- [impl->req~clafer-integer-extraction~1]
def intSupport : Support where
  classes := [⟨⟨7⟩, false⟩, ⟨⟨1⟩, true⟩]
  maps := []
  context := .zero

def badIntSupport : Support where
  classes := [⟨⟨7⟩, true⟩]
  maps := []
  context := .zero

-- [impl->req~clafer-core-binding~1]
def boundary : BendResolvedSyntax.Constraint where
  id := 21
  context := ⟨7⟩
  scope := [⟨2⟩, ⟨2⟩, ⟨6⟩, ⟨7⟩, ⟨0⟩]
  binders := []

def binderX : BendResolvedSyntax.Binder where
  id := ⟨10⟩
  name := BendName.encode "x"
  domain := [⟨2⟩, ⟨2⟩]

def externalBoundary : BendResolvedSyntax.Constraint where
  id := 21
  context := ⟨7⟩
  scope := [⟨2⟩, ⟨2⟩, ⟨6⟩, ⟨7⟩, ⟨0⟩]
  binders := [binderX]

-- [proof->req~clafer-core-support~1]
theorem support_shape_valid : Nonempty (Code.id support.graph).Realization :=
  ⟨support.shapeRealization⟩

-- [proof->req~clafer-core-support~1]
theorem support_decode_eq : support.decode = Clafer.Constraints.Examples.support := by
  have henc : Support.encode Clafer.Constraints.Examples.support = support := by
    apply Support.ext' (by decide)
    · rfl
    · rfl
  rw [← henc, Support.decode_encode]

-- [proof->req~clafer-core-support~1]
theorem support_resolved : Nonempty (Resolved ast support) := by
  rw [resolved_exact, ast, BendResolvedSyntax.AST.decode_encode, support_decode_eq]
  exact Clafer.Constraints.Examples.support_resolved

-- [proof->req~clafer-integer-extraction~1]
theorem intSupport_resolved : Nonempty (Resolved ast intSupport) := by
  rw [resolved_exact, ast, BendResolvedSyntax.AST.decode_encode]
  refine ⟨?_, ?_, ?_⟩
  · intro v
    fin_cases v <;>
      simp [Support.decode, intSupport, Support.classId, Support.nodeAt,
        AST.Known, sample_entries, derivedDecl, intDecl]
  · intro e
    exact Fin.elim0 e
  · intro v hv
    fin_cases v
    · simp [Support.decode, intSupport, Support.isInteger, Support.nodeAt] at hv
    · simp [Support.decode, intSupport, Support.classId, Support.nodeAt,
        sample_entries, intDecl]

def inheritedWiden : Widen support v1 v2 :=
  .inclusion e3 rfl rfl rfl

-- [proof->req~clafer-core-typing~1]
def duplicateIdWiden : Widen support v3 v4 :=
  .same rfl

-- [proof->req~clafer-core-support~1]
theorem widening_follows_super : Nonempty (Extends ast ⟨7⟩ ⟨6⟩) := by
  obtain ⟨res⟩ := support_resolved
  exact ⟨inheritedWiden.resolved res⟩

def scopeOccurrences : AllD (VertexFor support) boundary.scope :=
  .cons ⟨v3, rfl⟩
    (.cons ⟨v4, rfl⟩
      (.cons ⟨v2, rfl⟩
        (.cons ⟨v1, rfl⟩
          (.cons ⟨v0, rfl⟩ .nil))))

-- [impl->req~clafer-core-binding~1]
def boundaryValid : Boundary support boundary where
  context_eq := rfl
  occurrences := scopeOccurrences
  domains := .nil

-- [impl->req~clafer-core-binding~1]
def externalBoundaryValid : Boundary support externalBoundary where
  context_eq := rfl
  occurrences := scopeOccurrences
  domains := .cons (.cons ⟨v3, rfl⟩ (.cons ⟨v4, rfl⟩ .nil)) .nil

-- [proof->req~clafer-core-binding~1]
theorem repeated_scope_retained :
    boundaryValid.occurrence .zero ≠ boundaryValid.occurrence (.next .zero) ∧
    support.classId (boundaryValid.occurrence .zero) =
      support.classId (boundaryValid.occurrence (.next .zero)) := by
  refine ⟨?_, rfl⟩
  intro h
  cases h

-- [proof->req~clafer-core-binding~1]
theorem repeated_domain_retained :
    externalBoundaryValid.domain .zero .zero ≠
      externalBoundaryValid.domain .zero (.next .zero) ∧
    support.classId (externalBoundaryValid.domain .zero .zero) =
      support.classId (externalBoundaryValid.domain .zero (.next .zero)) := by
  refine ⟨?_, rfl⟩
  intro h
  cases h

-- [proof->req~clafer-core-support~1]
theorem repeated_maps_retained :
    support.mapRef e1 = support.mapRef e6 ∧ e1 ≠ e6 := by
  refine ⟨rfl, ?_⟩
  intro h
  have hv := congrArg indexValue h
  revert hv
  decide

-- [proof->req~clafer-core-typing~1]
theorem non_inclusion_cannot_widen : support.mapKind e1 ≠ .inclusion := by
  decide

private theorem sample_derived_chain_inv :
    ∀ x y, Clafer.Constraints.DirectSuper sample x y →
      (x = ⟨7⟩ ∨ x = ⟨6⟩) → (y = ⟨7⟩ ∨ y = ⟨6⟩) := by
  rintro x y ⟨d, hd, rfl, hsup⟩ hx
  simp only [sample_entries, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [rootDecl, intDecl, basicDecl, setDecl, bagDecl, derivedDecl,
      abstractDecl, abstractChild, abstractRefDecl]

-- [proof->req~clafer-core-support~1]
theorem unrelated_widening_rejected : ¬ Nonempty (Widen support v1 v0) := by
  rintro ⟨w⟩
  obtain ⟨res⟩ := support_resolved
  have ext : Clafer.Constraints.Extends sample ⟨7⟩ ⟨0⟩ := by
    have he := (extends_exact ast (support.classId v1) (support.classId v0)).mp ⟨w.resolved res⟩
    simpa [ast, BendResolvedSyntax.AST.decode_encode, support, supportClasses,
      Support.classId, Support.nodeAt, listAt, v1, v0] using he
  have hinv := ext.preserves sample_derived_chain_inv (Or.inl rfl)
  rcases hinv with h | h <;> cases h

-- [proof->req~clafer-core-support~1]
theorem wrong_map_incidence_rejected : ¬ Nonempty (support.Arrow v0 v2) := by
  rintro ⟨⟨e, hs, ht⟩⟩
  have hcheck : ∀ e : Index 7,
      ¬ ((support.mapSource e = v0) ∧ (support.mapTarget e = v2)) := by
    intro e ⟨h1, h2⟩
    rcases e with _ | e
    · cases h2
    · rcases e with _ | e
      · cases h1
      · rcases e with _ | e
        · cases h1
        · rcases e with _ | e
          · cases h1
          · rcases e with _ | e
            · cases h1
            · rcases e with _ | e
              · cases h2
              · rcases e with _ | e
                · cases h1
                · nomatch e
  exact hcheck e ⟨hs, ht⟩

-- [proof->req~clafer-integer-extraction~1]
theorem bad_integer_origin_rejected : ¬ Nonempty (Resolved ast badIntSupport) := by
  rw [resolved_exact, ast, BendResolvedSyntax.AST.decode_encode]
  intro h
  obtain ⟨d, hd, hid, horig⟩ := h.integers ⟨0, by decide⟩ rfl
  simp only [sample_entries, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Support.decode, badIntSupport, Support.classId, Support.nodeAt,
      rootDecl, intDecl, basicDecl, setDecl, bagDecl, derivedDecl,
      abstractDecl, abstractChild, abstractRefDecl]

namespace Candidate

def inclusionTargetAt (keep : Bool) : Index 5 :=
  if keep then v2 else v0

def supportAt (keep : Bool) : Support where
  classes := supportClasses
  maps := mapsWithInclTarget (inclusionTargetAt keep)
  context := v1

-- [proof->req~clafer-core-support~1]
theorem shape_valid_at (keep : Bool) : Nonempty (Code.id (supportAt keep).graph).Realization :=
  ⟨(supportAt keep).shapeRealization⟩

-- [proof->req~clafer-core-support~1]
theorem original_exact : supportAt true = support := rfl

-- [proof->req~clafer-core-support~1]
theorem mutated_resolution_rejected : ¬ Nonempty (Resolved ast (supportAt false)) := by
  rw [resolved_exact, ast, BendResolvedSyntax.AST.decode_encode]
  intro h
  obtain ⟨d, hd, howner, hend⟩ := h.maps ⟨3, by decide⟩
  simp only [sample_entries, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [Support.decode, MapRef.decode, supportAt, inclusionTargetAt, supportClasses,
      mapsWithInclTarget, Support.mapRef, Support.classId, Support.nodeAt, listAt,
      v0, v1, v2, v3, rootDecl, intDecl, basicDecl, setDecl, bagDecl, derivedDecl,
      abstractDecl, abstractChild, abstractRefDecl]

end Candidate

def vertex5Value : Index 5 → Nat
  | .zero => 0
  | .next .zero => 1
  | .next (.next .zero) => 2
  | .next (.next (.next .zero)) => 3
  | .next (.next (.next (.next .zero))) => 4

theorem vertex5Value_exact (v : Index 5) : vertex5Value v = indexValue v := by
  rcases v with _ | v
  · rfl
  · rcases v with _ | v
    · rfl
    · rcases v with _ | v
      · rfl
      · rcases v with _ | v
        · rfl
        · rcases v with _ | v
          · rfl
          · nomatch v

def observedMap3Target (s : Support) (h : s.classCount = 5) : Nat :=
  match s.maps[3]? with
  | some r => vertex5Value (h ▸ r.target)
  | none => 0

theorem candidate_observedMap3Target_exact (keep : Bool) :
    observedMap3Target (Candidate.supportAt keep) rfl =
      indexValue ((Candidate.supportAt keep).mapTarget e3) := by
  cases keep <;> rfl

def accepted {P : Prop} (_ : P) : Nat := 1
def rejected {P : Prop} (_ : ¬ P) : Nat := 0

-- [itest->req~clafer-constraint-boundary~1]
-- [itest->req~clafer-integer-extraction~1]
def observations (keep : Bool) : List Nat :=
  [accepted support_shape_valid,
   accepted support_resolved,
   support.classCount,
   support.mapCount,
   intSupport.mapCount,
   accepted intSupport_resolved,
   accepted widening_follows_super,
   accepted repeated_scope_retained,
   accepted repeated_maps_retained,
   rejected non_inclusion_cannot_widen,
   rejected unrelated_widening_rejected,
   rejected wrong_map_incidence_rejected,
   rejected bad_integer_origin_rejected,
   observedMap3Target (Candidate.supportAt keep) rfl]

def observationValues (keep : Bool) : List Nat :=
  [1, 1, 5, 7, 0, 1, 1, 1, 1, 0, 0, 0, 0, if keep then 2 else 0]

-- [proof->req~clafer-core-support~1]
theorem observations_eq (keep : Bool) : observations keep = observationValues keep := by
  cases keep <;> rfl

-- [proof->req~clafer-core-support~1]
theorem original_observations :
    observations true = [1, 1, 5, 7, 0, 1, 1, 1, 1, 0, 0, 0, 0, 2] := rfl

-- [proof->req~clafer-core-support~1]
theorem mutated_observations :
    observations false = [1, 1, 5, 7, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0] := rfl

end Clafer.BendConstraintSupportExamples
