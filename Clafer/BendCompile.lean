module

public import Clafer.Compile.Basic
public import Clafer.BendCompileStructure
public import Clafer.BendCompileLocal
public import FormalCD.BendVocabulary

/-!
# Complete constraint bindings, combined formula bank and structural `Compile`

SoSyM §6.2.2–§6.2.4, Figure 23 and Tables 5–8 (see Appendix 5), mirroring
`bend/Clafer/compile_basic/`. Complete resolved support bindings into the
canonical role graph (retaining isolated vertices, repeated support class
occurrences, and repeated map references), the disjoint signature extension
indexed by attached constraint occurrence `ConstraintId a` (so repeated
boundary IDs stay distinct symbols), the combined local + constraint formula
bank, and the total structural `Compile` producing a certified `BendMCSFormulas.Model`
correspond constructively to `Clafer.Compile`.
-/

@[expose] public noncomputable section

namespace Clafer.BendCompile
open CategoryTheory DPGraph DPGraph.BendMorphism DPGraph.BendPredicateSignature
open FormalCD FormalCD.BendName FormalCD.BendVocabulary
open Clafer.BendConstraintSupport Clafer.BendConstraintTyping
open Clafer.BendShapeRoles Clafer.BendMCSFamilies Clafer.BendMCSLabels
open Clafer.BendMCSFormulas Clafer.BendCompileLocal Clafer.BendCompileStructure

/-! ## Complete constraint bindings (`Binding.bend`) -/

def supportAt {a : BendResolvedSyntax.AST} (att : Attachments a) (q : ConstraintId a) :
    BendConstraintSupport.Support :=
  (constraintAt att q).support

def resolvedAt {a : BendResolvedSyntax.AST} (att : Attachments a) (q : ConstraintId a) :
    Resolved a (supportAt att q) :=
  (attachmentAt att q).resolved

def boundaryAt {a : BendResolvedSyntax.AST} (att : Attachments a) (q : ConstraintId a) :
    Boundary (supportAt att q) (boundary a q) :=
  (attachmentAt att q).boundary

-- [impl->req~clafer-compile-formulas~1]
def vertex {a : BendResolvedSyntax.AST} (att : Attachments a) (q : ConstraintId a)
    (v : (supportAt att q).Vertex) : Occ a :=
  resolve a ((supportAt att q).classId v) ((resolvedAt att q).classKnown v)

-- [proof->req~clafer-compile-formulas~1]
@[simp] theorem vertex_id {a : BendResolvedSyntax.AST} (att : Attachments a)
    (q : ConstraintId a) (v : (supportAt att q).Vertex) :
    sourceId a (vertex att q v) = (supportAt att q).classId v :=
  resolve_id a _ _

theorem compile_resolve_congr {a' : Clafer.AST} {id₁ id₂ : DeclId} (hid : id₁ = id₂)
    (h₁ : a'.Known id₁) (h₂ : a'.Known id₂) :
    Clafer.Compile.resolve a' id₁ h₁ = Clafer.Compile.resolve a' id₂ h₂ := by
  subst hid
  rfl

theorem support_classCount_decode_eq {a : BendResolvedSyntax.AST} (inp : Input a)
    (q : ConstraintId a) :
    (supportAt inp.attachments q).classCount =
      (Clafer.Compile.support (decodeInput inp) q.decode).classCount := by
  change (supportAt inp.attachments q).classCount =
    (supportAt inp.attachments (ConstraintId.encode q.decode)).classCount
  rw [ConstraintId.encode_decode]

theorem vertex_decode_eq {a : BendResolvedSyntax.AST} (inp : Input a)
    (q : ConstraintId a) (v : (supportAt inp.attachments q).Vertex) :
    occToDecode a (vertex inp.attachments q v) =
      Clafer.Compile.vertex (decodeInput inp) q.decode
        ((indexToFin v).cast (support_classCount_decode_eq inp q)) := by
  unfold vertex Clafer.Compile.vertex
  rw [resolve_decode_eq]
  have hid : (Clafer.Compile.support (decodeInput inp) q.decode).classId
      ((indexToFin v).cast (support_classCount_decode_eq inp q)) =
      (supportAt inp.attachments q).classId v := by
    have hq : ConstraintId.encode q.decode = q := ConstraintId.encode_decode q
    have hfn : ∀ (qe : ConstraintId a) (he : qe = q),
        (supportAt inp.attachments qe).classId
          (indexOfFin ((indexToFin v).cast (by rw [he]))) =
          (supportAt inp.attachments q).classId v := by
      intro qe he
      subst he
      simp
    exact hfn (ConstraintId.encode q.decode) hq
  exact compile_resolve_congr hid.symm _ _

def mapOwner {a : BendResolvedSyntax.AST} (att : Attachments a) (q : ConstraintId a)
    (e : (supportAt att q).Edge) : Occ a :=
  resolve a ((supportAt att q).mapOwner e) ((resolvedAt att q).mapOwnerKnown e)

@[simp] theorem mapOwner_id {a : BendResolvedSyntax.AST} (att : Attachments a)
    (q : ConstraintId a) (e : (supportAt att q).Edge) :
    sourceId a (mapOwner att q e) = (supportAt att q).mapOwner e :=
  resolve_id a _ _

-- [proof->req~clafer-compile-formulas~1]
theorem map_spec {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (att : Attachments a) (q : ConstraintId a) (e : (supportAt att q).Edge) :
    KindEndpoints a (supportAt att q) (mapOwner att q e)
      ((supportAt att q).mapRef e) := by
  let mr := (resolvedAt att q).mapResolved e
  have heq : mapOwner att q e = mr.atIdx := by
    apply sourceId_injective valid
    exact (mapOwner_id att q e).trans mr.owner_eq.symm
  rw [heq]
  exact mr.endpoints

def headSelectedFor {C : Type} (f : BendMCSFamilies.Code C) (c : C) :
    (m : Option C) → (y : C) → m = some y → Selected f c m
  | none, _, h => nomatch h
  | some _, _, _ => .head

theorem headSelectedFor_source {C : Type} (f : BendMCSFamilies.Code C) (c y : C)
    (m : Option C) (hm : m = some y) :
    (BendMCSFamilies.canonical f).sourceSelected c m
      (headSelectedFor f c m y hm) = c := by
  cases hm
  rfl

theorem headSelectedFor_target {C : Type} (f : BendMCSFamilies.Code C) (c y : C)
    (m : Option C) (hm : m = some y) :
    (BendMCSFamilies.canonical f).targetSelected c m
      (headSelectedFor f c m y hm) = y := by
  cases hm
  rfl

theorem family_reference_target_of_decl {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback c y : Occ a)
    (ht : (listAt a.entries c).declaration.reference.target = some (sourceId a y)) :
    ((familyCode a rootFallback).rows c).reference.target = some y := by
  have hw : a.decode.WellFormed := (BendInputValidity.native_exact a).mp ⟨valid⟩
  have hnodup : (a.entries.map (fun x => x.declaration.id)).Nodup := by
    have hmap : a.entries.map (fun x => x.declaration.id) =
        a.decode.entries.map (fun x => x.declaration.id) := by
      rw [← a.entries_exact, List.map_map]
      rfl
    rw [hmap]
    exact hw.unique_ids
  change (reference a c (listAt a.entries c).declaration.reference).target = some y
  cases hr : (listAt a.entries c).declaration.reference with
  | basic =>
    rw [hr] at ht
    cases ht
  | set id =>
    rw [hr] at ht
    have hid : id = sourceId a y := Option.some.inj ht
    subst hid
    have hfind := findOption_at a.entries hnodup y
    change some (findOr a.entries (listAt a.entries y).declaration.id c) = some y
    unfold findOr
    rw [hfind]
    rfl
  | bag id =>
    rw [hr] at ht
    have hid : id = sourceId a y := Option.some.inj ht
    subst hid
    have hfind := findOption_at a.entries hnodup y
    change some (findOr a.entries (listAt a.entries y).declaration.id c) = some y
    unfold findOr
    rw [hfind]
    rfl

theorem reference_flag_of_target {C : Type} {r : MCS.ReferenceTo C} {y : C}
    (ht : r.target = some y) :
    BendShapeRoles.reference r.kind = true := by
  cases r with
  | basic => cases ht
  | set _ => rfl
  | bag _ => rfl

-- [impl->req~clafer-compile-formulas~1]
def boundArrow {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) (q : ConstraintId a)
    (e : (supportAt att q).Edge) :
    MapId (familyCode a rootFallback) :=
  let c := mapOwner att q e
  let x := vertex att q ((supportAt att q).mapSource e)
  let y := vertex att q ((supportAt att q).mapTarget e)
  let hs := map_spec valid att q e
  match hk : ((supportAt att q).mapRef e).kind with
  | .head =>
    have hspec : occParent a c = some ((supportAt att q).classId ((supportAt att q).mapSource e)) ∧
        occId a c = (supportAt att q).classId ((supportAt att q).mapTarget e) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    have hp : ((familyCode a rootFallback).rows c).parent = some x :=
      resolveOption_id_to_some valid (listAt a.entries c).parent x
        (hspec.1.trans (congrArg some (vertex_id att q ((supportAt att q).mapSource e)).symm))
    have hpar : ((familyCode a rootFallback).recipe c).parent = true := by
      change ((familyCode a rootFallback).rows c).parent.isSome = true
      rw [hp]; rfl
    .ordinary c ⟨.head (enable _ hpar)⟩
  | .parent =>
    have hspec : occId a c = (supportAt att q).classId ((supportAt att q).mapSource e) ∧
        occParent a c = some ((supportAt att q).classId ((supportAt att q).mapTarget e)) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    have hp : ((familyCode a rootFallback).rows c).parent = some y :=
      resolveOption_id_to_some valid (listAt a.entries c).parent y
        (hspec.2.trans (congrArg some (vertex_id att q ((supportAt att q).mapTarget e)).symm))
    have hpar : ((familyCode a rootFallback).recipe c).parent = true := by
      change ((familyCode a rootFallback).rows c).parent.isSome = true
      rw [hp]; rfl
    .ordinary c ⟨.parent (enable _ hpar)⟩
  | .dereference =>
    have hspec : occId a c = (supportAt att q).classId ((supportAt att q).mapSource e) ∧
        (occDecl a c).reference.target =
          some ((supportAt att q).classId ((supportAt att q).mapTarget e)) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    have ht : ((familyCode a rootFallback).rows c).reference.target = some y :=
      family_reference_target_of_decl valid rootFallback c y
        (hspec.2.trans (congrArg some (vertex_id att q ((supportAt att q).mapTarget e)).symm))
    have href : BendShapeRoles.reference ((familyCode a rootFallback).recipe c).kind = true :=
      reference_flag_of_target ht
    .ordinary c ⟨.dereference (enable _ href)⟩
  | .target =>
    have hspec : occParent a c = some ((supportAt att q).classId ((supportAt att q).mapSource e)) ∧
        (occDecl a c).reference.target =
          some ((supportAt att q).classId ((supportAt att q).mapTarget e)) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    have hp : ((familyCode a rootFallback).rows c).parent = some x :=
      resolveOption_id_to_some valid (listAt a.entries c).parent x
        (hspec.1.trans (congrArg some (vertex_id att q ((supportAt att q).mapSource e)).symm))
    have hpar : ((familyCode a rootFallback).recipe c).parent = true := by
      change ((familyCode a rootFallback).rows c).parent.isSome = true
      rw [hp]; rfl
    have ht : ((familyCode a rootFallback).rows c).reference.target = some y :=
      family_reference_target_of_decl valid rootFallback c y
        (hspec.2.trans (congrArg some (vertex_id att q ((supportAt att q).mapTarget e)).symm))
    have href : BendShapeRoles.reference ((familyCode a rootFallback).recipe c).kind = true :=
      reference_flag_of_target ht
    .ordinary c ⟨.target (enable _ hpar) (enable _ href)⟩
  | .inclusion =>
    have hspec : occId a c = (supportAt att q).classId ((supportAt att q).mapSource e) ∧
        (occDecl a c).super =
          some ((supportAt att q).classId ((supportAt att q).mapTarget e)) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    have hsup : ((familyCode a rootFallback).rows c).super = some y :=
      resolveOption_id_to_some valid (listAt a.entries c).declaration.super y
        (hspec.2.trans (congrArg some (vertex_id att q ((supportAt att q).mapTarget e)).symm))
    .inclusion c ⟨headSelectedFor (familyCode a rootFallback) c
      ((familyCode a rootFallback).rows c).super y hsup⟩

-- [proof->req~clafer-compile-formulas~1]
theorem boundArrow_source {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) (q : ConstraintId a)
    (e : (supportAt att q).Edge) :
    (rolesCode a rootFallback).source (boundArrow valid rootFallback att q e) =
      vertex att q ((supportAt att q).mapSource e) := by
  let c := mapOwner att q e
  let x := vertex att q ((supportAt att q).mapSource e)
  let y := vertex att q ((supportAt att q).mapTarget e)
  have hs := map_spec valid att q e
  unfold boundArrow
  split <;> rename_i hk
  · have hspec : occParent a c = some ((supportAt att q).classId ((supportAt att q).mapSource e)) ∧
        occId a c = (supportAt att q).classId ((supportAt att q).mapTarget e) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    have hp : ((familyCode a rootFallback).rows c).parent = some x :=
      resolveOption_id_to_some valid (listAt a.entries c).parent x
        (hspec.1.trans (congrArg some (vertex_id att q ((supportAt att q).mapSource e)).symm))
    change ((familyCode a rootFallback).rows c).parent.getD c = x
    rw [hp]; rfl
  · have hspec : occId a c = (supportAt att q).classId ((supportAt att q).mapSource e) ∧
        occParent a c = some ((supportAt att q).classId ((supportAt att q).mapTarget e)) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    exact sourceId_injective valid
      (hspec.1.trans (vertex_id att q ((supportAt att q).mapSource e)).symm)
  · have hspec : occId a c = (supportAt att q).classId ((supportAt att q).mapSource e) ∧
        (occDecl a c).reference.target =
          some ((supportAt att q).classId ((supportAt att q).mapTarget e)) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    exact sourceId_injective valid
      (hspec.1.trans (vertex_id att q ((supportAt att q).mapSource e)).symm)
  · have hspec : occParent a c = some ((supportAt att q).classId ((supportAt att q).mapSource e)) ∧
        (occDecl a c).reference.target =
          some ((supportAt att q).classId ((supportAt att q).mapTarget e)) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    have hp : ((familyCode a rootFallback).rows c).parent = some x :=
      resolveOption_id_to_some valid (listAt a.entries c).parent x
        (hspec.1.trans (congrArg some (vertex_id att q ((supportAt att q).mapSource e)).symm))
    change ((familyCode a rootFallback).rows c).parent.getD c = x
    rw [hp]; rfl
  · have hspec : occId a c = (supportAt att q).classId ((supportAt att q).mapSource e) ∧
        (occDecl a c).super =
          some ((supportAt att q).classId ((supportAt att q).mapTarget e)) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    have hc : c = x :=
      sourceId_injective valid
        (hspec.1.trans (vertex_id att q ((supportAt att q).mapSource e)).symm)
    have hsup : ((familyCode a rootFallback).rows c).super = some y :=
      resolveOption_id_to_some valid (listAt a.entries c).declaration.super y
        (hspec.2.trans (congrArg some (vertex_id att q ((supportAt att q).mapTarget e)).symm))
    exact (headSelectedFor_source (familyCode a rootFallback) c y
      ((familyCode a rootFallback).rows c).super hsup).trans hc

-- [proof->req~clafer-compile-formulas~1]
theorem boundArrow_target {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) (q : ConstraintId a)
    (e : (supportAt att q).Edge) :
    (rolesCode a rootFallback).target (boundArrow valid rootFallback att q e) =
      vertex att q ((supportAt att q).mapTarget e) := by
  let c := mapOwner att q e
  let y := vertex att q ((supportAt att q).mapTarget e)
  have hs := map_spec valid att q e
  unfold boundArrow
  split <;> rename_i hk
  · have hspec : occParent a c = some ((supportAt att q).classId ((supportAt att q).mapSource e)) ∧
        occId a c = (supportAt att q).classId ((supportAt att q).mapTarget e) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    exact sourceId_injective valid
      (hspec.2.trans (vertex_id att q ((supportAt att q).mapTarget e)).symm)
  · have hspec : occId a c = (supportAt att q).classId ((supportAt att q).mapSource e) ∧
        occParent a c = some ((supportAt att q).classId ((supportAt att q).mapTarget e)) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    have hp : ((familyCode a rootFallback).rows c).parent = some y :=
      resolveOption_id_to_some valid (listAt a.entries c).parent y
        (hspec.2.trans (congrArg some (vertex_id att q ((supportAt att q).mapTarget e)).symm))
    change ((familyCode a rootFallback).rows c).parent.getD c = y
    rw [hp]; rfl
  · have hspec : occId a c = (supportAt att q).classId ((supportAt att q).mapSource e) ∧
        (occDecl a c).reference.target =
          some ((supportAt att q).classId ((supportAt att q).mapTarget e)) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    have ht : ((familyCode a rootFallback).rows c).reference.target = some y :=
      family_reference_target_of_decl valid rootFallback c y
        (hspec.2.trans (congrArg some (vertex_id att q ((supportAt att q).mapTarget e)).symm))
    change ((familyCode a rootFallback).rows c).reference.target.getD c = y
    rw [ht]; rfl
  · have hspec : occParent a c = some ((supportAt att q).classId ((supportAt att q).mapSource e)) ∧
        (occDecl a c).reference.target =
          some ((supportAt att q).classId ((supportAt att q).mapTarget e)) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    have ht : ((familyCode a rootFallback).rows c).reference.target = some y :=
      family_reference_target_of_decl valid rootFallback c y
        (hspec.2.trans (congrArg some (vertex_id att q ((supportAt att q).mapTarget e)).symm))
    change ((familyCode a rootFallback).rows c).reference.target.getD c = y
    rw [ht]; rfl
  · have hspec : occId a c = (supportAt att q).classId ((supportAt att q).mapSource e) ∧
        (occDecl a c).super =
          some ((supportAt att q).classId ((supportAt att q).mapTarget e)) := by
      simpa [KindEndpoints, Support.mapSource, Support.mapTarget, c, hk] using hs
    have hsup : ((familyCode a rootFallback).rows c).super = some y :=
      resolveOption_id_to_some valid (listAt a.entries c).declaration.super y
        (hspec.2.trans (congrArg some (vertex_id att q ((supportAt att q).mapTarget e)).symm))
    exact headSelectedFor_target (familyCode a rootFallback) c y
      ((familyCode a rootFallback).rows c).super hsup

-- [impl->req~clafer-compile-formulas~1]
def bindingCode {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) (q : ConstraintId a) :
    DPGraph.BendMorphism.Code (supportAt att q).graph (rolesCode a rootFallback).graph where
  vertex := vertex att q
  edge := boundArrow valid rootFallback att q

-- [proof->req~clafer-compile-formulas~1]
theorem binding_valid {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) (q : ConstraintId a) :
    (bindingCode valid rootFallback att q).Valid :=
  ⟨boundArrow_source valid rootFallback att q,
   boundArrow_target valid rootFallback att q⟩

def bindingMap {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) (q : ConstraintId a) :
    DPGraph.BendMorphism.Map (supportAt att q).graph (rolesCode a rootFallback).graph :=
  ⟨bindingCode valid rootFallback att q, binding_valid valid rootFallback att q⟩

-- [proof->req~clafer-compile-formulas~1]
theorem binding_vertices {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) (q : ConstraintId a)
    (v : (supportAt att q).Vertex) :
    sourceId a ((bindingCode valid rootFallback att q).vertex v) =
      (supportAt att q).classId v :=
  vertex_id att q v

-- [proof->req~clafer-compile-formulas~1]
@[simp] theorem binding_maps {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) (q : ConstraintId a)
    (e : (supportAt att q).Edge) :
    (bindingCode valid rootFallback att q).edge e =
      boundArrow valid rootFallback att q e := rfl

-- [proof->req~clafer-compile-formulas~1]
theorem binding_context {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) (q : ConstraintId a) :
    (bindingCode valid rootFallback att q).vertex (supportAt att q).context = q.owner := by
  have hw : a.decode.WellFormed := (BendInputValidity.native_exact a).mp ⟨valid⟩
  apply sourceId_injective valid
  rw [binding_vertices]
  have hb_ctx : (boundary a q).context = sourceId a q.owner := by
    have hc_dec := (hw.constraints_resolved (a.decode.at q.decode.1) (List.getElem_mem _)
      (Clafer.Compile.boundary a.decode q.decode) (List.getElem_mem _)).1
    rw [← boundary_decode] at hc_dec
    have ho : q.decode.1 = occToDecode a q.owner := rfl
    rw [ho] at hc_dec
    exact hc_dec.trans (sourceId_decode a q.owner).symm
  exact (boundaryAt att q).context_eq.trans hb_ctx

theorem binding_vertices_decode_eq {a : BendResolvedSyntax.AST}
    (rootFallback : Occ a) (inp : Input a) (q : ConstraintId a)
    (v : (supportAt inp.attachments q).Vertex) :
    occToDecode a ((bindingCode inp.astValid rootFallback inp.attachments q).vertex v) =
      (Clafer.Compile.binding (decodeInput inp) q.decode).obj
        ((indexToFin v).cast (support_classCount_decode_eq inp q)) :=
  vertex_decode_eq inp q v

/-! ## Disjoint vocabulary extension, combined formula bank & structural `Compile` (`Compile.bend`) -/

abbrev Symbols (a : BendResolvedSyntax.AST) :=
  Sum Predicates.Symbol (ConstraintId a)

def extraArity {a : BendResolvedSyntax.AST} (att : Attachments a)
    (q : ConstraintId a) : Graph :=
  (supportAt att q).graph

abbrev vocabArity {a : BendResolvedSyntax.AST} (att : Attachments a) :
    Symbols a → Graph :=
  FormalCD.BendVocabulary.extensionArity (extraArity att)

-- [impl->req~formalcd-signature-extension~1]
def vocabularyCode {a : BendResolvedSyntax.AST} (att : Attachments a) :
    FormalCD.BendVocabulary.Description (Symbols a) (vocabArity att) :=
  FormalCD.BendVocabulary.extension (extraArity att)

-- [proof->req~formalcd-signature-extension~1]
theorem vocabulary_valid {a : BendResolvedSyntax.AST} (att : Attachments a) :
    (vocabularyCode att).Valid :=
  FormalCD.BendVocabulary.extension_valid (extraArity att)

-- [proof->req~formalcd-signature-extension~1]
theorem vocabulary_live {a : BendResolvedSyntax.AST} (att : Attachments a) :
    Nonempty (vocabularyCode att).Live :=
  FormalCD.BendVocabulary.extension_live (extraArity att)

abbrev FormulaId (a : BendResolvedSyntax.AST) (rootFallback : Occ a) :=
  Sum (BendCompileLocal.LocalId (familyCode a rootFallback)) (ConstraintId a)

def formulaOwner {a : BendResolvedSyntax.AST} {rootFallback : Occ a} :
    FormulaId a rootFallback → Occ a
  | .inl l => l.owner
  | .inr q => q.owner

-- [impl->req~clafer-compile-formulas~1]
def formulaAt {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) :
    FormulaId a rootFallback →
      FormulaCode (Symbols a) (vocabArity att) (rolesCode a rootFallback).graph
  | .inl l =>
      (vocabularyCode att).embed
        ((BendCompileLocal.bank (familyCode a rootFallback)).code.formula l)
  | .inr q =>
      ⟨.inr q, bindingCode valid rootFallback att q⟩

-- [impl->req~clafer-compile-formulas~1]
def formulasCode {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) :
    BendMCSFormulas.Code (Occ a) (FormulaId a rootFallback)
      (Symbols a) (vocabArity att) (rolesCode a rootFallback).graph where
  owner := formulaOwner
  formula := formulaAt valid rootFallback att

-- [proof->req~clafer-compile-formulas~1]
-- [proof->req~clafer-mcs-formulas~1]
theorem formulaAt_valid {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (fid : FormulaId a rootFallback) :
    (formulaAt valid rootFallback att fid).Valid := by
  cases fid with
  | inl l =>
    exact (vocabularyCode att).embed_valid (vocabulary_valid att)
      ⟨(BendCompileLocal.bank (familyCode a rootFallback)).code.formula l,
       (BendCompileLocal.bank (familyCode a rootFallback)).bindings l⟩
  | inr q =>
    exact binding_valid valid rootFallback att q

def formulasBank {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) :
    BendMCSFormulas.Bank (rolesCode a rootFallback) (FormulaId a rootFallback)
      (Symbols a) (vocabArity att) where
  code := formulasCode valid rootFallback att
  bindings := formulaAt_valid valid rootFallback att

-- [proof->req~clafer-compile-formulas~1]
-- [proof->req~clafer-mcs-formulas~1]
theorem formulas_admitted {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) :
    Nonempty (formulasCode valid rootFallback att).Admission :=
  (formulasBank valid rootFallback att).admission_available

-- [proof->req~clafer-compile-formulas~1]
-- [proof->req~clafer-mcs-formulas~1]
def formulasWellFormedData {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) :
    (formulasBank valid rootFallback att).WellFormed where
  total_args fid := by
    cases fid with
    | inl l =>
      exact (BendCompileLocal.wellFormedData (familyCode a rootFallback)).total_args l
    | inr q =>
      exact ⟨indexOfFin ⟨0, positiveSupportAt att q⟩⟩
  literal_key i j hs hb := by
    cases i with
    | inl x =>
      cases j with
      | inl y =>
        exact congrArg Sum.inl
          ((BendCompileLocal.wellFormedData (familyCode a rootFallback)).literal_key
            x y (Sum.inl.inj hs) hb)
      | inr _ => nomatch hs
    | inr x =>
      cases j with
      | inl _ => nomatch hs
      | inr y => exact congrArg Sum.inr (Sum.inr.inj hs)

-- [proof->req~clafer-compile-formulas~1]
-- [proof->req~clafer-mcs-formulas~1]
theorem formulas_wellFormed {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a) :
    (formulasBank valid rootFallback att).decode.WellFormed :=
  (formulasBank valid rootFallback att).wellFormed_exact.mp
    ⟨formulasWellFormedData valid rootFallback att⟩

-- [impl->req~clafer-compile-contract~1]
-- [impl->req~clafer-compile-structure~1]
noncomputable def compileValid {a : BendResolvedSyntax.AST}
    (rootFallback : Occ a) (inp : Input a) :
    BendMCSFormulas.Valid (labelsCode a rootFallback)
      (formulasBank inp.astValid rootFallback inp.attachments) where
  family := Classical.choice (family_wellFormed_nonempty rootFallback inp)
  cojoining := Classical.choice
    (BendMCSFamilies.canonical_cojoining (familyCode a rootFallback))
  naming := naming rootFallback inp
  formulas := formulasWellFormedData inp.astValid rootFallback inp.attachments

-- [impl->req~clafer-compile-contract~1]
-- [impl->req~clafer-compile-structure~1]
noncomputable def compile {a : BendResolvedSyntax.AST}
    (rootFallback : Occ a) (inp : Input a) :
    BendMCSFormulas.Model (labelsCode a rootFallback)
      (formulasBank inp.astValid rootFallback inp.attachments) where
  admission := Classical.choice
    (formulas_admitted inp.astValid rootFallback inp.attachments)
  endpoints := (rolesCode a rootFallback).endpoints
  valid := compileValid rootFallback inp

-- [proof->req~clafer-compile-contract~1]
theorem wellFormed {a : BendResolvedSyntax.AST}
    (rootFallback : Occ a) (inp : Input a) :
    MCS.Valid (BendMCSLabels.decode (labelsCode a rootFallback))
      (formulasBank inp.astValid rootFallback inp.attachments).decode :=
  (compile rootFallback inp).decode.valid

-- [proof->req~clafer-compile-formulas~1]
theorem shape_declared {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (c : Occ a) (row : BendMCSFamilies.Row (Occ a))
    (same : row = (familyCode a rootFallback).rows c)
    (source : FormulaCode Predicates.Symbol BendPredicateSignature.arity
      (BendShapeRoles.graph (BendMCSFormulas.Local.rowRecipe row).kind
        (BendMCSFormulas.Local.rowRecipe row).parent))
    (member : BendShapeDiagrams.RawMember (BendMCSFormulas.Local.rowRecipe row) source) :
    Nonempty ((formulasCode valid rootFallback att).Member
      ((vocabularyCode att).embed
        (BendMCSFormulas.Local.rawTranslate (rolesCode a rootFallback) c row same source))) := by
  obtain ⟨l, _, hsame⟩ :=
    BendCompileLocal.local_complete (familyCode a rootFallback) c row same source member
  have heq : (BendCompileLocal.bank (familyCode a rootFallback)).code.formula l =
      BendMCSFormulas.Local.rawTranslate (rolesCode a rootFallback) c row same source :=
    (FormulaCode.same_exact _ _).mp hsame
  rw [← heq]
  exact ⟨(formulasCode valid rootFallback att).contains (.inl l)⟩

-- [proof->req~clafer-compile-formulas~1]
theorem inclusion_declared {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (c : Occ a) (slot : SelectedBox (familyCode a rootFallback) c) :
    Nonempty ((formulasCode valid rootFallback att).Member
      ((vocabularyCode att).embed
        (BendMCSFormulas.Local.formulaCode
          ⟨.inclusion, BendCompileLocal.roleUnary (familyCode a rootFallback)
            (.inclusion c slot)⟩))) :=
  ⟨(formulasCode valid rootFallback att).contains (.inl (.inclusion c slot))⟩

-- [proof->req~clafer-compile-formulas~1]
theorem constraint_declared {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (q : ConstraintId a) :
    Nonempty ((formulasCode valid rootFallback att).Member
      ⟨.inr q, bindingCode valid rootFallback att q⟩) :=
  ⟨(formulasCode valid rootFallback att).contains (.inr q)⟩

-- [proof->req~clafer-compile-formulas~1]
@[simp] theorem constraint_owner {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (q : ConstraintId a) :
    (formulasCode valid rootFallback att).owner (.inr q) = q.owner := rfl

-- [proof->req~clafer-compile-formulas~1]
@[simp] theorem constraint_binding {a : BendResolvedSyntax.AST}
    (valid : BendInputValidity.WellFormed a.decode)
    (rootFallback : Occ a) (att : Attachments a)
    (q : ConstraintId a) :
    ((formulasCode valid rootFallback att).formula (.inr q)).binding =
      bindingCode valid rootFallback att q := rfl

end Clafer.BendCompile
