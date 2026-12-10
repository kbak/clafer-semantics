module

public import Clafer.BendResolvedSyntax
public import DPGraph.BendFiniteCount

/-! Complete resolved-input validity, SoSyM sections 5.3.4–5, 5.4–5 and
6.2.2/Figure 22. Every field below covers all actual traversal occurrences.
Finite proof tables express the existing depth/rank implications; they do not
restrict natural ranks, arbitrary names or reference cycles. The final theorem
uses the exact decoded AST from the preceding syntax correspondence. -/

@[expose] public section
universe u v
namespace Clafer.BendInputValidity

abbrev At (a : Clafer.AST) := a.Occurrence
noncomputable def entry (a : Clafer.AST) (i : At a) : Clafer.Located := a.at i
noncomputable def decl (a : Clafer.AST) (i : At a) : Clafer.Declaration := (entry a i).declaration
noncomputable def id (a : Clafer.AST) (i : At a) : Clafer.DeclId := (decl a i).id

def Known (a : Clafer.AST) (value : Clafer.DeclId) := {i : At a // id a i = value}

-- [proof->req~clafer-finite-traversal~1]
theorem known_exact (a : Clafer.AST) (value : Clafer.DeclId) : Nonempty (Known a value) ↔ a.Known value := by
  constructor
  · rintro ⟨i,equal⟩
    exact ⟨entry a i,List.getElem_mem _,equal⟩
  · rintro ⟨l,member,equal⟩
    obtain ⟨i,atEqual⟩ := Clafer.AST.every_entry_indexed a l member
    exact ⟨i,by change (a.at i).declaration.id = value; rw [atEqual]; exact equal⟩

def Parent (a : Clafer.AST) (p d : At a) : Prop := (entry a d).parent = some (id a p)
def Super (a : Clafer.AST) (s d : At a) : Prop := (decl a d).super = some (id a s)
noncomputable def optionId (a : Clafer.AST) (x : Option (At a)) : Option Clafer.DeclId := x.map (id a)
noncomputable def optionDecl (a : Clafer.AST) (x : Option (At a)) : Option Clafer.Declaration := x.map (decl a)
noncomputable def optionEntry (a : Clafer.AST) (x : Option (At a)) : Option Clafer.Located := x.map (entry a)

-- [proof->req~clafer-input-wellformedness~1]
theorem option_members (a : Clafer.AST) (x : Option (At a)) : ∀ l ∈ optionEntry a x,l ∈ a.entries := by
  cases x with
  | none => intro l member; cases member
  | some i =>
    intro l member
    have equal : entry a i = l := Option.some.inj member
    rw [← equal]
    exact List.getElem_mem _

-- [proof->req~clafer-input-wellformedness~1]
theorem option_complete (a : Clafer.AST) (ls : Option Clafer.Located)
    (members : ∀ l ∈ ls,l ∈ a.entries) : ∃ x : Option (At a),optionEntry a x = ls := by
  cases ls with
  | none => exact ⟨none,rfl⟩
  | some l =>
    obtain ⟨i,equal⟩ := Clafer.AST.every_entry_indexed a l (members l rfl)
    exact ⟨some i,congrArg some equal⟩

abbrev RankEntry := Clafer.DeclId × Nat

def rankValue (table : List RankEntry) (id : Clafer.DeclId) : Nat :=
  table.foldr (fun entry rest => if id = entry.1 then entry.2 else rest) 0

def sample (rank : Clafer.DeclId → Nat) (ids : List Clafer.DeclId) : List RankEntry :=
  ids.map fun id => (id,rank id)

/-- Repeated IDs carry the same sampled value; no unique-ID premise is needed. -/
-- [proof->req~clafer-input-wellformedness~1]
theorem sample_exact (rank : Clafer.DeclId → Nat) (ids : List Clafer.DeclId) (id : Clafer.DeclId)
    (member : id ∈ ids) : rankValue (sample rank ids) id = rank id := by
  induction ids with
  | nil => cases member
  | cons key rest ih =>
    change (if id = key then rank key else rankValue (sample rank rest) id) = _
    by_cases same : id = key
    · simp [same]
    · simpa only [ite_eq_right (fun h => same h)] using ih ((List.mem_cons.mp member).resolve_left same)

noncomputable def sampled (a : Clafer.AST) (rank : Clafer.DeclId → Nat) : List RankEntry :=
  sample rank (a.entries.map (·.declaration.id))
-- [proof->req~clafer-input-wellformedness~1]
theorem sampled_known (a : Clafer.AST) (rank : Clafer.DeclId → Nat) (id : Clafer.DeclId)
    (known : a.Known id) : rankValue (sampled a rank) id = rank id := by
  obtain ⟨l,member,rfl⟩ := known
  exact sample_exact rank _ _ (List.mem_map.mpr ⟨l,member,rfl⟩)

/-- Indexed finite products model the copyable native guarded fact tables. -/
inductive Cells {A : Type u} (P : A → Type v) : List A → Type (max u v)
  | nil : Cells P []
  | cons {x xs} (head : P x) (tail : Cells P xs) : Cells P (x::xs)

-- [proof->req~clafer-input-wellformedness~1]
theorem cells_exact {A : Type u} (P : A → Type v) (xs : List A) :
    Nonempty (Cells P xs) ↔ ∀ x ∈ xs,Nonempty (P x) := by
  induction xs with
  | nil =>
    constructor
    · intro _ x h; cases h
    · intro _; exact ⟨.nil⟩
  | cons x xs ih =>
    constructor
    · rintro ⟨e⟩
      cases e with
      | cons h t =>
        intro y member
        rcases List.mem_cons.mp member with rfl | later
        · exact ⟨h⟩
        · exact ih.mp ⟨t⟩ y later
    · intro all
      obtain ⟨h⟩ := all x (by simp)
      obtain ⟨t⟩ := ih.mpr (fun y member => all y (List.mem_cons_of_mem _ member))
      exact ⟨.cons h t⟩

noncomputable def Guard (flag : Bool) (lower upper : Nat) : Type :=
  if flag then DPGraph.BendFiniteCount.LE (1+lower) upper else Unit
-- [proof->req~clafer-input-wellformedness~1]
theorem guard_exact (flag : Bool) (lower upper : Nat) :
    Nonempty (Guard flag lower upper) ↔ flag = true → lower < upper := by
  cases flag with
  | false => exact ⟨fun _ h => Bool.noConfusion h,fun _ => ⟨()⟩⟩
  | true => simp [Guard,DPGraph.BendFiniteCount.le_exact,Nat.lt_iff_add_one_le,Nat.add_comm]

noncomputable def ParentCell (d p : Clafer.Located) : Type :=
  Guard (decide (d.parent = some p.declaration.id)) p.depth d.depth
noncomputable def ParentFacts (a : Clafer.AST) : Type :=
  Cells (fun d => Cells (ParentCell d) a.entries) a.entries

-- [proof->req~clafer-input-wellformedness~1]
theorem parent_facts_exact (a : Clafer.AST) :
    Nonempty (ParentFacts a) ↔ ∀ d p : At a,Parent a p d → (entry a p).depth < (entry a d).depth := by
  simp only [ParentFacts,cells_exact,ParentCell,guard_exact,decide_eq_true_eq]
  constructor
  · intro h d p; exact h _ (List.getElem_mem _) _ (List.getElem_mem _)
  · intro h d dm p pm
    obtain ⟨di,rfl⟩ := Clafer.AST.every_entry_indexed a d dm
    obtain ⟨pi,rfl⟩ := Clafer.AST.every_entry_indexed a p pm
    exact h di pi

noncomputable def SuperCell (table : List RankEntry) (d s : Clafer.Located) : Type :=
  Guard (decide (d.declaration.super = some s.declaration.id))
    (rankValue table s.declaration.id) (rankValue table d.declaration.id)
noncomputable def SuperFacts (a : Clafer.AST) (table : List RankEntry) : Type :=
  Cells (fun d => Cells (SuperCell table d) a.entries) a.entries

-- [proof->req~clafer-input-wellformedness~1]
theorem super_facts_exact (a : Clafer.AST) (table : List RankEntry) :
    Nonempty (SuperFacts a table) ↔ ∀ d s : At a,Super a s d → rankValue table (id a s) < rankValue table (id a d) := by
  simp only [SuperFacts,cells_exact,SuperCell,guard_exact,decide_eq_true_eq]
  constructor
  · intro h d s; exact h _ (List.getElem_mem _) _ (List.getElem_mem _)
  · intro h d dm s sm
    obtain ⟨di,rfl⟩ := Clafer.AST.every_entry_indexed a d dm
    obtain ⟨si,rfl⟩ := Clafer.AST.every_entry_indexed a s sm
    exact h di si

structure Ranked (a : Clafer.AST) where
  table : List RankEntry
  facts : SuperFacts a table

-- [proof->req~clafer-input-wellformedness~1]
theorem ranked_exact (a : Clafer.AST)
    (resolved : ∀ d : At a,∀ s,(decl a d).super = some s → a.Known s) :
    Nonempty (Ranked a) ↔ ∃ rank : Clafer.DeclId → Nat,∀ d ∈ a.entries,∀ s,
      d.declaration.super = some s → rank s < rank d.declaration.id := by
  constructor
  · rintro ⟨⟨table,facts⟩⟩
    refine ⟨rankValue table,?_⟩
    intro d member s edge
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    obtain ⟨j,equal⟩ := (known_exact a s).mpr (resolved i s edge)
    have decrease := (super_facts_exact a table).mp ⟨facts⟩ i j (by unfold Super; rw [equal]; exact edge)
    change rankValue table s < rankValue table (id a i)
    simpa only [equal] using decrease
  · rintro ⟨rank,decrease⟩
    have facts : Nonempty (SuperFacts a (sampled a rank)) := (super_facts_exact _ _).mpr (by
      intro d s edge
      rw [sampled_known a rank (id a s) ⟨entry a s,List.getElem_mem _,rfl⟩,
        sampled_known a rank (id a d) ⟨entry a d,List.getElem_mem _,rfl⟩]
      exact decrease (entry a d) (List.getElem_mem _) (id a s) edge)
    exact facts.map (Ranked.mk (sampled a rank))

end Clafer.BendInputValidity

namespace Clafer.BendInputValidity

noncomputable def Bound (r : DPGraph.Predicates.Range) : Type :=
  match r.upper with
  | .finite n => DPGraph.BendFiniteCount.LE r.lower n
  | .unbounded => Unit
-- [proof->req~clafer-input-wellformedness~1]
theorem bound_exact (r : DPGraph.Predicates.Range) : Nonempty (Bound r) ↔ Clafer.ValidRange r := by
  rcases r with ⟨lower,upper⟩
  cases upper with
  | finite n => exact DPGraph.BendFiniteCount.le_exact lower n
  | unbounded => exact ⟨fun _ => trivial,fun _ => ⟨()⟩⟩

abbrev Resolution (a : Clafer.AST) (c : Clafer.ConstraintBoundary) :=
  BendResolvedSyntax.ResolvedEvidence (Known a) (BendResolvedSyntax.Constraint.encode c)
-- [proof->req~clafer-constraint-boundary~1]
theorem resolution_exact (a : Clafer.AST) (c : Clafer.ConstraintBoundary) :
    Nonempty (Resolution a c) ↔ c.Resolved a.Known := by
  rw [BendResolvedSyntax.resolution_evidence_exact,BendResolvedSyntax.Constraint.decode_encode]
  simp only [Clafer.ConstraintBoundary.Resolved,known_exact]

structure ConstraintFact (a : Clafer.AST) (owner : Clafer.DeclId) (c : Clafer.ConstraintBoundary) where
  context : c.context = owner
  resolved : Resolution a c

/-- Exact occurrence-indexed form of all eighteen original validity clauses.
Data-valued guards, known-identity witnesses and rank table remain explicit. -/
-- [impl->req~clafer-input-wellformedness~1]
structure WellFormed (a : Clafer.AST) where
  unique_ids : (a.entries.map (·.declaration.id)).Nodup
  root_exists : Known a a.root
  root_origin : ∀ i : At a,(decl a i).origin = .syntheticRoot ↔ id a i = a.root
  root_shape : ∀ i : At a,id a i = a.root →
    (entry a i).parent = none ∧ (decl a i).reference = .basic ∧
      (decl a i).super = none ∧ (decl a i).isAbstract = false
  parent_exists : ∀ i : At a,∀ p,(entry a i).parent = some p → Known a p
  parent_depth : ParentFacts a
  parentless_abstract : ∀ i : At a,(entry a i).parent = none → id a i ≠ a.root → (decl a i).isAbstract = true
  nested_abstract : ∀ d p : At a,Parent a p d → (decl a d).isAbstract = true → (decl a p).isAbstract = true
  primitive_shape : ∀ i : At a,∀ domain,(decl a i).origin = .primitive domain →
    (entry a i).parent = some a.root ∧ (decl a i).reference = .basic ∧
      (decl a i).super = none ∧ (decl a i).name = domain.name
  unique_domains : ∀ i j : At a,∀ domain,(decl a i).origin = .primitive domain →
    (decl a j).origin = .primitive domain → entry a i = entry a j
  targets_resolved : ∀ i : At a,∀ target,(decl a i).reference.target = some target → Known a target
  supers_resolved : ∀ i : At a,∀ super,(decl a i).super = some super → Known a super
  inheritance_kind : ∀ d s : At a,Super a s d → (decl a d).reference.kind.CanExtend (decl a s).reference.kind
  inheritance_parent : ∀ d s : At a,Super a s d → (entry a s).parent ≠ none → (entry a d).parent = (entry a s).parent
  inheritance_rank : Ranked a
  valid_bounds : ∀ i : At a,Bound (decl a i).multiplicity.effective × Bound (decl a i).group.effective.range
  defaults : ∀ i : At a,(decl a i).origin = .user → ∀ p s : Option (At a),
    optionId a p = (entry a i).parent → optionId a s = (decl a i).super →
    Clafer.Defaults (decl a i) (optionDecl a p) (optionDecl a s)
  constraints_resolved : ∀ i : At a,∀ j : Fin (decl a i).constraints.length,
    ConstraintFact a (id a i) (decl a i).constraints[j]

-- [proof->req~clafer-input-wellformedness~1]
theorem option_id (a : Clafer.AST) (x : Option (At a)) :
    optionId a x = (optionEntry a x).map (·.declaration.id) := by cases x <;> rfl
-- [proof->req~clafer-input-wellformedness~1]
theorem option_decl (a : Clafer.AST) (x : Option (At a)) :
    optionDecl a x = (optionEntry a x).map (·.declaration) := by cases x <;> rfl

-- [proof->req~clafer-input-wellformedness~1]
theorem toOrdinary {a : Clafer.AST} (h : WellFormed a) : a.WellFormed where
  unique_ids := h.unique_ids
  root_exists := (known_exact a a.root).mp ⟨h.root_exists⟩
  root_origin := by
    intro d member
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    exact h.root_origin i
  root_shape := by
    intro d member
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    exact h.root_shape i
  parent_exists := by
    intro d member p edge
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    exact (known_exact a p).mp ⟨h.parent_exists i p edge⟩
  parent_depth := by
    intro d member p parentMember edge
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    obtain ⟨j,rfl⟩ := Clafer.AST.every_entry_indexed a p parentMember
    exact (parent_facts_exact a).mp ⟨h.parent_depth⟩ i j edge
  parentless_abstract := by
    intro d member
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    exact h.parentless_abstract i
  nested_abstract := by
    intro d member p parentMember
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    obtain ⟨j,rfl⟩ := Clafer.AST.every_entry_indexed a p parentMember
    exact h.nested_abstract i j
  primitive_shape := by
    intro d member
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    exact h.primitive_shape i
  unique_domains := by
    intro d member p parentMember
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    obtain ⟨j,rfl⟩ := Clafer.AST.every_entry_indexed a p parentMember
    exact h.unique_domains i j
  targets_resolved := by
    intro d member target edge
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    exact (known_exact a target).mp ⟨h.targets_resolved i target edge⟩
  supers_resolved := by
    intro d member super edge
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    exact (known_exact a super).mp ⟨h.supers_resolved i super edge⟩
  inheritance_kind := by
    intro d member s superMember
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    obtain ⟨j,rfl⟩ := Clafer.AST.every_entry_indexed a s superMember
    exact h.inheritance_kind i j
  inheritance_parent := by
    intro d member s superMember
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    obtain ⟨j,rfl⟩ := Clafer.AST.every_entry_indexed a s superMember
    exact h.inheritance_parent i j
  inheritance_rank := (ranked_exact a (fun i s e => (known_exact a s).mp ⟨h.supers_resolved i s e⟩)).mp ⟨h.inheritance_rank⟩
  valid_bounds := by
    intro d member
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    exact ⟨(bound_exact _).mp ⟨(h.valid_bounds i).1⟩,(bound_exact _).mp ⟨(h.valid_bounds i).2⟩⟩
  defaults := by
    intro d member user p s parentId parentMembers superId superMembers
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    obtain ⟨pi,peq⟩ := option_complete a p parentMembers
    obtain ⟨si,seq⟩ := option_complete a s superMembers
    have checked := h.defaults i user pi si
      ((option_id a pi).trans (congrArg (Option.map (fun l : Clafer.Located => l.declaration.id)) peq) |>.trans parentId)
      ((option_id a si).trans (congrArg (Option.map (fun l : Clafer.Located => l.declaration.id)) seq) |>.trans superId)
    simpa only [option_decl,peq,seq,decl,entry] using checked
  constraints_resolved := by
    intro d member c constraintMember
    obtain ⟨i,rfl⟩ := Clafer.AST.every_entry_indexed a d member
    obtain ⟨j,jh,rfl⟩ := List.getElem_of_mem constraintMember
    exact ⟨(h.constraints_resolved i ⟨j,jh⟩).context,
      (resolution_exact a _).mp ⟨(h.constraints_resolved i ⟨j,jh⟩).resolved⟩⟩

/-- Every original proof supplies all finite data and callable facts. This is
mathematical existence, not a native operation copying one affine callback. -/
-- [proof->req~clafer-input-wellformedness~1]
noncomputable def ofOrdinary {a : Clafer.AST} (h : a.WellFormed) : WellFormed a where
  unique_ids := h.unique_ids
  root_exists := Classical.choice ((known_exact a a.root).mpr h.root_exists)
  root_origin i := h.root_origin (entry a i) (List.getElem_mem _)
  root_shape i := h.root_shape (entry a i) (List.getElem_mem _)
  parent_exists i p edge := Classical.choice ((known_exact a p).mpr (h.parent_exists (entry a i) (List.getElem_mem _) p edge))
  parent_depth := Classical.choice ((parent_facts_exact a).mpr (fun d p =>
    h.parent_depth (entry a d) (List.getElem_mem _) (entry a p) (List.getElem_mem _)))
  parentless_abstract i := h.parentless_abstract (entry a i) (List.getElem_mem _)
  nested_abstract d p := h.nested_abstract (entry a d) (List.getElem_mem _) (entry a p) (List.getElem_mem _)
  primitive_shape i := h.primitive_shape (entry a i) (List.getElem_mem _)
  unique_domains i j := h.unique_domains (entry a i) (List.getElem_mem _) (entry a j) (List.getElem_mem _)
  targets_resolved i target edge := Classical.choice ((known_exact a target).mpr (h.targets_resolved (entry a i) (List.getElem_mem _) target edge))
  supers_resolved i super edge := Classical.choice ((known_exact a super).mpr (h.supers_resolved (entry a i) (List.getElem_mem _) super edge))
  inheritance_kind d s := h.inheritance_kind (entry a d) (List.getElem_mem _) (entry a s) (List.getElem_mem _)
  inheritance_parent d s := h.inheritance_parent (entry a d) (List.getElem_mem _) (entry a s) (List.getElem_mem _)
  inheritance_rank := Classical.choice ((ranked_exact a (fun d s => h.supers_resolved (entry a d) (List.getElem_mem _) s)).mpr h.inheritance_rank)
  valid_bounds i := ⟨Classical.choice ((bound_exact _).mpr (h.valid_bounds (entry a i) (List.getElem_mem _)).1),
    Classical.choice ((bound_exact _).mpr (h.valid_bounds (entry a i) (List.getElem_mem _)).2)⟩
  defaults i user p s parentId superId := by
    simpa only [← option_decl,decl] using h.defaults (entry a i) (List.getElem_mem _) user
      (optionEntry a p) (optionEntry a s) ((option_id a p).symm.trans parentId) (option_members a p)
      ((option_id a s).symm.trans superId) (option_members a s)
  constraints_resolved i j :=
    ⟨(h.constraints_resolved (entry a i) (List.getElem_mem _) _ (List.getElem_mem _)).1,
      Classical.choice ((resolution_exact a _).mpr
        (h.constraints_resolved (entry a i) (List.getElem_mem _) _ (List.getElem_mem _)).2)⟩

-- [proof->req~clafer-input-wellformedness~1]
theorem exact (a : Clafer.AST) : Nonempty (WellFormed a) ↔ a.WellFormed :=
  ⟨fun ⟨h⟩ => toOrdinary h,fun h => ⟨ofOrdinary h⟩⟩

/-- Applied to the same decoded syntax, not an isomorphic replacement or a
weakened class of forests. Every ordinary AST is available by the prior exact
syntax equivalence, including arbitrary repeated names and cyclic references. -/
-- [proof->req~clafer-input-wellformedness~1]
theorem native_exact (a : BendResolvedSyntax.AST) :
    Nonempty (WellFormed a.decode) ↔ a.decode.WellFormed := exact a.decode

-- [proof->req~clafer-resolved-syntax~1]
theorem every_ordinary (a : Clafer.AST) :
    Nonempty (WellFormed (BendResolvedSyntax.AST.encode a).decode) ↔ a.WellFormed := by
  rw [BendResolvedSyntax.AST.decode_encode]
  exact exact a

end Clafer.BendInputValidity

namespace Clafer.BendInputValidity

-- [proof->req~clafer-input-wellformedness~1]
theorem no_self_parent {a : Clafer.AST} (h : WellFormed a) (i : At a) : ¬ Parent a i i := by
  intro edge
  exact Nat.lt_irrefl _ ((parent_facts_exact a).mp ⟨h.parent_depth⟩ i i edge)
-- [proof->req~clafer-input-wellformedness~1]
theorem no_self_super {a : Clafer.AST} (h : WellFormed a) (i : At a) : ¬ Super a i i := by
  intro edge
  exact Nat.lt_irrefl _ ((super_facts_exact a h.inheritance_rank.table).mp ⟨h.inheritance_rank.facts⟩ i i edge)

-- [proof->req~clafer-finite-traversal~1]
theorem parent_wellFounded {a : Clafer.AST} (facts : ParentFacts a) : WellFounded (Parent a) := by
  apply Subrelation.wf (r := fun p d : At a => (entry a p).depth < (entry a d).depth)
  · intro p d edge
    exact (parent_facts_exact a).mp ⟨facts⟩ d p edge
  · exact InvImage.wf (fun i : At a => (entry a i).depth) Nat.lt_wfRel.wf

-- [proof->req~clafer-finite-traversal~1]
theorem super_wellFounded {a : Clafer.AST} (ranked : Ranked a) : WellFounded (Super a) := by
  apply Subrelation.wf (r := fun s d : At a => rankValue ranked.table (id a s) < rankValue ranked.table (id a d))
  · intro s d edge
    exact (super_facts_exact a ranked.table).mp ⟨ranked.facts⟩ d s edge
  · exact InvImage.wf (fun i : At a => rankValue ranked.table (id a i)) Nat.lt_wfRel.wf

/-- Type-valued accessibility has exactly the ordinary Acc meaning. A next
certificate requires an actual relation edge, never a guessed predecessor. -/
inductive Accessible {A : Type u} (R : A → A → Prop) : A → Type u
  | node {x} (next : ∀ y,R y x → Accessible R y) : Accessible R x

-- [proof->req~clafer-finite-traversal~1]
theorem accessible_sound {A : Type u} {R : A → A → Prop} {x : A} (h : Accessible R x) : Acc R x := by
  induction h with
  | node next ih => exact Acc.intro _ ih

-- Mathematical recursive proof construction; suppress unsupported generated
-- native recursor helpers, retaining full kernel reduction and no new axiom.
noncomputable def accessible_complete {A : Type u} {R : A → A → Prop} {x : A} (h : Acc R x) : Accessible R x :=
  Acc.rec (motive := fun x _ => Accessible R x) (fun _ _ ih => .node ih) h

-- [proof->req~clafer-finite-traversal~1]
theorem accessible_exact {A : Type u} (R : A → A → Prop) (x : A) : Nonempty (Accessible R x) ↔ Acc R x :=
  ⟨fun ⟨h⟩ => accessible_sound h,fun h => ⟨accessible_complete h⟩⟩

-- [proof->req~clafer-finite-traversal~1]
noncomputable def parent_accessible {a : Clafer.AST} (h : WellFormed a) (x : At a) : Accessible (Parent a) x :=
  accessible_complete ((parent_wellFounded h.parent_depth).apply x)
-- [proof->req~clafer-finite-traversal~1]
noncomputable def super_accessible {a : Clafer.AST} (h : WellFormed a) (x : At a) : Accessible (Super a) x :=
  accessible_complete ((super_wellFounded h.inheritance_rank).apply x)

/-- Arbitrary Type-valued induction step, with the actual predecessor edge. -/
def Step {A : Type u} (R : A → A → Prop) (P : A → Type v) (x : A) :=
  (∀ y,R y x → P y) → P x

/-- A finite-depth supply of callable steps; no P-value is stored. The chosen
relation may have arbitrarily many predecessors. The successor selector supplies
resources on demand rather than enumerating or deciding that relation. -/
inductive InductionSupply {A : Type u} (R : A → A → Prop) (P : A → Type v) : Nat → A → Type (max u v)
  | zero {x} (step : Step R P x) : InductionSupply R P 0 x
  | succ {n x} (step : Step R P x) (next : ∀ y,R y x → InductionSupply R P n y) :
      InductionSupply R P (n+1) x

-- [proof->req~clafer-finite-traversal~1]
def supply_zero_equiv {A : Type u} (R : A → A → Prop) (P : A → Type v) (x : A) :
    InductionSupply R P 0 x ≃ Step R P x where
  toFun s := match s with | .zero f => f
  invFun := .zero
  left_inv s := by cases s; rfl
  right_inv _ := rfl

-- [proof->req~clafer-finite-traversal~1]
def supply_succ_equiv {A : Type u} (R : A → A → Prop) (P : A → Type v) (n : Nat) (x : A) :
    InductionSupply R P (n+1) x ≃ Step R P x × (∀ y,R y x → InductionSupply R P n y) where
  toFun s := match s with | .succ f next => ⟨f,next⟩
  invFun s := .succ s.1 s.2
  left_inv s := by cases s; rfl
  right_inv s := by cases s; rfl

/-- Every ordinary global induction step supplies the complete protocol at
any finite depth. This does not copy an opaque native affine callback. -/
-- [proof->req~clafer-finite-traversal~1]
noncomputable def induction_supply {A : Type u} (R : A → A → Prop) (P : A → Type v)
    (step : ∀ x,Step R P x) : ∀ n x,InductionSupply R P n x
  | 0,x => .zero (step x)
  | n+1,x => .succ (step x) (fun y _ => induction_supply R P step n y)

-- [proof->req~clafer-finite-traversal~1]
theorem induction_supply_available {A : Type u} (R : A → A → Prop) (P : A → Type v)
    (step : ∀ x,Step R P x) (n : Nat) (x : A) : Nonempty (InductionSupply R P n x) :=
  ⟨induction_supply R P step n x⟩

/-- The native bounded recursion follows genuine edges, justified only by the
existing strictly decreasing measure. Zero excludes a predecessor by arithmetic. -/
-- [impl->req~clafer-finite-traversal~1]
noncomputable def bounded {A : Type u} {R : A → A → Prop} {P : A → Type v}
    (measure : A → Nat) (decrease : ∀ y x,R y x → measure y < measure x) :
    ∀ n x,measure x ≤ n → InductionSupply R P n x → P x
  | 0,x,fits,.zero step => step (fun y edge => False.elim (by have := decrease y x edge; omega))
  | n+1,x,fits,.succ step next => step (fun y edge => bounded measure decrease n y
      (by have := decrease y x edge; omega) (next y edge))

-- [proof->req~clafer-finite-traversal~1]
noncomputable def parent_induction {a : Clafer.AST} (P : At a → Type v) (h : WellFormed a) (x : At a)
    (resources : InductionSupply (Parent a) P (entry a x).depth x) : P x :=
  bounded (fun i => (entry a i).depth) (fun y x => (parent_facts_exact a).mp ⟨h.parent_depth⟩ x y)
    (entry a x).depth x (Nat.le_refl _) resources

-- [proof->req~clafer-finite-traversal~1]
noncomputable def super_induction {a : Clafer.AST} (P : At a → Type v) (ranked : Ranked a) (x : At a)
    (resources : InductionSupply (Super a) P (rankValue ranked.table (id a x)) x) : P x :=
  bounded (fun i => rankValue ranked.table (id a i))
    (fun y x => (super_facts_exact a ranked.table).mp ⟨ranked.facts⟩ x y)
    (rankValue ranked.table (id a x)) x (Nat.le_refl _) resources

-- [proof->req~clafer-finite-traversal~1]
noncomputable def super_from_valid {a : Clafer.AST} (P : At a → Type v) (h : WellFormed a) (x : At a) :
    Σ ranked : Ranked a,InductionSupply (Super a) P (rankValue ranked.table (id a x)) x → P x :=
  ⟨h.inheritance_rank,super_induction P h.inheritance_rank x⟩

/-- Actual induction for every ordinary step, not bounded search, decidable P,
or a precomputed family of P witnesses. -/
-- [proof->req~clafer-finite-traversal~1]
noncomputable def parent_eliminate {a : Clafer.AST} (h : WellFormed a) (P : At a → Type v)
    (step : ∀ x,Step (Parent a) P x) (x : At a) : P x :=
  parent_induction P h x (induction_supply (Parent a) P step _ x)
-- [proof->req~clafer-finite-traversal~1]
noncomputable def super_eliminate {a : Clafer.AST} (h : WellFormed a) (P : At a → Type v)
    (step : ∀ x,Step (Super a) P x) (x : At a) : P x :=
  super_induction P h.inheritance_rank x (induction_supply (Super a) P step _ x)

/-- Bridge parent/super relations at the exact native traversal indices. -/
-- [proof->req~clafer-finite-traversal~1]
theorem native_parent (a : BendResolvedSyntax.AST) (p d : a.Occurrence) :
    Parent a.decode (a.occurrencesEquiv p) (a.occurrencesEquiv d) ↔
      (a.lookup d).parent = some (a.lookup p).declaration.id := by
  unfold Parent id decl entry
  rw [← a.lookup_exact p,← a.lookup_exact d]
  rfl
-- [proof->req~clafer-finite-traversal~1]
theorem native_super (a : BendResolvedSyntax.AST) (s d : a.Occurrence) :
    Super a.decode (a.occurrencesEquiv s) (a.occurrencesEquiv d) ↔
      (a.lookup d).declaration.super = some (a.lookup s).declaration.id := by
  unfold Super id decl entry
  rw [← a.lookup_exact s,← a.lookup_exact d]
  rfl
end Clafer.BendInputValidity
