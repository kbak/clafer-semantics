module

public import FormalCD.Gluing

/-! Independent ordinary referent gluing with repeated roles, infinite vertices,
parallel arrows and effective defaults. Computable observations are related to the
ordinary choice-based target by its full labeling equations. -/

@[expose] public section
namespace FormalCD.BendReferentDescentExamples
open CategoryTheory DPGraph.Gluing DPGraph.Predicates

inductive ArrowId where
  | first | second | ordinary | bag | authored
  deriving DecidableEq
abbrev Vertex := Bool × Nat
abbrev Edge := Bool × ArrowId

def src : ArrowId → Nat | .first => 1 | .second => 2 | .ordinary | .bag | .authored => 3
def tgt : ArrowId → Nat | .first | .second => 3 | .ordinary | .bag | .authored => 0
def ends (e : Edge) : Vertex × Vertex := ((e.1,src e.2),(e.1,tgt e.2))
def vertices : Vertex → Nat := Prod.snd
def arrows : Edge → ArrowId := Prod.snd

def registry : Registry where
  Id := Unit
  name _ := "Unit"
  kind _ := .singleton

def metadata : Gluing.Metadata Vertex Edge registry where
  className v := if v.2 = 0 then "Unit" else "Node"
  mapName e := match e.2 with | .first | .second => "isA" | .ordinary => "values" | .bag | .authored => "bag"
  predefined v := if v.2 = 0 then some () else none
  mode e := match e.2 with | .first | .second => .inclusion | .ordinary => .ordinary | .bag | .authored => .bag

-- [proof->req~formalcd-referent-descent~1]
theorem compatible : Gluing.Compatible ends vertices arrows metadata where
  source _ _ h := congrArg src h
  target _ _ h := congrArg tgt h
  class_name _ _ h := congrArg (fun n => if n = 0 then "Unit" else "Node") h
  map_name _ _ h := congrArg (fun e => match e with | .first | .second => "isA" | .ordinary => "values" | .bag | .authored => "bag") h
  predefined _ _ h := congrArg (fun n => if n = 0 then some () else none) h
  mode _ _ h := congrArg (fun e => match e with | .first | .second => MapMode.inclusion | .ordinary => .ordinary | .bag | .authored => .bag) h

-- [proof->req~formalcd-referent-descent~1]
theorem naming : Gluing.Naming vertices metadata where
  predefined_name := by rintro ⟨copy,n⟩ i h; cases n <;> simp_all [metadata,registry]
  user_name := by rintro ⟨copy,n⟩ h ⟨i,hi⟩; cases n <;> simp_all [metadata,registry]
  unique_predefined := by rintro ⟨copy,n⟩ ⟨other,m⟩ i hn hm; cases n <;> cases m <;> simp_all [metadata,vertices]
  inclusion_name := by rintro ⟨copy,e⟩ h; cases e <;> simp_all [metadata]

inductive Declaration where
  | inclusion (copy which : Bool)
  | setValued (copy which : Bool)
  | total (copy : Bool)

def firstEdge (copy which : Bool) : Edge := (copy,if which then .second else .first)
def valueEdge (copy which : Bool) : Edge := (copy,if which then .authored else .ordinary)

def declarations : Declaration → DPGraph.Formula Vocabulary.builtins.signature (origin ends)
  | .inclusion copy which => inclusionFormula (G := origin ends) (edge ends (firstEdge copy which))
  | .setValued copy which => setValuedFormula (G := origin ends) (edge ends (valueEdge copy which))
  | .total copy => ⟨.total,arrowBinding (edge ends (copy,.ordinary))⟩

-- [proof->req~formalcd-referent-descent~1]
theorem defaults : Gluing.Defaults ends metadata declarations where
  inclusion := by
    rintro ⟨copy,e⟩ h
    cases e with
    | first => exact ⟨.inclusion copy false,rfl⟩
    | second => exact ⟨.inclusion copy true,rfl⟩
    | ordinary => cases h
    | bag => cases h
    | authored => cases h
  ordinary := by
    rintro ⟨copy,e⟩ h
    cases e with
    | ordinary => exact ⟨.setValued copy false,rfl⟩
    | first => cases h
    | second => cases h
    | bag => cases h
    | authored => cases h

noncomputable def raw := Gluing.raw ends vertices arrows metadata compatible declarations
noncomputable def diagram := Gluing.cd compatible declarations naming defaults

-- [proof->req~formalcd-referent-descent~1]
theorem target_wellFormed : raw.WellFormed := Gluing.raw_wellFormed compatible declarations naming defaults

theorem source_occurrences_distinct : (false,(0 : Nat)) ≠ (true,0) := by decide

theorem duplicate_predefined : metadata.predefined (false,0) = some () ∧ metadata.predefined (true,0) = some () := ⟨rfl,rfl⟩

theorem merged : identify vertices (false,0) = identify vertices (true,0) := rfl

theorem source_identity_uniqueness_impossible
    (h : ∀ v w i, metadata.predefined v = some i → metadata.predefined w = some i → v = w) : False :=
  source_occurrences_distinct (h (false,0) (true,0) () rfl rfl)

theorem parallel_distinct : identify arrows (true,.ordinary) ≠ identify arrows (false,.bag) := by
  intro h
  have h' := congrArg Subtype.val h
  cases h'

theorem repeated_declarations :
    (declarations (.inclusion false false)).translate (label ends vertices arrows compatible.toIncidence) =
    (declarations (.inclusion true false)).translate (label ends vertices arrows compatible.toIncidence) := by
  apply congrArg (DPGraph.Formula.mk (σ := Vocabulary.builtins.signature) .inclusion)
  apply Prefunctor.ext (by intro x; cases x <;> rfl)
  intro x y e
  cases e
  rfl

noncomputable def targetBag := setValuedFormula
  ((label ends vertices arrows compatible.toIncidence).map (edge ends (false,.bag)))

-- [proof->req~formalcd-referent-descent~1]
theorem bag_no_default : targetBag ∉ raw.declarations := by
  rintro ⟨i,h⟩
  cases i with
  | inclusion copy which =>
    have hs := congrArg DPGraph.Formula.symbol h
    cases hs
  | total copy =>
    have hs := congrArg DPGraph.Formula.symbol h
    cases hs
  | setValued copy which =>
    change (setValuedFormula (G := origin ends) (edge ends (valueEdge copy which))).translate
      (label ends vertices arrows compatible.toIncidence) = targetBag at h
    have h := (FormalCD.setValuedFormula_translate (G := origin ends) (edge ends (valueEdge copy which))
      (label ends vertices arrows compatible.toIncidence)).symm.trans h
    cases which
    · have hb : arrowBinding ((label ends vertices arrows compatible.toIncidence).map (edge ends (copy,.ordinary))) =
          arrowBinding ((label ends vertices arrows compatible.toIncidence).map (edge ends (false,.bag))) := by injection h
      have he := Prefunctor.congr_hom hb Arity.UnaryEdge.arrow
      have hk := congrArg (fun e => e.val.val) he
      cases hk
    · have hb : arrowBinding ((label ends vertices arrows compatible.toIncidence).map (edge ends (copy,.authored))) =
          arrowBinding ((label ends vertices arrows compatible.toIncidence).map (edge ends (false,.bag))) := by injection h
      have he := Prefunctor.congr_hom hb Arity.UnaryEdge.arrow
      have hk := congrArg (fun e => e.val.val) he
      cases hk

-- [proof->req~formalcd-referent-descent~1]
theorem authored_bag : (declarations (.setValued false true)).translate
    (label ends vertices arrows compatible.toIncidence) ∈ raw.declarations := ⟨.setValued false true,rfl⟩

def conflictMetadata : Gluing.Metadata Vertex Edge registry :=
  {metadata with className := fun v => if v.2 = 0 then "Unit" else if v.1 then "Other" else "Node"}

-- [proof->req~formalcd-referent-descent~1]
theorem conflicting_names : ¬ Gluing.Compatible ends vertices arrows conflictMetadata := by
  intro h
  exact (by decide : "Node" ≠ "Other") (h.class_name (false,1) (true,1) rfl)

def modeConflict : Gluing.Metadata Vertex Edge registry :=
  {metadata with mode := fun e => if e.1 then .bag else metadata.mode e}

theorem conflicting_modes : ¬ Gluing.Compatible ends vertices arrows modeConflict := by
  intro h
  have eq := h.mode (false,.ordinary) (true,.ordinary) rfl
  cases eq

def duplicateMetadata : Gluing.Metadata Vertex Edge registry :=
  {metadata with className := fun _ => "Unit",predefined := fun _ => some ()}

theorem different_referents : ¬ Gluing.Naming vertices duplicateMetadata := by
  intro h
  have eq := h.unique_predefined (false,0) (false,1) () rfl rfl
  cases eq

def missing : Empty → DPGraph.Formula Vocabulary.builtins.signature (origin ends) := Empty.elim

theorem missing_ordinary : ¬ Gluing.Defaults ends metadata missing := by
  intro h
  obtain ⟨i,_⟩ := h.ordinary (false,.ordinary) rfl
  exact i.elim

theorem missing_inclusion : ¬ Gluing.Defaults ends metadata missing := by
  intro h
  obtain ⟨i,_⟩ := h.inclusion (false,.first) rfl
  exact i.elim

def badEnds (e : Edge) : Vertex × Vertex :=
  ((e.1,if e.1 then 99 else src e.2),(e.1,tgt e.2))

theorem conflicting_incidence : ¬ Incidence badEnds vertices arrows := by
  intro h
  have eq := h.source (false,.first) (true,.first) rfl
  cases eq

theorem infinite_vertices : Infinite (Used vertices) :=
  Infinite.of_injective (fun n => identify vertices (false,n)) (by intro x y h; exact congrArg Subtype.val h)

theorem isolated (n : Nat) (e : Edge) : vertices (ends e).1 ≠ n+4 ∧ vertices (ends e).2 ≠ n+4 := by
  rcases e with ⟨copy,e⟩
  cases e <;> simp [ends,vertices,src,tgt]

def ambient (v : Vertex) : Option Nat := some v.2

theorem unused_ambient : (none : Option Nat) ∉ Set.range ambient := by
  rintro ⟨v,h⟩
  cases h

def edgeIndex : ArrowId → Nat | .first => 0 | .second => 1 | .ordinary => 2 | .bag => 3 | .authored => 4

-- Runtime values use the computable sides of the checked ordinary label laws.
def observations : List Nat :=
  [(metadata.className (false,1)).length,(metadata.className (false,0)).length,
    (identify vertices (true,0)).val,(identify vertices (true,9)).val,
    edgeIndex (identify arrows (true,.ordinary)).val]

-- [proof->req~formalcd-referent-descent~1]
theorem actual_observations :
    [(raw.className (identify vertices (false,1))).length,(raw.className (identify vertices (false,0))).length,
      ((label ends vertices arrows compatible.toIncidence).obj (true,0)).val,
      ((label ends vertices arrows compatible.toIncidence).obj (true,9)).val,
      edgeIndex ((label ends vertices arrows compatible.toIncidence).map (edge ends (true,.ordinary))).val.val] = observations := by
  simp only [raw,Gluing.className_label]
  rfl

theorem observations_exact : observations = [4,4,0,9,2] := rfl

end FormalCD.BendReferentDescentExamples
