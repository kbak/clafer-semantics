module

public import Clafer.Examples

/-! Independent ordinary role/realization witnesses. Every target has infinitely
many isolated natural vertices and original arrow IDs. The native mathematical
correspondence is not imported. -/

@[expose] public section
namespace Clafer.BendShapeRolesExamples
open CategoryTheory Roles Clafer.Examples

inductive Edge where
  | ordinary : Nat → Edge
  | bag : Nat → Edge
  | inclusion : Nat → Edge
  deriving DecidableEq

def carrier : Quiv := ⟨Nat,⟨fun a b => {_edge : Edge // a = 0 ∧ b = 0}⟩⟩
def registry : FormalCD.Registry := ⟨Empty,Empty.elim,Empty.elim⟩
def edgeName : Edge → String
  | .ordinary _ | .bag _ => "map"
  | .inclusion _ => "isA"
def edgeMode (flag : Bool) : Edge → FormalCD.MapMode
  | .ordinary _ => .ordinary
  | .bag _ => if flag then .bag else .ordinary
  | .inclusion _ => .inclusion

def raw (flag : Bool) : FormalCD.Raw registry where
  carrier := carrier
  declarations := Set.univ
  className _ := "object"
  mapName e := edgeName e.val
  predefined _ := none
  mode e := edgeMode flag e.val

-- [proof->req~clafer-individual-shapes~1]
theorem target_valid (flag : Bool) : (raw flag).WellFormed where
  predefined_name := by intro c i; exact i.elim
  user_name := by intro c _ ⟨i,_⟩; exact i.elim
  unique_predefined := by intro c d i; exact i.elim
  inclusion_name := by
    intro a b e h
    rcases e with ⟨e,he⟩
    cases e <;> cases flag <;> simp_all [raw,edgeMode,edgeName]
  inclusion_decl := by intro a b e _; trivial
  ordinary_decl := by intro a b e _; trivial

-- [proof->req~clafer-individual-shapes~1]
theorem isolated (n : Nat) : IsEmpty ((n+1 : carrier) ⟶ (show carrier from (0 : Nat))) ∧
    IsEmpty ((show carrier from (0 : Nat)) ⟶ (n+1 : carrier)) := by
  constructor
  · exact ⟨fun e => Nat.noConfusion e.property.1⟩
  · exact ⟨fun e => Nat.noConfusion e.property.2⟩

def mapId : Roles.MapRole → Nat
  | .head => 0 | .parent => 1 | .dereference => 2 | .target => 3
def classId : Roles.ClassRole → Nat
  | .head => 0 | .source => 1 | .target => 2

def image (k : Kind) (r : Roles.MapRole) : Edge :=
  if Roles.mode k r = .bag then .bag (mapId r) else .ordinary (mapId r)

theorem image_mode (k : Kind) (r : Roles.MapRole) : edgeMode true (image k r) = Roles.mode k r := by
  cases k <;> cases r <;> rfl

def binding (s : Shape) : s.carrier ⥤q carrier where
  obj _ := (0 : Nat)
  map e := ⟨image s.kind e.val,rfl,rfl⟩

-- [proof->req~clafer-individual-shapes~1]
def realization (s : Shape) : s.Realization (raw true) where
  binding := binding s
  modes e := image_mode s.kind e.val

-- [proof->req~clafer-individual-shapes~1]
def inclusion (sub sup : Shape) : Shape.Inclusions (realization sub) (realization sup) where
  map r := ⟨Edge.inclusion (classId r.val),rfl,rfl⟩
  inclusion _ := rfl

-- [proof->req~clafer-individual-shapes~1]
theorem inclusion_declared (sub sup : Shape) (r : Shape.SharedClass sub sup) :
    FormalCD.inclusionFormula ((inclusion sub sup).map r) ∈ (raw true).declarations :=
  (inclusion sub sup).declared (target_valid true) r

-- [proof->req~clafer-individual-shapes~1]
def selectedSuper : Shape.OptionalInclusions (realization setShape) (some abstractReferenceShape) :=
  ⟨realization abstractReferenceShape,inclusion setShape abstractReferenceShape⟩
-- [proof->req~clafer-individual-shapes~1]
def absentSuper : Shape.OptionalInclusions (realization setShape) none := ⟨⟩

/-- The metadata mutation preserves a well-formed target and the entire fixed
binding. It fails the actual mode obligation of the bag target arrow. -/
-- [proof->req~clafer-individual-shapes~1]
theorem mutation_rejected : ¬ ∀ {a b} (edge : a ⟶ b),
    (raw false).mode ((binding bagShape).map edge) = Roles.mode bagShape.kind edge.val := by
  intro modes
  have mismatch := modes (Roles.arrow bagTargetMap)
  change FormalCD.MapMode.ordinary = FormalCD.MapMode.bag at mismatch
  cases mismatch

-- [proof->req~clafer-individual-shapes~1]
theorem mutation_no_realization : ¬ ∃ r : bagShape.Realization (raw false),r.binding = binding bagShape := by
  rintro ⟨r,h⟩
  exact mutation_rejected (by rw [← h]; exact r.modes)

-- [proof->req~clafer-individual-shapes~1]
theorem abstract_head : Nonempty abstractShape.carrier := abstract_basic_keeps_head
-- [proof->req~clafer-individual-shapes~1]
theorem abstract_target : (Roles.mapSource abstractDeref).val = .head ∧
    (Roles.mapTarget abstractDeref).val = .target := abstract_reference_incidence
-- [proof->req~clafer-individual-shapes~1]
theorem impossible_incidence : IsEmpty {e : (Roles.head .basic true) ⟶
    (⟨.source,rfl⟩ : Roles.Class .basic true) // e.val = .head} := wrong_head_incidence_uninhabitable

/-- Local decoding ignores this deliberately cyclic super ID; full input
well-formedness belongs to a different contract. -/
def localDeclaration (kind : Kind) : Declaration where
  id := ⟨42⟩
  name := "κλάση"
  origin := .user
  reference := match kind with | .basic => .basic | .referenceSet => .set ⟨99⟩ | .referenceBag => .bag ⟨99⟩
  super := some ⟨42⟩
  authoredAbstract := false
  isAbstract := true
  multiplicity := ⟨none,⟨2,.finite 5⟩⟩
  group := ⟨none,.opt⟩
  constraints := []
def located (kind : Kind) (parent : Option DeclId) : Located := ⟨localDeclaration kind,parent,7⟩
-- [proof->req~clafer-individual-shapes~1]
theorem local_metadata (kind : Kind) (parent : Option DeclId) :
    (located kind parent).shape.name = "κλάση" ∧
    (located kind parent).shape.multiplicity = ⟨2,.finite 5⟩ := ⟨rfl,rfl⟩
-- [proof->req~clafer-individual-shapes~1]
theorem local_parent (kind : Kind) (parent : Option DeclId) :
    (located kind parent).shape.hasParent = parent.isSome := rfl

-- The executable inventory uses the existing finite role subtypes.
def classes (k : Kind) (p : Bool) : Nat := Fintype.card (Roles.Class k p)
def maps (k : Kind) (p : Bool) : Nat := Fintype.card (Roles.Map k p)
def sharedCount : Nat := Fintype.card (Shape.SharedClass setShape abstractReferenceShape)
def status {P : Prop} (_ : P) : Nat := 1
def modeNumber : FormalCD.MapMode → Nat
  | .ordinary => 0 | .inclusion => 1 | .bag => 2

def actualTarget (flag : Bool) : FormalCD.MapMode :=
  (raw flag).mode ((binding bagShape).map (Roles.arrow bagTargetMap))

-- [itest->req~clafer-individual-shapes~1]
-- [itest->req~clafer-finite-traversal~1]
def observations (flag : Bool) : List Nat :=
  [classes .basic true,maps .basic true,classes .referenceSet true,maps .referenceSet true,
   classes .referenceBag true,maps .referenceBag true,classes .basic false,maps .basic false,
   classes .referenceSet false,maps .referenceSet false,classes .referenceBag false,maps .referenceBag false,
   sharedCount,status (inclusion_declared setShape abstractReferenceShape (Shape.headInclusion _ _)),
   modeNumber (actualTarget flag)]

-- [proof->req~clafer-finite-traversal~1]
theorem observation_exact : observations true = [2,2,3,4,3,4,1,0,2,1,2,1,2,1,2] := by decide
-- [proof->req~clafer-individual-shapes~1]
theorem mutation_observation : observations false = [2,2,3,4,3,4,1,0,2,1,2,1,2,1,0] := by decide
end Clafer.BendShapeRolesExamples
