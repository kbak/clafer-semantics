module

public import FormalCD.Telematics.VC
public import FormalCD.BendIntegerExamples

/-! Guarded VC fixtures on the full unbounded integer domain. These are actual
bound VC formulas, not claims that every Figure 21b declaration is satisfied.
Q7 compares the ECU version below the display version and permits equality. -/

@[expose] public section
namespace FormalCD.BendVCExamples
open CategoryTheory DPGraph DPGraph.Predicates FormalCD.Telematics

abbrev Object := BendIntegerExamples.Object
abbrev realization := BendIntegerExamples.realization

def object : Bool → Object
  | false => .inr 0
  | true => .inr 1

theorem object_injective : Function.Injective object := by
  intro a b h
  cases a <;> cases b <;> simp_all [object]

def comp : Set Object := Set.range object
def component (b : Bool) : comp := ⟨object b,⟨b,rfl⟩⟩
def view (b : Bool) : Set Object := {object b}
def point (b : Bool) : view b := ⟨object b,rfl⟩

def pick (display ecu : Int) : Bool → Int
  | false => display
  | true => ecu

def Server : Bool → Type
  | false => Empty
  | true => Unit

def between (H : Type) (a b : Bool) : Span (view a) (view b) :=
  ⟨H,fun _ => point a,fun _ => point b⟩

def inclusion (b : Bool) : Span (view b) comp :=
  ⟨Unit,fun _ => point b,fun _ => component b⟩

def version (display ecu : Int) : Span comp realization.domain :=
  ⟨Bool,component,fun b => ⟨realization.encode (pick display ecu b),⟨pick display ecu b,rfl⟩⟩⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem inclusion_valid (b : Bool) : Inclusion (inclusion b) := by
  refine ⟨⟨fun _ _ _ => Subsingleton.elim (α := Unit) _ _,?_⟩,fun _ => rfl⟩
  intro a
  exact ⟨(),Subtype.ext a.property.symm⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem version_total_single (display ecu : Int) : Total (version display ecu) ∧ SingleValued (version display ecu) := by
  constructor
  · rintro ⟨x,b,h⟩
    exact ⟨b,Subtype.ext h⟩
  · intro a b h
    exact object_injective (congrArg Subtype.val h)

-- [proof->req~formalcd-vc-semantics~1]
theorem version_one (display ecu : Int) : TargetMultiplicity ⟨1,.finite 1⟩ (version display ecu) :=
  (one_iff_total_single _).mpr (version_total_single display ecu)

def observedValue (display ecu : Int) (b : Bool) : Int :=
  realization.decode ((version display ecu).target b).val

-- [proof->req~formalcd-vc-semantics~1]
theorem observedValue_exact (display ecu : Int) (b : Bool) :
    observedValue display ecu b = versionValue realization (version display ecu)
      (version_total_single display ecu).1 (component b) :=
  (versionValue_link realization (version display ecu)
    (version_total_single display ecu).1 (version_total_single display ecu).2 b).symm

-- [impl->req~formalcd-vc-semantics~1]
def model (served : Bool) (display ecu : Int) : graph ⥤q semanticGraph Object where
  obj | .comp => comp | .ecu => view true | .display => view false | .int => realization.domain
  map | .i1 => inclusion true | .i2 => inclusion false
      | .server => between (Server served) false true
      | .display => between (Server served) true false
      | .version => version display ecu

-- The inherited witnesses use the actual inclusion and version links.
-- [proof->req~formalcd-vc-semantics~1]
theorem inherited_exact (display ecu : Int) (b : Bool) (n : Int) :
    InheritedVersion realization (inclusion b) (version display ecu) (point b) n ↔ n = pick display ecu b := by
  constructor
  · rintro ⟨i,v,_,joined,decoded⟩
    have hv : v = b := object_injective (congrArg Subtype.val joined)
    subst v
    exact decoded.symm
  · intro h
    exact ⟨(),b,rfl,rfl,h.symm⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem served_meaning (display ecu : Int) :
    VCMeaning realization (vcBinding.comp (model true display ecu)) ↔ ecu ≤ display := by
  constructor
  · intro h
    exact h.2 () display ecu ((inherited_exact display ecu false display).mpr rfl)
      ((inherited_exact display ecu true ecu).mpr rfl)
  · intro h
    refine ⟨rfl,?_⟩
    intro s nd ne hd he
    have hd' := (inherited_exact display ecu false nd).mp hd
    have he' := (inherited_exact display ecu true ne).mp he
    simpa only [hd',he',pick] using h

-- [proof->req~formalcd-vc-semantics~1]
theorem unserved_meaning (display ecu : Int) : VCMeaning realization (vcBinding.comp (model false display ecu)) :=
  ⟨rfl,fun s => s.elim⟩

-- [proof->req~formalcd-vc-semantics~1]
theorem satisfaction_exact (served : Bool) (display ecu : Int) :
    (interpretation realization).Satisfies (model served display ecu) vc ↔ (served = true → ecu ≤ display) := by
  rw [satisfies_vc]
  cases served with
  | false => exact ⟨fun _ h => Bool.noConfusion h,fun _ => unserved_meaning display ecu⟩
  | true => simpa using served_meaning display ecu

-- [proof->req~formalcd-vc-witnesses~1]
theorem greater : (interpretation realization).Satisfies (model true 9 7) vc :=
  (satisfaction_exact true 9 7).mpr (by decide)

-- [proof->req~formalcd-vc-witnesses~1]
theorem equal : (interpretation realization).Satisfies (model true 7 7) vc :=
  (satisfaction_exact true 7 7).mpr (by decide)

-- [proof->req~formalcd-vc-witnesses~1]
theorem lower : ¬ (interpretation realization).Satisfies (model true 7 9) vc := by
  rw [satisfaction_exact]; decide

-- [proof->req~formalcd-vc-witnesses~1]
theorem negative : (interpretation realization).Satisfies (model true (-2) (-5)) vc :=
  (satisfaction_exact true (-2) (-5)).mpr (by decide)

-- [proof->req~formalcd-vc-witnesses~1]
theorem crossing : (interpretation realization).Satisfies (model true 0 (-1)) vc :=
  (satisfaction_exact true 0 (-1)).mpr (by decide)

-- [proof->req~formalcd-vc-witnesses~1]
theorem unserved : (interpretation realization).Satisfies (model false 7 9) vc :=
  (satisfaction_exact false 7 9).mpr (by decide)

def wideVersion (display ecu : Int) : Span comp (Set.univ : Set Object) :=
  ⟨Bool,component,fun b => ⟨realization.encode (pick display ecu b),Set.mem_univ _⟩⟩

def wideModel (served : Bool) (display ecu : Int) : graph ⥤q semanticGraph Object where
  obj | .comp => comp | .ecu => view true | .display => view false | .int => Set.univ
  map | .i1 => inclusion true | .i2 => inclusion false
      | .server => between (Server served) false true
      | .display => between (Server served) true false
      | .version => wideVersion display ecu

-- Absence of servers does not erase the integer-domain obligation.
-- [proof->req~formalcd-vc-semantics~1]
theorem wrong_domain (served : Bool) (display ecu : Int) :
    ¬ (interpretation realization).Satisfies (wideModel served display ecu) vc := by
  intro h
  have domain : (Set.univ : Set Object) = realization.domain := h.1
  exact BendIntegerExamples.off_domain 3 (domain ▸ Set.mem_univ (Sum.inr 3))

-- [impl->req~formalcd-vc-semantics~1]
def check (served : Bool) (display ecu : Int) : Bool :=
  if served then decide (observedValue display ecu true ≤ observedValue display ecu false) else true

-- [proof->req~formalcd-vc-semantics~1]
theorem checker_exact (served : Bool) (display ecu : Int) :
    check served display ecu = true ↔ (interpretation realization).Satisfies (model served display ecu) vc := by
  rw [satisfaction_exact]
  cases served <;> simp [check,observedValue,version,pick,realization,BendIntegerExamples.realization]
  exact ⟨of_decide_eq_true,fun h => decide_eq_true h⟩

def bit (value : Bool) : Nat := if value then 1 else 0

def observations : List Nat :=
  [bit (check true 9 7),bit (check true 7 7),bit (check true 7 9),
   bit (check true (-2) (-5)),bit (check true (-5) (-2)),
   bit (check true 0 (-1)),bit (check true (-1) 0),bit (check false 7 9)]

-- [proof->req~formalcd-vc-witnesses~1]
theorem observations_eq : observations = [1,1,0,1,0,1,0,1] := rfl

end FormalCD.BendVCExamples
