module
public import Clafer.MCS.Metamodel

/-! Independent ordinary Figure 23 observations and correction-boundary
refutations. The native inventory and declaration presentation are not imported. -/
@[expose] public section
namespace Clafer.BendMCSMetamodelExamples
open CategoryTheory DPGraph DPGraph.Predicates FormalCD
open MCS.Metamodel

-- [proof->req~clafer-mcs-metamodel~1]
theorem actual_supported : raw.WellFormed := wellFormed
-- [proof->req~clafer-mcs-metamodel~1]
theorem actual_args : vocabulary.embed ⟨.total,arrowBinding (G := graph) Edge.args⟩ ∈ raw.declarations := args_total_declared
-- [proof->req~clafer-mcs-metamodel~1]
theorem actual_key : vocabulary.embed ⟨.key 2,keyBinding⟩ ∈ raw.declarations := literal_key_declared
-- [proof->req~clafer-mcs-metamodel~1]
theorem args_bag : raw.mode Edge.args = .bag := rfl
-- [proof->req~clafer-mcs-metamodel~1]
theorem same_name_distinct : edgeName Edge.headClass = edgeName Edge.headMap ∧
    (⟨.clafer,.classRole,Edge.headClass⟩ : Σ a b : graph,a ⟶ b) ≠ ⟨.clafer,.mapRole,Edge.headMap⟩ := by
  constructor
  · rfl
  · intro h
    have q := congrArg (fun x : Σ a b : graph,a ⟶ b => x.2.1) h
    cases q

theorem same_binding {p : vocabulary.signature.Symbol} {a b : vocabulary.signature.arity p ⥤q graph}
    (h : Formula.mk (σ := vocabulary.signature) p a = Formula.mk p b) : a = b := by cases h;rfl

def candidate (lower : Nat) : Formula vocabulary.signature graph :=
  vocabulary.embed ⟨.sourceMultiplicity ⟨lower,.finite 1⟩,arrowBinding (G := graph) Edge.parentMap⟩
-- [proof->req~clafer-mcs-metamodel~1]
theorem original_candidate : candidate 0 ∈ raw.declarations := corrected_declared Edge.parentMap rfl
-- [proof->req~clafer-mcs-metamodel~1]
theorem one_parent_rejected : candidate 1 ∉ raw.declarations := by
  intro h
  rcases h with incl | ordinary | total | single | owned | corrected | cover | disjoint | key | nd | ad
  · rcases incl with ⟨_,_,_,_,equal⟩;cases congrArg Formula.symbol equal
  · rcases ordinary with ⟨_,_,_,_,equal⟩;cases congrArg Formula.symbol equal
  · rcases total with ⟨_,_,_,_,equal⟩;cases congrArg Formula.symbol equal
  · rcases single with ⟨_,_,_,_,equal⟩;cases congrArg Formula.symbol equal
  · rcases owned with ⟨a,b,e,enabled,equal⟩
    have binding := same_binding equal
    have target := congrArg (fun b => b.obj Arity.Unary.target) binding
    cases e <;> simp only [isOwned] at enabled <;> cases enabled <;> cases target
  · rcases corrected with ⟨_,_,_,_,equal⟩;cases congrArg Formula.symbol equal
  · cases congrArg Formula.symbol cover
  · cases congrArg Formula.symbol disjoint
  · cases congrArg Formula.symbol key
  · cases congrArg Formula.symbol nd
  · cases congrArg Formula.symbol ad

-- [proof->req~clafer-mcs-metamodel~1]
theorem args_set_rejected : vocabulary.embed (setValuedFormula Edge.args) ∉ raw.declarations := by
  intro h
  rcases h with incl | ordinary | total | single | owned | corrected | cover | disjoint | key | nd | ad
  · rcases incl with ⟨_,_,_,_,equal⟩;cases congrArg Formula.symbol equal
  · rcases ordinary with ⟨a,b,e,enabled,equal⟩
    have binding := same_binding equal
    have origin := congrArg (fun b => b.obj Arity.Unary.source) binding
    have target := congrArg (fun b => b.obj Arity.Unary.target) binding
    cases e <;> simp only [edgeMode] at enabled <;> cases enabled <;> solve | cases origin | cases target
  · rcases total with ⟨_,_,_,_,equal⟩;cases congrArg Formula.symbol equal
  · rcases single with ⟨_,_,_,_,equal⟩;cases congrArg Formula.symbol equal
  · rcases owned with ⟨_,_,_,_,equal⟩;cases congrArg Formula.symbol equal
  · rcases corrected with ⟨_,_,_,_,equal⟩;cases congrArg Formula.symbol equal
  · cases congrArg Formula.symbol cover
  · cases congrArg Formula.symbol disjoint
  · cases congrArg Formula.symbol key
  · cases congrArg Formula.symbol nd
  · cases congrArg Formula.symbol ad

-- [proof->req~clafer-mcs-metamodel~1]
theorem correction_exact (e : Σ a b : graph,a ⟶ b) : corrected e.2.2 = true ↔
    e ∈ [⟨.clafer,.mapRole,.headMap⟩,⟨.clafer,.mapRole,.parentMap⟩,⟨.clafer,.mapRole,.drefMap⟩,
      ⟨.clafer,.mapRole,.targetMap⟩,⟨.clafer,.inclRole,.superS⟩,⟨.clafer,.inclRole,.superH⟩,⟨.clafer,.inclRole,.superT⟩] := by
  rcases e with ⟨a,b,e⟩
  cases e <;> simp [corrected]
  all_goals
    repeat' apply And.intro
    all_goals
      intro equal
      have bad := congrArg Sigma.fst equal
      cases bad

-- [proof->req~clafer-mcs-metamodel~1]
theorem discipline_identity (d : Discipline) : (discipline d).binding = Prefunctor.id graph := rfl
-- [proof->req~clafer-mcs-metamodel~1]
theorem discipline_declared (d : Discipline) : discipline d ∈ raw.declarations := by
  cases d
  · right;right;right;right;right;right;right;right;right;left;rfl
  · right;right;right;right;right;right;right;right;right;right;rfl

def nodes : List Node := [.clafer,.role,.classRole,.mapRole,.inclRole,.string,.predefStr,.formula,.signature]
-- [proof->req~clafer-mcs-metamodel~1]
theorem nodes_complete (n : Node) : n ∈ nodes := by cases n <;> simp [nodes]
-- [proof->req~clafer-mcs-metamodel~1]
theorem nodes_distinct : nodes.Nodup := by decide

def certified (_ : CDOver vocabulary Shape.roleRegistry) : Nat := 1
def declared {f : Formula vocabulary.signature graph} (_ : f ∈ raw.declarations) : Nat := 1
def lower : vocabulary.signature.Symbol → Nat
  | .inl (.sourceMultiplicity r) => r.lower
  | _ => 0
def modeCode : MapMode → Nat
  | .ordinary => 0 | .inclusion => 1 | .bag => 2

def observationsFor (candidateLower : Nat) : List Nat :=
  [nodes.length,edges.length,(edges.filter (fun e => corrected e.2.2)).length,
   certified diagram,declared actual_args,modeCode (raw.mode Edge.args),declared actual_key,
   lower (vocabulary.embed ⟨.sourceMultiplicity one,arrowBinding (G := graph) Edge.headClass⟩).symbol,
   lower (vocabulary.embed ⟨.sourceMultiplicity optional,arrowBinding (G := graph) Edge.parentMap⟩).symbol,
   lower (vocabulary.embed ⟨.sourceMultiplicity optional,arrowBinding (G := graph) Edge.superH⟩).symbol,
   lower (vocabulary.embed ⟨.sourceMultiplicity one,arrowBinding (G := graph) Edge.formulas⟩).symbol,
   if edgeName Edge.headClass == edgeName Edge.headMap then 1 else 0,
   lower (candidate candidateLower).symbol]
def observations := observationsFor 0
end Clafer.BendMCSMetamodelExamples
