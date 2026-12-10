import Base
import ./Lookup.bend as Lookup
import ./Input.bend as CompileInput
import ./Family.bend as CompileFamily
import ./Labels.bend as CompileLabels
import ./Source.bend as Source
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ../validity/Occurrence.bend as Occurrence
import ../mcs_family/Family.bend as Family
import ../mcs_family/WellFormed.bend as FamWF
import ../mcs_family/Occurrence.bend as FamOcc
import ../mcs_labels/Naming.bend as Naming
import ../constraint_typing/Constraint.bend as ConstraintTyping
import ../../DPGraph/navigation/FiniteOrder.bend as Order

# [itest->req~clafer-mcs-disciplines~1]
# [itest->req~clafer-finite-traversal~1]
def accept(-P: Type, proof: P) -> Nat:
  1n

def reject(-P: Data, proof: @+x: P -> Empty) -> Nat:
  0n

def reject_type(-P: Type, proof: P -> Empty) -> Nat:
  0n

def main() -> List<&2,Nat>:
  [List.length(&2,Traversal.Located,Traversal.ast_entries(Source.ast())),
   accept(FamWF.WellFormed<Occurrence.At(Source.ast()),Source.family()>,Fixture.family_valid()),
   accept(Naming.Naming<Occurrence.At(Source.ast()),Occurrence.At(Source.ast()),Context.DeclId,
     FamOcc.MapId<Occurrence.At(Source.ast()),Source.family()>,
     Source.family(),Fixture.roles(),Fixture.labels()>,
     Fixture.naming_valid()),
   accept(Family.TargetAt(Occurrence.At(Source.ast()),Source.family(),Source.c4(),Some{Source.c5()}) &
     Family.TargetAt(Occurrence.At(Source.ast()),Source.family(),Source.c5(),Some{Source.c4()}),
     Fixture.cyclic_references_resolved()),
   accept({Family.group(Occurrence.At(Source.ast()),CompileFamily.row_at(Source.ast(),Source.nested())) ==
     Syntax.GroupMultiplicity{Some{Syntax.Xor{}},Syntax.Xor{}} : Syntax.GroupMultiplicity},
     Fixture.empty_xor_metadata_preserved()),
   accept({CompileInput.boundary(Source.ast(),Source.q0()) ==
     CompileInput.boundary(Source.ast(),Source.q1()) : Context.Constraint} &
     ({Source.q0() == Source.q1() : CompileInput.ConstraintId<Source.ast()>} -> Empty),
     Fixture.repeated_constraint_boundaries()),
   accept(ConstraintTyping.Input<Source.ast(),Source.zero_constraint(),CompileInput.boundary(Source.ast(),Source.q0())>,
     Fixture.zero_generic_input_accepted()),
   reject(CompileFamily.DirectChild<Source.ast(),Source.c0(),Source.nested()>,
     Fixture.nested_has_no_direct_children),
   reject_type(CompileInput.Input<Source.reserved_user_ast()>,
     Fixture.reserved_user_ast_rejected),
   reject_type(CompileInput.Input<Source.bad_root_name_ast()>,
     Fixture.bad_root_name_rejected),
   reject(Order.LE(1n,0n),pos => CompileInput.le_one_zero_absurd(0n,{==},pos)),
   Fixture.selected_map_target_index(Candidate.selected_child_map())]
