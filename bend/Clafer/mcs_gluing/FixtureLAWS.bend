import Base
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/referent/Graph.bend as Used
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/PositiveFixture.bend as LogicFamily
import ../mcs_family/Rank.bend as Rank
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/WellFormed.bend as WF
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bag.bend as Bag
import ../mcs_formulas/Bank.bend as Admission
import ../mcs_formulas/Bundle.bend as Bundle
import ../mcs_formulas/Code.bend as Bank
import ../mcs_formulas/WellFormed.bend as WF2
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Expected.bend as Expected
import ../mcs_labels/Naming.bend as Naming
import ../shape/Roles.bend as Local
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ./BankFixture.bend as BankFixture
import ./Candidate.bend as Candidate
import ./Code.bend as Glue
import ./Comparison.bend as Comparison
import ./Declarations.bend as Declarations
import ./Endpoints.bend as Ends
import ./FamilyNamingFixture.bend as FamilyNamingFixture
import ./Fixture.bend as Fixture
import ./ImageFixture.bend as ImageFixture
import ./LabelFixture.bend as LabelFixture
import ./SourceFixture.bend as SourceFixture
import ./Translate.bend as Translate
import ./TranslationFixture.bend as TranslationFixture

law candidate_identity:
  (Graph.Same(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,Candidate.label(),ImageFixture.label()))

law familynamingfixture_family_valid:
  (WF.WellFormed<SourceFixture.Owner,SourceFixture.family()>)

law familynamingfixture_naming_valid:
  (Naming.Naming<SourceFixture.Owner,SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.family(),SourceFixture.roles(),LabelFixture.labels()>)

law sourcefixture_endpoints:
  (Graph.ShapeValid(SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.graph()))

law sourcefixture_normalize:
  for +e: SourceFixture.Maps()
  ({SourceFixture.actual(SourceFixture.tag(e)) == e : SourceFixture.Maps()})

law labelfixture_source_factor:
  for +e: SourceFixture.Maps()
  ({LabelFixture.class_ref(SourceFixture.source(e)) == LabelFixture.source_ref(LabelFixture.map_ref(e)) : Bool})

law labelfixture_target_factor:
  for +e: SourceFixture.Maps()
  ({LabelFixture.class_ref(SourceFixture.target(e)) == LabelFixture.target_ref(LabelFixture.map_ref(e)) : Bool})

law labelfixture_incidence:
  (Used.Incidence(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,SourceFixture.graph(),Fn.Code{LabelFixture.class_ref},Fn.Code{LabelFixture.map_ref}))

law labelfixture_parents_distinct:
  for same: {LabelFixture.LeftParent{} == LabelFixture.RightParent{} : LabelFixture.MapRef}
  (Empty)

law labelfixture_parent_names:
  (Name.Same(LabelFixture.map_name(SourceFixture.left_parent()),LabelFixture.map_name(SourceFixture.right_parent())))

law imagefixture_classes_valid:
  (Image.Valid<SourceFixture.Owner,Bool,Bool,Fn.Code{LabelFixture.class_ref},ImageFixture.classes()>)

law imagefixture_maps_valid:
  (Image.Valid<SourceFixture.Maps(),LabelFixture.MapRef,LabelFixture.MapRef,Fn.Code{LabelFixture.map_ref},ImageFixture.maps()>)

law imagefixture_inputs:
  (Glue.Inputs(SourceFixture.Owner,SourceFixture.Owner,Bool,LabelFixture.MapRef,Bool,LabelFixture.MapRef,SourceFixture.family(),SourceFixture.roles(),LabelFixture.labels(),ImageFixture.code()))

law imagefixture_label_valid:
  (Graph.Valid(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,SourceFixture.graph(),ImageFixture.graph(),ImageFixture.label()))

law imagefixture_graph_valid:
  (Graph.ShapeValid(Bool,LabelFixture.MapRef,ImageFixture.graph()))

law imagefixture_source_at:
  for +ref: LabelFixture.MapRef
  (Fn.At(LabelFixture.MapRef,Bool,ImageFixture.source_code(ImageFixture.graph()),ref,LabelFixture.source_ref(ref)))

law imagefixture_target_at:
  for +ref: LabelFixture.MapRef
  (Fn.At(LabelFixture.MapRef,Bool,ImageFixture.target_code(ImageFixture.graph()),ref,LabelFixture.target_ref(ref)))

law bankfixture_signature:
  (Diagram.Signature<Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity>)

law bankfixture_binding_valid:
  for +e: SourceFixture.Maps()
  (Graph.Valid(BankFixture.Vertex,Bool,SourceFixture.Owner,SourceFixture.Maps(),BankFixture.arity(Unit{}),SourceFixture.graph(),BankFixture.binding(e)))

law bankfixture_formula_valid:
  for +e: SourceFixture.Maps()
  (Formula.Valid(Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity,SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.graph(),BankFixture.formula(e)))

law bankfixture_admission:
  (Admission.Admission(SourceFixture.Owner,SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity,SourceFixture.graph(),BankFixture.code()))

law bankfixture_key:
  for +i: SourceFixture.Maps()
  for +j: SourceFixture.Maps()
  for symbols: {Unit{} == Unit{} : Unit}
  for bag: Arguments.SameBag(Unit,BankFixture.vertices,BankFixture.arrows,SourceFixture.Owner,SourceFixture.Maps(),BankFixture.formula(i),BankFixture.formula(j))
  ({i == j : SourceFixture.Maps()})

law bankfixture_total:
  (WF2.TotalArgs(SourceFixture.Owner,SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.code()))

law bankfixture_valid:
  (WF2.WellFormed<SourceFixture.Owner,SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.code()>)

law bankfixture_complete:
  for arg: Box.Box<Bool>
  (Either<&2,&2,{arg == Box.Box{False{}} : Box.Box<Bool>},{arg == Box.Box{True{}} : Box.Box<Bool>}>)

law candidate_valid_at:
  for +keep: Bool
  (Graph.Valid(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,SourceFixture.graph(),ImageFixture.graph(),Candidate.label_at(keep)))

law candidate_valid:
  (Graph.Valid(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,SourceFixture.graph(),ImageFixture.graph(),Candidate.label()))

law candidate_original_exact:
  (Graph.Same(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,Candidate.label_at(True{}),ImageFixture.label()))

law candidate_moved_rejected:
  for same: Graph.Same(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,Candidate.label_at(False{}),ImageFixture.label())
  (Empty)

law candidate_original_reflection:
  (Candidate.Reflection(True{}))

law candidate_moved_identifies:
  (Image.Same(SourceFixture.Maps(),LabelFixture.MapRef,Graph.edge_code(SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,Candidate.label_at(False{})),SourceFixture.left_parent(),SourceFixture.right_parent()))

law candidate_moved_identity_rejected:
  for reflect: Candidate.Reflection(False{})
  (Empty)

law translationfixture_admission:
  (Admission.Admission(SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity,ImageFixture.graph(),TranslationFixture.code()))

law translationfixture_hom:
  (Diagram.Hom<Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity,SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,SourceFixture.graph(),ImageFixture.graph(),Bank.Member(SourceFixture.Owner,SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.code()),Bank.Member(SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,TranslationFixture.code())>)

law translationfixture_declared:
  for +id: SourceFixture.Maps()
  (Diagram.Declared(Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity,Bool,LabelFixture.MapRef,ImageFixture.graph(),Bank.Member(SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,TranslationFixture.code()),Unit{},Formula.binding(Unit,BankFixture.vertices,BankFixture.arrows,Bool,LabelFixture.MapRef,TranslationFixture.formula(id))))

law translationfixture_preimage:
  for +id: SourceFixture.Maps()
  (Translate.Preimage<SourceFixture.Owner,SourceFixture.Owner,SourceFixture.Maps(),SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,Bool,LabelFixture.MapRef,BankFixture.code(),ImageFixture.label(),TranslationFixture.formula(id)>)

law translationfixture_head_collision:
  (Formula.Same(Unit,BankFixture.vertices,BankFixture.arrows,Bool,LabelFixture.MapRef,TranslationFixture.formula(SourceFixture.left_head()),TranslationFixture.formula(SourceFixture.right_head())))

law translationfixture_head_bags:
  (Arguments.SameBag(Unit,BankFixture.vertices,BankFixture.arrows,Bool,LabelFixture.MapRef,TranslationFixture.formula(SourceFixture.left_head()),TranslationFixture.formula(SourceFixture.right_head())))

law translationfixture_heads_distinct:
  for same: {SourceFixture.left_head() == SourceFixture.right_head() : SourceFixture.Maps()}
  (Empty)

law translationfixture_translated_key_rejected:
  for key: WF2.LiteralKey(SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,TranslationFixture.code())
  (Empty)

law translationfixture_candidate_admission:
  (Admission.Admission(SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity,ImageFixture.graph(),TranslationFixture.candidate_code()))

law translationfixture_image_member:
  for +id: SourceFixture.Maps()
  (Bank.Member(SourceFixture.Owner,Bool,LabelFixture.MapRef,SourceFixture.Maps(),Unit,BankFixture.vertices,BankFixture.arrows,TranslationFixture.code(),Unit{},Formula.binding(Unit,BankFixture.vertices,BankFixture.arrows,Bool,LabelFixture.MapRef,TranslationFixture.formula(id))))

law fixture_model:
  (Bundle.Model<SourceFixture.Owner,SourceFixture.Owner,SourceFixture.Maps(),Bool,LabelFixture.MapRef,Unit,BankFixture.vertices,BankFixture.arrows,BankFixture.arity>)

law fixture_class_merge:
  (Image.Same(SourceFixture.Owner,Bool,Image.label(SourceFixture.Owner,Bool,Bool,ImageFixture.classes()),SourceFixture.Left{},SourceFixture.Right{}))

law fixture_classes_distinct:
  for same: {SourceFixture.Left{} == SourceFixture.Right{} : SourceFixture.Owner}
  (Empty)

law fixture_head_merge:
  (Ends.FullSame(Bool,SourceFixture.Maps(),LabelFixture.MapRef,ImageFixture.graph(),Image.label(SourceFixture.Maps(),LabelFixture.MapRef,LabelFixture.MapRef,ImageFixture.maps()),SourceFixture.left_head(),SourceFixture.right_head()))

law fixture_parallel_sources:
  (Image.Same(LabelFixture.MapRef,Bool,ImageFixture.source_code(ImageFixture.graph()),LabelFixture.LeftParent{},LabelFixture.RightParent{}))

law fixture_parallel_targets:
  (Image.Same(LabelFixture.MapRef,Bool,ImageFixture.target_code(ImageFixture.graph()),LabelFixture.LeftParent{},LabelFixture.RightParent{}))

law fixture_parallel_distinct:
  for equal: Ends.FullSame(Bool,SourceFixture.Maps(),LabelFixture.MapRef,ImageFixture.graph(),Image.label(SourceFixture.Maps(),LabelFixture.MapRef,LabelFixture.MapRef,ImageFixture.maps()),SourceFixture.left_parent(),SourceFixture.right_parent())
  (Empty)

law fixture_source_conflict:
  for incidence: Fixture.Conflict()
  (Empty)

law fixture_target_conflict:
  for incidence: Fixture.Conflict()
  (Empty)

law fixture_repeated_occurrences:
  for same: {False{} == True{} : Bool}
  (Empty)

law fixture_repeated_images:
  ({TranslationFixture.edge(SourceFixture.right_head(),False{}) == TranslationFixture.edge(SourceFixture.right_head(),True{}) : LabelFixture.MapRef})

law fixture_isolated_retained:
  ({TranslationFixture.isolated(SourceFixture.right_head()) == Fixture.class_value(SourceFixture.Right{}) : Bool})

law observations:
  ({Comparison.main() == [1n,1n,1n,0n,0n,1n,2n,2n,1n,1n,0n,0n,1n,2n] : List<&2,Nat>})
