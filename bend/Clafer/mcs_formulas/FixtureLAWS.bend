import Base
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Fixture.bend as Old
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/PositiveFixture.bend as LogicFamily
import ../mcs_family/Rank.bend as Rank
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/WellFormed.bend as WF
import ../mcs_labels/NameFixture.bend as Names
import ../mcs_labels/PositiveFixture.bend as Naming
import ../mcs_labels/SourceFixture.bend as Host
import ../shape/Recipe.bend as Recipe
import ../shape/Slots.bend as Slots
import ../shape_diagram/Declarations.bend as ShapeDeclarations
import ../syntax/Data.bend as Syntax
import ../syntax/Kinds.bend as Kinds
import ./Arguments.bend as Arguments
import ./Bag.bend as Bag
import ./BagFixture.bend as BagFixture
import ./Bank.bend as Admission
import ./BankFixture.bend as BankFixture
import ./Bundle.bend as Bundle
import ./Candidate.bend as Candidate
import ./Code.bend as Bank
import ./Comparison.bend as Comparison
import ./EvaluationFixture.bend as EvaluationFixture
import ./FamilyValidFixture.bend as FamilyValidFixture
import ./Fixture.bend as Fixture
import ./IntegrationFixture.bend as IntegrationFixture
import ./IsolatedFixture.bend as IsolatedFixture
import ./Local.bend as Local
import ./LocalBinding.bend as LocalBinding
import ./MovedFixture.bend as MovedFixture
import ./PermutationFixture.bend as PermutationFixture
import ./PositiveFixture.bend as PositiveFixture
import ./SourceFixture.bend as SourceFixture
import ./WellFormed.bend as WF2
import ./ZeroFixture.bend as ZeroFixture

law candidate_wellformed:
  (WF2.WellFormed<Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,Candidate.code()>)

law familyvalidfixture_valid:
  (WF.WellFormed<Host.Owner,Host.family()>)

law integrationfixture_valid:
  (Bundle.Valid(Host.Owner,Host.Owner,Bool,Host.ClassRef,Host.MapRef,Unit,SourceFixture.vertices,SourceFixture.arrows,IntegrationFixture.code()))

law integrationfixture_model:
  (Bundle.Model<Host.Owner,Host.Owner,Bool,Host.ClassRef,Host.MapRef,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity>)

law integrationfixture_retained_code:
  ({IntegrationFixture.retained(IntegrationFixture.model()) == IntegrationFixture.code() : Bundle.Code<Host.Owner,Host.Owner,Bool,Host.ClassRef,Host.MapRef,Unit,SourceFixture.vertices,SourceFixture.arrows>})

law integrationfixture_local_declared:
  (Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Host.Owner,Host.Maps(),SourceFixture.graph(),Local.declarations(Host.Owner,Host.Owner,Host.family(),Host.roles(),Host.BasicOwner{},IntegrationFixture.row(),IntegrationFixture.row_at()),Formula.symbol(Builtin.Symbol,Arity.vertices,Arity.edges,Host.Owner,Host.Maps(),IntegrationFixture.image()),Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Host.Owner,Host.Maps(),IntegrationFixture.image())))

law integrationfixture_local_edge:
  (Fn.At(Unit,Host.Maps(),Graph.edge_code(Arity.Unary,Unit,Host.Owner,Host.Maps(),Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Host.Owner,Host.Maps(),IntegrationFixture.image())),Unit{},SourceFixture.first()))

law integrationfixture_local_source:
  (Fn.At(Arity.Unary,Host.Owner,Graph.vertex_code(Arity.Unary,Unit,Host.Owner,Host.Maps(),Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Host.Owner,Host.Maps(),IntegrationFixture.image())),Arity.Source{},Host.Root{}))

law integrationfixture_local_target:
  (Fn.At(Arity.Unary,Host.Owner,Graph.vertex_code(Arity.Unary,Unit,Host.Owner,Host.Maps(),Formula.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Host.Owner,Host.Maps(),IntegrationFixture.image())),Arity.Target{},Host.BasicOwner{}))

law sourcefixture_signature:
  (Diagram.Signature<Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity>)

law sourcefixture_endpoints:
  (Graph.ShapeValid(Host.Owner,Host.Maps(),SourceFixture.graph()))

law sourcefixture_binding_valid:
  for +repeated: Bool
  for +isolated: Bool
  (Graph.Valid(SourceFixture.Vertex,Bool,Host.Owner,Host.Maps(),SourceFixture.arity(Unit{}),SourceFixture.graph(),SourceFixture.binding(repeated,isolated)))

law sourcefixture_formula_valid:
  for +repeated: Bool
  for +isolated: Bool
  (Formula.Valid(Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,Host.Owner,Host.Maps(),SourceFixture.graph(),SourceFixture.formula(repeated,isolated)))

law sourcefixture_arrows_distinct:
  for same: {SourceFixture.first() == SourceFixture.second() : Host.Maps()}
  (Empty)

law bankfixture_live:
  (Fn.Realizes(Bool,Formula.Code<Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps()>,Bank.formulas(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,BankFixture.code())))

law bankfixture_bindings:
  (Bank.Bindings(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),BankFixture.code()))

law bankfixture_admission:
  (Admission.Admission(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),BankFixture.code()))

law bagfixture_box:
  for -L: Data
  for -K: Data
  for -E: Data
  for +left: Fn.Code<L,E>
  for +right: Fn.Code<K,E>
  for proof: Bag.Bijection<L,K,E,left,right>
  (Bag.Bijection<Box.Box<L>,Box.Box<K>,E,BagFixture.lift(L,E,left),BagFixture.lift(K,E,right)>)

law movedfixture_live:
  (Fn.Realizes(Bool,Formula.Code<Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps()>,Bank.formulas(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,MovedFixture.code())))

law movedfixture_bindings:
  (Bank.Bindings(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),MovedFixture.code()))

law movedfixture_admission:
  (Admission.Admission(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),MovedFixture.code()))

law movedfixture_same_bag:
  (Arguments.SameBag(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),MovedFixture.formula(False{}),MovedFixture.formula(True{})))

law movedfixture_rejected:
  for key: WF2.LiteralKey(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,MovedFixture.code())
  (Empty)

law candidate_bindings_at:
  for +choice: Bool
  (Bank.Bindings(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),Candidate.code_at(choice)))

law candidate_owners_retained:
  for +choice: Bool
  (Fn.Same(Bool,Host.Owner,Bank.owners(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,Candidate.code_at(choice)),Bank.owners(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,BankFixture.code())))

law candidate_admission_at:
  for +choice: Bool
  (Admission.Admission(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),Candidate.code_at(choice)))

law permutationfixture_valid:
  (Graph.Valid(SourceFixture.Vertex,Bool,Host.Owner,Host.Maps(),SourceFixture.arity(Unit{}),SourceFixture.graph(),PermutationFixture.binding()))

law permutationfixture_swapped_valid:
  (Graph.Valid(SourceFixture.Vertex,Bool,Host.Owner,Host.Maps(),SourceFixture.arity(Unit{}),SourceFixture.graph(),PermutationFixture.swapped()))

law permutationfixture_bag:
  (Bag.Bijection<Bool,Bool,Host.Maps(),Fn.Code{SourceFixture.edge},Fn.Code{x => SourceFixture.edge(Bool.not(x))}>)

law permutationfixture_same_bag:
  (Arguments.SameBag(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),PermutationFixture.formula(),PermutationFixture.swapped_formula()))

law permutationfixture_not_indexed:
  for same: Fn.Same(Bool,Host.Maps(),Fn.Code{SourceFixture.edge},Fn.Code{x => SourceFixture.edge(Bool.not(x))})
  (Empty)

law permutationfixture_admission:
  (Admission.Admission(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,SourceFixture.graph(),PermutationFixture.code()))

law permutationfixture_rejected:
  for key: WF2.LiteralKey(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,PermutationFixture.code())
  (Empty)

law positivefixture_different_forward:
  for bag: Arguments.SameBag(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),BankFixture.formula(False{}),BankFixture.formula(True{}))
  (Empty)

law positivefixture_different_backward:
  for bag: Arguments.SameBag(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),BankFixture.formula(True{}),BankFixture.formula(False{}))
  (Empty)

law positivefixture_key:
  for +i: Bool
  for +j: Bool
  for symbols: {Unit{} == Unit{} : Unit}
  for bag: Arguments.SameBag(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),BankFixture.formula(i),BankFixture.formula(j))
  ({i == j : Bool})

law positivefixture_total:
  (WF2.TotalArgs(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,BankFixture.code()))

law positivefixture_valid:
  (WF2.WellFormed<Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,BankFixture.code()>)

law zerofixture_valid:
  (Formula.Valid(Unit,ZeroFixture.vertices,ZeroFixture.arrows,ZeroFixture.arity,Host.Owner,Host.Maps(),SourceFixture.graph(),ZeroFixture.formula()))

law zerofixture_admission:
  (Admission.Admission(Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,ZeroFixture.vertices,ZeroFixture.arrows,ZeroFixture.arity,SourceFixture.graph(),ZeroFixture.code()))

law zerofixture_no_argument:
  for arg: Arguments.Args(Unit,ZeroFixture.vertices,ZeroFixture.arrows,Host.Owner,Host.Maps(),ZeroFixture.formula())
  (Empty)

law zerofixture_literal_key:
  (WF2.LiteralKey(Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,ZeroFixture.vertices,ZeroFixture.arrows,ZeroFixture.code()))

law zerofixture_rejected:
  for valid: WF2.WellFormed<Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,ZeroFixture.vertices,ZeroFixture.arrows,ZeroFixture.code()>
  (Empty)

law zerofixture_total_rejected:
  for total: WF2.TotalArgs(Host.Owner,Host.Owner,Host.Maps(),Unit,Unit,ZeroFixture.vertices,ZeroFixture.arrows,ZeroFixture.code())
  (Empty)

law evaluationfixture_occurrences_complete:
  for +formula: Formula.Code<Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps()>
  for +arg: Arguments.Args(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),formula)
  (Either<&2,&2,{arg == EvaluationFixture.occurrence(formula,False{}) : Arguments.Args(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),formula)},{arg == EvaluationFixture.occurrence(formula,True{}) : Arguments.Args(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),formula)}>)

law isolatedfixture_respects:
  for +first: Formula.Code<Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps()>
  for +second: Formula.Code<Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps()>
  for same: Formula.Same(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),first,second)
  (Fn.Same(Unit,Host.Owner,IsolatedFixture.observation(first),IsolatedFixture.observation(second)))

law isolatedfixture_different:
  for same: Formula.Same(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),MovedFixture.formula(False{}),MovedFixture.formula(True{}))
  (Empty)

law fixture_repeated_images:
  ({EvaluationFixture.evaluate(BankFixture.formula(False{}),SourceFixture.formula_valid(False{},False{}),False{}) == EvaluationFixture.evaluate(BankFixture.formula(False{}),SourceFixture.formula_valid(False{},False{}),True{}) : Host.Maps()})

law fixture_occurrences_distinct:
  for +formula: Formula.Code<Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps()>
  for same: {EvaluationFixture.occurrence(formula,False{}) == EvaluationFixture.occurrence(formula,True{}) : Arguments.Args(Unit,SourceFixture.vertices,SourceFixture.arrows,Host.Owner,Host.Maps(),formula)}
  (Empty)

law fixture_permutation_image:
  ({Fixture.image(PermutationFixture.same_bag()) == True{} : Bool})

law fixture_declared:
  for +id: Bool
  (Diagram.Declared(Unit,SourceFixture.vertices,SourceFixture.arrows,SourceFixture.arity,Host.Owner,Host.Maps(),SourceFixture.graph(),Bank.Member(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,BankFixture.code()),Unit{},SourceFixture.binding(id,id)))

law fixture_wrong_isolated_not_declared:
  for member: Bank.Member(Host.Owner,Host.Owner,Host.Maps(),Bool,Unit,SourceFixture.vertices,SourceFixture.arrows,BankFixture.code(),Unit{},SourceFixture.binding(False{},True{}))
  (Empty)

law observations:
  ({Comparison.main() == [1n,2n,1n,1n,1n,0n,0n,1n,0n,1n,1n] : List<&2,Nat>})
