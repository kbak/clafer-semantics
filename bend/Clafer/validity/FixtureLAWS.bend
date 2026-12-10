import Base
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index
import ../../FormalCD/structure/Name.bend as Name
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Kinds.bend as Kinds
import ../syntax/Lists.bend as Lists
import ../syntax/Natural.bend as Natural
import ../syntax/Resolution.bend as Resolution
import ../syntax/Traversal.bend as Traversal
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Consequences.bend as Consequences
import ./Facts.bend as Facts
import ./Fixture.bend as Fixture
import ./Induction.bend as Induction
import ./InductionFixture.bend as InductionFixture
import ./Negative.bend as Negative
import ./Occurrence.bend as Occurrence
import ./Positions.bend as Positions
import ./Positive.bend as Positive
import ./Project.bend as Project
import ./ProofHelpers.bend as Helper
import ./Rank.bend as Rank
import ./SourceFixture.bend as Source
import ./WellFormed.bend as Input

law candidate_wellformed:
  (Input.WellFormed<Candidate.ast()>)

law positive_sample_valid:
  (Input.WellFormed<Source.original()>)

law positions_unique:
  (Lists.Nodup(Context.DeclId,Occurrence.ids(Traversal.ast_entries(Source.original()))))

law positions_recover_index:
  for +i: Occurrence.At(Source.original())
  ({Positions.recover(Context.decl_value(Occurrence.id(Source.original(),i))) == Some{i} : Maybe<&2,Occurrence.At(Source.original())>})

law positions_select:
  for +picked: Maybe<&2,Occurrence.At(Source.original())>
  for +expected: Maybe<&2,Occurrence.At(Source.original())>
  for same: {Occurrence.option_id(Source.original(),picked) == Occurrence.option_id(Source.original(),expected) : Maybe<&2,Context.DeclId>}
  ({Occurrence.option_decl(Source.original(),picked) == Occurrence.option_decl(Source.original(),expected) : Maybe<&2,Syntax.Declaration>})

law fixture_occurrence_count:
  for +id: Nat
  ({List.length(&2,Traversal.Located,Traversal.ast_entries(Source.sample(id))) == 9n : Nat})

law fixture_repeated_names:
  (Name.Same(Syntax.name(Source.basic(2n)),Syntax.name(Source.set())))

law fixture_distinct_ids:
  for same: {Syntax.id(Source.basic(2n)) == Syntax.id(Source.set()) : Context.DeclId}
  (Empty)

law fixture_reference_cycle:
  ({Syntax.target(Syntax.reference(Source.set())) == Some{Syntax.id(Source.bag())} : Maybe<&2,Context.DeclId>} & {Syntax.target(Syntax.reference(Source.bag())) == Some{Syntax.id(Source.set())} : Maybe<&2,Context.DeclId>})

law negative_duplicate:
  for valid: Input.WellFormed<Source.duplicate()>
  (Empty)

law negative_orphan:
  for valid: Input.WellFormed<Source.orphan()>
  (Empty)

law negative_bad_parents:
  for valid: Input.WellFormed<Source.bad_parents()>
  (Empty)

law negative_bad_kind:
  for valid: Input.WellFormed<Source.bad_kind()>
  (Empty)

law negative_self_super:
  for valid: Input.WellFormed<Source.self_super()>
  (Empty)

law negative_cyclic_super:
  for valid: Input.WellFormed<Source.cyclic_super()>
  (Empty)

law negative_bad_primitive:
  for valid: Input.WellFormed<Source.bad_primitive()>
  (Empty)

law negative_bad_scope:
  for valid: Input.WellFormed<Source.bad_scope()>
  (Empty)

law negative_bad_domain:
  for valid: Input.WellFormed<Source.bad_domain()>
  (Empty)

law negative_candidate_duplicate:
  for valid: Input.WellFormed<Source.sample(3n)>
  (Empty)

law inductionfixture_parent_actual_path:
  ({InductionFixture.parent_path() == [8n,5n] : List<&2,Nat>})

law inductionfixture_super_actual_path:
  ({InductionFixture.super_path() == [7n,6n] : List<&2,Nat>})

law observations:
  ({Comparison.main() == [1n,9n,1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,2n] : List<&2,Nat>})
