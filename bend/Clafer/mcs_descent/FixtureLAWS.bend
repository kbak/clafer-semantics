import Base
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../FormalCD/descent/Defaults.bend as Generic
import ../../FormalCD/descent/Metadata.bend as Descend
import ../../FormalCD/descent/Naming.bend as Naming
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bag.bend as Bag
import ../mcs_formulas/Bank.bend as Admission
import ../mcs_formulas/Bundle.bend as Bundle
import ../mcs_formulas/Code.bend as Bank
import ../mcs_formulas/WellFormed.bend as WF
import ../mcs_gluing/Code.bend as Gluing
import ../mcs_gluing/Declarations.bend as Translation
import ../mcs_gluing/FamilyNamingFixture.bend as FamilyNaming
import ../mcs_gluing/ImageFixture.bend as Images
import ../mcs_gluing/LabelFixture.bend as Labels
import ../mcs_gluing/SourceFixture.bend as Source2
import ../mcs_labels/Code.bend as Labels2
import ../mcs_labels/Fixture.bend as RolesFixture
import ../mcs_labels/NameFixture.bend as Names
import ../mcs_labels/SourceFixture.bend as Source
import ../shape/Slots.bend as Slots
import ./BankFixture.bend as BankFixture
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./ConflictFixture.bend as ConflictFixture
import ./Defaults.bend as Defaults
import ./Fixture.bend as Fixture
import ./Metadata.bend as MCS
import ./MetadataFixture.bend as MetadataFixture
import ./Naming.bend as Naming2
import ./NegativeFixture.bend as NegativeFixture
import ./PositiveFixture.bend as PositiveFixture
import ./Raw.bend as Descent
import ./RichBankFixture.bend as RichBankFixture
import ./SetObserverFixture.bend as SetObserverFixture
import ./UnaryBankFixture.bend as UnaryBankFixture

law candidate_defaults:
  (Raw.WellFormed(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,Labels.MapRef,Unit,MetadataFixture.registry(),Builtins.code(),Candidate.raw()))

law richbankfixture_admission:
  (Admission.Admission(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,RichBankFixture.graph(),RichBankFixture.code()))

law richbankfixture_valid:
  (WF.WellFormed<Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,RichBankFixture.code()>)

law richbankfixture_source_defaults:
  (RichBankFixture.SourceDefaults())

law richbankfixture_inclusion_present:
  (Bank.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,RichBankFixture.code(),Symbol.Inclusion{},Arrow.inclusion(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Source.Owner,Source.Maps(),Builtins.code(),RichBankFixture.graph(),RolesFixture.head_inclusion())))

law richbankfixture_bag_symbol:
  ({Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps(),RichBankFixture.formula(RichBankFixture.bag_target())) == Symbol.Total{} : Symbol.Symbol})

law richbankfixture_bag_set_rejected:
  for member: Bank.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,RichBankFixture.code(),Symbol.SetValued{},Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Source.Owner,Source.Maps(),Builtins.code(),RichBankFixture.graph(),RichBankFixture.bag_target()))
  (Empty)

law unarybankfixture_valid:
  for -V: Data
  for -E: Data
  for +shape: Graph.Shape<V,E>
  for +tag: UnaryBankFixture.Tag
  for +edge: E
  for live: Graph.ShapeValid(V,E,shape)
  (Formula.Valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,V,E,shape,UnaryBankFixture.formula(V,E,shape,tag,edge)))

law unarybankfixture_key:
  for -V: Data
  for -E: Data
  for +shape: Graph.Shape<V,E>
  for +a: UnaryBankFixture.Tag
  for +b: UnaryBankFixture.Tag
  for +i: E
  for +j: E
  for bag: Arguments.SameBag(Symbol.Symbol,Arity.vertices,Arity.edges,V,E,UnaryBankFixture.formula(V,E,shape,a,i),UnaryBankFixture.formula(V,E,shape,b,j))
  ({i == j : E})

law metadatafixture_ordinary:
  for +e: Source2.Maps()
  ({MetadataFixture.mode(e) == Metadata.Ordinary{} : Metadata.Mode})

law metadatafixture_compatible:
  (MCS.Compatible<Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Unit,Source2.family(),Source2.roles(),Labels.labels(),MetadataFixture.annotations()>)

law metadatafixture_source_naming:
  (Naming.SourceNaming<Source2.Owner,Source2.Maps(),Bool,Unit,Fn.Code{Labels.class_ref},MetadataFixture.registry(),MetadataFixture.code()>)

law metadatafixture_preserved:
  (MCS.Preserved(Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Unit,Source2.family(),Labels.labels(),MetadataFixture.annotations(),Images.code()))

law bankfixture_admission:
  for +complete: Bool
  (Admission.Admission(Source2.Owner,Source2.Owner,Source2.Maps(),Source2.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Source2.graph(),BankFixture.code(complete)))

law bankfixture_key:
  for +complete: Bool
  for +i: Source2.Maps()
  for +j: Source2.Maps()
  for same: {Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Source2.Owner,Source2.Maps(),BankFixture.formula(complete,i)) == Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Source2.Owner,Source2.Maps(),BankFixture.formula(complete,j)) : Symbol.Symbol}
  for bag: Arguments.SameBag(Symbol.Symbol,Arity.vertices,Arity.edges,Source2.Owner,Source2.Maps(),BankFixture.formula(complete,i),BankFixture.formula(complete,j))
  ({i == j : Source2.Maps()})

law bankfixture_valid:
  for +complete: Bool
  (WF.WellFormed<Source2.Owner,Source2.Owner,Source2.Maps(),Source2.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,BankFixture.code(complete)>)

law bankfixture_translated_admission:
  for +complete: Bool
  (Admission.Admission(Source2.Owner,Bool,Labels.MapRef,Source2.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Images.graph(),BankFixture.translated(complete)))

law bankfixture_translated_member:
  for +complete: Bool
  for +e: Source2.Maps()
  (Bank.Member(Source2.Owner,Bool,Labels.MapRef,Source2.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,BankFixture.translated(complete), Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Labels.MapRef,BankFixture.actual_formula(complete,e)),Formula.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Labels.MapRef,BankFixture.actual_formula(complete,e))))

law bankfixture_hom:
  for +complete: Bool
  (Diagram.Hom<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Source2.Owner,Source2.Maps(),Bool,Labels.MapRef,Source2.graph(),Images.graph(),Bank.Member(Source2.Owner,Source2.Owner,Source2.Maps(),Source2.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,BankFixture.code(complete)),Bank.Member(Source2.Owner,Bool,Labels.MapRef,Source2.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,BankFixture.translated(complete))>)

law positivefixture_ordinary_declared:
  for +e: Source2.Maps()
  (Diagram.Declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Source2.Owner,Source2.Maps(),Source2.graph(),Bank.Member(Source2.Owner,Source2.Owner,Source2.Maps(),Source2.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,BankFixture.code(True{})),Symbol.SetValued{},Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Source2.Owner,Source2.Maps(),Builtins.code(),Source2.graph(),e)))

law positivefixture_source_defaults:
  (PositiveFixture.SourceDefaults(True{}))

law positivefixture_target_defaults:
  (PositiveFixture.TargetDefaults(True{}))

law positivefixture_model:
  for +complete: Bool
  (Bundle.Model<Source2.Owner,Source2.Owner,Source2.Maps(),Bool,Labels.MapRef,Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape>)

law positivefixture_diagram:
  (Supported.CD<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,Labels.MapRef,Unit,MetadataFixture.registry(),Builtins.code()>)

law positivefixture_raw_valid:
  (Raw.WellFormed(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,Labels.MapRef,Unit,MetadataFixture.registry(),Builtins.code(),PositiveFixture.raw(True{})))

law setobserverfixture_respects:
  for -V: Data
  for -E: Data
  for -test: E -> Bool
  for +f: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>
  for +g: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>
  for same: Formula.Same(Symbol.Symbol,Arity.vertices,Arity.edges,V,E,f,g)
  (Fn.Same(Unit,Bool,SetObserverFixture.observe(V,E,test,f),SetObserverFixture.observe(V,E,test,g)))

law setobserverfixture_refute:
  for -V: Data
  for -E: Data
  for -test: E -> Bool
  for +f: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>
  for +g: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>
  for zero: SetObserverFixture.Value(SetObserverFixture.observe(V,E,test,f),False{})
  for one: SetObserverFixture.Value(SetObserverFixture.observe(V,E,test,g),True{})
  for same: Formula.Same(Symbol.Symbol,Arity.vertices,Arity.edges,V,E,f,g)
  (Empty)

law negativefixture_missing_member:
  for member: Bank.Member(Source2.Owner,Bool,Labels.MapRef,Source2.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,BankFixture.translated(False{}),Symbol.SetValued{},Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Bool,Labels.MapRef,Builtins.code(),Images.graph(),Labels.RightParent{}))
  (Empty)

law negativefixture_defaults_rejected:
  for defaults: PositiveFixture.TargetDefaults(False{})
  (Empty)

law negativefixture_raw_rejected:
  for valid: Raw.WellFormed(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,Labels.MapRef,Unit,MetadataFixture.registry(),Builtins.code(),PositiveFixture.raw(False{}))
  (Empty)

law negativefixture_source_rejected:
  for source: PositiveFixture.SourceDefaults(False{})
  (Empty)

law conflictfixture_class_name_rejected:
  for valid: MCS.Compatible<Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Unit,Source2.family(),Source2.roles(),ConflictFixture.class_labels(),ConflictFixture.no_annotations()>
  (Empty)

law conflictfixture_map_name_rejected:
  for valid: MCS.Compatible<Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Unit,Source2.family(),Source2.roles(),ConflictFixture.map_labels(),ConflictFixture.no_annotations()>
  (Empty)

law conflictfixture_optional_annotation_rejected:
  for valid: MCS.Compatible<Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Unit,Source2.family(),Source2.roles(),Labels.labels(),Fn.Code{ConflictFixture.optional_annotation}>
  (Empty)

law conflictfixture_registry_kinds_distinct:
  for same: {ConflictFixture.registry_kind(False{}) == ConflictFixture.registry_kind(True{}) : Metadata.PredefinedKind}
  (Empty)

law conflictfixture_predefined_identity_rejected:
  for valid: MCS.Compatible<Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Bool,Source2.family(),Source2.roles(),Labels.labels(),Fn.Code{ConflictFixture.distinct_annotation}>
  (Empty)

law conflictfixture_mode_incidence:
  (Gluing.Incidence(Source.Owner,Source.Owner,Unit,Unit,Source.family(),Source.roles(),ConflictFixture.mode_labels()))

law conflictfixture_mode_rejected:
  for valid: MCS.Compatible<Source.Owner,Source.Owner,Unit,Unit,Unit,Source.family(),Source.roles(),ConflictFixture.mode_labels(),ConflictFixture.mode_annotations()>
  (Empty)

law fixture_original_covered:
  for +e: Source2.Maps()
  ({Source2.actual(Source2.tag(e)) == e : Source2.Maps()})

law fixture_used_covered:
  for +e: Labels.MapRef
  (Either<&2,&2,{e == Labels.MergedHead{} : Labels.MapRef},Either<&2,&2,{e == Labels.LeftParent{} : Labels.MapRef},{e == Labels.RightParent{} : Labels.MapRef}>>)

law fixture_original_count:
  ({List.length(&2,Source2.Maps(),Fixture.originals()) == 4n : Nat})

law fixture_used_count:
  ({List.length(&2,Labels.MapRef,Fixture.used()) == 3n : Nat})

law fixture_metadata_exact:
  ({Fixture.metadata() == MCS.descend(Source2.Owner,Source2.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Unit,Source2.family(),Labels.labels(),MetadataFixture.annotations(),Images.code()) : Metadata.Code<Bool,Labels.MapRef,Unit>})

law fixture_root_annotation:
  (Fn.At(Bool,Metadata.Annotation<Unit>,Metadata.annotations(Bool,Labels.MapRef,Unit,Fixture.metadata()),False{},Metadata.Predefined{Unit{}}))

law fixture_user_annotation:
  (Fn.At(Bool,Metadata.Annotation<Unit>,Metadata.annotations(Bool,Labels.MapRef,Unit,Fixture.metadata()),True{},Metadata.NoPredefined{}))

law fixture_root_kind:
  (Fn.At(Metadata.Annotation<Unit>,Metadata.Annotation<Metadata.PredefinedKind>,MCS.kinds(Unit,MetadataFixture.registry()),Metadata.Predefined{Unit{}},Metadata.Predefined{Metadata.Singleton{}}))

law fixture_metadata_unchanged:
  for +complete: Bool
  ({Descent.metadata(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Labels.MapRef,Unit,PositiveFixture.raw(complete)) == Fixture.metadata() : Metadata.Code<Bool,Labels.MapRef,Unit>})

law observations:
  ({Comparison.main() == [1n,1n,4n,3n,0n,0n,0n,0n,0n,0n,1n,1n,2n,1n] : List<&2,Nat>})
