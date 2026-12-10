import Base
import ./Candidate.bend as Candidate
import ../../DPGraph/semantic/Function.bend as Fn
import ./BankFixture.bend as Banks
import ./PositiveFixture.bend as Positive
import ./MetadataFixture.bend as Names
import ./Metadata.bend as Metadata
import ./Raw.bend as Descent
import ../mcs_gluing/SourceFixture.bend as Source
import ../mcs_gluing/LabelFixture.bend as Labels
import ../mcs_gluing/ImageFixture.bend as Images
import ../mcs_formulas/Bank.bend as Admission
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/structure/Metadata.bend as Meta
import ../../FormalCD/structure/Supported.bend as Supported

def originals() -> List<&2,Source.Maps()>:
  [Source.left_head(),Source.right_head(),Source.left_parent(),Source.right_parent()]

def used() -> List<&2,Labels.MapRef>:
  [Labels.MergedHead{},Labels.LeftParent{},Labels.RightParent{}]

# Completeness follows the actual role inventory; source normalization is
# independent of whether its effective formula is SetValued or Total.
# [proof->req~clafer-gluing-examples~1]
def original_covered(+e: Source.Maps()) -> {Source.actual(Source.tag(e)) == e : Source.Maps()}:
  Source.normalize(e)

# [proof->req~clafer-gluing-examples~1]
def used_covered(+e: Labels.MapRef) -> Either<&2,&2,{e == Labels.MergedHead{} : Labels.MapRef},Either<&2,&2,{e == Labels.LeftParent{} : Labels.MapRef},{e == Labels.RightParent{} : Labels.MapRef}>>:
  match e:
    case Labels.MergedHead{}: Inl{{==}}
    case Labels.LeftParent{}: Inr{Inl{{==}}}
    case Labels.RightParent{}: Inr{Inr{{==}}}

# [proof->req~clafer-gluing-examples~1]
def original_count() -> {List.length(&2,Source.Maps(),originals()) == 4n : Nat}:
  {==}

# [proof->req~clafer-gluing-examples~1]
def used_count() -> {List.length(&2,Labels.MapRef,used()) == 3n : Nat}:
  {==}

def metadata() -> Meta.Code<Bool,Labels.MapRef,Unit>:
  Descent.metadata(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Labels.MapRef,Unit,
    Supported.forget(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,Labels.MapRef,Unit,Names.registry(),Builtins.code(),Positive.diagram()))

# Pins all metadata of the actual returned supported CD, including annotations.
# [proof->req~clafer-gluing-examples~1]
def metadata_exact() -> {metadata() == Metadata.descend(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Unit,Source.family(),Labels.labels(),Names.annotations(),Images.code()) : Meta.Code<Bool,Labels.MapRef,Unit>}:
  {==}

def is_set(p: Symbol.Symbol) -> Bool:
  match p:
    case Symbol.Inverse{}: False{}
    case Symbol.Commutation{}: False{}
    case Symbol.KeyFamily{n}: False{}
    case Symbol.Cover{n}: False{}
    case Symbol.Disjoint{n}: False{}
    case Symbol.SetValued{}: True{}
    case Symbol.Total{}: False{}
    case Symbol.SingleValued{}: False{}
    case Symbol.Inclusion{}: False{}
    case Symbol.TargetMultiplicity{r}: False{}
    case Symbol.SourceMultiplicity{r}: False{}

def observed_set(result: Admission.At(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Images.graph(),Banks.translated(Candidate.complete()),Source.right_parent())) -> Bool:
  match result:
    case (f,(same,valid)): is_set(Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Labels.MapRef,f))

# Runtime observation comes from the admitted, actually translated bank member.
def candidate_set() -> Bool:
  observed_set(Banks.translated_admission(Candidate.complete())(Source.right_parent()))

# [proof->req~clafer-gluing-examples~1]
def root_annotation() -> Fn.At(Bool,Meta.Annotation<Unit>,Meta.annotations(Bool,Labels.MapRef,Unit,metadata()),False{},Meta.Predefined{Unit{}}):
  {==}

# [proof->req~clafer-gluing-examples~1]
def user_annotation() -> Fn.At(Bool,Meta.Annotation<Unit>,Meta.annotations(Bool,Labels.MapRef,Unit,metadata()),True{},Meta.NoPredefined{}):
  {==}

# Registry kinds follow the retained identity; the name plays no role.
# [proof->req~clafer-gluing-examples~1]
def root_kind() -> Fn.At(Meta.Annotation<Unit>,Meta.Annotation<Meta.PredefinedKind>,Metadata.kinds(Unit,Names.registry()),Meta.Predefined{Unit{}},Meta.Predefined{Meta.Singleton{}}):
  {==}

# The missing-default variant retains the metadata of the actual raw output.
# [proof->req~clafer-gluing-examples~1]
def metadata_unchanged(+complete: Bool) -> {Descent.metadata(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Labels.MapRef,Unit,Positive.raw(complete)) == metadata() : Meta.Code<Bool,Labels.MapRef,Unit>}:
  {==}
