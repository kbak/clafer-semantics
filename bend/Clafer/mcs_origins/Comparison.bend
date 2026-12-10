import Base
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Registry.bend as Registry
import ./RichFixture.bend as Rich
import ./SpellingFixture.bend as Spelling
import ./ThreeOwnerFixture.bend as ThreeOwner
import ../mcs_descent/Naming.bend as SourceNaming
import ../mcs_gluing/LabelFixture.bend as ThreeLabels
import ../mcs_labels/NameFixture.bend as Labels
import ../mcs_labels/SourceFixture.bend as Source
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Builtins.bend as Builtins

def accept(-P: Type, proof: P) -> Nat:
  1n

def reject(-P: Type, proof: P -> Empty) -> Nat:
  0n

def glued_cd() -> Nat:
  accept(Supported.CD<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,ThreeLabels.MapRef,Registry.Id,Registry.registry(),Builtins.code()>,ThreeOwner.diagram())

def derived_naming() -> Nat:
  accept(SourceNaming.Source(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Registry.Id,Source.family(),Labels.code(),Rich.annotations(),Registry.registry()),Rich.naming())

def wrong_origin() -> Nat:
  reject(Fn.Same(Source.Owner,Metadata.Annotation<Registry.Id>,Candidate.code_at(False{}),Rich.annotations()),Fixture.changed_origin_rejected)

def wrong_naming() -> Nat:
  reject(SourceNaming.Source(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Registry.Id,Source.family(),Labels.code(),Candidate.code_at(False{}),Registry.registry()),Fixture.changed_naming_rejected)

# Observes complete derived gluing, 8-owner naming, Sing + all three primitive
# domains + user annotation, reserved-spelling neutrality, and the candidate.
def main() -> List<&2,Nat>:
  [glued_cd(),
   derived_naming(),
   Fixture.annotation_index(Rich.value(Source.Root{})),
   Fixture.annotation_index(Rich.value(Source.IntOwner{})),
   Fixture.annotation_index(Rich.value(Source.StringOwner{})),
   Fixture.annotation_index(Rich.value(Source.BoolOwner{})),
   Fixture.annotation_index(Rich.value(Source.BasicOwner{})),
   Fixture.annotation_index(Spelling.value(Name.Name{"Sing",{==}})),
   Fixture.annotation_index(Spelling.value(Name.Name{"int",{==}})),
   wrong_origin(),
   wrong_naming(),
   Fixture.annotation_index(Candidate.value(Source.BasicOwner{}))]
