import Base
import ./Candidate.bend as Candidate
import ./RichFixture.bend as Rich
import ./Registry.bend as Registry
import ../mcs_labels/SourceFixture.bend as Source
import ../mcs_labels/NameFixture.bend as Labels
import ../mcs_descent/Naming.bend as SourceNaming
import ../../FormalCD/descent/Naming.bend as Generic
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../syntax/Data.bend as Syntax

def annotation_index(value: Metadata.Annotation<Registry.Id>) -> Nat:
  match value:
    case Metadata.NoPredefined{}: 0n
    case Metadata.Predefined{Registry.Sing{}}: 1n
    case Metadata.Predefined{Registry.Primitive{Syntax.IntDomain{}}}: 2n
    case Metadata.Predefined{Registry.Primitive{Syntax.StringDomain{}}}: 3n
    case Metadata.Predefined{Registry.Primitive{Syntax.BoolDomain{}}}: 4n

# [proof->req~clafer-gluing-examples~1]
def original_exact() -> Fn.Same(Source.Owner,Metadata.Annotation<Registry.Id>,Candidate.code_at(True{}),Rich.annotations()):
  v => {==}

# [proof->req~clafer-gluing-examples~1]
def changed_user() -> Fn.At(Source.Owner,Metadata.Annotation<Registry.Id>,Candidate.code_at(False{}),Source.BasicOwner{},Metadata.Predefined{Registry.Sing{}}):
  {==}

# [proof->req~clafer-gluing-examples~1]
def canonical_user() -> Fn.At(Source.Owner,Metadata.Annotation<Registry.Id>,Rich.annotations(),Source.BasicOwner{},Metadata.NoPredefined{}):
  {==}

def present(value: Metadata.Annotation<Registry.Id>) -> Bool:
  match value:
    case Metadata.NoPredefined{}: False{}
    case Metadata.Predefined{id}: True{}

# The altered annotation contradicts the actual original owner origin.
# [proof->req~clafer-gluing-examples~1]
def changed_origin_rejected(same: Fn.Same(Source.Owner,Metadata.Annotation<Registry.Id>,Candidate.code_at(False{}),Rich.annotations())) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Metadata.Annotation<Registry.Id>,Bool,present,Metadata.Predefined{Registry.Sing{}},Metadata.NoPredefined{},same(Source.BasicOwner{}))))

# It also fails a substantive gluing naming clause, with names unchanged.
# [proof->req~clafer-gluing-examples~1]
def changed_naming_rejected(naming: SourceNaming.Source(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Registry.Id,Source.family(),Labels.code(),Candidate.code_at(False{}),Registry.registry())) -> Empty:
  match naming:
    case Generic.SourceNaming{predefined,user,unique,inclusion}:
      Logic.false_true(Equal.cong(String,Bool,text => String.eq(text,"Sing"),"相机📷","Sing",predefined(Source.BasicOwner{},Registry.Sing{},changed_user())))
