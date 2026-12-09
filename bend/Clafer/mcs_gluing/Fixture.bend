import Base
import ./SourceFixture.bend as Source
import ./LabelFixture.bend as Labels
import ./ImageFixture.bend as Images
import ./BankFixture.bend as Bank
import ./TranslationFixture.bend as Translation
import ./FamilyNamingFixture.bend as Validity
import ./Endpoints.bend as Ends
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_formulas/Bundle.bend as Bundle
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/referent/Graph.bend as Used
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic

# This is actual structural MCS validity, independent of semantic satisfaction
# and of the additional defaults needed for a FormalCD after gluing.
# [proof->req~clafer-gluing-examples~1]
def model() -> Bundle.Model<Source.Owner,Source.Owner,Source.Maps(),Bool,Labels.MapRef,Unit,Bank.vertices,Bank.arrows,Bank.arity>:
  Bundle.Model{Bundle.Code{Source.family(),Source.roles(),Labels.labels(),Bank.code()},Source.endpoints(),Bank.admission(),
    Bundle.ValidParts{Validity.family_valid(),Canonical.cojoining(Source.Owner,Source.family()),Validity.naming_valid(),Bank.valid()}}

# [proof->req~clafer-gluing-examples~1]
def class_merge() -> Image.Same(Source.Owner,Bool,Image.label(Source.Owner,Bool,Bool,Images.classes()),Source.Left{},Source.Right{}):
  {==}

# [proof->req~clafer-gluing-examples~1]
def classes_distinct(same: {Source.Left{} == Source.Right{} : Source.Owner}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Source.Owner,Bool,Translation.is_left,Source.Left{},Source.Right{},same)))

# [proof->req~clafer-gluing-examples~1]
def head_merge() -> Ends.FullSame(Bool,Source.Maps(),Labels.MapRef,Images.graph(),Image.label(Source.Maps(),Labels.MapRef,Labels.MapRef,Images.maps()),Source.left_head(),Source.right_head()):
  Ends.complete(Bool,Source.Maps(),Labels.MapRef,Images.graph(),Image.label(Source.Maps(),Labels.MapRef,Labels.MapRef,Images.maps()),Source.left_head(),Source.right_head(),{==})

# [proof->req~clafer-gluing-examples~1]
def parallel_sources() -> Image.Same(Labels.MapRef,Bool,Images.source_code(Images.graph()),Labels.LeftParent{},Labels.RightParent{}):
  {==}

# [proof->req~clafer-gluing-examples~1]
def parallel_targets() -> Image.Same(Labels.MapRef,Bool,Images.target_code(Images.graph()),Labels.LeftParent{},Labels.RightParent{}):
  {==}

# [proof->req~clafer-gluing-examples~1]
def parallel_distinct(equal: Ends.FullSame(Bool,Source.Maps(),Labels.MapRef,Images.graph(),Image.label(Source.Maps(),Labels.MapRef,Labels.MapRef,Images.maps()),Source.left_parent(),Source.right_parent())) -> Empty:
  Labels.parents_distinct(Ends.identity(Bool,Source.Maps(),Labels.MapRef,Images.graph(),Image.label(Source.Maps(),Labels.MapRef,Labels.MapRef,Images.maps()),Source.left_parent(),Source.right_parent(),equal))

# Conflicting input merges a head and parent despite different class endpoints.
# Each of the two incidence clauses independently rejects it.
def Conflict() -> Type:
  Used.Incidence(Source.Owner,Source.Maps(),Bool,Labels.MapRef,Source.graph(),Fn.Code{Labels.class_ref},Fn.Code{e => Labels.MergedHead{}})

# [proof->req~clafer-gluing-examples~1]
def source_conflict(incidence: Conflict()) -> Empty:
  match incidence:
    case (source,target): Logic.false_true(source(Source.left_head(),Source.left_parent(),{==}))

# [proof->req~clafer-gluing-examples~1]
def target_conflict(incidence: Conflict()) -> Empty:
  match incidence:
    case (source,target): Logic.false_true(Equal.sym(Bool,True{},False{},target(Source.left_head(),Source.left_parent(),{==})))

def class_from(+v: Source.Owner,valid: Graph.Valid(Source.Owner,Source.Maps(),Bool,Labels.MapRef,Source.graph(),Images.graph(),Images.label())) -> Bool:
  match valid:
    case (vertices,edges): Fn.observe(Source.Owner,Bool,Fn.Code{Labels.class_ref},v,vertices)

def class_value(+v: Source.Owner) -> Bool:
  class_from(v,Images.label_valid())

# [proof->req~clafer-gluing-examples~1]
def repeated_occurrences(same: {False{} == True{} : Bool}) -> Empty:
  Logic.false_true(same)

# [proof->req~clafer-gluing-examples~1]
def repeated_images() -> {Translation.edge(Source.right_head(),False{}) == Translation.edge(Source.right_head(),True{}) : Labels.MapRef}:
  {==}

# [proof->req~clafer-gluing-examples~1]
def isolated_retained() -> {Translation.isolated(Source.right_head()) == class_value(Source.Right{}) : Bool}:
  {==}
