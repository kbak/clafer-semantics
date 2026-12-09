import Base
import ./UnaryBankFixture.bend as Unary
import ../mcs_gluing/SourceFixture.bend as Source
import ../mcs_gluing/LabelFixture.bend as Labels
import ../mcs_gluing/ImageFixture.bend as Images
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_formulas/Code.bend as Bank
import ../mcs_formulas/Bank.bend as Admission
import ../mcs_formulas/WellFormed.bend as WF
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_gluing/Declarations.bend as Translation
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Function.bend as Fn
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/Builtins.bend as Builtins

def missing_tag(tag: Source.Tag) -> Unary.Tag:
  match tag:
    case Source.LeftHead{}: Unary.SetTag{}
    case Source.RightHead{}: Unary.SetTag{}
    case Source.LeftParent{}: Unary.SetTag{}
    case Source.RightParent{}: Unary.TotalTag{}

def tag(+complete: Bool,e: Source.Maps()) -> Unary.Tag:
  match complete:
    case True{}: Unary.SetTag{}
    case False{}: missing_tag(Source.tag(e))

def formula(+complete: Bool,+e: Source.Maps()) -> Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps()>:
  Unary.formula(Source.Owner,Source.Maps(),Source.graph(),tag(complete,e),e)

# Every formula ID is an original map, even when its required default is missing.
# [impl->req~clafer-gluing-examples~1]
def code(+complete: Bool) -> Bank.Code<Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges>:
  Bank.Code{Fn.Code{e => Occurrence.owner(Source.Owner,Source.family(),e)},e => formula(complete,e)}

# [proof->req~clafer-gluing-examples~1]
def admission(+complete: Bool) -> Admission.Admission(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Source.graph(),code(complete)):
  e => (formula(complete,e),({==},Unary.valid(Source.Owner,Source.Maps(),Source.graph(),tag(complete,e),e,Source.endpoints())))

# [proof->req~clafer-gluing-examples~1]
def key(+complete: Bool,+i: Source.Maps(),+j: Source.Maps(),same: {Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps(),formula(complete,i)) == Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps(),formula(complete,j)) : Symbol.Symbol},
    bag: Arguments.SameBag(Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps(),formula(complete,i),formula(complete,j))) -> {i == j : Source.Maps()}:
  Unary.key(Source.Owner,Source.Maps(),Source.graph(),tag(complete,i),tag(complete,j),i,j,bag)

# [proof->req~clafer-gluing-examples~1]
def valid(+complete: Bool) -> WF.WellFormed<Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,code(complete)>:
  WF.WellFormed{e => Unary.first(Source.Owner,Source.Maps(),Source.graph(),tag(complete,e),e),key(complete)}

def signature() -> Diagram.Signature<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape>:
  Diagram.Signature{p => (Arity.shape(p),({==},Arity.shape_valid(p)))}

def translated(+complete: Bool) -> Bank.Code<Source.Owner,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges>:
  Translation.bank(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Source.family(),Source.roles(),Labels.labels(),Images.code(),code(complete))

# [proof->req~clafer-gluing-examples~1]
def translated_admission(+complete: Bool) -> Admission.Admission(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Images.graph(),translated(complete)):
  Translation.admission(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Source.family(),Source.roles(),Labels.labels(),Images.code(),code(complete),signature(),Images.inputs(),admission(complete))

def actual_formula(+complete: Bool,+e: Source.Maps()) -> Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Labels.MapRef>:
  Formula.translate(Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps(),Bool,Labels.MapRef,formula(complete,e),Images.label())

# All four original declarations remain present, before and after the mutation.
# [proof->req~clafer-gluing-examples~1]
def translated_member(+complete: Bool,+e: Source.Maps()) -> Bank.Member(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,translated(complete),
    Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Labels.MapRef,actual_formula(complete,e)),Formula.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Labels.MapRef,actual_formula(complete,e))):
  Bank.contains(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,translated(complete),e,actual_formula(complete,e),{==})

# DP declaration preservation does not depend on effective-default completeness.
# [proof->req~clafer-gluing-examples~1]
def hom(+complete: Bool) -> Diagram.Hom<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Source.Owner,Source.Maps(),Bool,Labels.MapRef,Source.graph(),Images.graph(),Bank.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,code(complete)),Bank.Member(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,translated(complete))>:
  Translation.label_hom(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Source.family(),Source.roles(),Labels.labels(),Images.code(),code(complete),signature(),Images.inputs(),Images.inputs())
