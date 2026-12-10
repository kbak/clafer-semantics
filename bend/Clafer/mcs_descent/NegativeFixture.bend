import Base
import ./SetObserverFixture.bend as Observer
import ./BankFixture.bend as Banks
import ./PositiveFixture.bend as Positive
import ./Defaults.bend as Defaults
import ./MetadataFixture.bend as Names
import ../mcs_gluing/SourceFixture.bend as Source
import ../mcs_gluing/LabelFixture.bend as Labels
import ../mcs_gluing/ImageFixture.bend as Images
import ../mcs_formulas/Code.bend as Bank
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram

def is_right(e: Labels.MapRef) -> Bool:
  match e:
    case Labels.MergedHead{}: False{}
    case Labels.LeftParent{}: False{}
    case Labels.RightParent{}: True{}

def required() -> Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Labels.MapRef>:
  Formula.Formula{Symbol.SetValued{},Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Bool,Labels.MapRef,Builtins.code(),Images.graph(),Labels.RightParent{})}

def zero_tag(+tag: Source.Tag) -> Observer.Value(Observer.observe(Bool,Labels.MapRef,is_right,Banks.actual_formula(False{},Source.actual(tag))),False{}):
  match tag:
    case Source.LeftHead{}: {==}
    case Source.RightHead{}: {==}
    case Source.LeftParent{}: {==}
    case Source.RightParent{}: {==}

def zero(+e: Source.Maps()) -> Observer.Value(Observer.observe(Bool,Labels.MapRef,is_right,Banks.actual_formula(False{},e)),False{}):
  +same: {Source.actual(Source.tag(e)) == e : Source.Maps()} = Source.normalize(e)
  %same : Observer.Value(Observer.observe(Bool,Labels.MapRef,is_right,Banks.actual_formula(False{},_)),False{})
  zero_tag(Source.tag(e))

def move(-V: Data,-E: Data,-f: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>,-g: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>,+q: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>,eq: {f == g : Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>},same: Formula.Same(Symbol.Symbol,Arity.vertices,Arity.edges,V,E,f,q)) -> Formula.Same(Symbol.Symbol,Arity.vertices,Arity.edges,V,E,g,q):
  %eq : Formula.Same(Symbol.Symbol,Arity.vertices,Arity.edges,V,E,_,q)
  same

# [proof->req~clafer-gluing-examples~1]
def missing_member(member: Bank.Member(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Banks.translated(False{}),Symbol.SetValued{},Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Bool,Labels.MapRef,Builtins.code(),Images.graph(),Labels.RightParent{}))) -> Empty:
  match member:
    case (+id,(+f,(observed,same))):
      Observer.refute(Bool,Labels.MapRef,is_right,Banks.actual_formula(False{},id),required(),zero(id),{==},move(Bool,Labels.MapRef,f,Banks.actual_formula(False{},id),required(),observed,same))

def declared_rejected(declared: Diagram.Declared(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Bool,Labels.MapRef,Images.graph(),Bank.Member(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Banks.translated(False{})),Symbol.SetValued{},Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Bool,Labels.MapRef,Builtins.code(),Images.graph(),Labels.RightParent{}))) -> Empty:
  match declared:
    case (valid,member): missing_member(member)

# The source remains a nonempty, structurally valid MCS; this exact required
# declaration is absent from its translated image, despite Total at that map.
# [proof->req~clafer-gluing-examples~1]
def defaults_rejected(defaults: Positive.TargetDefaults(False{})) -> Empty:
  match defaults:
    case Raw.Defaults{inclusion,ordinary}:
      declared_rejected(ordinary(Labels.RightParent{},{==}))

# [proof->req~clafer-gluing-examples~1]
def raw_rejected(valid: Raw.WellFormed(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Bool,Labels.MapRef,Unit,Names.registry(),Builtins.code(),Positive.raw(False{}))) -> Empty:
  match valid:
    case (naming,defaults): defaults_rejected(defaults)

# Missing target default also refutes source completeness: generic transport
# would otherwise produce the just-refuted exact target certificate.
# [proof->req~clafer-gluing-examples~1]
def source_rejected(source: Positive.SourceDefaults(False{})) -> Empty:
  defaults_rejected(Defaults.descend(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Unit,Source.family(),Source.roles(),Labels.labels(),Names.annotations(),Images.code(),Banks.code(False{}),Builtins.code(),Positive.inputs(False{}),source))
