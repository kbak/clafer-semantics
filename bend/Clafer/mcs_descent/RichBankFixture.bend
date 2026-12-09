import Base
import ./UnaryBankFixture.bend as Unary
import ./SetObserverFixture.bend as Observer
import ./Metadata.bend as MCS
import ../mcs_labels/SourceFixture.bend as Source
import ../mcs_labels/NameFixture.bend as Names
import ../mcs_labels/Fixture.bend as RolesFixture
import ../mcs_family/Family.bend as Family
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_formulas/Code.bend as Bank
import ../mcs_formulas/Bank.bend as Admission
import ../mcs_formulas/WellFormed.bend as WF
import ../mcs_formulas/Arguments.bend as Arguments
import ../shape/Slots.bend as Slots
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Arrow.bend as Arrow

# Every original role supplies a full unary declaration. A bag role uses Total,
# so the source bank remains nonempty and typed without a bag SetValued default.
def graph() -> Graph.Shape<Source.Owner,Source.Maps()>:
  Roles.graph(Source.Owner,Source.Owner,Source.family(),Source.roles())

def endpoints() -> Graph.ShapeValid(Source.Owner,Source.Maps(),graph()):
  Canonical.endpoints(Source.Owner,Source.family(),Source.live(),Source.live(),Source.live(),Source.live())

def mode(e: Source.Maps()) -> Metadata.Mode:
  Occurrence.mode_function(Source.Owner,Source.Root{},c => Source.row(c),e)

def tag(m: Metadata.Mode) -> Unary.Tag:
  match m:
    case Metadata.Ordinary{}: Unary.SetTag{}
    case Metadata.Inclusion{}: Unary.InclusionTag{}
    case Metadata.Bag{}: Unary.TotalTag{}

def formula(+e: Source.Maps()) -> Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps()>:
  Unary.formula(Source.Owner,Source.Maps(),graph(),tag(mode(e)),e)

# [impl->req~clafer-gluing-examples~1]
def code() -> Bank.Code<Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges>:
  Bank.Code{Fn.Code{e => Occurrence.owner(Source.Owner,Source.family(),e)},e => formula(e)}

# [proof->req~clafer-gluing-examples~1]
def admission() -> Admission.Admission(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,graph(),code()):
  e => (formula(e),({==},Unary.valid(Source.Owner,Source.Maps(),graph(),tag(mode(e)),e,endpoints())))

# [proof->req~clafer-gluing-examples~1]
def valid() -> WF.WellFormed<Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,code()>:
  WF.WellFormed{e => Unary.first(Source.Owner,Source.Maps(),graph(),tag(mode(e)),e),
    i => j => same => bag => Unary.key(Source.Owner,Source.Maps(),graph(),tag(mode(i)),tag(mode(j)),i,j,bag)}

def selected(+e: Source.Maps(),+m: Metadata.Mode,equal: {m == mode(e) : Metadata.Mode}) ->
    Bank.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,code(),
      Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps(),Unary.formula(Source.Owner,Source.Maps(),graph(),tag(m),e)),
      Formula.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps(),Unary.formula(Source.Owner,Source.Maps(),graph(),tag(m),e))):
  Bank.contains(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,code(),e,Unary.formula(Source.Owner,Source.Maps(),graph(),tag(m),e),
    Equal.cong(Metadata.Mode,Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps()>,x => Unary.formula(Source.Owner,Source.Maps(),graph(),tag(x),e),m,mode(e),equal))

def annotations() -> Fn.Code<Source.Owner,Metadata.Annotation<Unit>>:
  Fn.Code{v => Metadata.NoPredefined{}}

def metadata() -> Metadata.Code<Source.Owner,Source.Maps(),Unit>:
  MCS.code(Source.Owner,Source.Owner,Source.ClassRef,Source.MapRef,Unit,Source.family(),Names.code(),annotations())

def SourceDefaults() -> Type:
  Raw.Defaults<Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Source.Owner,Source.Maps(),Unit,Builtins.code(),graph(),Bank.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,code()),metadata()>

# [proof->req~clafer-gluing-examples~1]
def source_defaults() -> SourceDefaults():
  Raw.Defaults{
    e => h => (Unary.valid(Source.Owner,Source.Maps(),graph(),Unary.InclusionTag{},e,endpoints()),selected(e,Metadata.Inclusion{},Equal.sym(Metadata.Mode,mode(e),Metadata.Inclusion{},h))),
    e => h => (Unary.valid(Source.Owner,Source.Maps(),graph(),Unary.SetTag{},e,endpoints()),selected(e,Metadata.Ordinary{},Equal.sym(Metadata.Mode,mode(e),Metadata.Ordinary{},h)))}

def bag_target() -> Source.Maps():
  Occurrence.Ordinary{Source.BagOwner{},Family.MapBox{Slots.TargetMap{Unit{},Unit{}}}}

# [proof->req~clafer-gluing-examples~1]
def inclusion_present() -> Bank.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,code(),Symbol.Inclusion{},Arrow.inclusion(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Source.Owner,Source.Maps(),Builtins.code(),graph(),RolesFixture.head_inclusion())):
  selected(RolesFixture.head_inclusion(),Metadata.Inclusion{},{==})

# [proof->req~clafer-gluing-examples~1]
def bag_symbol() -> {Formula.symbol(Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps(),formula(bag_target())) == Symbol.Total{} : Symbol.Symbol}:
  {==}

def is_bag(m: Metadata.Mode) -> Bool:
  match m:
    case Metadata.Ordinary{}: False{}
    case Metadata.Inclusion{}: False{}
    case Metadata.Bag{}: True{}

def tests(e: Source.Maps()) -> Bool:
  is_bag(mode(e))

def zero_at(+e: Source.Maps(),+m: Metadata.Mode,equal: {mode(e) == m : Metadata.Mode}) -> Observer.Value(Observer.observe(Source.Owner,Source.Maps(),tests,Unary.formula(Source.Owner,Source.Maps(),graph(),tag(m),e)),False{}):
  match m:
    case Metadata.Ordinary{}: Equal.cong(Metadata.Mode,Bool,is_bag,mode(e),Metadata.Ordinary{},equal)
    case Metadata.Inclusion{}: {==}
    case Metadata.Bag{}: {==}

def zero_path(+e: Source.Maps(),+f: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps()>,+equal: {formula(e) == f : Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps()>}) -> Observer.Value(Observer.observe(Source.Owner,Source.Maps(),tests,f),False{}):
  %h@equal : Observer.Value(Observer.observe(Source.Owner,Source.Maps(),tests,_),False{})
  zero_at(e,mode(e),{==})

def zero(+e: Source.Maps(),+f: Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps()>,observed: {f == formula(e) : Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps()>}) -> Observer.Value(Observer.observe(Source.Owner,Source.Maps(),tests,f),False{}):
  zero_path(e,f,Equal.sym(Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,Source.Owner,Source.Maps()>,f,formula(e),observed))

# No alternative source formula can supply SetValued on the actual bag target.
# [proof->req~clafer-gluing-examples~1]
def bag_set_rejected(member: Bank.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Symbol.Symbol,Arity.vertices,Arity.edges,code(),Symbol.SetValued{},Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Source.Owner,Source.Maps(),Builtins.code(),graph(),bag_target()))) -> Empty:
  match member:
    case (e,(+f,(observed,same))):
      Observer.refute(Source.Owner,Source.Maps(),tests,f,Formula.Formula{Symbol.SetValued{},Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,Source.Owner,Source.Maps(),Builtins.code(),graph(),bag_target())},zero(e,f,observed),{==},same)
