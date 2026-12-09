import Base
import ./EmptyBank.bend as EmptyBank
import ../realization/Bank.bend as Bank
import ../../DPGraph/signature/Arity.bend as Arity
import ./Candidate.bend as Candidate
import ./Tags.bend as Tags
import ./Basic.bend as Basic
import ./Subset.bend as Subset
import ./Classification.bend as Classification
import ./Membership.bend as Membership
import ./Reserved.bend as Reserved
import ./Extents.bend as Extents
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/semantic/Fixture.bend as Logic

# This law fixes all registry names, including the unrealized identifier True.
# [proof->req~formalcd-realization-boundaries~1]
def reserved_complete(+i: Bool) -> Image.FactorAt(Bool,Name.Name,Unit,Reserved.names(Bool,Candidate.registry()),Candidate.image(),i):
  {==}

def section(+u: Unit) -> Image.SectionAt(Bool,Name.Name,Unit,Candidate.image(),u):
  match u:
    case Unit{}: {==}

# [proof->req~formalcd-metamodel-realization~1]
def exact_image() -> Image.Valid<Bool,Name.Name,Unit,Reserved.names(Bool,Candidate.registry()),Candidate.image()>:
  Image.Valid{i => j => Image.Images{Unit{},Unit{},{==},{==}},
    u => (Candidate.represented(u),{==}),u => (False{},{==}),
    i => j => Image.Factors{reserved_complete(i),reserved_complete(j)},
    x => y => same => Candidate.unit_equal(x,y),section}

# [proof->req~formalcd-realization-boundaries~1]
def duplicate_registry_names() -> Image.Same(Bool,Unit,Image.label(Bool,Name.Name,Unit,Candidate.image()),False{},True{}):
  Reserved.duplicate_names(Bool,Unit,Candidate.registry(),Candidate.image(),exact_image(),False{},True{},{==})

# [proof->req~formalcd-realization-boundaries~1]
def unrealized_name() -> &h: Unit -> Reserved.HasName(Bool,Unit,Candidate.registry(),Candidate.image(),True{},h):
  Reserved.all_names(Bool,Unit,Candidate.registry(),Candidate.image(),exact_image(),True{})

# [proof->req~formalcd-realization-boundaries~1]
def no_extra_name(+h: Unit) -> &i: Bool -> Reserved.HasName(Bool,Unit,Candidate.registry(),Candidate.image(),i,h):
  Reserved.only_names(Bool,Unit,Candidate.registry(),Candidate.image(),exact_image(),h)

# [proof->req~setmap-semantic-graph~1]
def extents_valid(+n: Shape.Node) -> Vertex.Valid(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Candidate.vertex(n)):
  Extents.valid(Bool,Bool,Empty,Symbol.Symbol,Bool,Unit,Candidate.registry(),Candidate.metadata(),Candidate.image(),exact_image(),n)

# [proof->req~formalcd-realization-boundaries~1]
def repeated_class_names() -> Metadata.UserAt(Bool,Bool,Bool,Candidate.metadata(),False{}) &
    Metadata.UserAt(Bool,Bool,Bool,Candidate.metadata(),True{}):
  ({==},{==})

# [proof->req~formalcd-realization-boundaries~1]
def classes_distinct(same: {Tags.Vertex{False{}} == Tags.Vertex{True{}} : Tags.Object<Bool,Bool,Empty,Symbol.Symbol>}) -> Empty:
  Logic.false_true(Tags.vertex_injective(Bool,Bool,Empty,Symbol.Symbol,False{},True{},same))

# [proof->req~formalcd-realization-boundaries~1]
def parallel_distinct(same: {Tags.Arrow{False{}} == Tags.Arrow{True{}} : Tags.Object<Bool,Bool,Empty,Symbol.Symbol>}) -> Empty:
  Logic.false_true(Tags.arrow_injective(Bool,Bool,Empty,Symbol.Symbol,False{},True{},same))

# [proof->req~formalcd-realization-boundaries~1]
def no_predefined(x: Vertex.Carrier(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Candidate.vertex(Shape.Predef{}))) -> Empty:
  match x:
    case Vertex.Box{Subset.Member{v,impossible}}: Logic.false_true(impossible)

# [proof->req~formalcd-realization-boundaries~1]
def empty_formulas(x: Vertex.Carrier(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Candidate.vertex(Shape.Formula{}))) -> Empty:
  match x:
    case Vertex.Box{impossible}: impossible

# [proof->req~formalcd-metamodel-realization~1]
def all_symbols(+symbol: Symbol.Symbol) -> Vertex.Carrier(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Candidate.vertex(Shape.Signature{})):
  Vertex.Box{symbol}

# [proof->req~formalcd-metamodel-realization~1]
def all_strings(+name: Name.Name) -> Vertex.Carrier(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Candidate.vertex(Shape.StringClass{})):
  Vertex.Box{name}

# A second metadata assignment exercises both kinds and an actual inclusion.
def kind_metadata() -> Metadata.Code<Bool,Bool,Bool>:
  Metadata.Code{Fn.Code{Candidate.registry_name},Fn.Code{e => Name.inclusion()},
    Fn.Code{v => Metadata.Predefined{v}},Fn.Code{e => Metadata.Inclusion{}}}

def registry_live() -> Metadata.RegistryLive(Bool,Candidate.registry()):
  (i => (Candidate.registry_name(i),{==}),i => (Candidate.kind(i),{==}))

def annotations() -> Fn.Realizes(Bool,Metadata.Annotation<Bool>,Metadata.annotations(Bool,Bool,Bool,kind_metadata())):
  v => (Metadata.Predefined{v},{==})

# [proof->req~predicate-cover~1]
def singleton_partition() -> Membership.ClassPartition(Bool,Bool,Bool,Candidate.registry(),kind_metadata(),False{}):
  Membership.class_partition(Bool,Bool,Bool,Candidate.registry(),kind_metadata(),registry_live(),annotations(),
    Membership.predefined_member(Bool,Bool,Bool,kind_metadata(),False{},False{},{==}))

# [proof->req~predicate-cover~1]
def primitive_partition() -> Membership.ClassPartition(Bool,Bool,Bool,Candidate.registry(),kind_metadata(),True{}):
  Membership.class_partition(Bool,Bool,Bool,Candidate.registry(),kind_metadata(),registry_live(),annotations(),
    Membership.predefined_member(Bool,Bool,Bool,kind_metadata(),True{},True{},{==}))

# [proof->req~formalcd-metamodel-realization~1]
def inclusion_retained(+e: Bool) -> Metadata.ModeAt(Bool,Bool,Bool,kind_metadata(),e,Metadata.Inclusion{}):
  Membership.inclusion_exact(Bool,Bool,Bool,kind_metadata(),e => (Metadata.Inclusion{},{==}),
    Membership.inclusion_member(Bool,Bool,Bool,kind_metadata(),e,{==}))

# [proof->req~formalcd-realization-boundaries~1]
def empty_bank() -> Bank.Exact<Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Bool,Bool,Candidate.shape(),
    EmptyBank.decode(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Bool),EmptyBank.member(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Bool)>:
  EmptyBank.exact(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Bool,Bool,Candidate.shape())

# [proof->req~formalcd-naming~1]
def same_class_names() -> Image.Same(Bool,Name.Name,Metadata.class_names(Bool,Bool,Bool,Candidate.metadata()),False{},True{}):
  {==}
