import Base
import ../../DPGraph/signature/Index.bend as Index
import ../structure/Metadata.bend as Metadata
import ./Unary.bend as Unary
import ./Packet.bend as Complete
import ./Subclass.bend as Subclass
import ./Partitions.bend as Partitions
import ../canonical_names/Primary.bend as Primary
import ../reification/Candidate.bend as Registry
import ../reification/Basic.bend as Basic
import ../reification/Classification.bend as Classification
import ../reification/Subset.bend as Subset
import ../reification/Tags.bend as Tags
import ../encoding/Actions.bend as Actions
import ../encoding/Observation.bend as Observation
import ../encoding/Construct.bend as Encoding
import ../metamodel/Bindings.bend as Bindings
import ../metamodel/Shape.bend as Shape
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/interpretation/Concrete.bend as Concrete

# Report acceptance only when the supplied semantic witness has been checked.
def accepted(-P: Type, proof: P) -> Nat:
  1n

def singleton_target() -> Vertex.Box<Subset.Carrier(Bool,Classification.predefined(Bool,Empty,Bool,Primary.metadata()))>:
  Fn.observe(Vertex.Box<Subset.Carrier(Bool,Classification.singles(Bool,Empty,Bool,Registry.registry(),Primary.metadata()))>,Vertex.Box<Subset.Carrier(Bool,Classification.predefined(Bool,Empty,Bool,Primary.metadata()))>,Actions.singles_in(Bool,Empty,Bool,Registry.registry(),Primary.metadata()),Vertex.Box{Subset.Member{False{},{==}}},Subclass.singles_live(Bool,Empty,Bool,Registry.registry(),Primary.metadata(),Primary.annotations()))

# [proof->req~formalcd-metamodel-realization~1]
def singleton_exact() -> {singleton_target() == Vertex.Box{Subset.Member{False{},{==}}} : Vertex.Box<Subset.Carrier(Bool,Classification.predefined(Bool,Empty,Bool,Primary.metadata()))>}:
  {==}

def singleton_origin() -> Nat:
  Observation.number(Subset.underlying(Bool,Classification.predefined(Bool,Empty,Bool,Primary.metadata()),Vertex.unbox(Subset.Carrier(Bool,Classification.predefined(Bool,Empty,Bool,Primary.metadata())),singleton_target())))

def domain_target() -> Vertex.Box<Subset.Carrier(Bool,Classification.predefined(Bool,Empty,Bool,Primary.metadata()))>:
  Fn.observe(Vertex.Box<Subset.Carrier(Bool,Classification.domains(Bool,Empty,Bool,Registry.registry(),Primary.metadata()))>,Vertex.Box<Subset.Carrier(Bool,Classification.predefined(Bool,Empty,Bool,Primary.metadata()))>,Actions.domains_in(Bool,Empty,Bool,Registry.registry(),Primary.metadata()),Vertex.Box{Subset.Member{True{},{==}}},Subclass.domains_live(Bool,Empty,Bool,Registry.registry(),Primary.metadata(),Primary.annotations()))

# [proof->req~formalcd-metamodel-realization~1]
def domain_exact() -> {domain_target() == Vertex.Box{Subset.Member{True{},{==}}} : Vertex.Box<Subset.Carrier(Bool,Classification.predefined(Bool,Empty,Bool,Primary.metadata()))>}:
  {==}

def domain_origin() -> Nat:
  Observation.number(Subset.underlying(Bool,Classification.predefined(Bool,Empty,Bool,Primary.metadata()),Vertex.unbox(Subset.Carrier(Bool,Classification.predefined(Bool,Empty,Bool,Primary.metadata())),domain_target())))

# [proof->req~formalcd-realization-boundaries~1]
def pred_total() -> Concrete.Meaning(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Symbol.Total{},Complete.binding(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate,Shape.Pred{})):
  Unary.total_from_inputs(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate,Unary.Predicates{},Primary.inputs(),Primary.inputs())

def pred_status() -> Nat:
  accepted(Concrete.Meaning(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Symbol.Total{},Complete.binding(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate,Shape.Pred{})),pred_total())

def PartitionMeanings() -> Type:
  (Concrete.Meaning(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Symbol.Cover{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>>,Arrow.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>>,Bindings.classifiers(),Encoding.code(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate))) & (Concrete.Meaning(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Symbol.Disjoint{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>>,Arrow.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>>,Bindings.classifiers(),Encoding.code(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate))) & (Concrete.Meaning(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Symbol.Cover{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>>,Arrow.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>>,Bindings.predefined(),Encoding.code(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate))) & Concrete.Meaning(Tags.Object<Bool,Empty,Empty,Symbol.Symbol>,Symbol.Disjoint{2n},Graph.compose(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>>,Arrow.Code<Tags.Object<Bool,Empty,Empty,Symbol.Symbol>>,Bindings.predefined(),Encoding.code(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate))))))

# [proof->req~formalcd-metamodel-realization~1]
def partitions() -> PartitionMeanings():
  (Partitions.classifiers_cover_meaning(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate),(Partitions.classifiers_disjoint_meaning(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate),(Partitions.predefined_cover_meaning(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate,(i => (Registry.registry_name(i),{==}),i => (Registry.kind(i),{==})),Primary.annotations(),Primary.annotations(),Primary.annotations()),Partitions.predefined_disjoint_meaning(Bool,Empty,Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Unit,Registry.registry(),Primary.metadata(),Registry.image(),Primary.shape(),Primary.decode,Primary.evaluate,(i => (Registry.registry_name(i),{==}),i => (Registry.kind(i),{==})),Primary.annotations(),Primary.annotations()))))

def partitions_status() -> Nat:
  accepted(PartitionMeanings(),partitions())
