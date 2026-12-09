import Base
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../metamodel/Shape.bend as Shape
import ../realization/Bank.bend as Bank
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ./Basic.bend as Basic
import ./BooleanPaths.bend as BooleanPaths
import ./Candidate.bend as Candidate
import ./Classification.bend as Classification
import ./EmptyBank.bend as EmptyBank
import ./Extents.bend as Extents
import ./Fixture.bend as Fixture
import ./Membership.bend as Membership
import ./Names.bend as Names
import ./Observation.bend as Observation
import ./Reserved.bend as Reserved
import ./Subset.bend as Subset
import ./Tags.bend as Tags

law booleanpaths_unique:
  for +x: Bool
  for +y: Bool
  for +p: {x == y : Bool}
  for +q: {x == y : Bool}
  ({p == q : {x == y : Bool}})

law booleanpaths_true_unique:
  for -x: Bool
  for +p: {x == True{} : Bool}
  for +q: {x == True{} : Bool}
  ({p == q : {x == True{} : Bool}})

law names_same_to_equal:
  for +a: Name.Name
  for +b: Name.Name
  for same: Name.Same(a,b)
  ({a == b : Name.Name})

law tags_vertex_injective:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: V
  for +y: V
  for same: {Tags.Vertex{x} == Tags.Vertex{y} : Tags.Object<V,E,F,S>}
  ({x == y : V})

law tags_arrow_injective:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: E
  for +y: E
  for same: {Tags.Arrow{x} == Tags.Arrow{y} : Tags.Object<V,E,F,S>}
  ({x == y : E})

law tags_formula_injective:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: F
  for +y: F
  for same: {Tags.Formula{x} == Tags.Formula{y} : Tags.Object<V,E,F,S>}
  ({x == y : F})

law tags_symbol_injective:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: S
  for +y: S
  for same: {Tags.Symbol{x} == Tags.Symbol{y} : Tags.Object<V,E,F,S>}
  ({x == y : S})

law tags_text_injective:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: Name.Name
  for +y: Name.Name
  for same: {Tags.TextValue{x} == Tags.TextValue{y} : Tags.Object<V,E,F,S>}
  ({x == y : Name.Name})

law tags_vertex_arrow_disjoint:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: V
  for +y: E
  for same: {Tags.Vertex{x} == Tags.Arrow{y} : Tags.Object<V,E,F,S>}
  (Empty)

law tags_vertex_formula_disjoint:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: V
  for +y: F
  for same: {Tags.Vertex{x} == Tags.Formula{y} : Tags.Object<V,E,F,S>}
  (Empty)

law tags_vertex_symbol_disjoint:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: V
  for +y: S
  for same: {Tags.Vertex{x} == Tags.Symbol{y} : Tags.Object<V,E,F,S>}
  (Empty)

law tags_vertex_text_disjoint:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: V
  for +y: Name.Name
  for same: {Tags.Vertex{x} == Tags.TextValue{y} : Tags.Object<V,E,F,S>}
  (Empty)

law tags_arrow_formula_disjoint:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: E
  for +y: F
  for same: {Tags.Arrow{x} == Tags.Formula{y} : Tags.Object<V,E,F,S>}
  (Empty)

law tags_arrow_symbol_disjoint:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: E
  for +y: S
  for same: {Tags.Arrow{x} == Tags.Symbol{y} : Tags.Object<V,E,F,S>}
  (Empty)

law tags_arrow_text_disjoint:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: E
  for +y: Name.Name
  for same: {Tags.Arrow{x} == Tags.TextValue{y} : Tags.Object<V,E,F,S>}
  (Empty)

law tags_formula_symbol_disjoint:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: F
  for +y: S
  for same: {Tags.Formula{x} == Tags.Symbol{y} : Tags.Object<V,E,F,S>}
  (Empty)

law tags_formula_text_disjoint:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: F
  for +y: Name.Name
  for same: {Tags.Formula{x} == Tags.TextValue{y} : Tags.Object<V,E,F,S>}
  (Empty)

law tags_symbol_text_disjoint:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: S
  for +y: Name.Name
  for same: {Tags.Symbol{x} == Tags.TextValue{y} : Tags.Object<V,E,F,S>}
  (Empty)

law subset_injective:
  for -A: Data
  for -predicate: A -> Bool
  for +x: Subset.Member<A,predicate>
  for +y: Subset.Member<A,predicate>
  for same: {Subset.value(A,predicate,x) == Subset.value(A,predicate,y) : A}
  ({x == y : Subset.Member<A,predicate>})

law subset_projection_valid:
  for -A: Data
  for +predicate: Fn.Code<A,Bool>
  (Ambient.Valid(Subset.Carrier(A,predicate),A,Fn.Code{Subset.underlying(A,predicate)}))

law subset_admitted:
  for -A: Data
  for +predicate: Fn.Code<A,Bool>
  for +x: Subset.Carrier(A,predicate)
  (Fn.At(A,Bool,predicate,Subset.underlying(A,predicate,x),True{}))

law subset_make_underlying:
  for -A: Data
  for +predicate: Fn.Code<A,Bool>
  for +x: A
  for proof: Fn.At(A,Bool,predicate,x,True{})
  ({Subset.underlying(A,predicate,Subset.make(A,predicate,x,proof)) == x : A})

law basic_classifiers_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  (Vertex.Valid(Tags.Object<V,E,F,S>,Basic.classifiers(V,E,F,S)))

law basic_classes_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  (Vertex.Valid(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S)))

law basic_maps_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  (Vertex.Valid(Tags.Object<V,E,F,S>,Basic.maps(V,E,F,S)))

law basic_formulas_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  (Vertex.Valid(Tags.Object<V,E,F,S>,Basic.formulas(V,E,F,S)))

law basic_symbols_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  (Vertex.Valid(Tags.Object<V,E,F,S>,Basic.symbols(V,E,F,S)))

law basic_strings_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  (Vertex.Valid(Tags.Object<V,E,F,S>,Basic.strings(V,E,F,S)))

law basic_subset_valid:
  for -A: Data
  for -U: Data
  for +predicate: Fn.Code<A,Bool>
  for +embedding: Fn.Code<A,U>
  for valid: Ambient.Valid(A,U,embedding)
  (Vertex.Valid(U,Basic.subset(A,U,predicate,embedding)))

law basic_classifiers_cover:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: Basic.Classifier<V,E>
  (Either<(&v: V -> {Basic.classifier(V,E,F,S,x) == Tags.Vertex{v} : Tags.Object<V,E,F,S>}), (&e: E -> {Basic.classifier(V,E,F,S,x) == Tags.Arrow{e} : Tags.Object<V,E,F,S>})>)

law basic_subset_identity:
  for -A: Data
  for -U: Data
  for +predicate: Fn.Code<A,Bool>
  for +embedding: Fn.Code<A,U>
  for +x: Subset.Carrier(A,predicate)
  (Ambient.Equal(Subset.Carrier(A,predicate),A,U, Fn.compose(Subset.Carrier(A,predicate),A,U,Fn.Code{Subset.underlying(A,predicate)},embedding),embedding,x,Subset.underlying(A,predicate,x)))

law membership_predefined_member:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +metadata: Metadata.Code<V,E,Id>
  for +v: V
  for +i: Id
  for member: Metadata.PredefinedAt(V,E,Id,metadata,v,i)
  (Subset.Carrier(V,Classification.predefined(V,E,Id,metadata)))

law membership_predefined_index:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +metadata: Metadata.Code<V,E,Id>
  for live: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for +x: Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))
  (&i: Id -> Metadata.PredefinedAt(V,E,Id,metadata,Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x),i))

law membership_inclusion_member:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +metadata: Metadata.Code<V,E,Id>
  for +e: E
  for member: Metadata.ModeAt(V,E,Id,metadata,e,Metadata.Inclusion{})
  (Subset.Carrier(E,Classification.inclusions(V,E,Id,metadata)))

law membership_inclusion_exact:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +metadata: Metadata.Code<V,E,Id>
  for live: Fn.Realizes(E,Metadata.Mode,Metadata.modes(V,E,Id,metadata))
  for +x: Subset.Carrier(E,Classification.inclusions(V,E,Id,metadata))
  (Metadata.ModeAt(V,E,Id,metadata,Subset.underlying(E,Classification.inclusions(V,E,Id,metadata),x),Metadata.Inclusion{}))

law membership_class_partition:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for kinds: Metadata.RegistryLive(Id,registry)
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for +x: Subset.Carrier(V,Classification.predefined(V,E,Id,metadata))
  (Membership.ClassPartition(V,E,Id,registry,metadata,Subset.underlying(V,Classification.predefined(V,E,Id,metadata),x)))

law membership_subclass_carriers:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +v: V
  for partition: Membership.ClassPartition(V,E,Id,registry,metadata,v)
  (Either<(&x: Subset.Carrier(V,Classification.singles(V,E,Id,registry,metadata)) -> {Subset.underlying(V,Classification.singles(V,E,Id,registry,metadata),x) == v : V}), (&x: Subset.Carrier(V,Classification.domains(V,E,Id,registry,metadata)) -> {Subset.underlying(V,Classification.domains(V,E,Id,registry,metadata),x) == v : V})>)

law membership_class_disjoint:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +v: V
  for kinds: Metadata.RegistryLive(Id,registry)
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Metadata.annotations(V,E,Id,metadata))
  for single: Fn.At(V,Bool,Classification.singles(V,E,Id,registry,metadata),v,True{})
  for domain: Fn.At(V,Bool,Classification.domains(V,E,Id,registry,metadata),v,True{})
  (Empty)

law reserved_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +image: Image.Code<Id,Name.Name,H>
  for proof: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>
  (Vertex.Valid(Tags.Object<V,E,F,S>,Reserved.vertex(V,E,F,S,Id,H,image)))

law reserved_all_names:
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +image: Image.Code<Id,Name.Name,H>
  for proof: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>
  for +i: Id
  (&h: H -> Reserved.HasName(Id,H,registry,image,i,h))

law reserved_only_names:
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +image: Image.Code<Id,Name.Name,H>
  for proof: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>
  for +h: H
  (&i: Id -> Reserved.HasName(Id,H,registry,image,i,h))

law reserved_duplicate_names:
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +image: Image.Code<Id,Name.Name,H>
  for proof: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>
  for +i: Id
  for +j: Id
  for same: Image.Same(Id,Name.Name,Reserved.names(Id,registry),i,j)
  (Image.Same(Id,H,Image.label(Id,Name.Name,H,image),i,j))

law extents_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for exact: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>
  for +node: Shape.Node
  (Vertex.Valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,node)))

law extents_admitted:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for image_admitted: Ambient.Valid(H,Name.Name,Image.referent(Id,Name.Name,H,image))
  for +node: Shape.Node
  (Vertex.Valid(Tags.Object<V,E,F,S>,Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,node)))

law emptybank_exact:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -shape: Graph.Shape<V,E>
  (Bank.Exact<Empty,S,A,R,arity,V,E,shape,EmptyBank.decode(S,A,R,V,E),EmptyBank.member(S,A,R,V,E)>)

law fixture_reserved_complete:
  for +i: Bool
  (Image.FactorAt(Bool,Name.Name,Unit,Reserved.names(Bool,Candidate.registry()),Candidate.image(),i))

law fixture_exact_image:
  (Image.Valid<Bool,Name.Name,Unit,Reserved.names(Bool,Candidate.registry()),Candidate.image()>)

law fixture_duplicate_registry_names:
  (Image.Same(Bool,Unit,Image.label(Bool,Name.Name,Unit,Candidate.image()),False{},True{}))

law fixture_unrealized_name:
  (&h: Unit -> Reserved.HasName(Bool,Unit,Candidate.registry(),Candidate.image(),True{},h))

law fixture_no_extra_name:
  for +h: Unit
  (&i: Bool -> Reserved.HasName(Bool,Unit,Candidate.registry(),Candidate.image(),i,h))

law fixture_extents_valid:
  for +n: Shape.Node
  (Vertex.Valid(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Candidate.vertex(n)))

law fixture_same_class_names:
  (Image.Same(Bool,Name.Name,Metadata.class_names(Bool,Bool,Bool,Candidate.metadata()),False{},True{}))

law fixture_classes_distinct:
  for same: {Tags.Vertex{False{}} == Tags.Vertex{True{}} : Tags.Object<Bool,Bool,Empty,Symbol.Symbol>}
  (Empty)

law fixture_parallel_distinct:
  for same: {Tags.Arrow{False{}} == Tags.Arrow{True{}} : Tags.Object<Bool,Bool,Empty,Symbol.Symbol>}
  (Empty)

law fixture_no_predefined:
  for x: Vertex.Carrier(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Candidate.vertex(Shape.Predef{}))
  (Empty)

law fixture_empty_formulas:
  for x: Vertex.Carrier(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Candidate.vertex(Shape.Formula{}))
  (Empty)

law fixture_all_symbols:
  for +symbol: Symbol.Symbol
  (Vertex.Carrier(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Candidate.vertex(Shape.Signature{})))

law fixture_all_strings:
  for +name: Name.Name
  (Vertex.Carrier(Tags.Object<Bool,Bool,Empty,Symbol.Symbol>,Candidate.vertex(Shape.StringClass{})))

law fixture_singleton_partition:
  (Membership.ClassPartition(Bool,Bool,Bool,Candidate.registry(),Fixture.kind_metadata(),False{}))

law fixture_primitive_partition:
  (Membership.ClassPartition(Bool,Bool,Bool,Candidate.registry(),Fixture.kind_metadata(),True{}))

law fixture_inclusion_retained:
  for +e: Bool
  (Metadata.ModeAt(Bool,Bool,Bool,Fixture.kind_metadata(),e,Metadata.Inclusion{}))

law fixture_empty_bank:
  (Bank.Exact<Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Bool,Bool,Candidate.shape(), EmptyBank.decode(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Bool),EmptyBank.member(Symbol.Symbol,Arity.vertices,Arity.edges,Bool,Bool)>)

law candidate_shape_valid:
  (Graph.ShapeValid(Bool,Bool,Candidate.shape()))

law observations:
  ({Observation.main() == [1n,1n,1n,0n,42n,1n] : List<&2,Nat>})
