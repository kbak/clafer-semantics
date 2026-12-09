import Base
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as Binding
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Dependent.bend as Dependent
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/support/Core.bend as Key
import ../metamodel/Fixture.bend as ShapeProof
import ../metamodel/Shape.bend as Shape
import ../realization/Arguments.bend as Original
import ../realization/Bank.bend as Bank
import ../reification/Basic.bend as Basic
import ../reification/Candidate.bend as Registry
import ../reification/Classification.bend as Classification
import ../reification/EmptyBank.bend as EmptyBank
import ../reification/Extents.bend as Extents
import ../reification/Fixture.bend as RegistryProof
import ../reification/Membership.bend as Membership
import ../reification/Reserved.bend as Reserved
import ../reification/Subset.bend as Subset
import ../reification/Tags.bend as Tags
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ./Actions.bend as Actions
import ./Admission.bend as Admission
import ./Arguments.bend as Arguments
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Construct.bend as Construct
import ./Fixture.bend as Fixture
import ./Functions.bend as Functions
import ./Inclusions.bend as Inclusions
import ./Isolated.bend as Isolated
import ./Live.bend as Live
import ./Observation.bend as Observation
import ./Predefined.bend as Predefined
import ./Spans.bend as Spans

law spans_original_valid:
  for -U: Data
  for +source: Vertex.Code<U>
  for +target: Vertex.Code<U>
  for -H: Data
  for +span: Raw.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target),H>
  for source_valid: Vertex.Valid(U,source)
  for target_valid: Vertex.Valid(U,target)
  for live: Raw.Valid(Vertex.Carrier(U,source),Vertex.Carrier(U,target),H,span)
  (Arrow.Valid(U,Spans.original(U,source,target,H,span)))

law spans_original_identity:
  for -U: Data
  for +source: Vertex.Code<U>
  for +target: Vertex.Code<U>
  for -H: Data
  for +span: Raw.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target),H>
  for +x: H
  for +y: H
  for same: Key.Same(Arrow.Head(U,Spans.original(U,source,target,H,span)),Arrow.Identity(U,Spans.original(U,source,target,H,span)),
      Arrow.key(U,Spans.original(U,source,target,H,span)),Vertex.Box{x},Vertex.Box{y})
  ({x == y : H})

law spans_function_valid:
  for -U: Data
  for +source: Vertex.Code<U>
  for +target: Vertex.Code<U>
  for +action: Fn.Code<Vertex.Carrier(U,source),Vertex.Carrier(U,target)>
  for source_valid: Vertex.Valid(U,source)
  for target_valid: Vertex.Valid(U,target)
  for live: Fn.Realizes(Vertex.Carrier(U,source),Vertex.Carrier(U,target),action)
  (Arrow.Valid(U,Spans.function(U,source,target,action)))

law actions_class_identity:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: Vertex.Box<V>
  (Vertex.Equal(Tags.Object<V,E,F,S>,Basic.classes(V,E,F,S),Basic.classifiers(V,E,F,S),x,Actions.class_in(V,E,x)))

law actions_map_identity:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for +x: Vertex.Box<E>
  (Vertex.Equal(Tags.Object<V,E,F,S>,Basic.maps(V,E,F,S),Basic.classifiers(V,E,F,S),x,Actions.map_in(V,E,x)))

law actions_subset_identity:
  for -A: Data
  for -U: Data
  for +predicate: Fn.Code<A,Bool>
  for +embedding: Fn.Code<A,U>
  for +x: Vertex.Box<Subset.Carrier(A,predicate)>
  (Vertex.Equal(U,Basic.subset(A,U,predicate,embedding),Vertex.Code{A,embedding},x,Actions.subset_in(A,predicate,x)))

law actions_refine_value:
  for -V: Data
  for -Id: Data
  for -annotations: V -> Metadata.Annotation<Id>
  for -kinds: Id -> Metadata.PredefinedKind
  for -test: Metadata.PredefinedKind -> Bool
  for +x: Subset.Member<V,v => Classification.kind_at(Id,kinds,test,annotations(v))>
  ({Subset.value(V,v => Classification.annotated(Id,annotations(v)),Actions.refine_kind(V,Id,annotations,kinds,test,x)) == Subset.value(V,v => Classification.kind_at(Id,kinds,test,annotations(v)),x) : V})

law actions_refine_live:
  for -V: Data
  for -Id: Data
  for -annotations: V -> Metadata.Annotation<Id>
  for -kinds: Id -> Metadata.PredefinedKind
  for -test: Metadata.PredefinedKind -> Bool
  for live: Fn.Realizes(V,Metadata.Annotation<Id>,Fn.Code{annotations})
  for +x: Subset.Member<V,v => Classification.kind_at(Id,kinds,test,annotations(v))>
  (&y: Subset.Member<V,v => Classification.annotated(Id,annotations(v))> -> {y == Actions.refine_kind(V,Id,annotations,kinds,test,x) : Subset.Member<V,v => Classification.annotated(Id,annotations(v))>})

law functions_boxed_live:
  for -A: Data
  for -B: Data
  for +code: Fn.Code<A,B>
  for live: Fn.Realizes(A,B,code)
  (Fn.Realizes(Vertex.Box<A>,Vertex.Box<B>,Functions.boxed(A,B,code)))

law functions_names_live:
  for -V: Data
  for -E: Data
  for -Id: Data
  for +metadata: Metadata.Code<V,E,Id>
  for live: Metadata.Live(V,E,Id,metadata)
  (Fn.Realizes(Basic.Classifier<V,E>,Name.Name,Functions.names(V,E,Id,metadata)))

law functions_predicate_live:
  for -F: Data
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for live: @+f: F -> (&c: Formula.Code<S,A,R,V,E> -> {c == decode(f) : Formula.Code<S,A,R,V,E>})
  (Fn.Realizes(F,S,Functions.predicate(F,S,A,R,V,E,decode)))

law predefined_names_live:
  for -V: Data
  for -Id: Data
  for -H: Data
  for -p: V -> Metadata.Annotation<Id>
  for -label: Id -> H
  for annotations: Fn.Realizes(V,Metadata.Annotation<Id>,Fn.Code{p})
  for labels: Fn.Realizes(Id,H,Fn.Code{label})
  for +x: Subset.Member<V,v => Classification.annotated(Id,p(v))>
  (&h: H -> {h == Predefined.name(V,Id,H,p,label,x) : H})

law predefined_canonical_at:
  for -V: Data
  for -E: Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for naming: Metadata.Naming<V,E,Id,registry,metadata>
  for +v: V
  for +i: Id
  for +annotation: Metadata.PredefinedAt(V,E,Id,metadata,v,i)
  for pair: Image.Factors<Id,Name.Name,H,Reserved.names(Id,registry),image,i,i>
  for admitted: Fn.At(V,Bool,Classification.predefined(V,E,Id,metadata),v,True{})
  (Predefined.Canonical(V,E,Id,H,metadata,image,v,admitted))

law arguments_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -I: @f: F -> Data
  for -eval: @f: F -> I(f) -> E
  for live: Dependent.Realizes(F,E,I,Dependent.Code{eval})
  (Arrow.Valid(Tags.Object<V,E,F,S>,Arguments.arrow(V,E,F,S,I,eval)))

law arguments_exact_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for exact: Original.Exact<F,S,A,R,V,E,decode,evaluate>
  (Arrow.Valid(Tags.Object<V,E,F,S>,Arguments.arrow(V,E,F,S,f => R(Formula.symbol(S,A,R,V,E,decode(f))),evaluate)))

law arguments_binding_target:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for exact: Original.Exact<F,S,A,R,V,E,decode,evaluate>
  for +f: F
  for +i: R(Formula.symbol(S,A,R,V,E,decode(f)))
  (Fn.At(R(Formula.symbol(S,A,R,V,E,decode(f))),E, Graph.edge_code(A(Formula.symbol(S,A,R,V,E,decode(f))),R(Formula.symbol(S,A,R,V,E,decode(f))),V,E,Formula.binding(S,A,R,V,E,decode(f))), i,Vertex.unbox(E,Arguments.target(F,E,x => R(Formula.symbol(S,A,R,V,E,decode(x))),evaluate,Dependent.Head{f,i}))))

law construct_source_exact:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +edge: Shape.Edge
  ({Arrow.source(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.source(edge)) : Vertex.Code<Tags.Object<V,E,F,S>>})

law construct_target_exact:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +edge: Shape.Edge
  ({Arrow.target(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)) == Extents.vertex(V,E,F,S,Id,H,registry,metadata,image,Shape.target(edge)) : Vertex.Code<Tags.Object<V,E,F,S>>})

law construct_incidence:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  (Graph.Valid(Shape.Node,Shape.Edge,Vertex.Code<Tags.Object<V,E,F,S>>,Arrow.Code<Tags.Object<V,E,F,S>>,Shape.shape(),Binding.shape(Tags.Object<V,E,F,S>),Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)))

law admission_arrow_valid:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for inputs: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  for +edge: Shape.Edge
  (Arrow.Valid(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,edge)))

law admission_admission:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for vertex_image: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>
  for inputs: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  (Binding.Admission(Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Construct.code(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate)))

law admission_binding:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for vertex_image: Image.Valid<Id,Name.Name,H,Reserved.names(Id,registry),image>
  for inputs: Admission.Inputs<V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate>
  (Binding.Binding<Tags.Object<V,E,F,S>,Shape.Node,Shape.Edge,Shape.shape()>)

law inclusions_class_identity:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.ClassIn{}))
  (Inclusions.Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.ClassIn{}),h))

law inclusions_map_identity:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.MapIn{}))
  (Inclusions.Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.MapIn{}),h))

law inclusions_inclusion_identity:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.InclIn{}))
  (Inclusions.Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.InclIn{}),h))

law inclusions_predefined_identity:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.PredefIn{}))
  (Inclusions.Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.PredefIn{}),h))

law inclusions_singleton_identity:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.SingIn{}))
  (Inclusions.Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.SingIn{}),h))

law inclusions_domain_identity:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.DomIn{}))
  (Inclusions.Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.DomIn{}),h))

law inclusions_reserved_identity:
  for -V: Data
  for -E: Data
  for -F: Data
  for -S: Data
  for -A: @s: S -> Data
  for -R: @s: S -> Data
  for -Id: Data
  for -H: Data
  for +registry: Metadata.Registry<Id>
  for +metadata: Metadata.Code<V,E,Id>
  for +image: Image.Code<Id,Name.Name,H>
  for +shape: Graph.Shape<V,E>
  for -decode: F -> Formula.Code<S,A,R,V,E>
  for -evaluate: @f: F -> R(Formula.symbol(S,A,R,V,E,decode(f))) -> E
  for +h: Arrow.Head(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.PredefStrIn{}))
  (Inclusions.Literal(Tags.Object<V,E,F,S>,Construct.arrow(V,E,F,S,A,R,Id,H,registry,metadata,image,shape,decode,evaluate,Shape.PredefStrIn{}),h))

law fixture_argument_target:
  for +f: Unit
  for +i: Bool
  (Fn.At(Bool,Bool,Graph.edge_code(Arity.Opposite,Bool,Unit,Bool, Formula.binding(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Bool,Candidate.decode(f))),i,Candidate.evaluate(f,i)))

law fixture_arguments:
  (Original.Exact<Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Bool,Candidate.decode,Candidate.evaluate>)

law fixture_canonical_binding:
  (Binding.Binding<Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Shape.Node,Shape.Edge,Shape.shape()>)

law fixture_formula_valid:
  for +f: Unit
  (Formula.Valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Bool,Candidate.shape(),Candidate.decode(f)))

law fixture_bank:
  (Bank.Exact<Unit,Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Bool,Candidate.shape(),Candidate.decode,Fixture.member>)

law fixture_repeated_distinct:
  for same: Key.Same(
    Arrow.Head(Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Candidate.arrow(Shape.Args{})),
    Arrow.Identity(Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Candidate.arrow(Shape.Args{})),
    Arrow.key(Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Candidate.arrow(Shape.Args{})),Observation.arg(False{}),Observation.arg(True{}))
  (Empty)

law fixture_repeated_targets:
  ({Observation.endpoint(Shape.Args{},Observation.arg(False{})) == Observation.endpoint(Shape.Args{},Observation.arg(True{})) : Tags.Object<Unit,Bool,Unit,Symbol.Symbol>})

law fixture_name_arrows_distinct:
  for same: {Shape.Name{} == Shape.PredefName{} : Shape.Edge}
  (Empty)

law isolated_naming:
  (Metadata.Naming<Unit,Empty,Bool,Registry.registry(),Isolated.metadata()>)

law isolated_bank:
  (Bank.Exact<Empty,Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Unit,Empty,Isolated.shape(),Isolated.decode,EmptyBank.member(Symbol.Symbol,Arity.vertices,Arity.edges,Unit,Empty)>)

law isolated_binding:
  (Binding.Binding<Tags.Object<Unit,Empty,Empty,Symbol.Symbol>,Shape.Node,Shape.Edge,Shape.shape()>)

law isolated_canonical_name:
  (Predefined.Canonical(Unit,Empty,Bool,Unit,Isolated.metadata(),Registry.image(),Unit{},{==}))

law isolated_name_target:
  ({Isolated.endpoint(Shape.PredefName{},Vertex.Box{Vertex.Box{Subset.Member{Unit{},{==}}}}) == Tags.TextValue{Name.Name{"Reserved",{==}}} : Tags.Object<Unit,Empty,Empty,Symbol.Symbol>})

law isolated_singleton_target:
  ({Isolated.endpoint(Shape.SingIn{},Vertex.Box{Vertex.Box{Subset.Member{Unit{},{==}}}}) == Tags.Vertex{Unit{}} : Tags.Object<Unit,Empty,Empty,Symbol.Symbol>})

law isolated_empty_arguments:
  for h: Arrow.Head(Tags.Object<Unit,Empty,Empty,Symbol.Symbol>,Isolated.arrow(Shape.Args{}))
  (Empty)

law candidate_binding:
  (Binding.Binding<Tags.Object<Unit,Bool,Unit,Symbol.Symbol>,Shape.Node,Shape.Edge,Shape.shape()>)

law observations:
  ({Comparison.main() == [0n,1n,0n,0n,1n,1n,1n,1n,1n,1n] : List<&2,Nat>})
