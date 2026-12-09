import Base
import ../../DPGraph/pushout/Bank.bend as Bank
import ../../DPGraph/referent/Endpoint.bend as Endpoint
import ../../DPGraph/referent/Graph.bend as Referent
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../structure/Arrow.bend as Arrow
import ../structure/Fixture.bend as Old
import ../structure/Metadata.bend as StructureMetadata
import ../structure/Name.bend as Name
import ../structure/Raw.bend as FormalRaw
import ../structure/Supported.bend as Supported
import ../vocabulary/Builtins.bend as Builtins
import ../vocabulary/Code.bend as Vocabulary
import ./Candidate.bend as Candidate
import ./Defaults.bend as Defaults
import ./Fixture.bend as Fixture
import ./Metadata.bend as Metadata
import ./Naming.bend as Naming
import ./Raw.bend as Raw
import ./Representative.bend as Representative
import ./Value.bend as Value

law candidate_class_labels:
  (Value.Preserved(Fixture.Vertex,Nat,Name.Name,String,Image.label(Fixture.Vertex,Nat,Nat,Fixture.vertices()), StructureMetadata.class_names(Fixture.Vertex,Fixture.Edge,Unit,Fixture.metadata(False{})), StructureMetadata.class_names(Nat,Old.Edge,Unit,Candidate.metadata()),Metadata.text()))

law value_realizes:
  for -A: Data
  for -B: Data
  for -H: Data
  for -M: Data
  for +image: Image.Code<A,B,H>
  for +values: Fn.Code<A,M>
  for representatives: Fn.Realizes(H,A,Image.representative(A,B,H,image))
  for live: Fn.Realizes(A,M,values)
  (Fn.Realizes(H,M,Value.descend(A,B,H,M,image,values)))

law value_labeling:
  for -A: Data
  for -B: Data
  for -H: Data
  for -M: Data
  for -O: Data
  for +referents: Fn.Code<A,B>
  for +image: Image.Code<A,B,H>
  for +values: Fn.Code<A,M>
  for +observation: Fn.Code<M,O>
  for valid: Image.Valid<A,B,H,referents,image>
  for compatible: Value.Compatible(A,B,M,O,referents,values,observation)
  ((@+a: A -> Value.LabelAt(A,B,H,M,O,image,values,observation,a)))

law value_labeling_same:
  for -A: Data
  for -B: Data
  for -H: Data
  for -M: Data
  for -O: Data
  for +referents: Fn.Code<A,B>
  for +image: Image.Code<A,B,H>
  for +values: Fn.Code<A,M>
  for +observation: Fn.Code<M,O>
  for valid: Image.Valid<A,B,H,referents,image>
  for compatible: Value.Compatible(A,B,M,O,referents,values,observation)
  (Fn.Same(A,O,Fn.compose(A,H,O,Image.label(A,B,H,image),Value.Observe(H,M,O,Value.descend(A,B,H,M,image,values),observation)),Value.Observe(A,M,O,values,observation)))

law value_representative_independent:
  for -A: Data
  for -B: Data
  for -H: Data
  for -M: Data
  for -O: Data
  for +referents: Fn.Code<A,B>
  for +image: Image.Code<A,B,H>
  for +values: Fn.Code<A,M>
  for +observation: Fn.Code<M,O>
  for factor: Image.FactorPair(A,B,H,referents,image)
  for compatible: Value.Compatible(A,B,M,O,referents,values,observation)
  for +x: A
  for +y: A
  for same: Image.Same(A,H,Image.label(A,B,H,image),x,y)
  (Image.Same(A,O,Value.Observe(A,M,O,values,observation),x,y))

law metadata_labeling:
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -UV: Data
  for -UE: Data
  for -Id: Data
  for +fv: Fn.Code<V,CV>
  for +fe: Fn.Code<E,CE>
  for +vertices: Image.Code<V,CV,UV>
  for +edges: Image.Code<E,CE,UE>
  for +metadata: StructureMetadata.Code<V,E,Id>
  for inputs: Metadata.Inputs<V,E,CV,CE,UV,UE,fv,fe,vertices,edges>
  for compatible: Metadata.Compatible<V,E,CV,CE,Id,fv,fe,metadata>
  (Metadata.Labels<V,E,CV,CE,UV,UE,Id,vertices,edges,metadata>)

law metadata_annotation_observation:
  for -V: Data
  for -E: Data
  for -CV: Data
  for -UV: Data
  for -Id: Data
  for -O: Data
  for +vertices: Image.Code<V,CV,UV>
  for +metadata: StructureMetadata.Code<V,E,Id>
  for +observe: Fn.Code<StructureMetadata.Annotation<Id>,O>
  for -v: V
  for same: Value.LabelAt(V,CV,UV,StructureMetadata.Annotation<Id>,StructureMetadata.Annotation<Id>,vertices,StructureMetadata.annotations(V,E,Id,metadata),Fn.identity(StructureMetadata.Annotation<Id>),v)
  (Value.LabelAt(V,CV,UV,StructureMetadata.Annotation<Id>,O,vertices,StructureMetadata.annotations(V,E,Id,metadata),observe,v))

law naming_canonical:
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -UV: Data
  for -UE: Data
  for -Id: Data
  for +vertices: Image.Code<V,CV,UV>
  for +edges: Image.Code<E,CE,UE>
  for +registry: StructureMetadata.Registry<Id>
  for +metadata: StructureMetadata.Code<V,E,Id>
  for rule: @+v: V -> @+i: Id -> StructureMetadata.PredefinedAt(V,E,Id,metadata,v,i) -> StructureMetadata.CanonicalAt(V,E,Id,registry,metadata,v,i)
  for live: Fn.Realizes(UV,V,Image.representative(V,CV,UV,vertices))
  for +u: UV
  for +i: Id
  for given: StructureMetadata.PredefinedAt(UV,UE,Id,Metadata.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),u,i)
  (StructureMetadata.CanonicalAt(UV,UE,Id,registry,Metadata.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),u,i))

law naming_user:
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -UV: Data
  for -UE: Data
  for -Id: Data
  for +vertices: Image.Code<V,CV,UV>
  for +edges: Image.Code<E,CE,UE>
  for +registry: StructureMetadata.Registry<Id>
  for +metadata: StructureMetadata.Code<V,E,Id>
  for rule: @+v: V -> StructureMetadata.UserAt(V,E,Id,metadata,v) -> @+i: Id -> StructureMetadata.UnreservedAt(V,E,Id,registry,metadata,v,i) -> Empty
  for live: Fn.Realizes(UV,V,Image.representative(V,CV,UV,vertices))
  for +u: UV
  for given: StructureMetadata.UserAt(UV,UE,Id,Metadata.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),u)
  ((@+i: Id -> StructureMetadata.UnreservedAt(UV,UE,Id,registry,Metadata.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),u,i) -> Empty))

law naming_inclusion:
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -UV: Data
  for -UE: Data
  for -Id: Data
  for +vertices: Image.Code<V,CV,UV>
  for +edges: Image.Code<E,CE,UE>
  for +metadata: StructureMetadata.Code<V,E,Id>
  for rule: @+e: E -> StructureMetadata.ModeAt(V,E,Id,metadata,e,StructureMetadata.Inclusion{}) -> StructureMetadata.InclusionNameAt(V,E,Id,metadata,e)
  for live: Fn.Realizes(UE,E,Image.representative(E,CE,UE,edges))
  for +e: UE
  for given: StructureMetadata.ModeAt(UV,UE,Id,Metadata.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),e,StructureMetadata.Inclusion{})
  (StructureMetadata.InclusionNameAt(UV,UE,Id,Metadata.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),e))

law naming_unique:
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -UV: Data
  for -UE: Data
  for -Id: Data
  for +fv: Fn.Code<V,CV>
  for +vertices: Image.Code<V,CV,UV>
  for +edges: Image.Code<E,CE,UE>
  for +metadata: StructureMetadata.Code<V,E,Id>
  for rule: @+v: V -> @+w: V -> @+i: Id -> StructureMetadata.PredefinedAt(V,E,Id,metadata,v,i) -> StructureMetadata.PredefinedAt(V,E,Id,metadata,w,i) -> Image.Same(V,CV,fv,v,w)
  for first: Image.Valid<V,CV,UV,fv,vertices>
  for second: Image.Valid<V,CV,UV,fv,vertices>
  for labels: Image.Valid<V,CV,UV,fv,vertices>
  for +u: UV
  for +w: UV
  for +i: Id
  for hu: StructureMetadata.PredefinedAt(UV,UE,Id,Metadata.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),u,i)
  for hw: StructureMetadata.PredefinedAt(UV,UE,Id,Metadata.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata),w,i)
  ({u == w : UV})

law naming_descend:
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -UV: Data
  for -UE: Data
  for -Id: Data
  for +fv: Fn.Code<V,CV>
  for +fe: Fn.Code<E,CE>
  for +vertices: Image.Code<V,CV,UV>
  for +edges: Image.Code<E,CE,UE>
  for +registry: StructureMetadata.Registry<Id>
  for +metadata: StructureMetadata.Code<V,E,Id>
  for inputs: Naming.Inputs<V,E,CV,CE,UV,UE,fv,fe,vertices,edges>
  for source: Naming.SourceNaming<V,E,CV,Id,fv,registry,metadata>
  (StructureMetadata.Naming<UV,UE,Id,registry,Metadata.descend(V,E,CV,CE,UV,UE,Id,vertices,edges,metadata)>)

law defaults_transfer:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -J: @p: S -> Data
  for +bank: Bank.Code<S,A,R,V,E,J>
  for -p: S
  for +project: Graph.Code<A(p),R(p),Arity.Unary,Unit>
  for +source: Graph.Shape<V,E>
  for +target: Graph.Shape<W,F>
  for +map: Graph.Code<V,E,W,F>
  for +edge: E
  for -h: F
  for image_eq: Fn.At(E,F,Graph.edge_code(V,E,W,F,map),edge,h)
  for member: Bank.Member(S,A,R,V,E,J,bank,p,Graph.compose(A(p),R(p),Arity.Unary,Unit,V,E,project,Arrow.binding(V,E,source,edge)))
  for project_live: Graph.Realizes(A(p),R(p),Arity.Unary,Unit,project)
  for map_live: Graph.Valid(V,E,W,F,source,target,map)
  (Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map),p, Graph.compose(A(p),R(p),Arity.Unary,Unit,W,F,project,Arrow.binding(W,F,target,h))))

law defaults_descend:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -W: Data
  for -F: Data
  for -J: @p: S -> Data
  for -Id: Data
  for +vocabulary: Vocabulary.Code<S,A,R,include>
  for +source: Graph.Shape<V,E>
  for +metadata: StructureMetadata.Code<V,E,Id>
  for +fe: Fn.Code<E,CE>
  for +vertices: Image.Code<V,CV,W>
  for +edges: Image.Code<E,CE,F>
  for +bank: Bank.Code<S,A,R,V,E,J>
  for inputs: Defaults.Inputs<S,A,R,arity,include,V,E,CV,CE,W,F,vocabulary,source,fe,vertices,edges>
  for defaults: FormalRaw.Defaults<S,A,R,arity,include,V,E,Id,vocabulary,source,Bank.Member(S,A,R,V,E,J,bank),metadata>
  (FormalRaw.Defaults<S,A,R,arity,include,W,F,Id,vocabulary,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges), Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,Referent.label(V,E,CV,CE,W,F,vertices,edges))), Metadata.descend(V,E,CV,CE,W,F,Id,vertices,edges,metadata)>)

law raw_raw:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -W: Data
  for -F: Data
  for -J: @p: S -> Data
  for -Id: Data
  for +source: Graph.Shape<V,E>
  for +metadata: StructureMetadata.Code<V,E,Id>
  for +vertices: Image.Code<V,CV,W>
  for +edges: Image.Code<E,CE,F>
  for +bank: Bank.Code<S,A,R,V,E,J>
  for target_live: Graph.ShapeValid(W,F,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges))
  for translated_valid: Bank.Valid(S,A,R,arity,W,F,J,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges),
          Bank.translate(S,A,R,V,E,W,F,J,bank,Referent.label(V,E,CV,CE,W,F,vertices,edges)))
  (FormalRaw.Raw<S,A,R,W,F,Id>)

law raw_build:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -W: Data
  for -F: Data
  for -J: @p: S -> Data
  for -Id: Data
  for +vocabulary: Vocabulary.Code<S,A,R,include>
  for +registry: StructureMetadata.Registry<Id>
  for +source: Graph.Shape<V,E>
  for +metadata: StructureMetadata.Code<V,E,Id>
  for +fv: Fn.Code<V,CV>
  for +fe: Fn.Code<E,CE>
  for +vertices: Image.Code<V,CV,W>
  for +edges: Image.Code<E,CE,F>
  for +bank: Bank.Code<S,A,R,V,E,J>
  for supported: Vocabulary.Valid<S,A,R,arity,include,vocabulary>
  for signature: Diagram.Signature<S,A,R,arity>
  for original_valid: Bank.Valid(S,A,R,arity,V,E,J,source,bank)
  for graph_inputs: Referent.Inputs<V,E,CV,CE,W,F,source,fv,fe,vertices,edges>
  for target_live: Graph.ShapeValid(W,F,Referent.shape(V,E,CV,CE,W,F,source,vertices,edges))
  for compatible: Metadata.Compatible<V,E,CV,CE,Id,fv,fe,metadata>
  for naming_inputs: Naming.Inputs<V,E,CV,CE,W,F,fv,fe,vertices,edges>
  for source_naming: Naming.SourceNaming<V,E,CV,Id,fv,registry,metadata>
  for default_inputs: Defaults.Inputs<S,A,R,arity,include,V,E,CV,CE,W,F,vocabulary,source,fe,vertices,edges>
  for source_defaults: FormalRaw.Defaults<S,A,R,arity,include,V,E,Id,vocabulary,source,Bank.Member(S,A,R,V,E,J,bank),metadata>
  (Supported.CD<S,A,R,arity,include,W,F,Id,registry,vocabulary>)

law fixture_vertices_valid:
  (Image.Valid<Fixture.Vertex,Nat,Nat,Fn.Code{Fixture.vertex_ref},Fixture.vertices()>)

law fixture_edges_valid:
  (Image.Valid<Fixture.Edge,Old.Edge,Old.Edge,Fn.Code{Fixture.edge_ref},Fixture.edges()>)

law fixture_label_valid:
  (Graph.Valid(Fixture.Vertex,Fixture.Edge,Nat,Old.Edge,Fixture.original(),Fixture.used(),Fixture.label()))

law fixture_used_valid:
  (Graph.ShapeValid(Nat,Old.Edge,Fixture.used()))

law fixture_compatible:
  for +flavor: Bool
  (Metadata.Compatible<Fixture.Vertex,Fixture.Edge,Nat,Old.Edge,Unit,Fn.Code{Fixture.vertex_ref},Fn.Code{Fixture.edge_ref},Fixture.metadata(flavor)>)

law fixture_labels:
  for +flavor: Bool
  (Metadata.Labels<Fixture.Vertex,Fixture.Edge,Nat,Old.Edge,Nat,Old.Edge,Unit,Fixture.vertices(),Fixture.edges(),Fixture.metadata(flavor)>)

law fixture_source_naming:
  for +flavor: Bool
  (Naming.SourceNaming<Fixture.Vertex,Fixture.Edge,Nat,Unit,Fn.Code{Fixture.vertex_ref},Old.registry(),Fixture.metadata(flavor)>)

law fixture_target_naming:
  for +flavor: Bool
  (StructureMetadata.Naming<Nat,Old.Edge,Unit,Old.registry(),Fixture.descended(flavor)>)

law fixture_bank_valid:
  for +p: Builtin.Symbol
  for +i: Fixture.Indices(p)
  (Graph.Valid(Arity.vertices(p),Arity.edges(p),Fixture.Vertex,Fixture.Edge,Arity.shape(p),Fixture.original(),Bank.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Fixture.Vertex,Fixture.Edge,Fixture.Indices,Fixture.bank(),p,i)))

law fixture_source_defaults:
  for +flavor: Bool
  (FormalRaw.Defaults<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Fixture.Vertex,Fixture.Edge,Unit,Builtins.code(),Fixture.original(), Bank.Member(Builtin.Symbol,Arity.vertices,Arity.edges,Fixture.Vertex,Fixture.Edge,Fixture.Indices,Fixture.bank()),Fixture.metadata(flavor)>)

law fixture_target_defaults:
  for +flavor: Bool
  (FormalRaw.Defaults<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Old.Edge,Unit,Builtins.code(),Fixture.used(), Bank.Member(Builtin.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Fixture.Indices,Fixture.translated_bank()),Fixture.descended(flavor)>)

law fixture_target_diagram:
  for +flavor: Bool
  (Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Old.Edge,Unit,Old.registry(),Builtins.code()>)

law fixture_actual_labels:
  for +flavor: Bool
  (Value.Preserved(Fixture.Vertex,Nat,Name.Name,String,Image.label(Fixture.Vertex,Nat,Nat,Fixture.vertices()), StructureMetadata.class_names(Fixture.Vertex,Fixture.Edge,Unit,Fixture.metadata(flavor)),StructureMetadata.class_names(Nat,Old.Edge,Unit,Fixture.actual_metadata(flavor)),Metadata.text()))

law fixture_source_occurrence_unique_rejected:
  for naming: StructureMetadata.Naming<Fixture.Vertex,Fixture.Edge,Unit,Old.registry(),Fixture.metadata(False{})>
  (Empty)

law fixture_selected_copies:
  ((StructureMetadata.PredefinedAt(Fixture.Vertex,Fixture.Edge,Unit,Fixture.metadata(False{}),Fixture.Vertex{False{},0n},Unit{}) & StructureMetadata.PredefinedAt(Fixture.Vertex,Fixture.Edge,Unit,Fixture.metadata(False{}),Fixture.Vertex{True{},0n},Unit{})))

law fixture_merged_referents:
  (Image.Same(Fixture.Vertex,Nat,Fn.Code{Fixture.vertex_ref},Fixture.Vertex{False{},0n},Fixture.Vertex{True{},0n}))

law fixture_parallel_distinct:
  for h: {Old.OrdinaryArrow{} == Old.BagArrow{} : Old.Edge}
  (Empty)

law fixture_repeated_declarations:
  for +copy: Bool
  (Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Old.Edge,Fixture.used(), Bank.Member(Builtin.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Fixture.Indices,Fixture.translated_bank()),Builtin.Inclusion{}, Bank.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Fixture.Indices,Fixture.translated_bank(),Builtin.Inclusion{},Fixture.Chosen{copy,False{}})))

law fixture_repeated_binding:
  (Graph.Same(Arity.Unary,Unit,Nat,Old.Edge, Bank.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Fixture.Indices,Fixture.translated_bank(),Builtin.Inclusion{},Fixture.Chosen{False{},False{}}), Bank.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Fixture.Indices,Fixture.translated_bank(),Builtin.Inclusion{},Fixture.Chosen{True{},False{}})))

law fixture_authored_bag:
  (Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Old.Edge,Fixture.used(), Bank.Member(Builtin.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Fixture.Indices,Fixture.translated_bank()),Builtin.SetValued{}, Bank.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Fixture.Indices,Fixture.translated_bank(),Builtin.SetValued{},Fixture.Chosen{False{},True{}})))

law fixture_bag_no_default:
  for member: Bank.Member(Builtin.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Fixture.Indices,Fixture.translated_bank(),Builtin.SetValued{},Arrow.binding(Nat,Old.Edge,Fixture.used(),Old.BagArrow{}))
  (Empty)

law fixture_conflicting_names_rejected:
  for h: Metadata.Compatible<Fixture.Vertex,Fixture.Edge,Nat,Old.Edge,Unit,Fn.Code{Fixture.vertex_ref},Fn.Code{Fixture.edge_ref},Fixture.conflicting()>
  (Empty)

law fixture_conflicting_modes_rejected:
  for h: Metadata.Compatible<Fixture.Vertex,Fixture.Edge,Nat,Old.Edge,Unit,Fn.Code{Fixture.vertex_ref},Fn.Code{Fixture.edge_ref},Fixture.conflicting_modes()>
  (Empty)

law fixture_different_referents_rejected:
  for h: Naming.SourceNaming<Fixture.Vertex,Fixture.Edge,Nat,Unit,Fn.Code{Fixture.vertex_ref},Old.registry(),Fixture.duplicated_predefined()>
  (Empty)

law fixture_missing_ordinary:
  for h: FormalRaw.Defaults<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Fixture.Vertex,Fixture.Edge,Unit,Builtins.code(),Fixture.original(),
    Bank.Member(Builtin.Symbol,Arity.vertices,Arity.edges,Fixture.Vertex,Fixture.Edge,Fixture.Missing,Fixture.missing_bank()),Fixture.metadata(False{})>
  (Empty)

law fixture_missing_inclusion:
  for h: FormalRaw.Defaults<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Fixture.Vertex,Fixture.Edge,Unit,Builtins.code(),Fixture.original(),
    Bank.Member(Builtin.Symbol,Arity.vertices,Arity.edges,Fixture.Vertex,Fixture.Edge,Fixture.Missing,Fixture.missing_bank()),Fixture.metadata(False{})>
  (Empty)

law fixture_actual_authored_bag:
  for +flavor: Bool
  (Fixture.DeclaredAt(Fixture.target_diagram(flavor),Builtin.SetValued{}, Bank.binding(Builtin.Symbol,Arity.vertices,Arity.edges,Nat,Old.Edge,Fixture.Indices,Fixture.translated_bank(),Builtin.SetValued{},Fixture.Chosen{False{},True{}})))

law fixture_actual_no_bag_default:
  for +flavor: Bool
  for dec: Fixture.DeclaredAt(Fixture.target_diagram(flavor),Builtin.SetValued{},Arrow.binding(Nat,Old.Edge,Fixture.used(),Old.BagArrow{}))
  (Empty)

law fixture_incidence_conflict:
  for h: Referent.Incidence(Fixture.Vertex,Fixture.Edge,Nat,Old.Edge,Graph.Shape{Fn.Code{Fixture.bad_source},Fn.Code{Fixture.target}},Fn.Code{Fixture.vertex_ref},Fn.Code{Fixture.edge_ref})
  (Empty)

law fixture_unused_ambient_valid:
  (Image.Valid<Fixture.Vertex,Fixture.Ambient,Nat,Fn.Code{Fixture.ambient_ref},Fixture.ambient_vertices()>)

law fixture_unused_absent:
  for +v: Fixture.Vertex
  for h: {Fixture.ambient_ref(v) == Fixture.UnusedReferent{} : Fixture.Ambient}
  (Empty)

law fixture_infinite_identity:
  for +n: Nat
  ({Fixture.labeled_vertex(Fixture.Vertex{True{},n},Fixture.label_valid()) == n : Nat})

law observations:
  ({Candidate.main() == [4n,4n,0n,9n,2n] : List<&2,Nat>})
