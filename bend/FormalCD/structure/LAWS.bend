import Base
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../vocabulary/Builtins.bend as Builtins
import ../vocabulary/Code.bend as Vocabulary
import ../vocabulary/Embed.bend as Embed
import ./Arrow.bend as Arrow
import ./Fixture.bend as Fixture
import ./Metadata.bend as Metadata
import ./Name.bend as Name
import ./Raw.bend as Raw
import ./Supported.bend as Supported

law candidate_binding:
  for +e: Fixture.Edge
  (Graph.Same(Arity.Unary,Unit,Nat,Fixture.Edge,Fixture.candidate(e),Arrow.binding(Nat,Fixture.Edge,Fixture.shape(),e)))

law name_refl:
  for +name: Name.Name
  (Name.Same(name,name))

law name_sym:
  for +a: Name.Name
  for +b: Name.Name
  for h: Name.Same(a,b)
  (Name.Same(b,a))

law name_trans:
  for +a: Name.Name
  for +b: Name.Name
  for +c: Name.Name
  for h: Name.Same(a,b)
  for k: Name.Same(b,c)
  (Name.Same(a,c))

law metadata_canonical:
  for -V: Data
  for -E: Data
  for -Id: Data
  for -registry: Metadata.Registry<Id>
  for -code: Metadata.Code<V,E,Id>
  for naming: Metadata.Naming<V,E,Id,registry,code>
  for +v: V
  for +i: Id
  for h: Metadata.PredefinedAt(V,E,Id,code,v,i)
  (Metadata.CanonicalAt(V,E,Id,registry,code,v,i))

law metadata_unreserved:
  for -V: Data
  for -E: Data
  for -Id: Data
  for -registry: Metadata.Registry<Id>
  for -code: Metadata.Code<V,E,Id>
  for naming: Metadata.Naming<V,E,Id,registry,code>
  for +v: V
  for h: Metadata.UserAt(V,E,Id,code,v)
  for +i: Id
  for eq: Metadata.UnreservedAt(V,E,Id,registry,code,v,i)
  (Empty)

law metadata_unique:
  for -V: Data
  for -E: Data
  for -Id: Data
  for -registry: Metadata.Registry<Id>
  for -code: Metadata.Code<V,E,Id>
  for naming: Metadata.Naming<V,E,Id,registry,code>
  for +v: V
  for +w: V
  for +i: Id
  for hv: Metadata.PredefinedAt(V,E,Id,code,v,i)
  for hw: Metadata.PredefinedAt(V,E,Id,code,w,i)
  ({v == w : V})

law metadata_inclusion_named:
  for -V: Data
  for -E: Data
  for -Id: Data
  for -registry: Metadata.Registry<Id>
  for -code: Metadata.Code<V,E,Id>
  for naming: Metadata.Naming<V,E,Id,registry,code>
  for +e: E
  for h: Metadata.ModeAt(V,E,Id,code,e,Metadata.Inclusion{})
  (Metadata.InclusionNameAt(V,E,Id,code,e))

law arrow_valid:
  for -V: Data
  for -E: Data
  for +shape: Graph.Shape<V,E>
  for +edge: E
  for live: Graph.ShapeValid(V,E,shape)
  (Graph.Valid(Arity.Unary,Unit,V,E,Arity.unary(),shape,Arrow.binding(V,E,shape,edge)))

law arrow_translated:
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +source: Graph.Shape<V,E>
  for +target: Graph.Shape<W,F>
  for +map: Graph.Code<V,E,W,F>
  for +edge: E
  for live: Graph.Valid(V,E,W,F,source,target,map)
  (&mapped: F -> (Fn.At(E,F,Graph.edge_code(V,E,W,F,map),edge,mapped) & Graph.Same(Arity.Unary,Unit,W,F,Graph.compose(Arity.Unary,Unit,V,E,W,F,Arrow.binding(V,E,source,edge),map),Arrow.binding(W,F,target,mapped))))

law arrow_inclusion_valid:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for +code: Vocabulary.Code<S,A,R,include>
  for +shape: Graph.Shape<V,E>
  for +edge: E
  for at: Vocabulary.At<S,A,R,arity,include,code,Builtin.Inclusion{}>
  for live: Graph.ShapeValid(V,E,shape)
  (Graph.Valid(A(include(Builtin.Inclusion{})),R(include(Builtin.Inclusion{})),V,E,arity(include(Builtin.Inclusion{})),shape,Arrow.inclusion(S,A,R,include,V,E,code,shape,edge)))

law arrow_set_valued_valid:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for +code: Vocabulary.Code<S,A,R,include>
  for +shape: Graph.Shape<V,E>
  for +edge: E
  for at: Vocabulary.At<S,A,R,arity,include,code,Builtin.SetValued{}>
  for live: Graph.ShapeValid(V,E,shape)
  (Graph.Valid(A(include(Builtin.SetValued{})),R(include(Builtin.SetValued{})),V,E,arity(include(Builtin.SetValued{})),shape,Arrow.set_valued(S,A,R,include,V,E,code,shape,edge)))

law arrow_embedded_translated:
  for -X: Data
  for -Y: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +project: Graph.Code<X,Y,Arity.Unary,Unit>
  for +source: Graph.Shape<V,E>
  for +target: Graph.Shape<W,F>
  for +map: Graph.Code<V,E,W,F>
  for +edge: E
  for project_live: Graph.Realizes(X,Y,Arity.Unary,Unit,project)
  for map_live: Graph.Valid(V,E,W,F,source,target,map)
  (&mapped: F -> (Fn.At(E,F,Graph.edge_code(V,E,W,F,map),edge,mapped) & Graph.Same(X,Y,W,F,Graph.compose(X,Y,V,E,W,F,Graph.compose(X,Y,Arity.Unary,Unit,V,E,project,Arrow.binding(V,E,source,edge)),map), Graph.compose(X,Y,Arity.Unary,Unit,W,F,project,Arrow.binding(W,F,target,mapped)))))

law raw_forget:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for -Id: Data
  for -registry: Metadata.Registry<Id>
  for -vocabulary: Vocabulary.Code<S,A,R,include>
  for cd: Raw.CD<S,A,R,arity,include,V,E,Id,registry,vocabulary>
  (Raw.Raw<S,A,R,V,E,Id>)

law fixture_naming:
  (Metadata.Naming<Nat,Fixture.Edge,Unit,Fixture.registry(),Fixture.metadata()>)

law fixture_defaults:
  (Raw.Defaults<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Fixture.Edge,Unit,Builtins.code(),Fixture.shape(),Fixture.declarations,Fixture.metadata()>)

law fixture_well_formed:
  (Raw.WellFormed(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Fixture.Edge,Unit,Fixture.registry(),Builtins.code(),Fixture.raw()))

law fixture_diagram:
  (Raw.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Fixture.Edge,Unit,Fixture.registry(),Builtins.code()>)

law fixture_bag_no_default:
  for member: Fixture.declarations(Builtin.SetValued{},Arrow.binding(Nat,Fixture.Edge,Fixture.shape(),Fixture.BagArrow{}))
  (Empty)

law fixture_authored_bag:
  (Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Fixture.Edge,Fixture.shape(),Fixture.declarations, Builtin.SetValued{},Arrow.binding(Nat,Fixture.Edge,Fixture.shape(),Fixture.AuthoredBag{})))

law fixture_authored_total:
  (Diagram.Declared(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Fixture.Edge,Fixture.shape(),Fixture.declarations, Builtin.Total{},Arrow.binding(Nat,Fixture.Edge,Fixture.shape(),Fixture.OrdinaryArrow{})))

law fixture_candidate_valid:
  for +e: Fixture.Edge
  (Graph.Valid(Arity.Unary,Unit,Nat,Fixture.Edge,Arity.unary(),Fixture.shape(),Fixture.candidate(e)))

law fixture_wrong_predefined_rejected:
  for h: Metadata.Naming<Nat,Fixture.Edge,Unit,Fixture.registry(),Fixture.wrong_predefined_metadata()>
  (Empty)

law fixture_reserved_user_rejected:
  for h: Metadata.Naming<Nat,Fixture.Edge,Unit,Fixture.registry(),Fixture.reserved_user_metadata()>
  (Empty)

law fixture_duplicate_rejected:
  for h: Metadata.Naming<Nat,Fixture.Edge,Unit,Fixture.registry(),Fixture.duplicate_metadata()>
  (Empty)

law fixture_wrong_inclusion_rejected:
  for h: Metadata.Naming<Nat,Fixture.Edge,Unit,Fixture.registry(),Fixture.wrong_inclusion_metadata()>
  (Empty)

law fixture_missing_inclusion:
  for h: Raw.WellFormed(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Fixture.Edge,Unit,Fixture.registry(),Builtins.code(),Fixture.missing_raw())
  (Empty)

law fixture_missing_ordinary:
  for h: Raw.WellFormed(Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Fixture.Edge,Unit,Fixture.registry(),Builtins.code(),Fixture.missing_raw())
  (Empty)

law fixture_no_model:
  for -U: Data
  for -G: Data
  for +omega: Graph.Shape<U,G>
  for model: Model.Model<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Nat,Fixture.Edge,U,G,Fixture.shape(),omega,Fixture.declarations,Fixture.no_meaning(U,G)>
  (Empty)

law fixture_repeated_names:
  (Name.Same(Fixture.class_name(1n),Fixture.class_name(2n)))

law fixture_inclusion_names:
  ((Name.Same(Fixture.map_name(Fixture.FirstInclusion{}),Name.inclusion()) & Name.Same(Fixture.map_name(Fixture.SecondInclusion{}),Name.inclusion())))

law fixture_infinite_names:
  for +n: Nat
  (Name.Same(Fixture.class_name(1n+n),Fixture.node_name()))

law fixture_translated:
  for +e: Fixture.Edge
  (&mapped: Fixture.Edge -> (Fn.At(Fixture.Edge,Fixture.Edge,Fn.identity(Fixture.Edge),e,mapped) & Graph.Same(Arity.Unary,Unit,Nat,Fixture.Edge, Graph.compose(Arity.Unary,Unit,Nat,Fixture.Edge,Nat,Fixture.Edge,Arrow.binding(Nat,Fixture.Edge,Fixture.shape(),e),Fixture.renamed()),Arrow.binding(Nat,Fixture.Edge,Fixture.renamed_shape(),mapped))))

law scalar_zero:
  ({Name.scalar(0) == True{} : Bool})

law scalar_before_surrogate:
  ({Name.scalar(55295) == True{} : Bool})

law scalar_surrogate_start:
  ({Name.scalar(55296) == False{} : Bool})

law scalar_surrogate_end:
  ({Name.scalar(57343) == False{} : Bool})

law scalar_after_surrogate:
  ({Name.scalar(57344) == True{} : Bool})

law scalar_last:
  ({Name.scalar(1114111) == True{} : Bool})

law scalar_too_large:
  ({Name.scalar(1114112) == False{} : Bool})

law observations:
  ({Fixture.main() == [2n,4n,3n,0n,3n,4n] : List<&2,Nat>})

law supported_build:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for -Id: Data
  for -registry: Metadata.Registry<Id>
  for -code: Vocabulary.Code<S,A,R,include>
  for vocabulary: Vocabulary.Valid<S,A,R,arity,include,code>
  for diagram: Raw.CD<S,A,R,arity,include,V,E,Id,registry,code>
  (Supported.CD<S,A,R,arity,include,V,E,Id,registry,code>)

law supported_split:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for -Id: Data
  for -registry: Metadata.Registry<Id>
  for -code: Vocabulary.Code<S,A,R,include>
  for supported: Supported.CD<S,A,R,arity,include,V,E,Id,registry,code>
  (Vocabulary.Valid<S,A,R,arity,include,code> & Raw.CD<S,A,R,arity,include,V,E,Id,registry,code>)

law supported_forget:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -include: Builtin.Symbol -> S
  for -V: Data
  for -E: Data
  for -Id: Data
  for -registry: Metadata.Registry<Id>
  for -code: Vocabulary.Code<S,A,R,include>
  for supported: Supported.CD<S,A,R,arity,include,V,E,Id,registry,code>
  (Raw.Raw<S,A,R,V,E,Id>)

law supported_fixture:
  (Supported.CD<Builtin.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,Nat,Fixture.Edge,Unit,Fixture.registry(),Builtins.code()>)
