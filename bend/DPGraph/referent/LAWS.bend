import Base
import ./Image.bend as Image
import ./Endpoint.bend as Endpoint
import ./Graph.bend as Used
import ./Declarations.bend as Declarations
import ./Fixture.bend as Fixture
import ./Models.bend as Models
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../restriction/Model.bend as Model
import ../pushout/Bank.bend as Bank

law image_eq_forward:
  for -A: Data
  for -B: Data
  for -H: Data
  for +f: Fn.Code<A,B>
  for +code: Image.Code<A,B,H>
  for -x: A
  for -y: A
  for pair: Image.Factors<A,B,H,f,code,x,y>
  for same: Image.Same(A,H,Image.label(A,B,H,code),x,y)
  Image.Same(A,B,f,x,y)

law image_eq_backward:
  for -A: Data
  for -B: Data
  for -H: Data
  for +f: Fn.Code<A,B>
  for +code: Image.Code<A,B,H>
  for labels: Image.PairRealizes(A,H,Image.label(A,B,H,code))
  for factor: Image.FactorPair(A,B,H,f,code)
  for injective: Image.Injective(H,B,Image.referent(A,B,H,code))
  for +x: A
  for +y: A
  for same: Image.Same(A,B,f,x,y)
  Image.Same(A,H,Image.label(A,B,H,code),x,y)

law image_surjective:
  for -A: Data
  for -B: Data
  for -H: Data
  for +code: Image.Code<A,B,H>
  for representatives: Fn.Realizes(H,A,Image.representative(A,B,H,code))
  for section: @+h: H -> Image.SectionAt(A,B,H,code,h)
  (@+h: H -> (&a: A -> Image.EqAt(A,H,Image.label(A,B,H,code),a,h)))

law representative_independence:
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -UV: Data
  for +end: Fn.Code<E,V>
  for +fv: Fn.Code<V,CV>
  for +fe: Fn.Code<E,CE>
  for +vertices: Image.Code<V,CV,UV>
  for live: Image.PairRealizes(E,V,end)
  for labels: Image.PairRealizes(V,UV,Image.label(V,CV,UV,vertices))
  for factor: Image.FactorPair(V,CV,UV,fv,vertices)
  for injective: Image.Injective(UV,CV,Image.referent(V,CV,UV,vertices))
  for respects: Endpoint.Respect(V,E,CV,CE,end,fv,fe)
  for +x: E
  for +y: E
  for same: Image.Same(E,CE,fe,x,y)
  Image.Same(E,UV,Fn.compose(E,V,UV,end,Image.label(V,CV,UV,vertices)),x,y)

law full_label:
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -UV: Data
  for -UE: Data
  for +original: Graph.Shape<V,E>
  for +fv: Fn.Code<V,CV>
  for +fe: Fn.Code<E,CE>
  for +vertices: Image.Code<V,CV,UV>
  for +edges: Image.Code<E,CE,UE>
  for inputs: Used.Inputs<V,E,CV,CE,UV,UE,original,fv,fe,vertices,edges>
  Graph.Valid(V,E,UV,UE,original,Used.shape(V,E,CV,CE,UV,UE,original,vertices,edges),Used.label(V,E,CV,CE,UV,UE,vertices,edges))

law used_endpoint_totality:
  for -V: Data
  for -E: Data
  for -CV: Data
  for -CE: Data
  for -UV: Data
  for -UE: Data
  for +original: Graph.Shape<V,E>
  for +vertices: Image.Code<V,CV,UV>
  for +edges: Image.Code<E,CE,UE>
  for source_original: Graph.ShapeValid(V,E,original)
  for source_representatives: Fn.Realizes(UE,E,Image.representative(E,CE,UE,edges))
  for target_representatives: Fn.Realizes(UE,E,Image.representative(E,CE,UE,edges))
  for source_labels: Fn.Realizes(V,UV,Image.label(V,CV,UV,vertices))
  for target_labels: Fn.Realizes(V,UV,Image.label(V,CV,UV,vertices))
  Graph.ShapeValid(UV,UE,Used.shape(V,E,CV,CE,UV,UE,original,vertices,edges))

law vertex_surjection:
  for -V: Data
  for -CV: Data
  for -UV: Data
  for +fv: Fn.Code<V,CV>
  for +vertices: Image.Code<V,CV,UV>
  for valid: Image.Valid<V,CV,UV,fv,vertices>
  (@+h: UV -> (&v: V -> Image.EqAt(V,UV,Image.label(V,CV,UV,vertices),v,h)))

law arrow_surjection:
  for -E: Data
  for -CE: Data
  for -UE: Data
  for +fe: Fn.Code<E,CE>
  for +edges: Image.Code<E,CE,UE>
  for valid: Image.Valid<E,CE,UE,fe,edges>
  (@+h: UE -> (&e: E -> Image.EqAt(E,UE,Image.label(E,CE,UE,edges),e,h)))

law declaration_image:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -J: @p: S -> Data
  for +bank: Bank.Code<S,A,R,V,E,J>
  for +map: Graph.Code<V,E,W,F>
  for +p: S
  for +b: Graph.Code<A(p),R(p),V,E>
  for member: Bank.Member(S,A,R,V,E,J,bank,p,b)
  Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map),p,Graph.compose(A(p),R(p),V,E,W,F,b,map))

law declaration_hom:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -J: @p: S -> Data
  for +source: Graph.Shape<V,E>
  for +target: Graph.Shape<W,F>
  for +bank: Bank.Code<S,A,R,V,E,J>
  for +map: Graph.Code<V,E,W,F>
  for signature: Diagram.Signature<S,A,R,arity>
  for valid: Graph.Valid(V,E,W,F,source,target,map)
  for preservation_valid: Graph.Valid(V,E,W,F,source,target,map)
  Diagram.Hom<S,A,R,arity,V,E,W,F,source,target,Bank.Member(S,A,R,V,E,J,bank),Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map))>

law model_reflection:
  for -S: Data
  for -A: @p: S -> Data
  for -R: @p: S -> Data
  for -arity: @p: S -> Graph.Shape<A(p),R(p)>
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for -U: Data
  for -G: Data
  for -J: @p: S -> Data
  for -source: Graph.Shape<V,E>
  for -target: Graph.Shape<W,F>
  for -meaning: @p: S -> @b: Graph.Code<A(p),R(p),U,G> -> Type
  for +bank: Bank.Code<S,A,R,V,E,J>
  for +map: Graph.Code<V,E,W,F>
  for +model: Graph.Code<W,F,U,G>
  for ext: Diagram.Extensional(S,A,R,U,G,meaning)
  for bank_valid: Bank.Valid(S,A,R,arity,V,E,J,source,bank)
  for holds: Model.IsModel(S,A,R,arity,V,E,U,G,source,Bank.Member(S,A,R,V,E,J,bank),meaning,Graph.compose(V,E,W,F,U,G,map,model))
  Model.IsModel(S,A,R,arity,W,F,U,G,target,Bank.Member(S,A,R,W,F,J,Bank.translate(S,A,R,V,E,W,F,J,bank,map)),meaning,model)

law candidate_exact:
  Graph.Same(Fixture.Vertex,Fixture.Arrow,Nat,Bool,Fixture.candidate(),Fixture.label())

law shared_referent:
  Image.Same(Fixture.Arrow,Bool,Image.label(Fixture.Arrow,Bool,Bool,Fixture.arrows()),Fixture.Arrow{False{},True{}},Fixture.Arrow{True{},True{}})

law parallel_distinct:
  for same: Image.Same(Fixture.Arrow,Bool,Image.label(Fixture.Arrow,Bool,Bool,Fixture.arrows()),Fixture.Arrow{False{},False{}},Fixture.Arrow{True{},True{}})
  Empty

law inconsistent_rejected:
  for inc: Used.Incidence(Fixture.Vertex,Fixture.Arrow,Nat,Bool,Fixture.bad(),Fn.Code{Fixture.vertex_ref},Fn.Code{Fixture.arrow_ref})
  Empty

law infinite_vertex_preimage:
  for +n: Nat
  (&v: Fixture.Vertex -> Image.EqAt(Fixture.Vertex,Nat,Image.label(Fixture.Vertex,Nat,Nat,Fixture.vertices()),v,n))

law used_arrow_preimage:
  for +b: Bool
  (&e: Fixture.Arrow -> Image.EqAt(Fixture.Arrow,Bool,Image.label(Fixture.Arrow,Bool,Bool,Fixture.arrows()),e,b))

law repeated_declarations:
  for +copy: Bool
  for +n: Nat
  Models.Source()(Unit{},Models.original_binding(copy))

law translated_collision:
  for +copy: Bool
  for +n: Nat
  Models.Target()(Unit{},Models.zero_binding())

law reflected_model:
  Model.Model<Unit,Models.Vertices,Models.Edges,Models.arity,Nat,Bool,Nat,Bool,Fixture.used(),Fixture.used(),Models.Target(),Models.Meaning>

law restricted_model:
  Model.Model<Unit,Models.Vertices,Models.Edges,Models.arity,Fixture.Vertex,Fixture.Arrow,Nat,Bool,Fixture.original(),Fixture.used(),Models.Source(),Models.Meaning>

law extra_obligation_preserving:
  Diagram.Hom<Unit,Models.Vertices,Models.Edges,Models.arity,Fixture.Vertex,Fixture.Arrow,Nat,Bool,Fixture.original(),Fixture.used(),Models.Source(),Models.Extra>

law extra_obligation_rejected:
  for holds: Model.IsModel(Unit,Models.Vertices,Models.Edges,Models.arity,Nat,Bool,Nat,Bool,Fixture.used(),Models.Extra,Models.Meaning,Graph.identity(Nat,Bool))
  Empty

law observations:
  {Models.observations() == [5n,0n,1n,1n,0n,1n,5n,5n] : List<Nat>}

