import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Fixture.bend as Logic
import ../span/Span.bend as Raw
import ../span/Fixture.bend as Old
import ../admitted/Span.bend as Ends
import ../support/Core.bend as Key
import ../support/Fixture.bend as Support
import ../isomorphism/Fixture.bend as IsoFixture
import ../inclusion/Ambient.bend as Ambient
import ./Vertex.bend as Vertex
import ./Arrow.bend as Arrow
import ./Binding.bend as Binding
import ./Fixture.bend as Fixture

law vertex_valid:
  for -A: Data
  for -U: Data
  for +code: Fn.Code<A,U>
  for validity: Ambient.Valid(A,U,code)
  Vertex.Valid(U,Vertex.Code{A,code})

law vertex_whole_valid:
  for -U: Data
  Vertex.Valid(U,Vertex.whole(U))

law vertex_equal_refl:
  for -U: Data
  for +v: Vertex.Code<U>
  for -x: Vertex.Carrier(U,v)
  Vertex.Equal(U,v,v,x,x)

law vertex_equal_sym:
  for -U: Data
  for +v: Vertex.Code<U>
  for +w: Vertex.Code<U>
  for -x: Vertex.Carrier(U,v)
  for -y: Vertex.Carrier(U,w)
  for eq: Vertex.Equal(U,v,w,x,y)
  Vertex.Equal(U,w,v,y,x)

law vertex_equal_trans:
  for -U: Data
  for +v: Vertex.Code<U>
  for +w: Vertex.Code<U>
  for +z: Vertex.Code<U>
  for -x: Vertex.Carrier(U,v)
  for -y: Vertex.Carrier(U,w)
  for -h: Vertex.Carrier(U,z)
  for first: Vertex.Equal(U,v,w,x,y)
  for second: Vertex.Equal(U,w,z,y,h)
  Vertex.Equal(U,v,z,x,h)

law vertex_refl:
  for -U: Data
  for +v: Vertex.Code<U>
  Vertex.SameExtent(U,v,v)

law vertex_symm:
  for -U: Data
  for +v: Vertex.Code<U>
  for +w: Vertex.Code<U>
  for same: Vertex.SameExtent(U,v,w)
  Vertex.SameExtent(U,w,v)

law vertex_subset_trans:
  for -U: Data
  for +v: Vertex.Code<U>
  for +w: Vertex.Code<U>
  for +z: Vertex.Code<U>
  for first: Vertex.Subset(U,v,w)
  for second: Vertex.Subset(U,w,z)
  Vertex.Subset(U,v,z)

law vertex_trans:
  for -U: Data
  for +v: Vertex.Code<U>
  for +w: Vertex.Code<U>
  for +z: Vertex.Code<U>
  for first: Vertex.SameExtent(U,v,w)
  for second: Vertex.SameExtent(U,w,z)
  Vertex.SameExtent(U,v,z)

law vertex_lift_unique:
  for -U: Data
  for +v: Vertex.Code<U>
  for +w: Vertex.Code<U>
  for injective: Ambient.Injective(Vertex.Carrier(U,w),U,Vertex.embedding(U,w))
  for -x: Vertex.Carrier(U,v)
  for +y: Vertex.Carrier(U,w)
  for +z: Vertex.Carrier(U,w)
  for first: Vertex.Equal(U,v,w,x,y)
  for second: Vertex.Equal(U,v,w,x,z)
  {y == z : Vertex.Carrier(U,w)}

law vertex_roundtrip:
  for -U: Data
  for +v: Vertex.Code<U>
  for +w: Vertex.Code<U>
  for injective: Ambient.Injective(Vertex.Carrier(U,v),U,Vertex.embedding(U,v))
  for +x: Vertex.Carrier(U,v)
  for -y: Vertex.Carrier(U,w)
  for +z: Vertex.Carrier(U,v)
  for first: Vertex.Equal(U,v,w,x,y)
  for second: Vertex.Equal(U,w,v,y,z)
  {x == z : Vertex.Carrier(U,v)}

law vertex_contains_forward:
  for -U: Data
  for +v: Vertex.Code<U>
  for +w: Vertex.Code<U>
  for -u: U
  for subset: Vertex.Subset(U,v,w)
  for member: Vertex.Contains(U,v,u)
  Vertex.Contains(U,w,u)

law vertex_transport_valid:
  for -U: Data
  for -v: Vertex.Code<U>
  for +w: Vertex.Code<U>
  for same: {v == w : Vertex.Code<U>}
  for valid: Vertex.Valid(U,v)
  Vertex.Valid(U,w)

law arrow_wrap_valid:
  for -A: Data
  for -B: Data
  for -H: Data
  for -I: Data
  for +q: Raw.Code<A,B,H>
  for +key: Fn.Code<H,I>
  for valid: Key.Valid(A,B,H,I,q,key)
  Key.Valid(A,B,Vertex.Box<H>,Vertex.Box<I>,Arrow.wrap_span(A,B,H,q),Arrow.wrap_key(H,I,key))

law arrow_admit:
  for -U: Data
  for +s: Vertex.Code<U>
  for +t: Vertex.Code<U>
  for -H: Data
  for -I: Data
  for +q: Raw.Code<Vertex.Carrier(U,s),Vertex.Carrier(U,t),H>
  for +key: Fn.Code<H,I>
  for source: Vertex.Valid(U,s)
  for target: Vertex.Valid(U,t)
  for valid: Key.Valid(Vertex.Carrier(U,s),Vertex.Carrier(U,t),H,I,q,key)
  Arrow.Valid(U,Arrow.Code{s,t,H,I,q,key})

law arrow_same_forward:
  for -H: Data
  for -I: Data
  for +key: Fn.Code<H,I>
  for -x: Vertex.Box<H>
  for -y: Vertex.Box<H>
  for same: Key.Same(Vertex.Box<H>,Vertex.Box<I>,Arrow.wrap_key(H,I,key),x,y)
  Key.Same(H,I,key,Vertex.unbox(H,x),Vertex.unbox(H,y))

law arrow_same_backward:
  for -H: Data
  for -I: Data
  for +key: Fn.Code<H,I>
  for -x: Vertex.Box<H>
  for -y: Vertex.Box<H>
  for same: Key.Same(H,I,key,Vertex.unbox(H,x),Vertex.unbox(H,y))
  Key.Same(Vertex.Box<H>,Vertex.Box<I>,Arrow.wrap_key(H,I,key),x,y)

law binding_shape_valid:
  for -U: Data
  Graph.ShapeValid(Vertex.Code<U>,Arrow.Code<U>,Binding.shape(U))

law binding_underlying:
  for -U: Data
  for -V: Data
  for -E: Data
  for +source: Graph.Shape<V,E>
  for binding: Binding.Binding<U,V,E,source>
  Graph.CertifiedMap<V,E,Vertex.Code<U>,Arrow.Code<U>,source,Binding.shape(U)>

law binding_vertex_realization:
  for -U: Data
  for -V: Data
  for +code: Fn.Code<V,Vertex.Code<U>>
  for -x: V
  for result: Binding.VertexAt(U,V,code,x)
  Fn.RealizationAt(V,Vertex.Code<U>,code,x)

law binding_arrow_realization:
  for -U: Data
  for -E: Data
  for +code: Fn.Code<E,Arrow.Code<U>>
  for -x: E
  for result: Binding.ArrowAt(U,E,code,x)
  Fn.RealizationAt(E,Arrow.Code<U>,code,x)

law binding_realizes:
  for -U: Data
  for -V: Data
  for -E: Data
  for +code: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>
  for admission: Binding.Admission(U,V,E,code)
  Graph.Realizes(V,E,Vertex.Code<U>,Arrow.Code<U>,code)

law binding_restrict_admission:
  for -U: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +f: Graph.Code<V,E,W,F>
  for +b: Graph.Code<W,F,Vertex.Code<U>,Arrow.Code<U>>
  for live: Graph.Realizes(V,E,W,F,f)
  for admitted: Binding.Admission(U,W,F,b)
  Binding.Admission(U,V,E,Graph.compose(V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,f,b))

law binding_restrict:
  for -U: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +source: Graph.Shape<V,E>
  for +middle: Graph.Shape<W,F>
  for +f: Graph.Code<V,E,W,F>
  for valid: Graph.Valid(V,E,W,F,source,middle,f)
  for live: Graph.Realizes(V,E,W,F,f)
  for binding: Binding.Binding<U,W,F,middle>
  Binding.Binding<U,V,E,source>

law singleton_valid:
  for +b: Bool
  Vertex.Valid(Bool,Fixture.singleton(b))

law alternate_valid:
  Vertex.Valid(Bool,Fixture.alternate())

law same_singleton:
  Vertex.SameExtent(Bool,Fixture.singleton(False{}),Fixture.alternate())

law overlap_small:
  Vertex.Contains(Bool,Fixture.singleton(False{}),False{})

law overlap_whole:
  Vertex.Contains(Bool,Vertex.whole(Bool),False{})

law singleton_subset:
  Vertex.Subset(Bool,Fixture.singleton(False{}),Vertex.whole(Bool))

law distinct_extents:
  for same: Vertex.SameExtent(Bool,Fixture.singleton(False{}),Fixture.singleton(True{}))
  Empty

law permuted_valid:
  Vertex.Valid(Bool,Fixture.permuted())

law permutation_extent:
  Vertex.SameExtent(Bool,Vertex.whole(Bool),Fixture.permuted())

law moved_rejected:
  for same: Vertex.Equal(Bool,Vertex.whole(Bool),Fixture.permuted(),Vertex.Box{False{}},Vertex.Box{False{}})
  Empty

law empty_valid:
  for -U: Data
  Vertex.Valid(U,Fixture.empty(U))

law infinite_extent:
  Vertex.SameExtent(Nat,Vertex.whole(Nat),Vertex.whole(Nat))

law parallel_valid:
  Arrow.Valid(Bool,Fixture.parallel())

law parallel_distinct:
  for same: Key.Same(Arrow.Head(Bool,Fixture.parallel()),Arrow.Identity(Bool,Fixture.parallel()),Arrow.key(Bool,Fixture.parallel()),Vertex.Box{False{}},Vertex.Box{True{}})
  Empty

law map_valid:
  for +isolated: Vertex.Code<Bool>
  Graph.Valid(Fixture.Site,Unit,Vertex.Code<Bool>,Arrow.Code<Bool>,Fixture.source_shape(),Binding.shape(Bool),Fixture.binding_code(isolated))

law admitted:
  for +isolated: Vertex.Code<Bool>
  for valid: Vertex.Valid(Bool,isolated)
  Binding.Admission(Bool,Fixture.Site,Unit,Fixture.binding_code(isolated))

law binding:
  for +isolated: Vertex.Code<Bool>
  for valid: Vertex.Valid(Bool,isolated)
  Binding.Binding<Bool,Fixture.Site,Unit,Fixture.source_shape()>

law bad_rejected:
  for valid: Vertex.Valid(Bool,Fixture.bad_vertex())
  Empty

law isolated_required:
  for admission: Binding.Admission(Bool,Fixture.Site,Unit,Fixture.binding_code(Fixture.bad_vertex()))
  Empty

law candidate_preserves:
  for +x: Vertex.Carrier(Bool,Vertex.whole(Bool))
  Vertex.Equal(Bool,Vertex.whole(Bool),Fixture.permuted(),x,Fixture.candidate_image(x))

law candidate_live:
  Fn.Realizes(Vertex.Carrier(Bool,Vertex.whole(Bool)),Vertex.Carrier(Bool,Fixture.permuted()),Fixture.candidate_code())

law isolated_observation:
  for +b: Bool
  {Fixture.isolated_observation(b) == Fixture.singleton(b) : Vertex.Code<Bool>}

law isolated_value:
  for +b: Bool
  {Fixture.singleton_observation(b) == b : Bool}

law parallel_key:
  for +b: Bool
  {Fixture.parallel_key(b) == b : Bool}

law infinite_image:
  for +n: Nat
  {Fixture.infinite_image(n) == n : Nat}

law observations:
  {Fixture.main() == [1n,0n,0n,1n,0n,1n,5n] : List<&2,Nat>}
