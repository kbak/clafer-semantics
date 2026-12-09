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
import ./LAWS.bend as Laws

# [proof->req~setmap-semantic-graph~1]
def Laws.vertex_valid(A,U,code,validity):
  Vertex.valid(A,U,code,validity)

# [proof->req~setmap-semantic-graph~1]
def Laws.vertex_whole_valid(U):
  Vertex.whole_valid(U)

# [proof->req~setmap-semantic-graph~1]
def Laws.vertex_equal_refl(U,v,x):
  Vertex.equal_refl(U,v,x)

# [proof->req~setmap-semantic-graph~1]
def Laws.vertex_equal_sym(U,v,w,x,y,eq):
  Vertex.equal_sym(U,v,w,x,y,eq)

# [proof->req~setmap-semantic-graph~1]
def Laws.vertex_equal_trans(U,v,w,z,x,y,h,first,second):
  Vertex.equal_trans(U,v,w,z,x,y,h,first,second)

# [proof->req~setmap-semantic-graph~1]
def Laws.vertex_refl(U,v):
  Vertex.refl(U,v)

# [proof->req~setmap-semantic-graph~1]
def Laws.vertex_symm(U,v,w,same):
  Vertex.symm(U,v,w,same)

# [proof->req~setmap-semantic-graph~1]
def Laws.vertex_subset_trans(U,v,w,z,first,second):
  Vertex.subset_trans(U,v,w,z,first,second)

# [proof->req~setmap-semantic-graph~1]
def Laws.vertex_trans(U,v,w,z,first,second):
  Vertex.trans(U,v,w,z,first,second)

# [proof->req~setmap-semantic-graph~1]
def Laws.vertex_lift_unique(U,v,w,injective,x,y,z,first,second):
  Vertex.lift_unique(U,v,w,injective,x,y,z,first,second)

# [proof->req~setmap-semantic-graph~1]
def Laws.vertex_roundtrip(U,v,w,injective,x,y,z,first,second):
  Vertex.roundtrip(U,v,w,injective,x,y,z,first,second)

# [proof->req~setmap-semantic-graph~1]
def Laws.vertex_contains_forward(U,v,w,u,subset,member):
  Vertex.contains_forward(U,v,w,u,subset,member)

# [proof->req~setmap-semantic-graph~1]
def Laws.vertex_transport_valid(U,v,w,same,valid):
  Vertex.transport_valid(U,v,w,same,valid)

# [proof->req~span-representation~1]
def Laws.arrow_wrap_valid(A,B,H,I,q,key,valid):
  Arrow.wrap_valid(A,B,H,I,q,key,valid)

# [proof->req~span-representation~1]
def Laws.arrow_admit(U,s,t,H,I,q,key,source,target,valid):
  Arrow.admit(U,s,t,H,I,q,key,source,target,valid)

# [proof->req~span-representation~1]
def Laws.arrow_same_forward(H,I,key,x,y,same):
  Arrow.same_forward(H,I,key,x,y,same)

# [proof->req~span-representation~1]
def Laws.arrow_same_backward(H,I,key,x,y,same):
  Arrow.same_backward(H,I,key,x,y,same)

# [proof->req~setmap-semantic-graph~1]
def Laws.binding_shape_valid(U):
  Binding.shape_valid(U)

# [proof->req~setmap-semantic-graph~1]
def Laws.binding_underlying(U,V,E,source,binding):
  Binding.underlying(U,V,E,source,binding)

# [proof->req~setmap-semantic-graph~1]
def Laws.binding_vertex_realization(U,V,code,x,result):
  Binding.vertex_realization(U,V,code,x,result)

# [proof->req~setmap-semantic-graph~1]
def Laws.binding_arrow_realization(U,E,code,x,result):
  Binding.arrow_realization(U,E,code,x,result)

# [proof->req~setmap-semantic-graph~1]
def Laws.binding_realizes(U,V,E,code,admission):
  Binding.realizes(U,V,E,code,admission)

# [proof->req~setmap-semantic-graph~1]
def Laws.binding_restrict_admission(U,V,E,W,F,f,b,live,admitted):
  Binding.restrict_admission(U,V,E,W,F,f,b,live,admitted)

# [proof->req~setmap-semantic-graph~1]
def Laws.binding_restrict(U,V,E,W,F,source,middle,f,valid,live,binding):
  Binding.restrict(U,V,E,W,F,source,middle,f,valid,live,binding)

# [proof->req~setmap-semantic-graph~1]
def Laws.singleton_valid(b):
  Fixture.singleton_valid(b)

# [proof->req~setmap-semantic-graph~1]
def Laws.alternate_valid():
  Fixture.alternate_valid()

# [proof->req~setmap-semantic-graph~1]
def Laws.same_singleton():
  Fixture.same_singleton()

# [proof->req~setmap-semantic-graph~1]
def Laws.overlap_small():
  Fixture.overlap_small()

# [proof->req~setmap-semantic-graph~1]
def Laws.overlap_whole():
  Fixture.overlap_whole()

# [proof->req~setmap-semantic-graph~1]
def Laws.singleton_subset():
  Fixture.singleton_subset()

# [proof->req~setmap-semantic-graph~1]
def Laws.distinct_extents(same):
  Fixture.distinct_extents(same)

# [proof->req~setmap-semantic-graph~1]
def Laws.permuted_valid():
  Fixture.permuted_valid()

# [proof->req~setmap-semantic-graph~1]
def Laws.permutation_extent():
  Fixture.permutation_extent()

# [proof->req~setmap-semantic-graph~1]
def Laws.moved_rejected(same):
  Fixture.moved_rejected(same)

# [proof->req~setmap-semantic-graph~1]
def Laws.empty_valid(U):
  Fixture.empty_valid(U)

# [proof->req~setmap-semantic-graph~1]
def Laws.infinite_extent():
  Fixture.infinite_extent()

# [proof->req~span-representation~1]
def Laws.parallel_valid():
  Fixture.parallel_valid()

# [proof->req~span-representation~1]
def Laws.parallel_distinct(same):
  Fixture.parallel_distinct(same)

# [proof->req~setmap-semantic-graph~1]
def Laws.map_valid(isolated):
  Fixture.map_valid(isolated)

# [proof->req~setmap-semantic-graph~1]
def Laws.admitted(isolated,valid):
  Fixture.admitted(isolated,valid)

# [proof->req~setmap-semantic-graph~1]
def Laws.binding(isolated,valid):
  Fixture.binding(isolated,valid)

# [proof->req~setmap-semantic-graph~1]
def Laws.bad_rejected(valid):
  Fixture.bad_rejected(valid)

# [proof->req~setmap-semantic-graph~1]
def Laws.isolated_required(admission):
  Fixture.isolated_required(admission)

# [proof->req~setmap-semantic-graph~1]
def Laws.candidate_preserves(x):
  match x:
    case Vertex.Box{b}:
      Fixture.correct_lift(b)

# [proof->req~setmap-semantic-graph~1]
def Laws.candidate_live():
  Fixture.candidate_live()

# [proof->req~setmap-semantic-graph~1]
def Laws.isolated_observation(b):
  {==}

# [proof->req~setmap-semantic-graph~1]
def Laws.isolated_value(b):
  {==}

# [proof->req~span-representation~1]
def Laws.parallel_key(b):
  {==}

# [proof->req~setmap-semantic-graph~1]
def Laws.infinite_image(n):
  {==}

# [proof->req~predicate-examples~1]
def Laws.observations():
  {==}
