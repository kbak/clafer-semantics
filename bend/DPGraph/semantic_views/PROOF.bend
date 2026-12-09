import Base
import ./Span.bend as ImplSpan
import ../semantic/Function.bend as SpanFn
import ./Realization.bend as ImplRealization
import ../ambient/Arrow.bend as RealizationArrow
import ../support/Core.bend as RealizationKey
import ./Arrow.bend as ImplArrow
import ./Original.bend as ImplOriginal
import ../ambient/Vertex.bend as OriginalVertex
import ../span/Span.bend as OriginalRaw
import ./Binding.bend as ImplBinding
import ../semantic/Graph.bend as BindingGraph
import ./Observation.bend as ImplObservation
import ../admitted/Span.bend as Ends
import ../semantic/Fixture.bend as Logic
import ../span/Fixture.bend as Old
import ../span/Iso.bend as Iso
import ../support/Fixture.bend as Support
import ./Candidate.bend as Candidate
import ./Equality.bend as Equality
import ./Fixture.bend as Fixture
import ./IsolatedFixture.bend as Isolated
import ./Comparison.bend as Comparison
import ./LAWS.bend as Laws

def Laws.span_refl(U,span):
  ImplSpan.refl(U,span)

def Laws.span_sym(U,first,second,proof):
  ImplSpan.sym(U,first,second,proof)

def Laws.span_trans(U,first,second,third,ab,bc):
  ImplSpan.trans(U,first,second,third,ab,bc)

def Laws.span_live(U,H,ends,realized):
  ImplSpan.live(U,H,ends,realized)

def Laws.span_same_head(U,H,first,second,same):
  ImplSpan.same_head(U,H,first,second,same)

def Laws.realization_image(U,raw,span,map,valid,x):
  ImplRealization.image(U,raw,span,map,valid,x)

def Laws.realization_preimage(U,raw,span,map,valid,h):
  ImplRealization.preimage(U,raw,span,map,valid,h)

def Laws.realization_keys_forward(U,raw,span,map,valid,x,y,same):
  ImplRealization.keys_forward(U,raw,span,map,valid,x,y,same)

def Laws.realization_keys_backward(U,raw,span,map,valid,x,y,same):
  ImplRealization.keys_backward(U,raw,span,map,valid,x,y,same)

def Laws.realization_endpoint_action(U,raw,span,map,valid):
  ImplRealization.endpoint_action(U,raw,span,map,valid)

def Laws.arrow_refl(U,code):
  ImplArrow.refl(U,code)

def Laws.arrow_sym(U,first,second,same):
  ImplArrow.sym(U,first,second,same)

def Laws.arrow_trans(U,first,second,third,ab,bc):
  ImplArrow.trans(U,first,second,third,ab,bc)

def Laws.arrow_of_equal(U,first,second,same):
  ImplArrow.of_equal(U,first,second,same)

def Laws.original_endpoint_action(U,source,target,H,q):
  ImplOriginal.endpoint_action(U,source,target,H,q)

def Laws.original_realization(U,source,target,H,q):
  ImplOriginal.realization(U,source,target,H,q)

def Laws.original_valid(U,source,target,H,q,source_valid,target_valid,live):
  ImplOriginal.valid(U,source,target,H,q,source_valid,target_valid,live)

def Laws.original_original_links(U,source,target,H,q):
  ImplOriginal.original_links(U,source,target,H,q)

def Laws.observation_live(U,code,valid):
  ImplObservation.live(U,code,valid)

def Laws.binding_underlying(U,V,E,source,binding):
  ImplBinding.underlying(U,V,E,source,binding)

def Laws.binding_realizes(U,V,E,code,admission):
  ImplBinding.realizes(U,V,E,code,admission)

def Laws.binding_restrict_admission(U,V,E,W,F,f,b,live,admitted):
  ImplBinding.restrict_admission(U,V,E,W,F,f,b,live,admitted)

def Laws.binding_restrict(U,V,E,W,F,source,middle,f,valid,live,binding):
  ImplBinding.restrict(U,V,E,W,F,source,middle,f,valid,live,binding)

def Laws.binding_same_refl(U,V,E,code,live):
  ImplBinding.same_refl(U,V,E,code,live)

def Laws.binding_same_sym(U,V,E,first,second,same):
  ImplBinding.same_sym(U,V,E,first,second,same)

def Laws.binding_same_trans(U,V,E,first,second,third,ab,bc):
  ImplBinding.same_trans(U,V,E,first,second,third,ab,bc)

def Laws.binding_same_of_raw(U,V,E,first,second,same,live):
  ImplBinding.same_of_raw(U,V,E,first,second,same,live)

def Laws.binding_same_restrict(U,V,E,W,F,map,first,second,live,same):
  ImplBinding.same_restrict(U,V,E,W,F,map,first,second,live,same)

def main() -> Nat:
  Zero{}

# [proof->req~span-representation~1]
def Laws.candidate_endpoints(x):
  {==}

# [proof->req~span-representation~1]
def Laws.candidate_equal():
  ImplSpan.same_head(Bool,Bool,SpanFn.Code{Fixture.ends},SpanFn.Code{Candidate.ends},x => Laws.candidate_endpoints(x))

# [proof->req~span-examples~1]
def Laws.candidate_live():
  Candidate.live()

# [proof->req~span-examples~1]
def Laws.candidate_admitted():
  Candidate.admitted()

# [proof->req~span-examples~1]
def Laws.fixture_parallel_distinct(proof):
  Fixture.parallel_distinct(proof)

# [proof->req~span-examples~1]
def Laws.fixture_endpoint_changed(proof):
  Fixture.endpoint_changed(proof)

# [proof->req~span-examples~1]
def Laws.fixture_original_live():
  Fixture.original_live()

# [proof->req~span-examples~1]
def Laws.fixture_renamed_live():
  Fixture.renamed_live()

# [proof->req~span-examples~1]
def Laws.fixture_relabeling():
  Fixture.relabeling()

# [proof->req~span-examples~1]
def Laws.fixture_relabeled_original_ids(proof):
  Fixture.relabeled_original_ids(proof)

# [proof->req~span-examples~1]
def Laws.fixture_singleton_realization(H,witness):
  Fixture.singleton_realization(H,witness)

# [proof->req~span-examples~1]
def Laws.fixture_singleton_admitted(H,witness):
  Fixture.singleton_admitted(H,witness)

# [proof->req~span-examples~1]
def Laws.fixture_duplicate_equal():
  Fixture.duplicate_equal()

# [proof->req~span-examples~1]
def Laws.fixture_duplicate_raw_different(same):
  Fixture.duplicate_raw_different(same)

# [proof->req~span-examples~1]
def Laws.fixture_parallel_admitted():
  Fixture.parallel_admitted()

# [proof->req~span-examples~1]
def Laws.fixture_collapse_rejected(valid):
  Fixture.collapse_rejected(valid)

# [proof->req~span-examples~1]
def Laws.fixture_missed_key_rejected(valid):
  Fixture.missed_key_rejected(valid)

# [proof->req~span-examples~1]
def Laws.fixture_arbitrary_original(H):
  Fixture.arbitrary_original(H)

# [proof->req~span-examples~1]
def Laws.fixture_empty_original():
  Fixture.empty_original()

# [proof->req~span-examples~1]
def Laws.fixture_infinite_original():
  Fixture.infinite_original()

# [proof->req~span-examples~1]
def Laws.isolatedfixture_shape_valid():
  Isolated.shape_valid()

# [proof->req~span-examples~1]
def Laws.isolatedfixture_vertex_valid(moved,n):
  Isolated.vertex_valid(moved,n)

# [proof->req~span-examples~1]
def Laws.isolatedfixture_points_differ(same):
  Isolated.points_differ(same)

# [proof->req~span-examples~1]
def Laws.isolatedfixture_admitted(moved):
  Isolated.admitted(moved)

# [proof->req~span-examples~1]
def Laws.isolatedfixture_full(moved):
  Isolated.full(moved)

# [proof->req~span-examples~1]
def Laws.isolatedfixture_isolated_rejected(same):
  Isolated.isolated_rejected(same)

# [proof->req~span-examples~1]
def Laws.isolatedfixture_arrows_equal():
  Isolated.arrows_equal()

# [proof->req~span-examples~1]
def Laws.isolatedfixture_duplicate_admitted(H,support):
  Isolated.duplicate_admitted(H,support)

# [proof->req~span-examples~1]
def Laws.isolatedfixture_duplicate_equal():
  Isolated.duplicate_equal()

# [proof->req~span-examples~1]
def Laws.isolatedfixture_duplicate_raw_different(same):
  Isolated.duplicate_raw_different(same)

# [proof->req~span-representation~1]
def Laws.observations():
  {==}
