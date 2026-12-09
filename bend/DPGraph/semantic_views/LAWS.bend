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

# Fixed-carrier span equality and complete binding laws.
# [proof->req~span-representation~1]
law span_refl:
  for -U: Data
  for +span: ImplSpan.Code<U>
  ImplSpan.Same(U,span,span)

# [proof->req~span-representation~1]
law span_sym:
  for -U: Data
  for +first: ImplSpan.Code<U>
  for +second: ImplSpan.Code<U>
  for proof: ImplSpan.Same(U,first,second)
  ImplSpan.Same(U,second,first)

# [proof->req~span-representation~1]
law span_trans:
  for -U: Data
  for +first: ImplSpan.Code<U>
  for +second: ImplSpan.Code<U>
  for +third: ImplSpan.Code<U>
  for ab: ImplSpan.Same(U,first,second)
  for bc: ImplSpan.Same(U,second,third)
  ImplSpan.Same(U,first,third)

# [proof->req~span-representation~1]
law span_live:
  for -U: Data
  for -H: Data
  for +ends: SpanFn.Code<H,ImplSpan.Ends<U>>
  for realized: SpanFn.Realizes(H,ImplSpan.Ends<U>,ends)
  ImplSpan.Live(U,ImplSpan.Code{H,ends})

# [proof->req~span-representation~1]
law span_same_head:
  for -U: Data
  for -H: Data
  for +first: SpanFn.Code<H,ImplSpan.Ends<U>>
  for +second: SpanFn.Code<H,ImplSpan.Ends<U>>
  for same: SpanFn.Same(H,ImplSpan.Ends<U>,first,second)
  ImplSpan.Same(U,ImplSpan.Code{H,first},ImplSpan.Code{H,second})

# [proof->req~span-representation~1]
law realization_image:
  for -U: Data
  for +raw: RealizationArrow.Code<U>
  for +span: ImplSpan.Code<U>
  for +map: SpanFn.Code<RealizationArrow.Head(U,raw),ImplSpan.Head(U,span)>
  for valid: ImplRealization.Valid<U,raw,span,map>
  for +x: RealizationArrow.Head(U,raw)
  SpanFn.RealizationAt(RealizationArrow.Head(U,raw),ImplSpan.Head(U,span),map,x)

# [proof->req~span-representation~1]
law realization_preimage:
  for -U: Data
  for +raw: RealizationArrow.Code<U>
  for +span: ImplSpan.Code<U>
  for +map: SpanFn.Code<RealizationArrow.Head(U,raw),ImplSpan.Head(U,span)>
  for valid: ImplRealization.Valid<U,raw,span,map>
  for +h: ImplSpan.Head(U,span)
  (&x: RealizationArrow.Head(U,raw) -> SpanFn.At(RealizationArrow.Head(U,raw),ImplSpan.Head(U,span),map,x,h))

# [proof->req~span-representation~1]
law realization_keys_forward:
  for -U: Data
  for +raw: RealizationArrow.Code<U>
  for +span: ImplSpan.Code<U>
  for +map: SpanFn.Code<RealizationArrow.Head(U,raw),ImplSpan.Head(U,span)>
  for valid: ImplRealization.Valid<U,raw,span,map>
  for +x: RealizationArrow.Head(U,raw)
  for +y: RealizationArrow.Head(U,raw)
  for same: RealizationKey.Same(RealizationArrow.Head(U,raw),RealizationArrow.Identity(U,raw),RealizationArrow.key(U,raw),x,y)
  ImplRealization.Same(U,raw,span,map,x,y)

# [proof->req~span-representation~1]
law realization_keys_backward:
  for -U: Data
  for +raw: RealizationArrow.Code<U>
  for +span: ImplSpan.Code<U>
  for +map: SpanFn.Code<RealizationArrow.Head(U,raw),ImplSpan.Head(U,span)>
  for valid: ImplRealization.Valid<U,raw,span,map>
  for +x: RealizationArrow.Head(U,raw)
  for +y: RealizationArrow.Head(U,raw)
  for same: ImplRealization.Same(U,raw,span,map,x,y)
  RealizationKey.Same(RealizationArrow.Head(U,raw),RealizationArrow.Identity(U,raw),RealizationArrow.key(U,raw),x,y)

# [proof->req~span-representation~1]
law realization_endpoint_action:
  for -U: Data
  for +raw: RealizationArrow.Code<U>
  for +span: ImplSpan.Code<U>
  for +map: SpanFn.Code<RealizationArrow.Head(U,raw),ImplSpan.Head(U,span)>
  for valid: ImplRealization.Valid<U,raw,span,map>
  SpanFn.Same(RealizationArrow.Head(U,raw),ImplSpan.Ends<U>,ImplRealization.endpoints(U,raw),SpanFn.compose(RealizationArrow.Head(U,raw),ImplSpan.Head(U,span),ImplSpan.Ends<U>,map,ImplSpan.endpoints(U,span)))

# [proof->req~span-representation~1]
law arrow_refl:
  for -U: Data
  for +code: ImplArrow.Code<U>
  ImplArrow.Same(U,code,code)

# [proof->req~span-representation~1]
law arrow_sym:
  for -U: Data
  for +first: ImplArrow.Code<U>
  for +second: ImplArrow.Code<U>
  for same: ImplArrow.Same(U,first,second)
  ImplArrow.Same(U,second,first)

# [proof->req~span-representation~1]
law arrow_trans:
  for -U: Data
  for +first: ImplArrow.Code<U>
  for +second: ImplArrow.Code<U>
  for +third: ImplArrow.Code<U>
  for ab: ImplArrow.Same(U,first,second)
  for bc: ImplArrow.Same(U,second,third)
  ImplArrow.Same(U,first,third)

# [proof->req~span-representation~1]
law arrow_of_equal:
  for -U: Data
  for +first: ImplArrow.Code<U>
  for -second: ImplArrow.Code<U>
  for same: {first == second : ImplArrow.Code<U>}
  ImplArrow.Same(U,first,second)

# [proof->req~span-representation~1]
law original_endpoint_action:
  for -U: Data
  for +source: OriginalVertex.Code<U>
  for +target: OriginalVertex.Code<U>
  for -H: Data
  for +q: OriginalRaw.Code<OriginalVertex.Carrier(U,source),OriginalVertex.Carrier(U,target),H>
  SpanFn.Same(OriginalVertex.Box<H>,ImplSpan.Ends<U>,ImplRealization.endpoints(U,ImplOriginal.raw(U,source,target,H,q)),SpanFn.compose(OriginalVertex.Box<H>,OriginalVertex.Box<H>,ImplSpan.Ends<U>,SpanFn.identity(OriginalVertex.Box<H>),ImplSpan.endpoints(U,ImplOriginal.semantic(U,source,target,H,q))))

# [proof->req~span-representation~1]
law original_realization:
  for -U: Data
  for +source: OriginalVertex.Code<U>
  for +target: OriginalVertex.Code<U>
  for -H: Data
  for +q: OriginalRaw.Code<OriginalVertex.Carrier(U,source),OriginalVertex.Carrier(U,target),H>
  ImplRealization.Valid<U,ImplOriginal.raw(U,source,target,H,q),ImplOriginal.semantic(U,source,target,H,q),SpanFn.identity(OriginalVertex.Box<H>)>

# [proof->req~span-representation~1]
law original_valid:
  for -U: Data
  for +source: OriginalVertex.Code<U>
  for +target: OriginalVertex.Code<U>
  for -H: Data
  for +q: OriginalRaw.Code<OriginalVertex.Carrier(U,source),OriginalVertex.Carrier(U,target),H>
  for source_valid: OriginalVertex.Valid(U,source)
  for target_valid: OriginalVertex.Valid(U,target)
  for live: OriginalRaw.Valid(OriginalVertex.Carrier(U,source),OriginalVertex.Carrier(U,target),H,q)
  ImplArrow.Valid(U,ImplOriginal.code(U,source,target,H,q))

# [proof->req~span-representation~1]
law original_original_links:
  for -U: Data
  for +source: OriginalVertex.Code<U>
  for +target: OriginalVertex.Code<U>
  for -H: Data
  for +q: OriginalRaw.Code<OriginalVertex.Carrier(U,source),OriginalVertex.Carrier(U,target),H>
  {ImplArrow.span(U,ImplOriginal.code(U,source,target,H,q)) == ImplOriginal.semantic(U,source,target,H,q) : ImplSpan.Code<U>}

# [proof->req~span-representation~1]
law observation_live:
  for -U: Data
  for +code: ImplArrow.Code<U>
  for valid: ImplArrow.Valid(U,code)
  ImplSpan.Live(U,ImplArrow.span(U,code))

# [proof->req~dpgraph-morphisms~1]
law binding_underlying:
  for -U: Data
  for -V: Data
  for -E: Data
  for +source: BindingGraph.Shape<V,E>
  for binding: ImplBinding.Binding<U,V,E,source>
  BindingGraph.CertifiedMap<V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>,source,ImplBinding.shape(U)>

# [proof->req~dpgraph-morphisms~1]
law binding_realizes:
  for -U: Data
  for -V: Data
  for -E: Data
  for +code: BindingGraph.Code<V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>>
  for admission: ImplBinding.Admission(U,V,E,code)
  BindingGraph.Realizes(V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>,code)

# [proof->req~dpgraph-morphisms~1]
law binding_restrict_admission:
  for -U: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +f: BindingGraph.Code<V,E,W,F>
  for +b: BindingGraph.Code<W,F,OriginalVertex.Code<U>,ImplArrow.Code<U>>
  for live: BindingGraph.Realizes(V,E,W,F,f)
  for admitted: ImplBinding.Admission(U,W,F,b)
  ImplBinding.Admission(U,V,E,BindingGraph.compose(V,E,W,F,OriginalVertex.Code<U>,ImplArrow.Code<U>,f,b))

# [proof->req~dpgraph-morphisms~1]
law binding_restrict:
  for -U: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +source: BindingGraph.Shape<V,E>
  for +middle: BindingGraph.Shape<W,F>
  for +f: BindingGraph.Code<V,E,W,F>
  for valid: BindingGraph.Valid(V,E,W,F,source,middle,f)
  for live: BindingGraph.Realizes(V,E,W,F,f)
  for binding: ImplBinding.Binding<U,W,F,middle>
  ImplBinding.Binding<U,V,E,source>

# [proof->req~dpgraph-morphisms~1]
law binding_same_refl:
  for -U: Data
  for -V: Data
  for -E: Data
  for +code: BindingGraph.Code<V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>>
  for live: BindingGraph.Realizes(V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>,code)
  ImplBinding.Same(U,V,E,code,code)

# [proof->req~dpgraph-morphisms~1]
law binding_same_sym:
  for -U: Data
  for -V: Data
  for -E: Data
  for +first: BindingGraph.Code<V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>>
  for +second: BindingGraph.Code<V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>>
  for same: ImplBinding.Same(U,V,E,first,second)
  ImplBinding.Same(U,V,E,second,first)

# [proof->req~dpgraph-morphisms~1]
law binding_same_trans:
  for -U: Data
  for -V: Data
  for -E: Data
  for +first: BindingGraph.Code<V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>>
  for +second: BindingGraph.Code<V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>>
  for +third: BindingGraph.Code<V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>>
  for ab: ImplBinding.Same(U,V,E,first,second)
  for bc: ImplBinding.Same(U,V,E,second,third)
  ImplBinding.Same(U,V,E,first,third)

# [proof->req~dpgraph-morphisms~1]
law binding_same_of_raw:
  for -U: Data
  for -V: Data
  for -E: Data
  for +first: BindingGraph.Code<V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>>
  for +second: BindingGraph.Code<V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>>
  for same: BindingGraph.Same(V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>,first,second)
  for live: BindingGraph.Realizes(V,E,OriginalVertex.Code<U>,ImplArrow.Code<U>,first)
  ImplBinding.Same(U,V,E,first,second)

# [proof->req~dpgraph-morphisms~1]
law binding_same_restrict:
  for -U: Data
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +map: BindingGraph.Code<V,E,W,F>
  for +first: BindingGraph.Code<W,F,OriginalVertex.Code<U>,ImplArrow.Code<U>>
  for +second: BindingGraph.Code<W,F,OriginalVertex.Code<U>,ImplArrow.Code<U>>
  for live: BindingGraph.Realizes(V,E,W,F,map)
  for same: ImplBinding.Same(U,W,F,first,second)
  ImplBinding.Same(U,V,E,BindingGraph.compose(V,E,W,F,OriginalVertex.Code<U>,ImplArrow.Code<U>,map,first),BindingGraph.compose(V,E,W,F,OriginalVertex.Code<U>,ImplArrow.Code<U>,map,second))

# The target is observed on the actual fixed original Bool identity. The Head
# witness is reflexivity; this does not assert UIP for universe equalities.
law candidate_endpoints:
  for +x: Bool
  (SpanFn.At(ImplSpan.Head(Bool,ImplArrow.span(Bool,Candidate.arrow())),ImplSpan.Ends<Bool>,ImplSpan.endpoints(Bool,ImplArrow.span(Bool,Candidate.arrow())),OriginalVertex.Box{x},Fixture.ends(x)))

law candidate_equal:
  (ImplSpan.Same(Bool,Fixture.original(),ImplArrow.span(Bool,Candidate.arrow())))

law candidate_live:
  (ImplSpan.Live(Bool,Candidate.view()))

law candidate_admitted:
  (ImplArrow.Valid(Bool,Candidate.arrow()))

law fixture_parallel_distinct:
  for proof: ImplSpan.Same(Bool,Fixture.constant(Unit,False{}),Fixture.constant(Bool,False{}))
  (Empty)

law fixture_endpoint_changed:
  for proof: ImplSpan.Same(Bool,Fixture.constant(Unit,False{}),Fixture.constant(Unit,True{}))
  (Empty)

law fixture_original_live:
  (ImplSpan.Live(Bool,Fixture.original()))

law fixture_renamed_live:
  (ImplSpan.Live(Bool,Fixture.renamed()))

law fixture_relabeling:
  (Iso.Iso<Bool,Bool,Bool,Bool,Fixture.original_span(),Fixture.renamed_span()>)

law fixture_relabeled_original_ids:
  for proof: Fixture.FixedOriginalEndpoints()
  (Empty)

law fixture_singleton_realization:
  for -H: Data
  for +witness: H
  (ImplRealization.Valid<Bool,Fixture.raw_singleton(H),Fixture.constant(Unit,False{}),Fixture.singleton_map(H)>)

law fixture_singleton_admitted:
  for -H: Data
  for +witness: H
  (ImplArrow.Valid(Bool,Fixture.singleton(H)))

law fixture_duplicate_equal:
  (ImplArrow.Same(Bool,Fixture.singleton(Unit),Fixture.singleton(Bool)))

law fixture_duplicate_raw_different:
  for same: {Fixture.singleton(Unit) == Fixture.singleton(Bool) : ImplArrow.Code<Bool>}
  (Empty)

law fixture_parallel_admitted:
  (ImplArrow.Valid(Bool,Fixture.parallel()))

law fixture_collapse_rejected:
  for valid: ImplRealization.Valid<Bool,Fixture.raw_parallel(),Fixture.constant(Unit,False{}),Fixture.collapse()>
  (Empty)

law fixture_missed_key_rejected:
  for valid: ImplRealization.Valid<Bool,Fixture.raw_singleton(Unit),Fixture.constant(Bool,False{}),Fixture.missing_map()>
  (Empty)

law fixture_arbitrary_original:
  for -H: Data
  (ImplArrow.Valid(Bool,ImplOriginal.code(Bool,Fixture.point(False{}),Fixture.point(False{}),H,Fixture.original_constant(H))))

law fixture_empty_original:
  (ImplArrow.Valid(Bool,ImplOriginal.code(Bool,Fixture.point(False{}),Fixture.point(False{}),Empty,Fixture.original_constant(Empty))))

law fixture_infinite_original:
  (ImplArrow.Valid(Bool,ImplOriginal.code(Bool,Fixture.point(False{}),Fixture.point(False{}),Nat,Fixture.original_constant(Nat))))

law isolatedfixture_shape_valid:
  (BindingGraph.ShapeValid(Bool,Unit,Isolated.shape()))

law isolatedfixture_vertex_valid:
  for +moved: Bool
  for +n: Bool
  (OriginalVertex.Valid(Bool,Isolated.vertex(moved,n)))

law isolatedfixture_points_differ:
  for same: OriginalVertex.SameExtent(Bool,Fixture.point(False{}),Fixture.point(True{}))
  (Empty)

law isolatedfixture_admitted:
  for +moved: Bool
  (ImplBinding.Valid(Bool,Bool,Unit,Isolated.shape(),Isolated.code(moved)))

law isolatedfixture_full:
  for +moved: Bool
  (ImplBinding.Binding<Bool,Bool,Unit,Isolated.shape()>)

law isolatedfixture_isolated_rejected:
  for same: ImplBinding.Same(Bool,Bool,Unit,Isolated.code(False{}),Isolated.code(True{}))
  (Empty)

law isolatedfixture_arrows_equal:
  (Equality.Same(Unit,ImplArrow.Code<Bool>,ImplArrow.Same(Bool),BindingGraph.edge_code(Bool,Unit,OriginalVertex.Code<Bool>,ImplArrow.Code<Bool>,Isolated.code(False{})),BindingGraph.edge_code(Bool,Unit,OriginalVertex.Code<Bool>,ImplArrow.Code<Bool>,Isolated.code(True{}))))

law isolatedfixture_duplicate_admitted:
  for -H: Data
  for +support: H
  (ImplBinding.Valid(Bool,Bool,Unit,Isolated.shape(),Isolated.duplicate(H)))

law isolatedfixture_duplicate_equal:
  (ImplBinding.Same(Bool,Bool,Unit,Isolated.duplicate(Unit),Isolated.duplicate(Bool)))

law isolatedfixture_duplicate_raw_different:
  for same: BindingGraph.Same(Bool,Unit,OriginalVertex.Code<Bool>,ImplArrow.Code<Bool>,Isolated.duplicate(Unit),Isolated.duplicate(Bool))
  (Empty)

law observations:
  ({Comparison.main() == [1n,0n,1n,0n,0n,0n,0n,1n] : List<&2,Nat>})
