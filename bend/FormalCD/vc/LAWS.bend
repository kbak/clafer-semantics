import Base
import ../../DPGraph/admitted/Span.bend as Ends
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as AmbientBinding
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/bagkeys/Fiber.bend as Fiber
import ../../DPGraph/family/Family.bend as Family
import ../../DPGraph/inclusion/Ambient.bend as AmbientIdentity
import ../../DPGraph/inclusion/Inclusion.bend as Inclusion
import ../../DPGraph/interpretation/Concrete.bend as Concrete
import ../../DPGraph/interpretation/Packet.bend as Edge
import ../../DPGraph/interpretation/Witness.bend as Witness
import ../../DPGraph/multiplicity/Meaning.bend as Multiplicity
import ../../DPGraph/navigation/One.bend as One
import ../../DPGraph/navigation/OneSpan.bend as OneSpan
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Span.bend as Span
import ../../DPGraph/support/Core.bend as Key
import ../integer/Fixture.bend as Integer
import ../integer/Integer.bend as Z
import ../integer/Order.bend as Order
import ../integer/Realization.bend as Realization
import ../integer/Singleton.bend as Singleton
import ../vocabulary/Code.bend as VocabularyCode
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/Meaning.bend as Restriction
import ./AmbientWitness.bend as AmbientWitness
import ./Candidate.bend as Candidate
import ./Equivalence.bend as Equivalence
import ./Extraction.bend as Extraction
import ./Fixture.bend as Fixture
import ./FixtureBase.bend as BaseFixture
import ./FixtureDeclarations.bend as FixtureDeclarations
import ./FixtureExtraction.bend as FixtureExtraction
import ./FixtureModel.bend as FixtureModel
import ./FixtureNavigation.bend as FixtureNavigation
import ./FixtureSatisfaction.bend as Satisfaction
import ./Graph.bend as Carrier
import ./Guarded.bend as Guarded
import ./Inherited.bend as Inherited
import ./Interpretation.bend as Interpretation
import ./Meaning.bend as Meaning
import ./Observation.bend as Observation
import ./ObservationMeaning.bend as ObservationMeaning
import ./Packet.bend as Packet
import ./Raw.bend as VC
import ./Shape.bend as Shape
import ./Value.bend as Value
import ./Vocabulary.bend as Vocabulary

law checker_sound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for yes: {Candidate.check(served,display,ecu) == True{} : Bool}
  (Satisfaction.Satisfies(served,display,ecu))

law checker_complete:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: VC.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu))
  ({Candidate.check(served,display,ecu) == True{} : Bool})

law shape_valid:
  (Graph.ShapeValid(Shape.Node,Shape.Edge,Shape.shape()))

law graph_valid:
  (Graph.ShapeValid(Shape.Node,Carrier.Edge,Carrier.shape()))

law graph_binding_valid:
  (Graph.Valid(Shape.Node,Shape.Edge,Shape.Node,Carrier.Edge,Shape.shape(),Carrier.shape(),Carrier.binding()))

law vocabulary_signature:
  (Diagram.Signature<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),Extension.shape(Vocabulary.Extra,Vocabulary.vertices,Vocabulary.edges,Vocabulary.extra())>)

law vocabulary_valid:
  (VocabularyCode.Valid<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),Extension.shape(Vocabulary.Extra,Vocabulary.vertices,Vocabulary.edges,Vocabulary.extra()),Extension.include(Vocabulary.Extra),Vocabulary.code()>)

law vocabulary_formula_valid:
  (Formula.Valid(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),Extension.shape(Vocabulary.Extra,Vocabulary.vertices,Vocabulary.edges,Vocabulary.extra()),Shape.Node,Carrier.Edge,Carrier.shape(),Vocabulary.formula()))

law packet_valid:
  for -U: Data
  for +p: Packet.Code<U>
  (Graph.Valid(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,Shape.shape(),AmbientBinding.shape(U),Packet.binding(U,p)))

law packet_admitted:
  for -U: Data
  for +p: Packet.Code<U>
  for proof: Packet.Admitted(U,p)
  (AmbientBinding.Valid(U,Shape.Node,Shape.Edge,Shape.shape(),Packet.binding(U,p)))

law inherited_decoded:
  for -A: Data
  for -C: Data
  for -B: Data
  for -H: Data
  for -V: Data
  for +c: Inherited.Code<A,C,B,H,V>
  for -v: V
  for -n: Z.Integer
  for at: Fn.At(V,Z.Integer,Inherited.link_value(A,C,B,H,V,c),v,n)
  (Inherited.Decoded(A,C,B,H,V,c,v,n))

law inherited_decoded_at:
  for -A: Data
  for -C: Data
  for -B: Data
  for -H: Data
  for -V: Data
  for +c: Inherited.Code<A,C,B,H,V>
  for -v: V
  for -n: Z.Integer
  for at: Inherited.Decoded(A,C,B,H,V,c,v,n)
  (Fn.At(V,Z.Integer,Inherited.link_value(A,C,B,H,V,c),v,n))

law inherited_cast_source:
  for -A: Data
  for -C: Data
  for -B: Data
  for -H: Data
  for -V: Data
  for +c: Inherited.Code<A,C,B,H,V>
  for -a: A
  for -b: A
  for same: {a == b : A}
  for -n: Z.Integer
  for witness: Inherited.Witness<A,C,B,H,V,c,a,n>
  (Inherited.Witness<A,C,B,H,V,c,b,n>)

law value_values:
  for -U: Data
  for -A: Data
  for -C: Data
  for -B: Data
  for -H: Data
  for -V: Data
  for -I: Data
  for -J: Data
  for +c: Inherited.Code<A,C,B,H,V>
  for +ik: Fn.Code<H,I>
  for +vk: Fn.Code<V,J>
  for +fa: Fn.Code<A,U>
  for +fc: Fn.Code<C,U>
  for inputs: Value.Inputs<U,A,C,B,H,V,I,J,c,ik,vk,fa,fc>
  (Inherited.Values(A,C,B,H,V,c))

law guarded_forward:
  for -D: Data
  for -E: Data
  for -C: Data
  for -B: Data
  for -S: Data
  for -HD: Data
  for -HE: Data
  for -V: Data
  for +q: Span.Code<D,E,S>
  for +display: Inherited.Code<D,C,B,HD,V>
  for +ecu: Inherited.Code<E,C,B,HE,V>
  for display_values: Inherited.Values(D,C,B,HD,V,display)
  for ecu_values: Inherited.Values(E,C,B,HE,V,ecu)
  for comparison: VC.LinkComparison(D,E,C,B,S,HD,HE,V,q,display,ecu)
  (Guarded.Comparison(D,E,C,B,S,HD,HE,V,q,display,ecu))

law guarded_backward:
  for -D: Data
  for -E: Data
  for -C: Data
  for -B: Data
  for -S: Data
  for -HD: Data
  for -HE: Data
  for -V: Data
  for +q: Span.Code<D,E,S>
  for +display: Inherited.Code<D,C,B,HD,V>
  for +ecu: Inherited.Code<E,C,B,HE,V>
  for valid: Span.Valid(D,E,S,q)
  for comparison: Guarded.Comparison(D,E,C,B,S,HD,HE,V,q,display,ecu)
  (VC.LinkComparison(D,E,C,B,S,HD,HE,V,q,display,ecu))

law meaning_introduce:
  for -U: Data
  for +r: Realization.Code<U>
  for +p: Packet.Code<U>
  for admission: Packet.Admitted(U,p)
  for proof: VC.Meaning(U,r,p)
  (Meaning.Meaning(U,r,Packet.binding(U,p)))

law meaning_transport:
  for -U: Data
  for +r: Realization.Code<U>
  for +binding: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>
  for +next: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>
  for same: Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>,binding,next)
  for proof: Meaning.Meaning(U,r,binding)
  (Meaning.Meaning(U,r,next))

law meaning_retain:
  for -U: Data
  for +r: Realization.Code<U>
  for +binding: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>
  for proof: Meaning.Meaning(U,r,binding)
  (Meaning.Retained<U,r,binding>)

law interpretation_interpretation:
  for -U: Data
  for +r: Realization.Code<U>
  for valid: Realization.Valid(U,r)
  (Semantics.Interpretation<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),Vertex.Code<U>,Arrow.Code<U>>)

law interpretation_builtin_forward:
  for -U: Data
  for +r: Realization.Code<U>
  for +p: Builtin.Symbol
  for +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>
  for proof: Interpretation.meaning(U,r,Inl{p},binding)
  (Concrete.Meaning(U,p,binding))

law interpretation_builtin_backward:
  for -U: Data
  for +r: Realization.Code<U>
  for +p: Builtin.Symbol
  for +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>
  for proof: Concrete.Meaning(U,p,binding)
  (Interpretation.meaning(U,r,Inl{p},binding))

law interpretation_restricted_forward:
  for -U: Data
  for +r: Realization.Code<U>
  for +p: Builtin.Symbol
  for +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>
  for proof: Restriction.Restricted<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),Extension.include(Vocabulary.Extra),Vertex.Code<U>,Arrow.Code<U>,Vocabulary.code(),Interpretation.meaning(U,r),p,binding>
  (Concrete.Meaning(U,p,binding))

law interpretation_restricted_backward:
  for -U: Data
  for +r: Realization.Code<U>
  for +p: Builtin.Symbol
  for +binding: Graph.Code<Arity.vertices(p),Arity.edges(p),Vertex.Code<U>,Arrow.Code<U>>
  for proof: Concrete.Meaning(U,p,binding)
  (Restriction.Restricted<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),Extension.include(Vocabulary.Extra),Vertex.Code<U>,Arrow.Code<U>,Vocabulary.code(),Interpretation.meaning(U,r),p,binding>)

law interpretation_satisfies_forward:
  for -U: Data
  for -V: Data
  for -E: Data
  for +r: Realization.Code<U>
  for +binding: Graph.Code<Shape.Node,Shape.Edge,V,E>
  for +model: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>
  for proof: Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),V,E,Vertex.Code<U>,Arrow.Code<U>,Interpretation.meaning(U,r),Inr{Vocabulary.VC{}},binding,model)
  (Meaning.Meaning(U,r,Graph.compose(Shape.Node,Shape.Edge,V,E,Vertex.Code<U>,Arrow.Code<U>,binding,model)))

law interpretation_satisfies_backward:
  for -U: Data
  for -V: Data
  for -E: Data
  for +r: Realization.Code<U>
  for +binding: Graph.Code<Shape.Node,Shape.Edge,V,E>
  for +model: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>
  for proof: Meaning.Meaning(U,r,Graph.compose(Shape.Node,Shape.Edge,V,E,Vertex.Code<U>,Arrow.Code<U>,binding,model))
  (Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),V,E,Vertex.Code<U>,Arrow.Code<U>,Interpretation.meaning(U,r),Inr{Vocabulary.VC{}},binding,model))

law fixturebase_admitted:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Packet.Admitted(Integer.Object,BaseFixture.packet(served,display,ecu)))

law fixturebase_wide_admitted:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Packet.Admitted(Integer.Object,BaseFixture.wide_packet(served,display,ecu)))

law fixturenavigation_witness:
  for +b: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for +a: Vertex.Box<Unit>
  (Inherited.Witness<Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,FixtureNavigation.code(b,display,ecu),a,BaseFixture.pick(display,ecu,b)>)

law fixturenavigation_unique:
  for +b: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for -a: Vertex.Box<Unit>
  for +n: Z.Integer
  for w: Inherited.Witness<Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,FixtureNavigation.code(b,display,ecu),a,n>
  ({n == BaseFixture.pick(display,ecu,b) : Z.Integer})

law fixturenavigation_value:
  for +b: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for +a: Vertex.Box<Unit>
  (Inherited.Value<Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,FixtureNavigation.code(b,display,ecu),a>)

law fixturedeclarations_inclusion:
  for +b: Bool
  (Inclusion.Inclusion(Integer.Object,Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Unit>,Vertex.Box<Unit>, Arrow.wrap_span(Vertex.Box<Unit>,Vertex.Box<Bool>,Unit,BaseFixture.inclusion(b)),Arrow.wrap_key(Unit,Unit,Fn.identity(Unit)), Vertex.embedding(Integer.Object,BaseFixture.view(b)),Vertex.embedding(Integer.Object,BaseFixture.component())))

law fixturedeclarations_version:
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Multiplicity.TargetMultiplicity(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Bool>,Vertex.Box<Bool>, Arrow.wrap_span(Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Bool,BaseFixture.version(display,ecu)),Arrow.wrap_key(Bool,Bool,Fn.identity(Bool)),One.range()))

law fixturedeclarations_inputs:
  for +b: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Value.Inputs<Integer.Object,Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Unit>,Vertex.Box<Bool>, FixtureNavigation.code(b,display,ecu),Arrow.wrap_key(Unit,Unit,Fn.identity(Unit)),Arrow.wrap_key(Bool,Bool,Fn.identity(Bool)), Vertex.embedding(Integer.Object,BaseFixture.view(b)),Vertex.embedding(Integer.Object,BaseFixture.component())>)

law fixturedeclarations_normalized:
  for +b: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for +a: Vertex.Box<Unit>
  (Inherited.Value<Vertex.Box<Unit>,Vertex.Box<Bool>,Vertex.Box<Z.Integer>,Vertex.Box<Unit>,Vertex.Box<Bool>,FixtureNavigation.code(b,display,ecu),a>)

law fixturedeclarations_observed_value:
  for +b: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  ({FixtureDeclarations.observed(b,display,ecu) == BaseFixture.pick(display,ecu,b) : Z.Integer})

law fixturemodel_valid:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Graph.Valid(Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Carrier.shape(),AmbientBinding.shape(Integer.Object),FixtureModel.model(served,display,ecu)))

law fixturemodel_admitted:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (AmbientBinding.Valid(Integer.Object,Shape.Node,Carrier.Edge,Carrier.shape(),FixtureModel.model(served,display,ecu)))

law fixturemodel_bound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Graph.Same(Shape.Node,Shape.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>, Graph.compose(Shape.Node,Shape.Edge,Shape.Node,Carrier.Edge,Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>,Carrier.binding(),FixtureModel.model(served,display,ecu)),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu))))

law fixture_comparison:
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: Order.Leq(ecu,display)
  (VC.Comparison(Integer.Object,Integer.realization(),BaseFixture.packet(True{},display,ecu)))

law fixture_served_meaning:
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: Order.Leq(ecu,display)
  (VC.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(True{},display,ecu)))

law fixture_served_value:
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: VC.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(True{},display,ecu))
  (Order.Leq(ecu,display))

law fixture_unserved:
  for +display: Z.Integer
  for +ecu: Z.Integer
  (VC.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(False{},display,ecu)))

law fixture_wrong_domain:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: VC.Meaning(Integer.Object,Integer.realization(),BaseFixture.wide_packet(served,display,ecu))
  (Empty)

law fixture_accepted_sound:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for yes: {Fixture.accepted(served,display,ecu) == True{} : Bool}
  (VC.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu)))

law fixture_accepted_complete:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: VC.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu))
  ({Fixture.accepted(served,display,ecu) == True{} : Bool})

law fixturesatisfaction_satisfies:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: VC.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu))
  (Satisfaction.Satisfies(served,display,ecu))

law fixturesatisfaction_interpretation:
  (Semantics.Interpretation<Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),Vertex.Code<Integer.Object>,Arrow.Code<Integer.Object>>)

law fixturesatisfaction_greater:
  (Satisfaction.Satisfies(True{},Z.Nonnegative{9n},Z.Nonnegative{7n}))

law fixturesatisfaction_equal:
  (Satisfaction.Satisfies(True{},Z.Nonnegative{7n},Z.Nonnegative{7n}))

law fixturesatisfaction_negative:
  (Satisfaction.Satisfies(True{},Z.Negative{1n},Z.Negative{4n}))

law fixturesatisfaction_crossing:
  (Satisfaction.Satisfies(True{},Z.Nonnegative{0n},Z.Negative{0n}))

law fixturesatisfaction_unserved:
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Satisfaction.Satisfies(False{},display,ecu))

law fixturesatisfaction_lower_raw:
  for proof: VC.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(True{},Z.Nonnegative{7n},Z.Nonnegative{9n}))
  (Empty)

law fixturesatisfaction_negative_lower_raw:
  for proof: VC.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(True{},Z.Negative{4n},Z.Negative{1n}))
  (Empty)

law observation_equal:
  for -U: Data
  for +b: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>
  for +c: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>
  for copies: Observation.Copies<U,b,c>
  (Observation.Equal(U,b,c))

law observation_packets:
  for -U: Data
  for +p: Packet.Code<U>
  for +q: Packet.Code<U>
  for copies: Observation.Copies<U,Packet.binding(U,p),Packet.binding(U,q)>
  ({Observation.packet(U,p) == Observation.packet(U,q) : Observation.Code<U>})

law observationmeaning_forward:
  for -U: Data
  for +r: Realization.Code<U>
  for +p: Packet.Code<U>
  for reflection: ObservationMeaning.Reflection(U,p)
  for proof: VC.Meaning(U,r,p)
  (ObservationMeaning.Meaning(U,r,Observation.packet(U,p)))

law observationmeaning_backward:
  for -U: Data
  for +r: Realization.Code<U>
  for +p: Packet.Code<U>
  for proof: ObservationMeaning.Meaning(U,r,Observation.packet(U,p))
  (VC.Meaning(U,r,p))

law observationmeaning_transport:
  for -U: Data
  for +r: Realization.Code<U>
  for -p: Observation.Code<U>
  for -q: Observation.Code<U>
  for same: {p == q : Observation.Code<U>}
  for proof: ObservationMeaning.Meaning(U,r,p)
  (ObservationMeaning.Meaning(U,r,q))

law ambientwitness_forward:
  for -U: Data
  for -A: Data
  for -C: Data
  for -B: Data
  for -H: Data
  for -V: Data
  for +inc: Span.Code<A,C,H>
  for +ver: Span.Code<C,B,V>
  for +fa: Fn.Code<A,U>
  for +fc: Fn.Code<C,U>
  for +fb: Fn.Code<B,U>
  for +decode: Fn.Code<U,Z.Integer>
  for -a: A
  for -n: Z.Integer
  for witness: Inherited.Witness<A,C,B,H,V,AmbientWitness.typed(U,A,C,B,H,V,inc,ver,fb,decode),a,n>
  (AmbientWitness.At(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,n))

law ambientwitness_backward:
  for -U: Data
  for -A: Data
  for -C: Data
  for -B: Data
  for -H: Data
  for -V: Data
  for +inc: Span.Code<A,C,H>
  for +ver: Span.Code<C,B,V>
  for +fa: Fn.Code<A,U>
  for +fc: Fn.Code<C,U>
  for +fb: Fn.Code<B,U>
  for +decode: Fn.Code<U,Z.Integer>
  for +a: A
  for -n: Z.Integer
  for reflection: AmbientWitness.Reflection<U,A,C,B,H,V,inc,ver,fa,fc>
  for witness: AmbientWitness.At(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,n)
  (Inherited.Witness<A,C,B,H,V,AmbientWitness.typed(U,A,C,B,H,V,inc,ver,fb,decode),a,n>)

law ambientwitness_reflect_source:
  for -U: Data
  for -A: Data
  for -C: Data
  for -B: Data
  for -H: Data
  for -V: Data
  for +inc: Span.Code<A,C,H>
  for +ver: Span.Code<C,B,V>
  for +fa: Fn.Code<A,U>
  for +fc: Fn.Code<C,U>
  for +fb: Fn.Code<B,U>
  for +decode: Fn.Code<U,Z.Integer>
  for -a: A
  for +actual: A
  for +same: {actual == a : A}
  for -n: Z.Integer
  for reflection: AmbientWitness.Reflection<U,A,C,B,H,V,inc,ver,fa,fc>
  for witness: AmbientWitness.At(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,n)
  (Inherited.Witness<A,C,B,H,V,AmbientWitness.typed(U,A,C,B,H,V,inc,ver,fb,decode),a,n>)

law equivalence_forward:
  for -U: Data
  for +r: Realization.Code<U>
  for +p: Packet.Code<U>
  for inputs: Equivalence.Inputs(U,r,p)
  for proof: VC.Meaning(U,r,p)
  (Equivalence.Guarded(U,r,p))

law equivalence_backward:
  for -U: Data
  for +r: Realization.Code<U>
  for +p: Packet.Code<U>
  for valid: Span.Valid(VC.Carrier(U,p,Shape.Display{}),VC.Carrier(U,p,Shape.ECU{}),VC.Head(U,p,Shape.Server{}),VC.span(U,p,Shape.Server{}))
  for proof: Equivalence.Guarded(U,r,p)
  (VC.Meaning(U,r,p))

law extraction_fixed:
  for -U: Data
  for +r: Realization.Code<U>
  for +p: Packet.Code<U>
  for admission: Packet.Admitted(U,p)
  for reflection: ObservationMeaning.Reflection(U,p)
  for proof: VC.Meaning(U,r,p)
  (Extraction.Certificate<U,r,Packet.binding(U,p)>)

law extraction_meaning:
  for -U: Data
  for +r: Realization.Code<U>
  for +binding: Graph.Code<Shape.Node,Shape.Edge,Vertex.Code<U>,Arrow.Code<U>>
  for certificate: Extraction.Certificate<U,r,binding>
  (Meaning.Meaning(U,r,binding))

law extraction_raw:
  for -U: Data
  for +r: Realization.Code<U>
  for +p: Packet.Code<U>
  for certificate: Extraction.Certificate<U,r,Packet.binding(U,p)>
  (VC.Meaning(U,r,p))

law extraction_guarded:
  for -U: Data
  for +r: Realization.Code<U>
  for +p: Packet.Code<U>
  for inputs: Equivalence.Inputs(U,r,p)
  for certificate: Extraction.Certificate<U,r,Packet.binding(U,p)>
  (Equivalence.Guarded(U,r,p))

law extraction_of_guarded:
  for -U: Data
  for +r: Realization.Code<U>
  for +p: Packet.Code<U>
  for admission: Packet.Admitted(U,p)
  for reflection: ObservationMeaning.Reflection(U,p)
  for server: Span.Valid(VC.Carrier(U,p,Shape.Display{}),VC.Carrier(U,p,Shape.ECU{}),VC.Head(U,p,Shape.Server{}),VC.span(U,p,Shape.Server{}))
  for proof: Equivalence.Guarded(U,r,p)
  (Extraction.Certificate<U,r,Packet.binding(U,p)>)

law extraction_satisfies:
  for -U: Data
  for -V: Data
  for -E: Data
  for +r: Realization.Code<U>
  for +binding: Graph.Code<Shape.Node,Shape.Edge,V,E>
  for +model: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>
  for certificate: Extraction.Certificate<U,r,Graph.compose(Shape.Node,Shape.Edge,V,E,Vertex.Code<U>,Arrow.Code<U>,binding,model)>
  (Semantics.CodeSatisfies(Vocabulary.Symbol(),Extension.vertices(Vocabulary.Extra,Vocabulary.vertices),Extension.edges(Vocabulary.Extra,Vocabulary.edges),V,E,Vertex.Code<U>,Arrow.Code<U>,Interpretation.meaning(U,r),Inr{Vocabulary.VC{}},binding,model))

law fixtureextraction_reflection:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  (ObservationMeaning.Reflection(Integer.Object,BaseFixture.packet(served,display,ecu)))

law fixtureextraction_certificate:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for yes: {Fixture.accepted(served,display,ecu) == True{} : Bool}
  (Extraction.Certificate<Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu))>)

law fixtureextraction_recovered:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: Extraction.Certificate<Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu))>
  (VC.Meaning(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu)))

law fixtureextraction_guarded:
  for +served: Bool
  for +display: Z.Integer
  for +ecu: Z.Integer
  for proof: Extraction.Certificate<Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(served,display,ecu))>
  (Equivalence.Guarded(Integer.Object,Integer.realization(),BaseFixture.packet(served,display,ecu)))

law fixtureextraction_served:
  (Extraction.Certificate<Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(True{},Z.Nonnegative{9n},Z.Nonnegative{7n}))>)

law fixtureextraction_unserved:
  for +display: Z.Integer
  for +ecu: Z.Integer
  (Extraction.Certificate<Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(False{},display,ecu))>)

law fixtureextraction_lower_rejected:
  for proof: Extraction.Certificate<Integer.Object,Integer.realization(),Packet.binding(Integer.Object,BaseFixture.packet(True{},Z.Nonnegative{7n},Z.Nonnegative{9n}))>
  (Empty)

law observations:
  ({Candidate.main() == [1n,1n,0n,1n,0n,1n,0n,1n] : List<&2,Nat>})
