import Base
import ./Binding.bend as Binding
import ./Fragment.bend as Fragment
import ./Navigation.bend as Navigation
import ./Compare.bend as Compare
import ./Candidate.bend as Candidate
import ./Fixture.bend as Fixture
import ./Comparison.bend as Comparison
import ../constraint_support/Support.bend as Support
import ../constraint_support/Resolution.bend as Resolution
import ../constraint_support/Widen.bend as Widen
import ../constraint_typing/Constraint.bend as Constraint
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../validity/WellFormed.bend as WellFormed
import ../../FormalCD/integer/Integer.bend as Z
import ../../FormalCD/integer/Order.bend as Order
import ../../FormalCD/integer/Realization.bend as R
import ../../FormalCD/integer/Singleton.bend as Singleton
import ../../FormalCD/integer/Result.bend as Result
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/ambient/Arrow.bend as Arrow
import ../../DPGraph/ambient/Binding.bend as AmbientBinding
import ../../DPGraph/navigation/Image.bend as Image
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Vocabulary.bend as Bounds

# SoSyM D.3–D.4, §5.3, §5.5 and Appendix 6 (PDF p.34):
# integer extraction support bindings, widening subset preservation,
# predicate-level extraction bridge, 1..1 navigation singletons,
# Appendix 6 resolved fragment and comparison semantics, concrete
# unbounded integer witnesses, single-site Q7 mutation gate, and
# executable observation agreement.

# ============================================================================
# Section 1: Semantic Support Bindings & Integer Extraction (Binding.bend)
# ============================================================================

# [proof->req~clafer-integer-extraction~1]
law binding_graph_valid:
  for +s: Support.Support
  for -U: Data
  for +m: Binding.ModelCode<s,U>
  (Graph.Valid(Support.Vertex(s),Support.Edge(s),Vertex.Code<U>,Arrow.Code<U>,
    Support.shape(s),AmbientBinding.shape(U),Binding.to_graph_code(s,U,m)))

# [proof->req~clafer-integer-extraction~1]
law binding_to_ambient:
  for +s: Support.Support
  for -U: Data
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s,U>
  for b: Binding.IntegerBinding<s,U,r,m>
  (AmbientBinding.Valid(U,Support.Vertex(s),Support.Edge(s),Support.shape(s),Binding.to_graph_code(s,U,m)))

# [proof->req~clafer-integer-extraction~1]
law binding_widen_subset:
  for +s: Support.Support
  for -U: Data
  for +m: Binding.ModelCode<s,U>
  for +x: Support.Vertex(s)
  for +y: Support.Vertex(s)
  for +w: Widen.Widen<s,x,y>
  for supply: Binding.WidenSupply(s,U,m,Binding.widen_steps(s,x,y,w))
  (Vertex.Subset(U,Binding.obj_at(s,U,m,x),Binding.obj_at(s,U,m,y)))

# [proof->req~clafer-integer-extraction~1]
law binding_singleton_defined:
  for +s: Support.Support
  for -U: Data
  for +r: R.Code<U>
  for +m: Binding.ModelCode<s,U>
  for b: Binding.IntegerBinding<s,U,r,m>
  for +v: Support.Vertex(s)
  for hint: {Support.is_integer(s,v) == True{} : Bool}
  for +x: U
  for hx: Vertex.Contains(U,Binding.obj_at(s,U,m,v),x)
  (&n: Z.Integer -> (Fn.At(U,Z.Integer,R.decoding(U,r),x,n) &
    Result.Valid(U,r,Singleton.singleton(U,x),Some{n})))

# ============================================================================
# Section 2: Predicate Extraction Bridge & 1..1 Navigation (Navigation.bend)
# ============================================================================

# [proof->req~clafer-integer-extraction~1]
law pred_result_of_vertex:
  for -U: Data
  for +r: R.Code<U>
  for +values: Vertex.Code<U>
  for enc_live: Fn.Realizes(Z.Integer,U,R.encoding(U,r))
  for val_live1: Fn.Realizes(Vertex.Carrier(U,values),U,Vertex.embedding(U,values))
  for val_live2: Fn.Realizes(Vertex.Carrier(U,values),U,Vertex.embedding(U,values))
  for +res: Maybe<&2,Z.Integer>
  for valid: Result.Valid(U,r,values,res)
  (Navigation.PredResult(U,r,x => Vertex.Contains(U,values,x),res))

# [proof->req~clafer-integer-extraction~1]
law pred_result_to_vertex:
  for -U: Data
  for +r: R.Code<U>
  for +values: Vertex.Code<U>
  for enc_live: Fn.Realizes(Z.Integer,U,R.encoding(U,r))
  for val_live1: Fn.Realizes(Vertex.Carrier(U,values),U,Vertex.embedding(U,values))
  for val_live2: Fn.Realizes(Vertex.Carrier(U,values),U,Vertex.embedding(U,values))
  for +res: Maybe<&2,Z.Integer>
  for valid: Navigation.PredResult(U,r,x => Vertex.Contains(U,values,x),res)
  (Result.Valid(U,r,values,res))

# [proof->req~clafer-version-navigation~1]
law navigation_singleton_of_one:
  for -U: Data
  for +a: Arrow.Code<U>
  for valid: Arrow.Valid(U,a)
  for one: Navigation.ArrowTargetOne(U,a)
  for +u: U
  for hu: Vertex.Contains(U,Arrow.source(U,a),u)
  (&y: U -> (Vertex.Contains(U,Arrow.target(U,a),y) &
    Navigation.SamePred(U,z => Navigation.ArrowImage(U,a,Image.Singleton(U,u),z),z => {y == z : U})))

# ============================================================================
# Section 3: Appendix 6 Fragment, Support & Typed Constraint (Fragment.bend)
# ============================================================================

# [proof->req~clafer-version-navigation~1]
law fragment_well_formed:
  (WellFormed.WellFormed<Fragment.fragment()>)

# [proof->req~clafer-version-navigation~1]
law fragment_default_multiplicities:
  ({Syntax.effective_multiplicity(Syntax.multiplicity(Fragment.version_decl())) == Defaults.one() : Bounds.Range} &
   {Syntax.effective_multiplicity(Syntax.multiplicity(Fragment.server_decl())) == Defaults.one() : Bounds.Range})

# [proof->req~clafer-version-navigation~1]
law fragment_support_resolved:
  (Resolution.Resolved<Fragment.fragment(),Fragment.support()>)

# [proof->req~clafer-version-navigation~1]
law fragment_constraint_input:
  (Constraint.Input<Fragment.fragment(),Fragment.constraint(),Fragment.boundary()>)

# ============================================================================
# Section 4: Order, Version/Server Navigation & Comparison (Navigation/Compare)
# ============================================================================

# [proof->req~clafer-version-navigation~1]
law not_lt_eq_le:
  for +d: Z.Integer
  for +e: Z.Integer
  ({Bool.not(Compare.int_lt(d,e)) == Order.compare(e,d) : Bool})

# [proof->req~clafer-version-navigation~1]
law version_singleton:
  for -U: Data
  for +r: R.Code<U>
  for +m: Binding.ModelCode<Fragment.support(),U>
  for model: Navigation.Model<U,r,m>
  for +x: U
  for hx: Vertex.Contains(U,Binding.obj_at(Fragment.support(),U,m,Fragment.v_comp()),x)
  (&y: U -> (Vertex.Contains(U,Binding.obj_at(Fragment.support(),U,m,Fragment.v_int()),y) &
    Navigation.SamePred(U,z => Navigation.version_objects(U,m,w => {x == w : U},z),z => {y == z : U})))

# [proof->req~clafer-version-navigation~1]
law server_singleton:
  for -U: Data
  for +r: R.Code<U>
  for +m: Binding.ModelCode<Fragment.support(),U>
  for model: Navigation.Model<U,r,m>
  for +d: U
  for hd: Vertex.Contains(U,Binding.obj_at(Fragment.support(),U,m,Fragment.v_display()),d)
  (&e: U -> (Vertex.Contains(U,Binding.obj_at(Fragment.support(),U,m,Fragment.v_ecu()),e) &
    Navigation.SamePred(U,z => Navigation.server_objects(U,m,w => {d == w : U},z),z => {e == z : U})))

# [proof->req~clafer-version-navigation~1]
law operands_defined:
  for -U: Data
  for +r: R.Code<U>
  for +m: Binding.ModelCode<Fragment.support(),U>
  for m_display1: Navigation.Model<U,r,m>
  for m_display2: Navigation.Model<U,r,m>
  for m_server1: Navigation.Model<U,r,m>
  for m_server2: Navigation.Model<U,r,m>
  for +d: U
  for hd: Vertex.Contains(U,Binding.obj_at(Fragment.support(),U,m,Fragment.v_display()),d)
  (Navigation.PredWellDefined(U,r,Navigation.display_version_objects(U,m,d)) &
   Navigation.PredWellDefined(U,r,Navigation.server_version_objects(U,m,d)))

# [proof->req~clafer-version-navigation~1]
law compare_versions_encoded:
  for -U: Data
  for +r: R.Code<U>
  for -displayP: U -> Type
  for -serverP: U -> Type
  for +d: Z.Integer
  for +e: Z.Integer
  for hd: Navigation.PredExtracts(U,r,displayP,d)
  for he: Navigation.PredExtracts(U,r,serverP,e)
  (Compare.CompareVersionsValid(U,r,displayP,serverP,Some{Order.compare(e,d)}))

# [proof->req~clafer-version-navigation~1]
law compare_versions_not_less:
  for -U: Data
  for +r: R.Code<U>
  for -displayP: U -> Type
  for -serverP: U -> Type
  for +d: Z.Integer
  for +e: Z.Integer
  for hd: Navigation.PredExtracts(U,r,displayP,d)
  for he: Navigation.PredExtracts(U,r,serverP,e)
  (Compare.CompareVersionsValid(U,r,displayP,serverP,Some{Bool.not(Compare.int_lt(d,e))}))

# [proof->req~clafer-version-navigation~1]
law compare_versions_unique:
  for -U: Data
  for +r: R.Code<U>
  for -displayP: U -> Type
  for -serverP: U -> Type
  for rv_display: R.Valid(U,r)
  for rv_server: R.Valid(U,r)
  for +r1: Maybe<&2,Bool>
  for +r2: Maybe<&2,Bool>
  for h1: Compare.CompareVersionsValid(U,r,displayP,serverP,r1)
  for h2: Compare.CompareVersionsValid(U,r,displayP,serverP,r2)
  ({r1 == r2 : Maybe<&2,Bool>})

# [proof->req~clafer-version-navigation~1]
law comparison_defined:
  for -U: Data
  for +r: R.Code<U>
  for +m: Binding.ModelCode<Fragment.support(),U>
  for m_display1: Navigation.Model<U,r,m>
  for m_display2: Navigation.Model<U,r,m>
  for m_server1: Navigation.Model<U,r,m>
  for m_server2: Navigation.Model<U,r,m>
  for +d: U
  for hd: Vertex.Contains(U,Binding.obj_at(Fragment.support(),U,m,Fragment.v_display()),d)
  (&res: Bool -> Compare.CompareVersionsValid(U,r,
    Navigation.display_version_objects(U,m,d),
    Navigation.server_version_objects(U,m,d),
    Some{res}))

# ============================================================================
# Section 5: Concrete Appendix 6 Fixture & Rejection Witnesses (Fixture.bend)
# ============================================================================

# [proof->req~clafer-version-navigation~1]
law fixture_comparison_value:
  for +e: Z.Integer
  for +d: Z.Integer
  (Navigation.Model<Fixture.U(),Fixture.integers(),Fixture.model_code(e,d)> &
   Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
     Navigation.display_version_objects(Fixture.U(),Fixture.model_code(e,d),Fixture.display_obj()),
     Navigation.server_version_objects(Fixture.U(),Fixture.model_code(e,d),Fixture.display_obj()),
     Some{Order.compare(e,d)}))

# [proof->req~clafer-version-navigation~1]
law fixture_greater_equal_lower:
  (Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
     Navigation.display_version_objects(Fixture.U(),Fixture.model_code(Z.Nonnegative{2n},Z.Nonnegative{3n}),Fixture.display_obj()),
     Navigation.server_version_objects(Fixture.U(),Fixture.model_code(Z.Nonnegative{2n},Z.Nonnegative{3n}),Fixture.display_obj()),
     Some{True{}}) &
   (Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
      Navigation.display_version_objects(Fixture.U(),Fixture.model_code(Z.Nonnegative{2n},Z.Nonnegative{2n}),Fixture.display_obj()),
      Navigation.server_version_objects(Fixture.U(),Fixture.model_code(Z.Nonnegative{2n},Z.Nonnegative{2n}),Fixture.display_obj()),
      Some{True{}}) &
    Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
      Navigation.display_version_objects(Fixture.U(),Fixture.model_code(Z.Nonnegative{3n},Z.Nonnegative{2n}),Fixture.display_obj()),
      Navigation.server_version_objects(Fixture.U(),Fixture.model_code(Z.Nonnegative{3n},Z.Nonnegative{2n}),Fixture.display_obj()),
      Some{False{}})))

# [proof->req~clafer-version-navigation~1]
law fixture_negative_unbounded:
  for +n: Z.Integer
  (Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
     Navigation.display_version_objects(Fixture.U(),Fixture.model_code(n,n),Fixture.display_obj()),
     Navigation.server_version_objects(Fixture.U(),Fixture.model_code(n,n),Fixture.display_obj()),
     Some{True{}}) &
   Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
     Navigation.display_version_objects(Fixture.U(),Fixture.model_code(Z.Negative{4n},Z.Negative{4n}),Fixture.display_obj()),
     Navigation.server_version_objects(Fixture.U(),Fixture.model_code(Z.Negative{4n},Z.Negative{4n}),Fixture.display_obj()),
     Some{True{}}))

# [proof->req~clafer-integer-extraction~1]
law fixture_display_rejections:
  for +e: Z.Integer
  for +d: Z.Integer
  (Navigation.PredResult(Fixture.U(),Fixture.integers(),Image.EmptySet(Fixture.U()),None{}) &
   (Navigation.PredResult(Fixture.U(),Fixture.integers(),
      Navigation.version_objects(Fixture.U(),Fixture.model_code(e,d),Image.EmptySet(Fixture.U())),None{}) &
    (Navigation.PredResult(Fixture.U(),Fixture.integers(),Fixture.TwoInts,None{}) &
     Navigation.PredResult(Fixture.U(),Fixture.integers(),Fixture.WrongAtom,None{}))))

# [proof->req~clafer-version-navigation~1]
law fixture_server_rejections:
  (Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
     Navigation.EncodedPred(Fixture.U(),Fixture.integers(),Z.Nonnegative{3n}),
     Image.EmptySet(Fixture.U()),None{}) &
   (Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
      Navigation.EncodedPred(Fixture.U(),Fixture.integers(),Z.Nonnegative{3n}),
      Fixture.TwoInts,None{}) &
    Compare.CompareVersionsValid(Fixture.U(),Fixture.integers(),
      Navigation.EncodedPred(Fixture.U(),Fixture.integers(),Z.Nonnegative{3n}),
      Fixture.WrongAtom,None{})))

# [proof->req~clafer-integer-extraction~1]
law fixture_forged_primitive_rejected:
  for +r: Resolution.Resolved<Fragment.fragment(),Fragment.bad_support()>
  (Empty)

# ============================================================================
# Section 6: Single-Site Q7 Mutation Gate & Executable Observations
# ============================================================================

# [proof->req~clafer-version-navigation~1]
law candidate_input_valid:
  (Constraint.Input<Fragment.fragment(),Candidate.selected_constraint(),Fragment.boundary()>)

# [proof->req~clafer-version-navigation~1]
law candidate_equal_agrees:
  ({Candidate.selected_compare(Z.Nonnegative{2n},Z.Nonnegative{2n}) == True{} : Bool})

# [proof->req~clafer-version-navigation~1]
law candidate_direction_exact:
  ({Candidate.selected_compare(Z.Nonnegative{3n},Z.Nonnegative{2n}) == True{} : Bool})

# [itest->req~clafer-integer-extraction~1]
law observations:
  ({Comparison.main() == [1n,1n,1n,0n,1n,0n,0n,0n,0n,0n,0n,0n,0n,1n,1n,1n] : List<&2,Nat>})
