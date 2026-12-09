import Base
import ../../DPGraph/restriction/Fixture.bend as Models
import ../../DPGraph/restriction/Model.bend as Model
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Finite.bend as Finite
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Semantics.bend as Semantics
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../structure/Arrow.bend as Arrow
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../structure/Raw.bend as Raw
import ../structure/Supported.bend as Supported
import ../vocabulary/Builtins.bend as Builtins
import ../vocabulary/Code.bend as Vocabulary
import ../vocabulary/Extension.bend as Extension
import ./Candidate.bend as Candidate
import ./Category.bend as Category
import ./Fixture.bend as Fixture
import ./FixtureCommon.bend as Common
import ./FixtureLift.bend as Lift
import ./Hom.bend as Hom
import ./Metadata.bend as Preservation
import ./NegativeFixture.bend as NegativeFixture
import ./Reduct.bend as Reduct
import ./LAWS.bend as Laws

# [proof->req~formalcd-morphisms~1]
def Laws.reduct_isolated():
  {==}

# [proof->req~formalcd-morphisms~1]
def Laws.candidate_whole_map():
  Graph.refl(Finite.Vertex,Bool,Finite.Vertex,Bool,Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.collapse(),Finite.swap()))

# [proof->req~formalcd-examples~1]
def Laws.noninjective():
  {==}

# [proof->req~formalcd-morphisms~1]
def Laws.metadata_identity(V,E,Id,metadata):
  Preservation.identity(V,E,Id,metadata)

# [proof->req~formalcd-morphisms~1]
def Laws.metadata_compose(V,E,W,F,U,G,Id,source,middle,target,first,second,f,g):
  Preservation.compose(V,E,W,F,U,G,Id,source,middle,target,first,second,f,g)

# [proof->req~formalcd-morphisms~1]
def Laws.hom_identity(S,A,R,arity,V,E,Id,source,P,metadata):
  Hom.identity(S,A,R,arity,V,E,Id,source,P,metadata)

# [proof->req~formalcd-morphisms~1]
def Laws.hom_compose(S,A,R,arity,V,E,W,F,U,G,Id,source,middle,target,P,Q,T,source_metadata,middle_metadata,target_metadata,f,g):
  Hom.compose(S,A,R,arity,V,E,W,F,U,G,Id,source,middle,target,P,Q,T,source_metadata,middle_metadata,target_metadata,f,g)

# [proof->req~formalcd-morphisms~1]
def Laws.hom_identity_between(S,A,R,arity,include,V,E,Id,registry,vocabulary,source):
  Hom.identity_between(S,A,R,arity,include,V,E,Id,registry,vocabulary,source)

# [proof->req~formalcd-morphisms~1]
def Laws.hom_compose_between(S,A,R,arity,include,V,E,W,F,U,G,Id,registry,vocabulary,source,middle,target,f,g):
  Hom.compose_between(S,A,R,arity,include,V,E,W,F,U,G,Id,registry,vocabulary,source,middle,target,f,g)

# [proof->req~formalcd-morphisms~1]
def Laws.category_refl(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f):
  Category.refl(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f)

# [proof->req~formalcd-morphisms~1]
def Laws.category_sym(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f,g,eq):
  Category.sym(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f,g,eq)

# [proof->req~formalcd-morphisms~1]
def Laws.category_trans(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f,g,h,fg,gh):
  Category.trans(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f,g,h,fg,gh)

# [proof->req~formalcd-morphisms~1]
def Laws.category_ext_map(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f,g,eq):
  Category.ext_map(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f,g,eq)

# [proof->req~formalcd-morphisms~1]
def Laws.category_ext_dp(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f,g,eq):
  Category.ext_dp(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f,g,eq)

# [proof->req~formalcd-morphisms~1]
def Laws.category_identity_left(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f):
  Category.identity_left(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f)

# [proof->req~formalcd-morphisms~1]
def Laws.category_identity_right(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f):
  Category.identity_right(S,A,R,arity,V,E,W,F,Id,source,P,sm,middle,Q,mm,f)

# [proof->req~formalcd-morphisms~1]
def Laws.category_associative(S,A,R,arity,V,E,W,F,U,G,X,Y,Id,source,P,sm,middle,Q,mm,target,T,tm,last,L,lm,f,g,h):
  Category.associative(S,A,R,arity,V,E,W,F,U,G,X,Y,Id,source,P,sm,middle,Q,mm,target,T,tm,last,L,lm,f,g,h)

# [proof->req~formalcd-morphisms~1]
def Laws.category_forget_identity(S,A,R,arity,V,E,Id,source,P,sm):
  Category.forget_identity(S,A,R,arity,V,E,Id,source,P,sm)

# [proof->req~formalcd-morphisms~1]
def Laws.category_forget_compose(S,A,R,arity,V,E,W,F,U,G,Id,source,P,sm,middle,Q,mm,target,T,tm,f,g):
  Category.forget_compose(S,A,R,arity,V,E,W,F,U,G,Id,source,P,sm,middle,Q,mm,target,T,tm,f,g)

# [proof->req~formalcd-morphisms~1]
def Laws.reduct_reduct(S,A,R,arity,V,E,W,F,U,G,Id,source,target,omega,P,Q,source_metadata,target_metadata,meaning,f,m):
  Reduct.reduct(S,A,R,arity,V,E,W,F,U,G,Id,source,target,omega,P,Q,source_metadata,target_metadata,meaning,f,m)

# [proof->req~formalcd-morphisms~1]
def Laws.reduct_interpreted(S,A,R,arity,V,E,W,F,U,G,Id,source,target,P,Q,source_metadata,target_metadata,f,interpretation,m):
  Reduct.interpreted(S,A,R,arity,V,E,W,F,U,G,Id,source,target,P,Q,source_metadata,target_metadata,f,interpretation,m)

# [proof->req~formalcd-morphisms~1]
def Laws.reduct_map(S,A,R,arity,V,E,W,F,U,G,Id,source,target,omega,P,Q,source_metadata,target_metadata,meaning,f,m):
  Reduct.map(S,A,R,arity,V,E,W,F,U,G,Id,source,target,omega,P,Q,source_metadata,target_metadata,meaning,f,m)

# [proof->req~formalcd-morphisms~1]
def Laws.reduct_identity(S,A,R,arity,V,E,U,G,Id,source,omega,P,metadata,meaning,m):
  Reduct.identity(S,A,R,arity,V,E,U,G,Id,source,omega,P,metadata,meaning,m)

# [proof->req~formalcd-morphisms~1]
def Laws.reduct_composition(S,A,R,arity,V,E,W,F,X,Y,U,G,Id,source,middle,target,omega,P,Q,T,sm,mm,tm,meaning,f,g,m):
  Reduct.composition(S,A,R,arity,V,E,W,F,X,Y,U,G,Id,source,middle,target,omega,P,Q,T,sm,mm,tm,meaning,f,g,m)

# [proof->req~formalcd-examples~1]
def Laws.fixture_source():
  Fixture.source()

# [proof->req~formalcd-examples~1]
def Laws.fixture_target():
  Fixture.target()

# [proof->req~formalcd-examples~1]
def Laws.fixture_final():
  Fixture.final()

# [proof->req~formalcd-examples~1]
def Laws.fixture_collapse():
  Fixture.collapse()

# [proof->req~formalcd-examples~1]
def Laws.fixture_swap():
  Fixture.swap()

# [proof->req~formalcd-examples~1]
def Laws.fixture_composite():
  Fixture.composite()

# [proof->req~formalcd-examples~1]
def Laws.fixture_interpretation():
  Fixture.interpretation()

# [proof->req~formalcd-examples~1]
def Laws.fixture_restricted():
  Fixture.restricted()

# [proof->req~formalcd-examples~1]
def Laws.fixture_alternative():
  Fixture.alternative()

# [proof->req~formalcd-examples~1]
def Laws.fixture_identity_not_model(h):
  Fixture.identity_not_model(h)

# [proof->req~formalcd-examples~1]
def Laws.negativefixture_diagram(cn,mn):
  NegativeFixture.diagram(cn,mn)

# [proof->req~formalcd-examples~1]
def Laws.negativefixture_dp():
  NegativeFixture.dp()

# [proof->req~formalcd-examples~1]
def Laws.negativefixture_changed_class(f):
  NegativeFixture.changed_class(f)

# [proof->req~formalcd-examples~1]
def Laws.negativefixture_changed_map(f):
  NegativeFixture.changed_map(f)

# [proof->req~formalcd-examples~1]
def Laws.negativefixture_mode_diagram(mode):
  NegativeFixture.mode_diagram(mode)

# [proof->req~formalcd-examples~1]
def Laws.negativefixture_mode_preserved(source,target,f):
  NegativeFixture.mode_preserved(source,target,f)

# [proof->req~formalcd-examples~1]
def Laws.negativefixture_bag_to_ordinary(f):
  NegativeFixture.bag_to_ordinary(f)

# [proof->req~formalcd-examples~1]
def Laws.negativefixture_ordinary_to_inclusion(f):
  NegativeFixture.ordinary_to_inclusion(f)

# [proof->req~formalcd-examples~1]
def Laws.negativefixture_annotated_diagram(annotation):
  NegativeFixture.annotated_diagram(annotation)

# [proof->req~formalcd-examples~1]
def Laws.negativefixture_annotated_dp():
  NegativeFixture.annotated_dp()

# [proof->req~formalcd-examples~1]
def Laws.negativefixture_annotations_preserved(source,target,f):
  NegativeFixture.annotations_preserved(source,target,f)

# [proof->req~formalcd-examples~1]
def Laws.negativefixture_changed_identifier(f):
  NegativeFixture.changed_identifier(f)

# [proof->req~formalcd-examples~1]
def Laws.negativefixture_missing_annotation(f):
  NegativeFixture.missing_annotation(f)

# [proof->req~formalcd-examples~1]
def Laws.observations():
  {==}
