import Base
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ./Model.bend as Model
import ./LAWS.bend as Laws
import ./Fixture.bend as Fixture
import ../semantic/Finite.bend as Finite
import ../semantic/Fixture.bend as Infinite

# [proof->req~dpgraph-interpretation~1]
def Laws.model_holds(S, A, R, arity, V, E, U, G, source, omega, P, meaning, m):
  match m:
    case Model.Model{mc,mv,mh}:
      mh

# [proof->req~dpgraph-model-reduct~1]
def Laws.model_refl(S, A, R, arity, V, E, U, G, source, omega, P, meaning, m):
  match m:
    case Model.Model{mc,mv,mh}:
      Graph.refl(V,E,U,G,mc)

# [proof->req~dpgraph-model-reduct~1]
def Laws.model_sym(S, A, R, arity, V, E, U, G, source, omega, P, meaning, m, n, eq):
  match m n:
    case Model.Model{mc,mv,mh} Model.Model{nc,nv,nh}:
      Graph.sym(V,E,U,G,mc,nc,eq)

# [proof->req~dpgraph-model-reduct~1]
def Laws.model_trans(S, A, R, arity, V, E, U, G, source, omega, P, meaning, m, n, o, mn, no):
  match m n o:
    case Model.Model{mc,mv,mh} Model.Model{nc,nv,nh} Model.Model{oc,ov,oh}:
      Graph.trans(V,E,U,G,mc,nc,oc,mn,no)

# [proof->req~dpgraph-model-reduct~1]
def Laws.certificate_independent(S, A, R, arity, V, E, U, G, source, omega, P, meaning, code, v1, v2, h1, h2):
  Graph.refl(V,E,U,G,code)

# [proof->req~dpgraph-model-reduct~1]
def Laws.isModel_reduct(S, A, R, arity, V, E, W, F, U, G, source, target, omega, P, Q, meaning, f, mc, hm):
  match f:
    case Diagram.Hom{fc,fv,fp}:
      Model.restrict_holds(S,A,R,arity,V,E,W,F,U,G,source,target,P,Q,meaning,fc,mc,fp,hm)

# [proof->req~dpgraph-model-reduct~1]
def Laws.reduct_map(S, A, R, arity, V, E, W, F, U, G, source, target, omega, P, Q, meaning, f, m):
  match f m:
    case Diagram.Hom{fc,fv,fp} Model.Model{mc,mv,mh}:
      Graph.refl(V,E,U,G,Graph.compose(V,E,W,F,U,G,fc,mc))

# [proof->req~dpgraph-model-reduct~1]
def Laws.reduct_id(S, A, R, arity, V, E, U, G, source, omega, P, meaning, m):
  match m:
    case Model.Model{mc,mv,mh}:
      Graph.identity_left(V,E,U,G,mc)

# [proof->req~dpgraph-model-reduct~1]
def Laws.reduct_comp(S, A, R, arity, V, E, W, F, X, Y, U, G, source, middle, target, omega, P, Q, T, meaning, f, g, m):
  match f g m:
    case Diagram.Hom{fc,fv,fp} Diagram.Hom{gc,gv,gp} Model.Model{mc,mv,mh}:
      Graph.associative(V,E,W,F,X,Y,U,G,fc,gc,mc)

# [proof->req~dpgraph-model-reduct~1]
def Laws.reduct_cong(S, A, R, arity, V, E, W, F, U, G, source, target, omega, P, Q, meaning, f, f2, m, m2, ef, em):
  match f f2 m m2:
    case Diagram.Hom{fc,fv,fp} Diagram.Hom{f2c,f2v,f2p} Model.Model{mc,mv,mh} Model.Model{m2c,m2v,m2h}:
      Graph.compose_cong(V,E,W,F,U,G,fc,f2c,mc,m2c,Graph.realizes(V,E,W,F,source,target,fc,fv),ef,em)

# [proof->req~dpgraph-semantics-examples~1]
def Laws.interpreted_model():
  Fixture.restricted_model()

# [proof->req~dpgraph-semantics-examples~1]
def Laws.interpretation_respects():
  Fixture.interpretation()

# [proof->req~dpgraph-semantics-examples~1]
def Laws.identity_fails(h):
  Fixture.identity_not_model(h)

# [proof->req~dpgraph-semantics-examples~1]
def Laws.bare_graph_map_fails(h):
  Fixture.bare_map_fails(h)

# [proof->req~dpgraph-semantics-examples~1]
def Laws.reflection_fails(reflect):
  Fixture.identity_not_model(reflect(p => b => dec => Fixture.empty_holds(p,b,dec)))

# [proof->req~dpgraph-semantics-examples~1]
def Laws.empty_inclusion():
  Fixture.inclusion()

# [proof->req~dpgraph-model-reduct~1]
def Laws.candidate_restriction():
  Graph.refl(Finite.Vertex,Bool,Finite.Vertex,Bool,Graph.compose(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.collapse(),Finite.swap()))

# [proof->req~dpgraph-semantics-examples~1]
def Laws.observations():
  {==}

# [proof->req~dpgraph-semantics-examples~1]
def Laws.infinite_vertices(n):
  {==}

# [proof->req~dpgraph-semantics-examples~1]
def Laws.explicit_composition():
  Laws.reduct_comp(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.source_shape(),Finite.target_shape(),Finite.target_shape(),Finite.target_shape(),Finite.Source,Finite.Target,Finite.Final,Fixture.Meaning,Finite.collapse_hom(),Finite.swap_hom(),Fixture.final_model())

# [proof->req~dpgraph-semantics-examples~1]
def Laws.explicit_identity():
  Laws.reduct_id(Unit,Finite.Vertices,Finite.Arrows,Finite.arity,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.target_shape(),Finite.target_shape(),Finite.Target,Fixture.Meaning,Fixture.target_model())

# [proof->req~dpgraph-semantics-examples~1]
def Laws.empty_model():
  Fixture.empty_model()
