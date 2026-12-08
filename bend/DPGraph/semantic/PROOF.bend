import Base
import ./Fixture.bend as Fixture
import ./Finite.bend as Finite
import ./Function.bend as Fn
import ./Graph.bend as Graph
import ./Diagram.bend as Diagram
import ./Semantics.bend as Semantics
import ./LAWS.bend as Laws

# [proof->req~dpgraph-morphisms~1]
def Laws.hom_refl(S, A, R, arity, V, E, W, F, source, middle, P, Q, f):
  match f:
    case Diagram.Hom{fc,fv,fp}:
      Graph.refl(V,E,W,F,fc)

# [proof->req~dpgraph-morphisms~1]
def Laws.hom_sym(S, A, R, arity, V, E, W, F, source, middle, P, Q, f, g, eq):
  match f g:
    case Diagram.Hom{fc,fv,fp} Diagram.Hom{gc,gv,gp}:
      Graph.sym(V,E,W,F,fc,gc,eq)

# [proof->req~dpgraph-morphisms~1]
def Laws.hom_trans(S, A, R, arity, V, E, W, F, source, middle, P, Q, f, g, h, fg, gh):
  match f g h:
    case Diagram.Hom{fc,fv,fp} Diagram.Hom{gc,gv,gp} Diagram.Hom{hc,hv,hp}:
      Graph.trans(V,E,W,F,fc,gc,hc,fg,gh)

# [proof->req~dpgraph-morphisms~1]
def Laws.proof_insensitive(S, A, R, arity, V, E, W, F, source, middle, P, Q, code, v1, v2, p1, p2):
  Graph.refl(V,E,W,F,code)

# [proof->req~dpgraph-category~1]
def Laws.hom_identity_left(S, A, R, arity, V, E, W, F, source, middle, P, Q, f):
  match f:
    case Diagram.Hom{fc,fv,fp}:
      Graph.identity_left(V,E,W,F,fc)

# [proof->req~dpgraph-category~1]
def Laws.hom_identity_right(S, A, R, arity, V, E, W, F, source, middle, P, Q, f):
  match f:
    case Diagram.Hom{fc,fv,fp}:
      Graph.identity_right(V,E,W,F,fc)

# [proof->req~dpgraph-category~1]
def Laws.hom_associative(S, A, R, arity, V, E, W, F, U, G, Z, H, source, middle, target, last, P, Q, T, Y, f, g, h):
  match f g h:
    case Diagram.Hom{fc,fv,fp} Diagram.Hom{gc,gv,gp} Diagram.Hom{hc,hv,hp}:
      Graph.associative(V,E,W,F,U,G,Z,H,fc,gc,hc)

# [proof->req~dpgraph-category~1]
def Laws.hom_compose_cong(S, A, R, arity, V, E, W, F, U, G, source, middle, target, P, Q, T, f, f2, g, g2, ef, eg):
  match f f2 g g2:
    case Diagram.Hom{fc,fv,fp} Diagram.Hom{f2c,f2v,f2p} Diagram.Hom{gc,gv,gp} Diagram.Hom{g2c,g2v,g2p}:
      Graph.compose_cong(V,E,W,F,U,G,fc,f2c,gc,g2c,Graph.realizes(V,E,W,F,source,middle,fc,fv),ef,eg)

# [proof->req~dpgraph-morphisms~1]
def Laws.declaration_preserved(S, A, R, arity, V, E, W, F, source, middle, P, Q, f, p, b, dec):
  match f:
    case Diagram.Hom{fc,fv,fp}:
      fp(p,b,dec)

# [proof->req~dpgraph-morphisms~1]
def Laws.map_refl(V, E, W, F, m):
  Graph.refl(V,E,W,F,m)

# [proof->req~dpgraph-morphisms~1]
def Laws.map_sym(V, E, W, F, f, g, eq):
  Graph.sym(V,E,W,F,f,g,eq)

# [proof->req~dpgraph-morphisms~1]
def Laws.map_trans(V, E, W, F, f, g, h, fg, gh):
  Graph.trans(V,E,W,F,f,g,h,fg,gh)

# [proof->req~formula-translation~1]
def Laws.translation_cong(V, E, W, F, U, G, f, f2, g, g2, rf, ef, eg):
  Graph.compose_cong(V,E,W,F,U,G,f,f2,g,g2,rf,ef,eg)

# [proof->req~formula-translation~1]
def Laws.translation_identity(V, E, W, F, f):
  Graph.identity_right(V,E,W,F,f)

# [proof->req~formula-translation~1]
def Laws.translation_compose(V, E, W, F, U, G, Z, H, f, g, h):
  Graph.associative(V,E,W,F,U,G,Z,H,f,g,h)

# [proof->req~dpgraph-interpretation~1]
def Laws.satisfaction_respects(S, A, R, V, E, U, G, meaning, ext, p, b, b2, m, m2, rb, eb, em, sat):
  Semantics.respects(S,A,R,V,E,U,G,meaning,ext,p,b,b2,m,m2,rb,eb,em,sat)

# [proof->req~dpgraph-interpretation~1]
def Laws.satisfaction_translate_forward(S, A, R, V, E, W, F, U, G, meaning, p, b, f, m, sat):
  Semantics.translate_forward(S,A,R,V,E,W,F,U,G,meaning,p,b,f,m,sat)

# [proof->req~dpgraph-interpretation~1]
def Laws.satisfaction_translate_backward(S, A, R, V, E, W, F, U, G, meaning, p, b, f, m, sat):
  Semantics.translate_backward(S,A,R,V,E,W,F,U,G,meaning,p,b,f,m,sat)

# [proof->req~dpgraph-examples~1]
def Laws.noninjective_witness():
  Fixture.collapse_hom()

def Laws.no_missing_declaration(f):
  Fixture.no_missing(f)

def Laws.parallel_distinct(eq):
  Fixture.false_true(eq)

def Laws.parallel_equal_images():
  {==}

def Laws.isolated_vertex():
  {==}

def Laws.infinite_vertices(n):
  {==}

def Laws.equivalent_descriptions():
  Fixture.same_alternate()

# [proof->req~dpgraph-interpretation~1]
def Laws.same_satisfaction():
  Semantics.respects(Unit,Fixture.Vertices,Fixture.Arrows,Nat,Bool,Nat,Unit,Fixture.Target,
    p => b => c => eq => mem => Fixture.target_ext(p,b,c,eq,mem),
    Unit{},Graph.identity(Nat,Bool),Graph.identity(Nat,Bool),Fixture.collapse(),Fixture.alternate(),
    Graph.realizes(Nat,Bool,Nat,Bool,Fixture.source_shape(),Fixture.source_shape(),Graph.identity(Nat,Bool),Graph.valid_identity(Nat,Bool,Fixture.source_shape())),
    Graph.refl(Nat,Bool,Nat,Bool,Graph.identity(Nat,Bool)),Fixture.same_alternate(),
    Graph.refl(Nat,Bool,Nat,Unit,Fixture.collapse()))

# [proof->req~dpgraph-examples~1]
def Laws.checker_sound(present, accepted):
  match present:
    case True{}:
      Fixture.collapse_hom()
    case False{}:
      Fixture.absurd(Diagram.Hom<Unit,Fixture.Vertices,Fixture.Arrows,Fixture.arity,Nat,Bool,Nat,Unit,Fixture.source_shape(),Fixture.target_shape(),Fixture.Source,p => b => Fixture.Destination(False{},p,b)>,Fixture.false_true(accepted))

def Laws.checker_complete(present, f):
  match present:
    case True{}:
      {==}
    case False{}:
      Fixture.absurd({False{} == True{} : Bool},Fixture.no_missing(f))

# [proof->req~dpgraph-examples~1]
def Laws.retain_arrow_actions(eq):
  Fixture.reject_parallel(eq)

def Laws.retain_isolated_actions(eq):
  Fixture.reject_isolated(eq)

# [utest->req~dpgraph-core~1]
def Laws.certified_signature():
  Fixture.signature()

def Laws.certified_objects():
  Fixture.between()

# [proof->req~dpgraph-morphisms~1]
def Laws.hom_ext(S, A, R, arity, V, E, W, F, source, middle, P, Q, f, g, eq):
  match f g:
    case Diagram.Hom{fc,fv,fp} Diagram.Hom{gc,gv,gp}:
      eq

# [proof->req~dpgraph-interpretation~1]
def Laws.satisfaction_respects_backward(S, A, R, V, E, U, G, meaning, ext, p, b, b2, m, m2, rb2, eb, em, sat):
  Semantics.respects_backward(S,A,R,V,E,U,G,meaning,ext,p,b,b2,m,m2,rb2,eb,em,sat)

# [proof->req~dpgraph-interpretation~1]
def Laws.certified_respects(S, A, R, arity, V, E, U, G, source, omega, meaning, ext, p, b, b2, m, m2, eb, em, sat):
  Semantics.certified_respects(S,A,R,arity,V,E,U,G,source,omega,meaning,ext,p,b,b2,m,m2,eb,em,sat)

# [proof->req~dpgraph-interpretation~1]
def Laws.certified_respects_backward(S, A, R, arity, V, E, U, G, source, omega, meaning, ext, p, b, b2, m, m2, eb, em, sat):
  Semantics.certified_respects_backward(S,A,R,arity,V,E,U,G,source,omega,meaning,ext,p,b,b2,m,m2,eb,em,sat)

# [proof->req~dpgraph-interpretation~1]
def Laws.certified_translate_forward(S, A, R, arity, V, E, W, F, U, G, source, target, omega, meaning, p, b, f, m, sat):
  Semantics.certified_translate_forward(S,A,R,arity,V,E,W,F,U,G,source,target,omega,meaning,p,b,f,m,sat)

# [proof->req~dpgraph-interpretation~1]
def Laws.certified_translate_backward(S, A, R, arity, V, E, W, F, U, G, source, target, omega, meaning, p, b, f, m, sat):
  Semantics.certified_translate_backward(S,A,R,arity,V,E,W,F,U,G,source,target,omega,meaning,p,b,f,m,sat)

# [proof->req~dpgraph-examples~1]
def Laws.finite_morphism():
  Finite.collapse_hom()

def Laws.finite_composed():
  Finite.composed_hom()

def Laws.finite_translation_comp():
  Graph.associative(Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,Finite.Vertex,Bool,
    Graph.identity(Finite.Vertex,Bool),Finite.collapse(),Finite.swap())

def Laws.finite_observations():
  {==}

# [proof->req~dpgraph-examples~1]
def Laws.finite_no_missing(f):
  Finite.no_missing(f)
