import Base
import ./Fixture.bend as Fixture
import ./Examples.bend as Examples
import ./Graph.bend as Graph
import ./Formula.bend as Formula
import ./Semantics.bend as Semantics
import ./LAWS.bend as Laws

# [proof->req~bend-graph-foundation~1]
def Laws.identity_left_vertex(V, E, W, F, f, x):
  match f:
    case Graph.MkMap{fo,fe}:
      {==}

# [proof->req~bend-graph-foundation~1]
def Laws.identity_left_edge(V, E, W, F, fo, fe, x, y, e):
  {==}

# [proof->req~bend-graph-foundation~1]
def Laws.identity_right_vertex(V, E, W, F, f, x):
  match f:
    case Graph.MkMap{fo,fe}:
      {==}

# [proof->req~bend-graph-foundation~1]
def Laws.identity_right_edge(V, E, W, F, fo, fe, x, y, e):
  {==}

# [proof->req~bend-graph-foundation~1]
def Laws.compose_assoc(V, E, W, F, U, G, Z, H, f, g, h):
  match f g h:
    case Graph.MkMap{fo,fe} Graph.MkMap{go,ge} Graph.MkMap{ho,he}:
      {==}

# [proof->req~bend-graph-foundation~1]
def Laws.translate_comp(S, A, R, V, E, W, F, U, G, phi, f, g):
  match phi f g:
    case Formula.Formula{p,Graph.MkMap{bo,be}} Graph.MkMap{fo,fe} Graph.MkMap{go,ge}:
      {==}

# [proof->req~bend-graph-foundation~1]
def Laws.satisfies_translate_forward(S, A, R, V, E, W, F, U, G, meaning, phi, f, m, valid):
  match phi f m:
    case Formula.Formula{p,Graph.MkMap{bo,be}} Graph.MkMap{fo,fe} Graph.MkMap{mo,me}:
      valid

# [proof->req~bend-graph-foundation~1]
def Laws.satisfies_translate_backward(S, A, R, V, E, W, F, U, G, meaning, phi, f, m, valid):
  match phi f m:
    case Formula.Formula{p,Graph.MkMap{bo,be}} Graph.MkMap{fo,fe} Graph.MkMap{mo,me}:
      valid


# [utest->req~bend-graph-foundation~1]
def Laws.parallel_arrows():
  {==}

# [utest->req~bend-graph-foundation~1]
def Laws.isolated_vertex():
  {==}

# [utest->req~bend-graph-foundation~1]
def Laws.noninjective_vertices():
  {==}

# [utest->req~bend-graph-foundation~1]
def Laws.satisfies_witness():
  ({==},{==})
