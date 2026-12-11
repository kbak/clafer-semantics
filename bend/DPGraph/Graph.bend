import Base
import ../Common/Logic.bend as Logic
import ../Common/Nat.bend as NatLib
import ../Common/Fin.bend as FinLib

# Core finite DP-graph syntax, graph maps, formulas, morphisms, category laws,
# and abstract interpretation / contravariant model reduct (SoSyM B.4–B.5).

# ---------------------------------------------------------------------------
# Basic equality helpers (erased Bool proof irrelevance and path inversion)
# ---------------------------------------------------------------------------

def true_unique_at(-b: Bool, h: {True{} == b : Bool}) ->
    @+p: {b == True{} : Bool} -> @+q: {b == True{} : Bool} ->
    {p == q : {b == True{} : Bool}}:
  %h : @+p: {_ == True{} : Bool} -> @+q: {_ == True{} : Bool} ->
    {p == q : {_ == True{} : Bool}}
  +p => +q => Logic.true_unique(True{}, p, q)

def true_unique_erased(-b: Bool, +p: {b == True{} : Bool}, +q: {b == True{} : Bool}) ->
    {p == q : {b == True{} : Bool}}:
  true_unique_at(b, Equal.sym(Bool, b, True{}, p))(p)(q)

def eq_trans_sym_left(-A: Type, -x: A, -y: A, e: {x == y : A}) ->
    {Equal.trans(A, y, x, y, Equal.sym(A, x, y, e), e) == {==} : {y == y : A}}:
  %h@e : {Equal.trans(A, _, x, _, Equal.sym(A, x, _, h), h) == {==} : {_ == _ : A}}
  {==}

def tuple_congr(-A: Data, -B: Data, +a1: A, +a2: A, +b1: B, +b2: B,
    ea: {a1 == a2 : A}, eb: {b1 == b2 : B}) ->
    {(a1, b1) == (a2, b2) : Logic.And(A, B)}:
  %ea : {(a1, b1) == (_, b2) : Logic.And(A, B)}
  %eb : {(a1, b1) == (a1, _) : Logic.And(A, B)}
  {==}

# ---------------------------------------------------------------------------
# Graphs and GraphMaps (SoSyM B.4, Definition 6)
# ---------------------------------------------------------------------------

# [impl->req~dpgraph-core~1]
type Graph<-nv: Nat, -ne: Nat> is Data:
  Graph{+src: FinLib.Vec(FinLib.At(nv), ne), +tgt: FinLib.Vec(FinLib.At(nv), ne)}

# [impl->req~dpgraph-core~1]
def graph_src(-nv: Nat, -ne: Nat, g: Graph<nv, ne>) -> FinLib.Vec(FinLib.At(nv), ne):
  match g:
    case Graph{s, _}: s

# [impl->req~dpgraph-core~1]
def graph_tgt(-nv: Nat, -ne: Nat, g: Graph<nv, ne>) -> FinLib.Vec(FinLib.At(nv), ne):
  match g:
    case Graph{_, t}: t

def edge_src(+nv: Nat, +ne: Nat, +g: Graph<nv, ne>, e: FinLib.At(ne)) -> FinLib.At(nv):
  FinLib.get(FinLib.At(nv), ne, graph_src(nv, ne, g), e)

def edge_tgt(+nv: Nat, +ne: Nat, +g: Graph<nv, ne>, e: FinLib.At(ne)) -> FinLib.At(nv):
  FinLib.get(FinLib.At(nv), ne, graph_tgt(nv, ne, g), e)

# [impl->req~dpgraph-core~1]
type GraphMap<-nv1: Nat, -ne1: Nat, -nv2: Nat, -ne2: Nat> is Data:
  GraphMap{
    +obj: FinLib.Vec(FinLib.At(nv2), nv1),
    +map: FinLib.Vec(FinLib.At(ne2), ne1)
  }

def map_obj(-nv1: Nat, -ne1: Nat, -nv2: Nat, -ne2: Nat,
    f: GraphMap<nv1, ne1, nv2, ne2>) -> FinLib.Vec(FinLib.At(nv2), nv1):
  match f:
    case GraphMap{o, _}: o

def map_arr(-nv1: Nat, -ne1: Nat, -nv2: Nat, -ne2: Nat,
    f: GraphMap<nv1, ne1, nv2, ne2>) -> FinLib.Vec(FinLib.At(ne2), ne1):
  match f:
    case GraphMap{_, m}: m

def apply_obj(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>, v: FinLib.At(nv1)) -> FinLib.At(nv2):
  FinLib.get(FinLib.At(nv2), nv1, map_obj(nv1, ne1, nv2, ne2, f), v)

def apply_map(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>, e: FinLib.At(ne1)) -> FinLib.At(ne2):
  FinLib.get(FinLib.At(ne2), ne1, map_arr(nv1, ne1, nv2, ne2, f), e)

# ---------------------------------------------------------------------------
# Vector composition, identity, and decidable GraphMap equality + Hedberg UIP
# ---------------------------------------------------------------------------

def get_indices(+n: Nat, +i: FinLib.At(n)) ->
    {FinLib.get(FinLib.At(n), n, FinLib.indices(n), i) == i : FinLib.At(n)}:
  match n:
    case 0n:
      Empty.absurd(
        {FinLib.get(FinLib.At(0n), 0n, FinLib.indices(0n), i) == i : FinLib.At(0n)}, i)
    case 1n+p:
      match i:
        case FinLib.ZeroIndex{}: {==}
        case FinLib.NextIndex{j}:
          %Equal.sym(FinLib.At(1n+p),
            FinLib.get(FinLib.At(1n+p), p, FinLib.vec_map_next(p, p, FinLib.indices(p)), j),
            FinLib.NextIndex{FinLib.get(FinLib.At(p), p, FinLib.indices(p), j)},
            FinLib.get_vec_map_next(p, p, FinLib.indices(p), j)) :
            {_ == FinLib.NextIndex{j} : FinLib.At(1n+p)}
          %get_indices(p, j) : {FinLib.NextIndex{FinLib.get(FinLib.At(p), p, FinLib.indices(p), j)} == FinLib.NextIndex{_} : FinLib.At(1n+p)}
          {==}

def vec_comp(+n1: Nat, +n2: Nat, +n3: Nat,
    +f: FinLib.Vec(FinLib.At(n2), n1),
    +g: FinLib.Vec(FinLib.At(n3), n2)) -> FinLib.Vec(FinLib.At(n3), n1):
  match n1:
    case 0n: FinLib.VNil{}
    case 1n+p:
      match f:
        case FinLib.Cell{hd, tl}:
          FinLib.Cell{FinLib.get(FinLib.At(n3), n2, g, hd), vec_comp(p, n2, n3, tl, g)}

def vec_comp_get(+n1: Nat, +n2: Nat, +n3: Nat,
    +f: FinLib.Vec(FinLib.At(n2), n1),
    +g: FinLib.Vec(FinLib.At(n3), n2),
    +i: FinLib.At(n1)) ->
    {FinLib.get(FinLib.At(n3), n1, vec_comp(n1, n2, n3, f, g), i) ==
     FinLib.get(FinLib.At(n3), n2, g, FinLib.get(FinLib.At(n2), n1, f, i)) : FinLib.At(n3)}:
  match n1:
    case 0n:
      Empty.absurd(
        {FinLib.get(FinLib.At(n3), 0n, vec_comp(0n, n2, n3, f, g), i) ==
         FinLib.get(FinLib.At(n3), n2, g, FinLib.get(FinLib.At(n2), 0n, f, i)) : FinLib.At(n3)}, i)
    case 1n+p:
      match f:
        case FinLib.Cell{hd, tl}:
          match i:
            case FinLib.ZeroIndex{}: {==}
            case FinLib.NextIndex{j}: vec_comp_get(p, n2, n3, tl, g, j)

def vec_id_comp(+n1: Nat, +n2: Nat, +f: FinLib.Vec(FinLib.At(n2), n1)) ->
    {vec_comp(n1, n1, n2, FinLib.indices(n1), f) == f : FinLib.Vec(FinLib.At(n2), n1)}:
  FinLib.vec_fin_ext(n2, n1, vec_comp(n1, n1, n2, FinLib.indices(n1), f), f,
    +i => Equal.trans(FinLib.At(n2),
      FinLib.get(FinLib.At(n2), n1, vec_comp(n1, n1, n2, FinLib.indices(n1), f), i),
      FinLib.get(FinLib.At(n2), n1, f, FinLib.get(FinLib.At(n1), n1, FinLib.indices(n1), i)),
      FinLib.get(FinLib.At(n2), n1, f, i),
      vec_comp_get(n1, n1, n2, FinLib.indices(n1), f, i),
      Equal.cong(FinLib.At(n1), FinLib.At(n2), x => FinLib.get(FinLib.At(n2), n1, f, x),
        FinLib.get(FinLib.At(n1), n1, FinLib.indices(n1), i), i, get_indices(n1, i))))

def vec_comp_id(+n1: Nat, +n2: Nat, +f: FinLib.Vec(FinLib.At(n2), n1)) ->
    {vec_comp(n1, n2, n2, f, FinLib.indices(n2)) == f : FinLib.Vec(FinLib.At(n2), n1)}:
  match n1:
    case 0n:
      match f:
        case FinLib.VNil{}: {==}
    case 1n+p:
      match f:
        case FinLib.Cell{hd, tl}:
          FinLib.cell_congr(FinLib.At(n2), FinLib.Vec(FinLib.At(n2), p),
            FinLib.get(FinLib.At(n2), n2, FinLib.indices(n2), hd), hd,
            vec_comp(p, n2, n2, tl, FinLib.indices(n2)), tl,
            get_indices(n2, hd), vec_comp_id(p, n2, tl))

def vec_comp_assoc(+n1: Nat, +n2: Nat, +n3: Nat, +n4: Nat,
    +f: FinLib.Vec(FinLib.At(n2), n1),
    +g: FinLib.Vec(FinLib.At(n3), n2),
    +h: FinLib.Vec(FinLib.At(n4), n3)) ->
    {vec_comp(n1, n3, n4, vec_comp(n1, n2, n3, f, g), h) ==
     vec_comp(n1, n2, n4, f, vec_comp(n2, n3, n4, g, h)) : FinLib.Vec(FinLib.At(n4), n1)}:
  match n1:
    case 0n: {==}
    case 1n+p:
      match f:
        case FinLib.Cell{hd, tl}:
          FinLib.cell_congr(FinLib.At(n4), FinLib.Vec(FinLib.At(n4), p),
            FinLib.get(FinLib.At(n4), n3, h, FinLib.get(FinLib.At(n3), n2, g, hd)),
            FinLib.get(FinLib.At(n4), n2, vec_comp(n2, n3, n4, g, h), hd),
            vec_comp(p, n3, n4, vec_comp(p, n2, n3, tl, g), h),
            vec_comp(p, n2, n4, tl, vec_comp(n2, n3, n4, g, h)),
            Equal.sym(FinLib.At(n4),
              FinLib.get(FinLib.At(n4), n2, vec_comp(n2, n3, n4, g, h), hd),
              FinLib.get(FinLib.At(n4), n3, h, FinLib.get(FinLib.At(n3), n2, g, hd)),
              vec_comp_get(n2, n3, n4, g, h, hd)),
            vec_comp_assoc(p, n2, n3, n4, tl, g, h))

# [impl->req~dpgraph-core~1]
def id_map(+nv: Nat, +ne: Nat) -> GraphMap<nv, ne, nv, ne>:
  GraphMap{FinLib.indices(nv), FinLib.indices(ne)}

# [impl->req~dpgraph-core~1]
def comp_map(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat, +nv3: Nat, +ne3: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>,
    +g: GraphMap<nv2, ne2, nv3, ne3>) -> GraphMap<nv1, ne1, nv3, ne3>:
  match f g:
    case GraphMap{fo, fm} GraphMap{go, gm}:
      GraphMap{vec_comp(nv1, nv2, nv3, fo, go), vec_comp(ne1, ne2, ne3, fm, gm)}

def graph_map_congr(-nv1: Nat, -ne1: Nat, -nv2: Nat, -ne2: Nat,
    +o1: FinLib.Vec(FinLib.At(nv2), nv1), +o2: FinLib.Vec(FinLib.At(nv2), nv1),
    +m1: FinLib.Vec(FinLib.At(ne2), ne1), +m2: FinLib.Vec(FinLib.At(ne2), ne1),
    eo: {o1 == o2 : FinLib.Vec(FinLib.At(nv2), nv1)},
    em: {m1 == m2 : FinLib.Vec(FinLib.At(ne2), ne1)}) ->
    {GraphMap{o1, m1} == GraphMap{o2, m2} : GraphMap<nv1, ne1, nv2, ne2>}:
  %eo : {GraphMap{o1, m1} == GraphMap{_, m2} : GraphMap<nv1, ne1, nv2, ne2>}
  %em : {GraphMap{o1, m1} == GraphMap{o1, _} : GraphMap<nv1, ne1, nv2, ne2>}
  {==}

# [proof->req~dpgraph-category~1]
def map_id_comp(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>) ->
    {comp_map(nv1, ne1, nv1, ne1, nv2, ne2, id_map(nv1, ne1), f) == f :
     GraphMap<nv1, ne1, nv2, ne2>}:
  match f:
    case GraphMap{fo, fm}:
      graph_map_congr(nv1, ne1, nv2, ne2,
        vec_comp(nv1, nv1, nv2, FinLib.indices(nv1), fo), fo,
        vec_comp(ne1, ne1, ne2, FinLib.indices(ne1), fm), fm,
        vec_id_comp(nv1, nv2, fo), vec_id_comp(ne1, ne2, fm))

# [proof->req~dpgraph-category~1]
def map_comp_id(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>) ->
    {comp_map(nv1, ne1, nv2, ne2, nv2, ne2, f, id_map(nv2, ne2)) == f :
     GraphMap<nv1, ne1, nv2, ne2>}:
  match f:
    case GraphMap{fo, fm}:
      graph_map_congr(nv1, ne1, nv2, ne2,
        vec_comp(nv1, nv2, nv2, fo, FinLib.indices(nv2)), fo,
        vec_comp(ne1, ne2, ne2, fm, FinLib.indices(ne2)), fm,
        vec_comp_id(nv1, nv2, fo), vec_comp_id(ne1, ne2, fm))

# [proof->req~dpgraph-category~1]
def map_comp_assoc(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +nv3: Nat, +ne3: Nat, +nv4: Nat, +ne4: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>,
    +g: GraphMap<nv2, ne2, nv3, ne3>,
    +h: GraphMap<nv3, ne3, nv4, ne4>) ->
    {comp_map(nv1, ne1, nv3, ne3, nv4, ne4,
       comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, g), h) ==
     comp_map(nv1, ne1, nv2, ne2, nv4, ne4,
       f, comp_map(nv2, ne2, nv3, ne3, nv4, ne4, g, h)) :
     GraphMap<nv1, ne1, nv4, ne4>}:
  match f g h:
    case GraphMap{fo, fm} GraphMap{go, gm} GraphMap{ho, hm}:
      graph_map_congr(nv1, ne1, nv4, ne4,
        vec_comp(nv1, nv3, nv4, vec_comp(nv1, nv2, nv3, fo, go), ho),
        vec_comp(nv1, nv2, nv4, fo, vec_comp(nv2, nv3, nv4, go, ho)),
        vec_comp(ne1, ne3, ne4, vec_comp(ne1, ne2, ne3, fm, gm), hm),
        vec_comp(ne1, ne2, ne4, fm, vec_comp(ne2, ne3, ne4, gm, hm)),
        vec_comp_assoc(nv1, nv2, nv3, nv4, fo, go, ho),
        vec_comp_assoc(ne1, ne2, ne3, ne4, fm, gm, hm))

# Decidable GraphMap equality + constructive Hedberg UIP.
def vec_fin_eq(+k: Nat, +n: Nat,
    +xs: FinLib.Vec(FinLib.At(k), n), +ys: FinLib.Vec(FinLib.At(k), n)) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          Bool.and(FinLib.fin_eq(k, hx, hy), vec_fin_eq(k, p, tx, ty))

def vec_fin_eq_refl(+k: Nat, +n: Nat, +xs: FinLib.Vec(FinLib.At(k), n)) ->
    {vec_fin_eq(k, n, xs, xs) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+p:
      match xs:
        case FinLib.Cell{hx, tx}:
          Logic.and_join(FinLib.fin_eq(k, hx, hx), vec_fin_eq(k, p, tx, tx),
            FinLib.fin_eq_refl(k, hx), vec_fin_eq_refl(k, p, tx))

def vec_fin_eq_sound(+k: Nat, +n: Nat,
    +xs: FinLib.Vec(FinLib.At(k), n), +ys: FinLib.Vec(FinLib.At(k), n),
    +h: {vec_fin_eq(k, n, xs, ys) == True{} : Bool}) ->
    {xs == ys : FinLib.Vec(FinLib.At(k), n)}:
  match n:
    case 0n:
      match xs ys:
        case FinLib.VNil{} FinLib.VNil{}: {==}
    case 1n+p:
      match xs ys:
        case FinLib.Cell{hx, tx} FinLib.Cell{hy, ty}:
          FinLib.cell_congr(FinLib.At(k), FinLib.Vec(FinLib.At(k), p), hx, hy, tx, ty,
            FinLib.fin_eq_sound(k, hx, hy,
              Logic.and_left(FinLib.fin_eq(k, hx, hy), vec_fin_eq(k, p, tx, ty), h)),
            vec_fin_eq_sound(k, p, tx, ty,
              Logic.and_right(FinLib.fin_eq(k, hx, hy), vec_fin_eq(k, p, tx, ty), h)))

def graph_map_eq(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +g: GraphMap<nv1, ne1, nv2, ne2>) -> Bool:
  match f g:
    case GraphMap{fo, fm} GraphMap{go, gm}:
      Bool.and(vec_fin_eq(nv2, nv1, fo, go), vec_fin_eq(ne2, ne1, fm, gm))

def graph_map_eq_refl(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>) ->
    {graph_map_eq(nv1, ne1, nv2, ne2, f, f) == True{} : Bool}:
  match f:
    case GraphMap{fo, fm}:
      Logic.and_join(vec_fin_eq(nv2, nv1, fo, fo), vec_fin_eq(ne2, ne1, fm, fm),
        vec_fin_eq_refl(nv2, nv1, fo), vec_fin_eq_refl(ne2, ne1, fm))

def graph_map_eq_sound(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +g: GraphMap<nv1, ne1, nv2, ne2>,
    +h: {graph_map_eq(nv1, ne1, nv2, ne2, f, g) == True{} : Bool}) ->
    {f == g : GraphMap<nv1, ne1, nv2, ne2>}:
  match f g:
    case GraphMap{fo, fm} GraphMap{go, gm}:
      graph_map_congr(nv1, ne1, nv2, ne2, fo, go, fm, gm,
        vec_fin_eq_sound(nv2, nv1, fo, go,
          Logic.and_left(vec_fin_eq(nv2, nv1, fo, go), vec_fin_eq(ne2, ne1, fm, gm), h)),
        vec_fin_eq_sound(ne2, ne1, fm, gm,
          Logic.and_right(vec_fin_eq(nv2, nv1, fo, go), vec_fin_eq(ne2, ne1, fm, gm), h)))

def graph_map_eq_complete(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +g: GraphMap<nv1, ne1, nv2, ne2>,
    h: {f == g : GraphMap<nv1, ne1, nv2, ne2>}) ->
    {graph_map_eq(nv1, ne1, nv2, ne2, f, g) == True{} : Bool}:
  %h : {graph_map_eq(nv1, ne1, nv2, ne2, f, _) == True{} : Bool}
  graph_map_eq_refl(nv1, ne1, nv2, ne2, f)

def graph_map_canon(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +g: GraphMap<nv1, ne1, nv2, ne2>,
    p: {f == g : GraphMap<nv1, ne1, nv2, ne2>}) ->
    {f == g : GraphMap<nv1, ne1, nv2, ne2>}:
  graph_map_eq_sound(nv1, ne1, nv2, ne2, f, g,
    graph_map_eq_complete(nv1, ne1, nv2, ne2, f, g, p))

def graph_map_canon_const(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +g: GraphMap<nv1, ne1, nv2, ne2>,
    +p: {f == g : GraphMap<nv1, ne1, nv2, ne2>}, +q: {f == g : GraphMap<nv1, ne1, nv2, ne2>}) ->
    {graph_map_canon(nv1, ne1, nv2, ne2, f, g, p) ==
     graph_map_canon(nv1, ne1, nv2, ne2, f, g, q) : {f == g : GraphMap<nv1, ne1, nv2, ne2>}}:
  %Logic.true_unique(graph_map_eq(nv1, ne1, nv2, ne2, f, g),
     graph_map_eq_complete(nv1, ne1, nv2, ne2, f, g, p),
     graph_map_eq_complete(nv1, ne1, nv2, ne2, f, g, q)) :
    {graph_map_eq_sound(nv1, ne1, nv2, ne2, f, g,
       graph_map_eq_complete(nv1, ne1, nv2, ne2, f, g, p)) ==
     graph_map_eq_sound(nv1, ne1, nv2, ne2, f, g, _) : {f == g : GraphMap<nv1, ne1, nv2, ne2>}}
  {==}

def graph_map_canon_recover(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +g: GraphMap<nv1, ne1, nv2, ne2>,
    +p: {f == g : GraphMap<nv1, ne1, nv2, ne2>}) ->
    {Equal.trans(GraphMap<nv1, ne1, nv2, ne2>, f, f, g,
       Equal.sym(GraphMap<nv1, ne1, nv2, ne2>, f, f,
         graph_map_canon(nv1, ne1, nv2, ne2, f, f, {==})),
       graph_map_canon(nv1, ne1, nv2, ne2, f, g, p)) == p :
     {f == g : GraphMap<nv1, ne1, nv2, ne2>}}:
  %h@p : {Equal.trans(GraphMap<nv1, ne1, nv2, ne2>, f, f, _,
            Equal.sym(GraphMap<nv1, ne1, nv2, ne2>, f, f,
              graph_map_canon(nv1, ne1, nv2, ne2, f, f, {==})),
            graph_map_canon(nv1, ne1, nv2, ne2, f, _, h)) == h :
          {f == _ : GraphMap<nv1, ne1, nv2, ne2>}}
  eq_trans_sym_left(GraphMap<nv1, ne1, nv2, ne2>, f, f,
    graph_map_canon(nv1, ne1, nv2, ne2, f, f, {==}))

def graph_map_path_unique(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +g: GraphMap<nv1, ne1, nv2, ne2>,
    +p: {f == g : GraphMap<nv1, ne1, nv2, ne2>}, +q: {f == g : GraphMap<nv1, ne1, nv2, ne2>}) ->
    {p == q : {f == g : GraphMap<nv1, ne1, nv2, ne2>}}:
  %graph_map_canon_recover(nv1, ne1, nv2, ne2, f, g, p) : {_ == q : {f == g : GraphMap<nv1, ne1, nv2, ne2>}}
  %graph_map_canon_recover(nv1, ne1, nv2, ne2, f, g, q) :
    {Equal.trans(GraphMap<nv1, ne1, nv2, ne2>, f, f, g,
       Equal.sym(GraphMap<nv1, ne1, nv2, ne2>, f, f, graph_map_canon(nv1, ne1, nv2, ne2, f, f, {==})),
       graph_map_canon(nv1, ne1, nv2, ne2, f, g, p)) == _ : {f == g : GraphMap<nv1, ne1, nv2, ne2>}}
  %graph_map_canon_const(nv1, ne1, nv2, ne2, f, g, p, q) :
    {Equal.trans(GraphMap<nv1, ne1, nv2, ne2>, f, f, g,
       Equal.sym(GraphMap<nv1, ne1, nv2, ne2>, f, f, graph_map_canon(nv1, ne1, nv2, ne2, f, f, {==})),
       graph_map_canon(nv1, ne1, nv2, ne2, f, g, p)) ==
     Equal.trans(GraphMap<nv1, ne1, nv2, ne2>, f, f, g,
       Equal.sym(GraphMap<nv1, ne1, nv2, ne2>, f, f, graph_map_canon(nv1, ne1, nv2, ne2, f, f, {==})),
       _) : {f == g : GraphMap<nv1, ne1, nv2, ne2>}}
  {==}

# ---------------------------------------------------------------------------
# Decidable graph-homomorphism check (incidence preservation)
# ---------------------------------------------------------------------------

def is_hom_edges(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +src1: FinLib.Vec(FinLib.At(nv1), ne1), +tgt1: FinLib.Vec(FinLib.At(nv1), ne1),
    +src2: FinLib.Vec(FinLib.At(nv2), ne2), +tgt2: FinLib.Vec(FinLib.At(nv2), ne2),
    +obj: FinLib.Vec(FinLib.At(nv2), nv1), +mp: FinLib.Vec(FinLib.At(ne2), ne1)) -> Bool:
  match ne1:
    case 0n: True{}
    case 1n+p:
      match src1 tgt1 mp:
        case FinLib.Cell{s1, ts1} FinLib.Cell{t1, tt1} FinLib.Cell{e2, tmp}:
          Bool.and(
            Bool.and(
              FinLib.fin_eq(nv2,
                FinLib.get(FinLib.At(nv2), nv1, obj, s1),
                FinLib.get(FinLib.At(nv2), ne2, src2, e2)),
              FinLib.fin_eq(nv2,
                FinLib.get(FinLib.At(nv2), nv1, obj, t1),
                FinLib.get(FinLib.At(nv2), ne2, tgt2, e2))),
            is_hom_edges(nv1, p, nv2, ne2, ts1, tt1, src2, tgt2, obj, tmp))

# [impl->req~dpgraph-core~1]
def is_hom_bool(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +g1: Graph<nv1, ne1>, +g2: Graph<nv2, ne2>,
    +f: GraphMap<nv1, ne1, nv2, ne2>) -> Bool:
  match g1 g2 f:
    case Graph{s1, t1} Graph{s2, t2} GraphMap{o, m}:
      is_hom_edges(nv1, ne1, nv2, ne2, s1, t1, s2, t2, o, m)

def is_hom_edges_src(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +src1: FinLib.Vec(FinLib.At(nv1), ne1), +tgt1: FinLib.Vec(FinLib.At(nv1), ne1),
    +src2: FinLib.Vec(FinLib.At(nv2), ne2), +tgt2: FinLib.Vec(FinLib.At(nv2), ne2),
    +obj: FinLib.Vec(FinLib.At(nv2), nv1), +mp: FinLib.Vec(FinLib.At(ne2), ne1),
    +h: {is_hom_edges(nv1, ne1, nv2, ne2, src1, tgt1, src2, tgt2, obj, mp) == True{} : Bool},
    +e: FinLib.At(ne1)) ->
    {FinLib.get(FinLib.At(nv2), nv1, obj, FinLib.get(FinLib.At(nv1), ne1, src1, e)) ==
     FinLib.get(FinLib.At(nv2), ne2, src2, FinLib.get(FinLib.At(ne2), ne1, mp, e)) : FinLib.At(nv2)}:
  match ne1:
    case 0n:
      Empty.absurd(
        {FinLib.get(FinLib.At(nv2), nv1, obj, FinLib.get(FinLib.At(nv1), 0n, src1, e)) ==
         FinLib.get(FinLib.At(nv2), ne2, src2, FinLib.get(FinLib.At(ne2), 0n, mp, e)) : FinLib.At(nv2)}, e)
    case 1n+p:
      match src1 tgt1 mp:
        case FinLib.Cell{s1, ts1} FinLib.Cell{t1, tt1} FinLib.Cell{e2, tmp}:
          match e:
            case FinLib.ZeroIndex{}:
              +b1: Bool = FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, obj, s1), FinLib.get(FinLib.At(nv2), ne2, src2, e2))
              +b2: Bool = FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, obj, t1), FinLib.get(FinLib.At(nv2), ne2, tgt2, e2))
              +br: Bool = is_hom_edges(nv1, p, nv2, ne2, ts1, tt1, src2, tgt2, obj, tmp)
              FinLib.fin_eq_sound(nv2,
                FinLib.get(FinLib.At(nv2), nv1, obj, s1), FinLib.get(FinLib.At(nv2), ne2, src2, e2),
                Logic.and_left(b1, b2, Logic.and_left(Bool.and(b1, b2), br, h)))
            case FinLib.NextIndex{ep}:
              +b1: Bool = FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, obj, s1), FinLib.get(FinLib.At(nv2), ne2, src2, e2))
              +b2: Bool = FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, obj, t1), FinLib.get(FinLib.At(nv2), ne2, tgt2, e2))
              +br: Bool = is_hom_edges(nv1, p, nv2, ne2, ts1, tt1, src2, tgt2, obj, tmp)
              is_hom_edges_src(nv1, p, nv2, ne2, ts1, tt1, src2, tgt2, obj, tmp,
                Logic.and_right(Bool.and(b1, b2), br, h), ep)

def is_hom_edges_tgt(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +src1: FinLib.Vec(FinLib.At(nv1), ne1), +tgt1: FinLib.Vec(FinLib.At(nv1), ne1),
    +src2: FinLib.Vec(FinLib.At(nv2), ne2), +tgt2: FinLib.Vec(FinLib.At(nv2), ne2),
    +obj: FinLib.Vec(FinLib.At(nv2), nv1), +mp: FinLib.Vec(FinLib.At(ne2), ne1),
    +h: {is_hom_edges(nv1, ne1, nv2, ne2, src1, tgt1, src2, tgt2, obj, mp) == True{} : Bool},
    +e: FinLib.At(ne1)) ->
    {FinLib.get(FinLib.At(nv2), nv1, obj, FinLib.get(FinLib.At(nv1), ne1, tgt1, e)) ==
     FinLib.get(FinLib.At(nv2), ne2, tgt2, FinLib.get(FinLib.At(ne2), ne1, mp, e)) : FinLib.At(nv2)}:
  match ne1:
    case 0n:
      Empty.absurd(
        {FinLib.get(FinLib.At(nv2), nv1, obj, FinLib.get(FinLib.At(nv1), 0n, tgt1, e)) ==
         FinLib.get(FinLib.At(nv2), ne2, tgt2, FinLib.get(FinLib.At(ne2), 0n, mp, e)) : FinLib.At(nv2)}, e)
    case 1n+p:
      match src1 tgt1 mp:
        case FinLib.Cell{s1, ts1} FinLib.Cell{t1, tt1} FinLib.Cell{e2, tmp}:
          match e:
            case FinLib.ZeroIndex{}:
              +b1: Bool = FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, obj, s1), FinLib.get(FinLib.At(nv2), ne2, src2, e2))
              +b2: Bool = FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, obj, t1), FinLib.get(FinLib.At(nv2), ne2, tgt2, e2))
              +br: Bool = is_hom_edges(nv1, p, nv2, ne2, ts1, tt1, src2, tgt2, obj, tmp)
              FinLib.fin_eq_sound(nv2,
                FinLib.get(FinLib.At(nv2), nv1, obj, t1), FinLib.get(FinLib.At(nv2), ne2, tgt2, e2),
                Logic.and_right(b1, b2, Logic.and_left(Bool.and(b1, b2), br, h)))
            case FinLib.NextIndex{ep}:
              +b1: Bool = FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, obj, s1), FinLib.get(FinLib.At(nv2), ne2, src2, e2))
              +b2: Bool = FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, obj, t1), FinLib.get(FinLib.At(nv2), ne2, tgt2, e2))
              +br: Bool = is_hom_edges(nv1, p, nv2, ne2, ts1, tt1, src2, tgt2, obj, tmp)
              is_hom_edges_tgt(nv1, p, nv2, ne2, ts1, tt1, src2, tgt2, obj, tmp,
                Logic.and_right(Bool.and(b1, b2), br, h), ep)

def is_hom_edges_id_go(+nv: Nat, +m: Nat, +ne: Nat,
    +src_cur: FinLib.Vec(FinLib.At(nv), m), +tgt_cur: FinLib.Vec(FinLib.At(nv), m),
    +src_full: FinLib.Vec(FinLib.At(nv), ne), +tgt_full: FinLib.Vec(FinLib.At(nv), ne),
    +mp: FinLib.Vec(FinLib.At(ne), m),
    +hs: FinLib.VecEq(FinLib.At(nv), m, src_cur, vec_comp(m, ne, nv, mp, src_full)),
    +ht: FinLib.VecEq(FinLib.At(nv), m, tgt_cur, vec_comp(m, ne, nv, mp, tgt_full))) ->
    {is_hom_edges(nv, m, nv, ne, src_cur, tgt_cur, src_full, tgt_full, FinLib.indices(nv), mp) == True{} : Bool}:
  match m:
    case 0n: {==}
    case 1n+p:
      match src_cur tgt_cur mp hs ht:
        case FinLib.Cell{s1, ts1} FinLib.Cell{t1, tt1} FinLib.Cell{e2, tmp} FinLib.Cell{hs_h, hs_t} FinLib.Cell{ht_h, ht_t}:
          +b1: Bool = FinLib.fin_eq(nv, FinLib.get(FinLib.At(nv), nv, FinLib.indices(nv), s1), FinLib.get(FinLib.At(nv), ne, src_full, e2))
          +b2: Bool = FinLib.fin_eq(nv, FinLib.get(FinLib.At(nv), nv, FinLib.indices(nv), t1), FinLib.get(FinLib.At(nv), ne, tgt_full, e2))
          Logic.and_join(Bool.and(b1, b2),
            is_hom_edges(nv, p, nv, ne, ts1, tt1, src_full, tgt_full, FinLib.indices(nv), tmp),
            Logic.and_join(b1, b2,
              FinLib.fin_eq_complete(nv,
                FinLib.get(FinLib.At(nv), nv, FinLib.indices(nv), s1), FinLib.get(FinLib.At(nv), ne, src_full, e2),
                Equal.trans(FinLib.At(nv),
                  FinLib.get(FinLib.At(nv), nv, FinLib.indices(nv), s1), s1, FinLib.get(FinLib.At(nv), ne, src_full, e2),
                  get_indices(nv, s1), hs_h)),
              FinLib.fin_eq_complete(nv,
                FinLib.get(FinLib.At(nv), nv, FinLib.indices(nv), t1), FinLib.get(FinLib.At(nv), ne, tgt_full, e2),
                Equal.trans(FinLib.At(nv),
                  FinLib.get(FinLib.At(nv), nv, FinLib.indices(nv), t1), t1, FinLib.get(FinLib.At(nv), ne, tgt_full, e2),
                  get_indices(nv, t1), ht_h))),
            is_hom_edges_id_go(nv, p, ne, ts1, tt1, src_full, tgt_full, tmp, hs_t, ht_t))

# [proof->req~dpgraph-morphisms~1]
def is_hom_id(+nv: Nat, +ne: Nat, +g: Graph<nv, ne>) ->
    {is_hom_bool(nv, ne, nv, ne, g, g, id_map(nv, ne)) == True{} : Bool}:
  match g:
    case Graph{s, t}:
      is_hom_edges_id_go(nv, ne, ne, s, t, s, t, FinLib.indices(ne),
        FinLib.vec_eq_of_eq(FinLib.At(nv), ne, s, vec_comp(ne, ne, nv, FinLib.indices(ne), s),
          Equal.sym(FinLib.Vec(FinLib.At(nv), ne), vec_comp(ne, ne, nv, FinLib.indices(ne), s), s,
            vec_id_comp(ne, nv, s))),
        FinLib.vec_eq_of_eq(FinLib.At(nv), ne, t, vec_comp(ne, ne, nv, FinLib.indices(ne), t),
          Equal.sym(FinLib.Vec(FinLib.At(nv), ne), vec_comp(ne, ne, nv, FinLib.indices(ne), t), t,
            vec_id_comp(ne, nv, t))))

def is_hom_edges_comp(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat, +nv3: Nat, +ne3: Nat,
    +src1: FinLib.Vec(FinLib.At(nv1), ne1), +tgt1: FinLib.Vec(FinLib.At(nv1), ne1),
    +src2: FinLib.Vec(FinLib.At(nv2), ne2), +tgt2: FinLib.Vec(FinLib.At(nv2), ne2),
    +src3: FinLib.Vec(FinLib.At(nv3), ne3), +tgt3: FinLib.Vec(FinLib.At(nv3), ne3),
    +fo: FinLib.Vec(FinLib.At(nv2), nv1), +fm: FinLib.Vec(FinLib.At(ne2), ne1),
    +go: FinLib.Vec(FinLib.At(nv3), nv2), +gm: FinLib.Vec(FinLib.At(ne3), ne2),
    +hf: {is_hom_edges(nv1, ne1, nv2, ne2, src1, tgt1, src2, tgt2, fo, fm) == True{} : Bool},
    +hg: {is_hom_edges(nv2, ne2, nv3, ne3, src2, tgt2, src3, tgt3, go, gm) == True{} : Bool}) ->
    {is_hom_edges(nv1, ne1, nv3, ne3, src1, tgt1, src3, tgt3,
       vec_comp(nv1, nv2, nv3, fo, go), vec_comp(ne1, ne2, ne3, fm, gm)) == True{} : Bool}:
  match ne1:
    case 0n: {==}
    case 1n+p:
      match src1 tgt1 fm:
        case FinLib.Cell{s1, ts1} FinLib.Cell{t1, tt1} FinLib.Cell{e2, tfm}:
          +b1: Bool = FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, fo, s1), FinLib.get(FinLib.At(nv2), ne2, src2, e2))
          +b2: Bool = FinLib.fin_eq(nv2, FinLib.get(FinLib.At(nv2), nv1, fo, t1), FinLib.get(FinLib.At(nv2), ne2, tgt2, e2))
          +br: Bool = is_hom_edges(nv1, p, nv2, ne2, ts1, tt1, src2, tgt2, fo, tfm)
          +h_head: {Bool.and(b1, b2) == True{} : Bool} = Logic.and_left(Bool.and(b1, b2), br, hf)
          +eq_s1: {FinLib.get(FinLib.At(nv2), nv1, fo, s1) == FinLib.get(FinLib.At(nv2), ne2, src2, e2) : FinLib.At(nv2)} =
            FinLib.fin_eq_sound(nv2, FinLib.get(FinLib.At(nv2), nv1, fo, s1), FinLib.get(FinLib.At(nv2), ne2, src2, e2),
              Logic.and_left(b1, b2, h_head))
          +eq_t1: {FinLib.get(FinLib.At(nv2), nv1, fo, t1) == FinLib.get(FinLib.At(nv2), ne2, tgt2, e2) : FinLib.At(nv2)} =
            FinLib.fin_eq_sound(nv2, FinLib.get(FinLib.At(nv2), nv1, fo, t1), FinLib.get(FinLib.At(nv2), ne2, tgt2, e2),
              Logic.and_right(b1, b2, h_head))
          +c1: Bool = FinLib.fin_eq(nv3, FinLib.get(FinLib.At(nv3), nv1, vec_comp(nv1, nv2, nv3, fo, go), s1),
            FinLib.get(FinLib.At(nv3), ne3, src3, FinLib.get(FinLib.At(ne3), ne2, gm, e2)))
          +c2: Bool = FinLib.fin_eq(nv3, FinLib.get(FinLib.At(nv3), nv1, vec_comp(nv1, nv2, nv3, fo, go), t1),
            FinLib.get(FinLib.At(nv3), ne3, tgt3, FinLib.get(FinLib.At(ne3), ne2, gm, e2)))
          +eq_s: {FinLib.get(FinLib.At(nv3), nv1, vec_comp(nv1, nv2, nv3, fo, go), s1) ==
                  FinLib.get(FinLib.At(nv3), ne3, src3, FinLib.get(FinLib.At(ne3), ne2, gm, e2)) : FinLib.At(nv3)} =
            Equal.trans(FinLib.At(nv3),
              FinLib.get(FinLib.At(nv3), nv1, vec_comp(nv1, nv2, nv3, fo, go), s1),
              FinLib.get(FinLib.At(nv3), nv2, go, FinLib.get(FinLib.At(nv2), nv1, fo, s1)),
              FinLib.get(FinLib.At(nv3), ne3, src3, FinLib.get(FinLib.At(ne3), ne2, gm, e2)),
              vec_comp_get(nv1, nv2, nv3, fo, go, s1),
              Equal.trans(FinLib.At(nv3),
                FinLib.get(FinLib.At(nv3), nv2, go, FinLib.get(FinLib.At(nv2), nv1, fo, s1)),
                FinLib.get(FinLib.At(nv3), nv2, go, FinLib.get(FinLib.At(nv2), ne2, src2, e2)),
                FinLib.get(FinLib.At(nv3), ne3, src3, FinLib.get(FinLib.At(ne3), ne2, gm, e2)),
                Equal.cong(FinLib.At(nv2), FinLib.At(nv3), x => FinLib.get(FinLib.At(nv3), nv2, go, x),
                  FinLib.get(FinLib.At(nv2), nv1, fo, s1), FinLib.get(FinLib.At(nv2), ne2, src2, e2), eq_s1),
                is_hom_edges_src(nv2, ne2, nv3, ne3, src2, tgt2, src3, tgt3, go, gm, hg, e2)))
          +eq_t: {FinLib.get(FinLib.At(nv3), nv1, vec_comp(nv1, nv2, nv3, fo, go), t1) ==
                  FinLib.get(FinLib.At(nv3), ne3, tgt3, FinLib.get(FinLib.At(ne3), ne2, gm, e2)) : FinLib.At(nv3)} =
            Equal.trans(FinLib.At(nv3),
              FinLib.get(FinLib.At(nv3), nv1, vec_comp(nv1, nv2, nv3, fo, go), t1),
              FinLib.get(FinLib.At(nv3), nv2, go, FinLib.get(FinLib.At(nv2), nv1, fo, t1)),
              FinLib.get(FinLib.At(nv3), ne3, tgt3, FinLib.get(FinLib.At(ne3), ne2, gm, e2)),
              vec_comp_get(nv1, nv2, nv3, fo, go, t1),
              Equal.trans(FinLib.At(nv3),
                FinLib.get(FinLib.At(nv3), nv2, go, FinLib.get(FinLib.At(nv2), nv1, fo, t1)),
                FinLib.get(FinLib.At(nv3), nv2, go, FinLib.get(FinLib.At(nv2), ne2, tgt2, e2)),
                FinLib.get(FinLib.At(nv3), ne3, tgt3, FinLib.get(FinLib.At(ne3), ne2, gm, e2)),
                Equal.cong(FinLib.At(nv2), FinLib.At(nv3), x => FinLib.get(FinLib.At(nv3), nv2, go, x),
                  FinLib.get(FinLib.At(nv2), nv1, fo, t1), FinLib.get(FinLib.At(nv2), ne2, tgt2, e2), eq_t1),
                is_hom_edges_tgt(nv2, ne2, nv3, ne3, src2, tgt2, src3, tgt3, go, gm, hg, e2)))
          Logic.and_join(Bool.and(c1, c2),
            is_hom_edges(nv1, p, nv3, ne3, ts1, tt1, src3, tgt3,
              vec_comp(nv1, nv2, nv3, fo, go), vec_comp(p, ne2, ne3, tfm, gm)),
            Logic.and_join(c1, c2,
              FinLib.fin_eq_complete(nv3,
                FinLib.get(FinLib.At(nv3), nv1, vec_comp(nv1, nv2, nv3, fo, go), s1),
                FinLib.get(FinLib.At(nv3), ne3, src3, FinLib.get(FinLib.At(ne3), ne2, gm, e2)), eq_s),
              FinLib.fin_eq_complete(nv3,
                FinLib.get(FinLib.At(nv3), nv1, vec_comp(nv1, nv2, nv3, fo, go), t1),
                FinLib.get(FinLib.At(nv3), ne3, tgt3, FinLib.get(FinLib.At(ne3), ne2, gm, e2)), eq_t)),
            is_hom_edges_comp(nv1, p, nv2, ne2, nv3, ne3, ts1, tt1, src2, tgt2, src3, tgt3,
              fo, tfm, go, gm, Logic.and_right(Bool.and(b1, b2), br, hf), hg))

# [proof->req~dpgraph-morphisms~1]
def is_hom_comp(+nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat, +nv3: Nat, +ne3: Nat,
    +g1: Graph<nv1, ne1>, +g2: Graph<nv2, ne2>, +g3: Graph<nv3, ne3>,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +g: GraphMap<nv2, ne2, nv3, ne3>,
    +hf: {is_hom_bool(nv1, ne1, nv2, ne2, g1, g2, f) == True{} : Bool},
    +hg: {is_hom_bool(nv2, ne2, nv3, ne3, g2, g3, g) == True{} : Bool}) ->
    {is_hom_bool(nv1, ne1, nv3, ne3, g1, g3,
       comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, g)) == True{} : Bool}:
  match g1 g2 g3 f g:
    case Graph{s1, t1} Graph{s2, t2} Graph{s3, t3} GraphMap{fo, fm} GraphMap{go, gm}:
      is_hom_edges_comp(nv1, ne1, nv2, ne2, nv3, ne3, s1, t1, s2, t2, s3, t3,
        fo, fm, go, gm, hf, hg)

# ---------------------------------------------------------------------------
# Formulas and translation (SoSyM B.4, Definitions 8 and 10)
# ---------------------------------------------------------------------------

# [impl->req~dpgraph-core~1]
type Formula<-S: Data, -nv: Nat, -ne: Nat> is Data:
  Formula{+sym: S, +anv: Nat, +ane: Nat, +binding: GraphMap<anv, ane, nv, ne>}

# [impl->req~formula-translation~1]
def translate(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +phi: Formula<S, nv1, ne1>,
    +f: GraphMap<nv1, ne1, nv2, ne2>) -> Formula<S, nv2, ne2>:
  match phi:
    case Formula{sym, anv, ane, binding}:
      Formula{sym, anv, ane, comp_map(anv, ane, nv1, ne1, nv2, ne2, binding, f)}

def translate_list(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +xs: List<&2, Formula<S, nv1, ne1>>,
    +f: GraphMap<nv1, ne1, nv2, ne2>) -> List<&2, Formula<S, nv2, ne2>>:
  match xs:
    case Nil{}: Nil{}
    case h <> t: translate(S, nv1, ne1, nv2, ne2, h, f) <> translate_list(S, nv1, ne1, nv2, ne2, t, f)

# [proof->req~formula-translation~1]
def translate_id(-S: Data, +nv: Nat, +ne: Nat, +phi: Formula<S, nv, ne>) ->
    {translate(S, nv, ne, nv, ne, phi, id_map(nv, ne)) == phi : Formula<S, nv, ne>}:
  match phi:
    case Formula{sym, anv, ane, binding}:
      Equal.cong(GraphMap<anv, ane, nv, ne>, Formula<S, nv, ne>,
        b => Formula{sym, anv, ane, b},
        comp_map(anv, ane, nv, ne, nv, ne, binding, id_map(nv, ne)),
        binding, map_comp_id(anv, ane, nv, ne, binding))

# [proof->req~formula-translation~1]
def translate_comp(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat, +nv3: Nat, +ne3: Nat,
    +phi: Formula<S, nv1, ne1>,
    +f: GraphMap<nv1, ne1, nv2, ne2>,
    +j: GraphMap<nv2, ne2, nv3, ne3>) ->
    {translate(S, nv2, ne2, nv3, ne3, translate(S, nv1, ne1, nv2, ne2, phi, f), j) ==
     translate(S, nv1, ne1, nv3, ne3, phi, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)) :
     Formula<S, nv3, ne3>}:
  match phi:
    case Formula{sym, anv, ane, binding}:
      Equal.cong(GraphMap<anv, ane, nv3, ne3>, Formula<S, nv3, ne3>,
        b => Formula{sym, anv, ane, b},
        comp_map(anv, ane, nv2, ne2, nv3, ne3,
          comp_map(anv, ane, nv1, ne1, nv2, ne2, binding, f), j),
        comp_map(anv, ane, nv1, ne1, nv3, ne3,
          binding, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)),
        map_comp_assoc(anv, ane, nv1, ne1, nv2, ne2, nv3, ne3, binding, f, j))

# ---------------------------------------------------------------------------
# DP-graphs and declaration-preserving morphisms (SoSyM B.4, Definitions 9–10)
# ---------------------------------------------------------------------------

# [impl->req~dpgraph-core~1]
type DPGraph<-S: Data, -nv: Nat, -ne: Nat> is Data:
  DPGraph{+carrier: Graph<nv, ne>, +decls: List<&2, Formula<S, nv, ne>>}

def dp_carrier(-S: Data, -nv: Nat, -ne: Nat, g: DPGraph<S, nv, ne>) -> Graph<nv, ne>:
  match g:
    case DPGraph{c, _}: c

def dp_decls(-S: Data, -nv: Nat, -ne: Nat, g: DPGraph<S, nv, ne>) ->
    List<&2, Formula<S, nv, ne>>:
  match g:
    case DPGraph{_, d}: d

# [impl->req~dpgraph-morphisms~1]
def MemFormula(-S: Data, -nv: Nat, -ne: Nat,
    +phi: Formula<S, nv, ne>, +xs: List<&2, Formula<S, nv, ne>>) -> Data:
  match xs:
    case Nil{}: Empty
    case h <> t: Logic.OrData({phi == h : Formula<S, nv, ne>}, MemFormula(S, nv, ne, phi, t))

def mem_rewrite(-S: Data, -nv: Nat, -ne: Nat,
    +phi1: Formula<S, nv, ne>, +phi2: Formula<S, nv, ne>,
    +xs: List<&2, Formula<S, nv, ne>>,
    eq: {phi1 == phi2 : Formula<S, nv, ne>},
    m: MemFormula(S, nv, ne, phi2, xs)) -> MemFormula(S, nv, ne, phi1, xs):
  %Equal.sym(Formula<S, nv, ne>, phi1, phi2, eq) : MemFormula(S, nv, ne, _, xs)
  m

def mem_rewrite_bind(-S: Data, -nv: Nat, -ne: Nat,
    +sym: S, +anv: Nat, +ane: Nat,
    +b1: GraphMap<anv, ane, nv, ne>, +b2: GraphMap<anv, ane, nv, ne>,
    +xs: List<&2, Formula<S, nv, ne>>,
    eq: {b1 == b2 : GraphMap<anv, ane, nv, ne>},
    m: MemFormula(S, nv, ne, Formula{sym, anv, ane, b2}, xs)) ->
    MemFormula(S, nv, ne, Formula{sym, anv, ane, b1}, xs):
  %Equal.sym(GraphMap<anv, ane, nv, ne>, b1, b2, eq) : MemFormula(S, nv, ne, Formula{sym, anv, ane, _}, xs)
  m

def mem_rewrite_bind_trans(-S: Data, -nv: Nat, -ne: Nat,
    +sym: S, +anv: Nat, +ane: Nat,
    +b1: GraphMap<anv, ane, nv, ne>, +b2: GraphMap<anv, ane, nv, ne>, +b3: GraphMap<anv, ane, nv, ne>,
    +xs: List<&2, Formula<S, nv, ne>>,
    e1: {b1 == b2 : GraphMap<anv, ane, nv, ne>}, e2: {b2 == b3 : GraphMap<anv, ane, nv, ne>}) ->
    @+m: MemFormula(S, nv, ne, Formula{sym, anv, ane, b3}, xs) ->
    {mem_rewrite_bind(S, nv, ne, sym, anv, ane, b1, b2, xs, e1,
       mem_rewrite_bind(S, nv, ne, sym, anv, ane, b2, b3, xs, e2, m)) ==
     mem_rewrite_bind(S, nv, ne, sym, anv, ane, b1, b3, xs,
       Equal.trans(GraphMap<anv, ane, nv, ne>, b1, b2, b3, e1, e2), m) :
     MemFormula(S, nv, ne, Formula{sym, anv, ane, b1}, xs)}:
  %h2@e2 : @+m: MemFormula(S, nv, ne, Formula{sym, anv, ane, _}, xs) ->
    {mem_rewrite_bind(S, nv, ne, sym, anv, ane, b1, b2, xs, e1,
       mem_rewrite_bind(S, nv, ne, sym, anv, ane, b2, _, xs, h2, m)) ==
     mem_rewrite_bind(S, nv, ne, sym, anv, ane, b1, _, xs,
       Equal.trans(GraphMap<anv, ane, nv, ne>, b1, b2, _, e1, h2), m) :
     MemFormula(S, nv, ne, Formula{sym, anv, ane, b1}, xs)}
  %h1@e1 : @+m: MemFormula(S, nv, ne, Formula{sym, anv, ane, _}, xs) ->
    {mem_rewrite_bind(S, nv, ne, sym, anv, ane, b1, _, xs, h1,
       mem_rewrite_bind(S, nv, ne, sym, anv, ane, _, _, xs, {==}, m)) ==
     mem_rewrite_bind(S, nv, ne, sym, anv, ane, b1, _, xs,
       Equal.trans(GraphMap<anv, ane, nv, ne>, b1, _, _, h1, {==}), m) :
     MemFormula(S, nv, ne, Formula{sym, anv, ane, b1}, xs)}
  +m => {==}

def mem_rewrite_bind_uip(-S: Data, +nv: Nat, +ne: Nat,
    +sym: S, +anv: Nat, +ane: Nat,
    +b1: GraphMap<anv, ane, nv, ne>, +b2: GraphMap<anv, ane, nv, ne>,
    +xs: List<&2, Formula<S, nv, ne>>,
    +e1: {b1 == b2 : GraphMap<anv, ane, nv, ne>}, +e2: {b1 == b2 : GraphMap<anv, ane, nv, ne>},
    +m: MemFormula(S, nv, ne, Formula{sym, anv, ane, b2}, xs)) ->
    {mem_rewrite_bind(S, nv, ne, sym, anv, ane, b1, b2, xs, e1, m) ==
     mem_rewrite_bind(S, nv, ne, sym, anv, ane, b1, b2, xs, e2, m) :
     MemFormula(S, nv, ne, Formula{sym, anv, ane, b1}, xs)}:
  %graph_map_path_unique(anv, ane, nv, ne, b1, b2, e1, e2) :
    {mem_rewrite_bind(S, nv, ne, sym, anv, ane, b1, b2, xs, e1, m) ==
     mem_rewrite_bind(S, nv, ne, sym, anv, ane, b1, b2, xs, _, m) :
     MemFormula(S, nv, ne, Formula{sym, anv, ane, b1}, xs)}
  {==}

# [impl->req~dpgraph-morphisms~1]
def PreservesDecls(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +src_decls: List<&2, Formula<S, nv1, ne1>>,
    +tgt_decls: List<&2, Formula<S, nv2, ne2>>,
    +f: GraphMap<nv1, ne1, nv2, ne2>) -> Data:
  match src_decls:
    case Nil{}: Unit
    case phi <> rest:
      Logic.And(
        MemFormula(S, nv2, ne2, translate(S, nv1, ne1, nv2, ne2, phi, f), tgt_decls),
        PreservesDecls(S, nv1, ne1, nv2, ne2, rest, tgt_decls, f))

def preserves_lookup(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +decls1: List<&2, Formula<S, nv1, ne1>>, +decls2: List<&2, Formula<S, nv2, ne2>>,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +phi: Formula<S, nv1, ne1>,
    +m: MemFormula(S, nv1, ne1, phi, decls1),
    +p: PreservesDecls(S, nv1, ne1, nv2, ne2, decls1, decls2, f)) ->
    MemFormula(S, nv2, ne2, translate(S, nv1, ne1, nv2, ne2, phi, f), decls2):
  match decls1:
    case Nil{}:
      Empty.absurd(MemFormula(S, nv2, ne2, translate(S, nv1, ne1, nv2, ne2, phi, f), decls2), m)
    case h <> t:
      match m p:
        case Inl{eq} Tuple{ph, _}:
          mem_rewrite(S, nv2, ne2,
            translate(S, nv1, ne1, nv2, ne2, phi, f), translate(S, nv1, ne1, nv2, ne2, h, f), decls2,
            Equal.cong(Formula<S, nv1, ne1>, Formula<S, nv2, ne2>,
              x => translate(S, nv1, ne1, nv2, ne2, x, f), phi, h, eq), ph)
        case Inr{mt} Tuple{_, pt}:
          preserves_lookup(S, nv1, ne1, nv2, ne2, t, decls2, f, phi, mt, pt)

def preserves_lookup_bind_go(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +decls1: List<&2, Formula<S, nv1, ne1>>, +decls2: List<&2, Formula<S, nv2, ne2>>,
    +f: GraphMap<nv1, ne1, nv2, ne2>,
    +sym: S, +anv: Nat, +ane: Nat,
    +b1: GraphMap<anv, ane, nv1, ne1>, +b2: GraphMap<anv, ane, nv1, ne1>,
    eq: {b1 == b2 : GraphMap<anv, ane, nv1, ne1>},
    +pr: PreservesDecls(S, nv1, ne1, nv2, ne2, decls1, decls2, f)) ->
    @+m: MemFormula(S, nv1, ne1, Formula{sym, anv, ane, b2}, decls1) ->
    {preserves_lookup(S, nv1, ne1, nv2, ne2, decls1, decls2, f, Formula{sym, anv, ane, b1},
       mem_rewrite_bind(S, nv1, ne1, sym, anv, ane, b1, b2, decls1, eq, m), pr) ==
     mem_rewrite_bind(S, nv2, ne2, sym, anv, ane,
       comp_map(anv, ane, nv1, ne1, nv2, ne2, b1, f),
       comp_map(anv, ane, nv1, ne1, nv2, ne2, b2, f), decls2,
       Equal.cong(GraphMap<anv, ane, nv1, ne1>, GraphMap<anv, ane, nv2, ne2>,
         x => comp_map(anv, ane, nv1, ne1, nv2, ne2, x, f), b1, b2, eq),
       preserves_lookup(S, nv1, ne1, nv2, ne2, decls1, decls2, f, Formula{sym, anv, ane, b2}, m, pr)) :
     MemFormula(S, nv2, ne2, Formula{sym, anv, ane, comp_map(anv, ane, nv1, ne1, nv2, ne2, b1, f)}, decls2)}:
  %h@eq : @+m: MemFormula(S, nv1, ne1, Formula{sym, anv, ane, _}, decls1) ->
    {preserves_lookup(S, nv1, ne1, nv2, ne2, decls1, decls2, f, Formula{sym, anv, ane, b1},
       mem_rewrite_bind(S, nv1, ne1, sym, anv, ane, b1, _, decls1, h, m), pr) ==
     mem_rewrite_bind(S, nv2, ne2, sym, anv, ane,
       comp_map(anv, ane, nv1, ne1, nv2, ne2, b1, f),
       comp_map(anv, ane, nv1, ne1, nv2, ne2, _, f), decls2,
       Equal.cong(GraphMap<anv, ane, nv1, ne1>, GraphMap<anv, ane, nv2, ne2>,
         x => comp_map(anv, ane, nv1, ne1, nv2, ne2, x, f), b1, _, h),
       preserves_lookup(S, nv1, ne1, nv2, ne2, decls1, decls2, f, Formula{sym, anv, ane, _}, m, pr)) :
     MemFormula(S, nv2, ne2, Formula{sym, anv, ane, comp_map(anv, ane, nv1, ne1, nv2, ne2, b1, f)}, decls2)}
  +m => {==}

def preserves_weaken_tail(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +src_decls: List<&2, Formula<S, nv1, ne1>>, +h: Formula<S, nv2, ne2>,
    +tgt_decls: List<&2, Formula<S, nv2, ne2>>, +f: GraphMap<nv1, ne1, nv2, ne2>,
    +p: PreservesDecls(S, nv1, ne1, nv2, ne2, src_decls, tgt_decls, f)) ->
    PreservesDecls(S, nv1, ne1, nv2, ne2, src_decls, h <> tgt_decls, f):
  match src_decls:
    case Nil{}: Unit{}
    case _ <> rest:
      match p:
        case (pm, pr): (Inr{pm}, preserves_weaken_tail(S, nv1, ne1, nv2, ne2, rest, h, tgt_decls, f, pr))

def id_preserves_decls(-S: Data, +nv: Nat, +ne: Nat, +decls: List<&2, Formula<S, nv, ne>>) ->
    PreservesDecls(S, nv, ne, nv, ne, decls, decls, id_map(nv, ne)):
  match decls:
    case Nil{}: Unit{}
    case phi <> rest:
      (Inl{translate_id(S, nv, ne, phi)},
       preserves_weaken_tail(S, nv, ne, nv, ne, rest, phi, rest, id_map(nv, ne),
         id_preserves_decls(S, nv, ne, rest)))

def comp_mem_step(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat, +nv3: Nat, +ne3: Nat,
    +decls2: List<&2, Formula<S, nv2, ne2>>, +decls3: List<&2, Formula<S, nv3, ne3>>,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +j: GraphMap<nv2, ne2, nv3, ne3>,
    +phi: Formula<S, nv1, ne1>,
    +mf: MemFormula(S, nv2, ne2, translate(S, nv1, ne1, nv2, ne2, phi, f), decls2),
    +pj: PreservesDecls(S, nv2, ne2, nv3, ne3, decls2, decls3, j)) ->
    MemFormula(S, nv3, ne3,
      translate(S, nv1, ne1, nv3, ne3, phi, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)), decls3):
  match phi:
    case Formula{sym, anv, ane, b}:
      mem_rewrite_bind(S, nv3, ne3, sym, anv, ane,
        comp_map(anv, ane, nv1, ne1, nv3, ne3, b, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)),
        comp_map(anv, ane, nv2, ne2, nv3, ne3, comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f), j),
        decls3,
        Equal.sym(GraphMap<anv, ane, nv3, ne3>,
          comp_map(anv, ane, nv2, ne2, nv3, ne3, comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f), j),
          comp_map(anv, ane, nv1, ne1, nv3, ne3, b, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)),
          map_comp_assoc(anv, ane, nv1, ne1, nv2, ne2, nv3, ne3, b, f, j)),
        preserves_lookup(S, nv2, ne2, nv3, ne3, decls2, decls3, j,
          Formula{sym, anv, ane, comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f)}, mf, pj))

def comp_preserves_decls(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat, +nv3: Nat, +ne3: Nat,
    +decls1: List<&2, Formula<S, nv1, ne1>>,
    +decls2: List<&2, Formula<S, nv2, ne2>>,
    +decls3: List<&2, Formula<S, nv3, ne3>>,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +j: GraphMap<nv2, ne2, nv3, ne3>,
    +pf: PreservesDecls(S, nv1, ne1, nv2, ne2, decls1, decls2, f),
    +pj: PreservesDecls(S, nv2, ne2, nv3, ne3, decls2, decls3, j)) ->
    PreservesDecls(S, nv1, ne1, nv3, ne3, decls1, decls3,
      comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)):
  match decls1:
    case Nil{}: Unit{}
    case phi <> rest:
      match pf:
        case (mf, pf_rest):
          (comp_mem_step(S, nv1, ne1, nv2, ne2, nv3, ne3, decls2, decls3, f, j, phi, mf, pj),
           comp_preserves_decls(S, nv1, ne1, nv2, ne2, nv3, ne3, rest, decls2, decls3, f, j, pf_rest, pj))

# [impl->req~dpgraph-morphisms~1]
type Hom<-S: Data, -nv1: Nat, -ne1: Nat, -nv2: Nat, -ne2: Nat,
    -g1: DPGraph<S, nv1, ne1>, -g2: DPGraph<S, nv2, ne2>> is Data:
  Hom{
    +gmap: GraphMap<nv1, ne1, nv2, ne2>,
    +hom_ok: {is_hom_bool(nv1, ne1, nv2, ne2,
        dp_carrier(S, nv1, ne1, g1), dp_carrier(S, nv2, ne2, g2), gmap) == True{} : Bool},
    +preserves: PreservesDecls(S, nv1, ne1, nv2, ne2,
        dp_decls(S, nv1, ne1, g1), dp_decls(S, nv2, ne2, g2), gmap)
  }

def hom_gmap(-S: Data, -nv1: Nat, -ne1: Nat, -nv2: Nat, -ne2: Nat,
    -g1: DPGraph<S, nv1, ne1>, -g2: DPGraph<S, nv2, ne2>,
    h: Hom<S, nv1, ne1, nv2, ne2, g1, g2>) -> GraphMap<nv1, ne1, nv2, ne2>:
  match h:
    case Hom{gm, _, _}: gm

# [impl->req~dpgraph-category~1]
def id_hom(-S: Data, +nv: Nat, +ne: Nat, +g: DPGraph<S, nv, ne>) ->
    Hom<S, nv, ne, nv, ne, g, g>:
  match g:
    case DPGraph{c, d}:
      Hom{id_map(nv, ne), is_hom_id(nv, ne, c), id_preserves_decls(S, nv, ne, d)}

# [impl->req~dpgraph-category~1]
def comp_hom(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat, +nv3: Nat, +ne3: Nat,
    +g1: DPGraph<S, nv1, ne1>, +g2: DPGraph<S, nv2, ne2>, +g3: DPGraph<S, nv3, ne3>,
    +f: Hom<S, nv1, ne1, nv2, ne2, g1, g2>,
    +j: Hom<S, nv2, ne2, nv3, ne3, g2, g3>) -> Hom<S, nv1, ne1, nv3, ne3, g1, g3>:
  match g1 g2 g3 f j:
    case DPGraph{c1, d1} DPGraph{c2, d2} DPGraph{c3, d3} Hom{fm, fh, fp} Hom{jm, jh, jp}:
      Hom{
        comp_map(nv1, ne1, nv2, ne2, nv3, ne3, fm, jm),
        is_hom_comp(nv1, ne1, nv2, ne2, nv3, ne3, c1, c2, c3, fm, jm, fh, jh),
        comp_preserves_decls(S, nv1, ne1, nv2, ne2, nv3, ne3, d1, d2, d3, fm, jm, fp, jp)
      }

# [proof->req~dpgraph-morphisms~1]
def hom_preserves_mem(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +g1: DPGraph<S, nv1, ne1>, +g2: DPGraph<S, nv2, ne2>,
    +f: Hom<S, nv1, ne1, nv2, ne2, g1, g2>,
    +phi: Formula<S, nv1, ne1>,
    +m: MemFormula(S, nv1, ne1, phi, dp_decls(S, nv1, ne1, g1))) ->
    MemFormula(S, nv2, ne2,
      translate(S, nv1, ne1, nv2, ne2, phi, hom_gmap(S, nv1, ne1, nv2, ne2, g1, g2, f)),
      dp_decls(S, nv2, ne2, g2)):
  match g1 g2 f:
    case DPGraph{_, d1} DPGraph{_, d2} Hom{fm, _, fp}:
      preserves_lookup(S, nv1, ne1, nv2, ne2, d1, d2, fm, phi, m, fp)

# Compact full Hom associativity via mem_rewrite_bind + GraphMap UIP.
def preserves_lookup_comp_head(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat, +nv3: Nat, +ne3: Nat,
    +d2: List<&2, Formula<S, nv2, ne2>>, +d3: List<&2, Formula<S, nv3, ne3>>,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +j: GraphMap<nv2, ne2, nv3, ne3>,
    +phi: Formula<S, nv1, ne1>, +h: Formula<S, nv1, ne1>,
    eq: {phi == h : Formula<S, nv1, ne1>},
    +pj: PreservesDecls(S, nv2, ne2, nv3, ne3, d2, d3, j)) ->
    @+ph: MemFormula(S, nv2, ne2, translate(S, nv1, ne1, nv2, ne2, h, f), d2) ->
    {mem_rewrite(S, nv3, ne3,
       translate(S, nv1, ne1, nv3, ne3, phi, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)),
       translate(S, nv1, ne1, nv3, ne3, h, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)), d3,
       Equal.cong(Formula<S, nv1, ne1>, Formula<S, nv3, ne3>,
         x => translate(S, nv1, ne1, nv3, ne3, x, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)), phi, h, eq),
       comp_mem_step(S, nv1, ne1, nv2, ne2, nv3, ne3, d2, d3, f, j, h, ph, pj)) ==
     comp_mem_step(S, nv1, ne1, nv2, ne2, nv3, ne3, d2, d3, f, j, phi,
       mem_rewrite(S, nv2, ne2,
         translate(S, nv1, ne1, nv2, ne2, phi, f), translate(S, nv1, ne1, nv2, ne2, h, f), d2,
         Equal.cong(Formula<S, nv1, ne1>, Formula<S, nv2, ne2>,
           x => translate(S, nv1, ne1, nv2, ne2, x, f), phi, h, eq), ph), pj) :
     MemFormula(S, nv3, ne3,
       translate(S, nv1, ne1, nv3, ne3, phi, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)), d3)}:
  %heq@eq : @+ph: MemFormula(S, nv2, ne2, translate(S, nv1, ne1, nv2, ne2, _, f), d2) ->
    {mem_rewrite(S, nv3, ne3,
       translate(S, nv1, ne1, nv3, ne3, phi, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)),
       translate(S, nv1, ne1, nv3, ne3, _, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)), d3,
       Equal.cong(Formula<S, nv1, ne1>, Formula<S, nv3, ne3>,
         x => translate(S, nv1, ne1, nv3, ne3, x, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)), phi, _, heq),
       comp_mem_step(S, nv1, ne1, nv2, ne2, nv3, ne3, d2, d3, f, j, _, ph, pj)) ==
     comp_mem_step(S, nv1, ne1, nv2, ne2, nv3, ne3, d2, d3, f, j, phi,
       mem_rewrite(S, nv2, ne2,
         translate(S, nv1, ne1, nv2, ne2, phi, f), translate(S, nv1, ne1, nv2, ne2, _, f), d2,
         Equal.cong(Formula<S, nv1, ne1>, Formula<S, nv2, ne2>,
           x => translate(S, nv1, ne1, nv2, ne2, x, f), phi, _, heq), ph), pj) :
     MemFormula(S, nv3, ne3,
       translate(S, nv1, ne1, nv3, ne3, phi, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)), d3)}
  +ph => {==}

def preserves_lookup_comp(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat, +nv3: Nat, +ne3: Nat,
    +d1: List<&2, Formula<S, nv1, ne1>>, +d2: List<&2, Formula<S, nv2, ne2>>, +d3: List<&2, Formula<S, nv3, ne3>>,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +j: GraphMap<nv2, ne2, nv3, ne3>,
    +phi: Formula<S, nv1, ne1>, +m: MemFormula(S, nv1, ne1, phi, d1),
    +pf: PreservesDecls(S, nv1, ne1, nv2, ne2, d1, d2, f),
    +pj: PreservesDecls(S, nv2, ne2, nv3, ne3, d2, d3, j)) ->
    {preserves_lookup(S, nv1, ne1, nv3, ne3, d1, d3,
       comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j), phi, m,
       comp_preserves_decls(S, nv1, ne1, nv2, ne2, nv3, ne3, d1, d2, d3, f, j, pf, pj)) ==
     comp_mem_step(S, nv1, ne1, nv2, ne2, nv3, ne3, d2, d3, f, j, phi,
       preserves_lookup(S, nv1, ne1, nv2, ne2, d1, d2, f, phi, m, pf), pj) :
     MemFormula(S, nv3, ne3,
       translate(S, nv1, ne1, nv3, ne3, phi, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)), d3)}:
  match d1:
    case Nil{}:
      Empty.absurd(
        {preserves_lookup(S, nv1, ne1, nv3, ne3, Nil{}, d3,
           comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j), phi, m,
           comp_preserves_decls(S, nv1, ne1, nv2, ne2, nv3, ne3, Nil{}, d2, d3, f, j, pf, pj)) ==
         comp_mem_step(S, nv1, ne1, nv2, ne2, nv3, ne3, d2, d3, f, j, phi,
           preserves_lookup(S, nv1, ne1, nv2, ne2, Nil{}, d2, f, phi, m, pf), pj) :
         MemFormula(S, nv3, ne3,
           translate(S, nv1, ne1, nv3, ne3, phi, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)), d3)}, m)
    case h <> t:
      match m pf:
        case Inl{eq} Tuple{ph, _}:
          preserves_lookup_comp_head(S, nv1, ne1, nv2, ne2, nv3, ne3, d2, d3, f, j, phi, h, eq, pj)(ph)
        case Inr{mt} Tuple{_, pt}:
          preserves_lookup_comp(S, nv1, ne1, nv2, ne2, nv3, ne3, t, d2, d3, f, j, phi, mt, pt, pj)

def preserves_transport(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +d1: List<&2, Formula<S, nv1, ne1>>, +d2: List<&2, Formula<S, nv2, ne2>>,
    +f1: GraphMap<nv1, ne1, nv2, ne2>, +f2: GraphMap<nv1, ne1, nv2, ne2>,
    ef: {f1 == f2 : GraphMap<nv1, ne1, nv2, ne2>},
    p: PreservesDecls(S, nv1, ne1, nv2, ne2, d1, d2, f1)) ->
    PreservesDecls(S, nv1, ne1, nv2, ne2, d1, d2, f2):
  %ef : PreservesDecls(S, nv1, ne1, nv2, ne2, d1, d2, _)
  p

def preserves_transport_nil(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +d2: List<&2, Formula<S, nv2, ne2>>,
    +f1: GraphMap<nv1, ne1, nv2, ne2>, +f2: GraphMap<nv1, ne1, nv2, ne2>,
    ef: {f1 == f2 : GraphMap<nv1, ne1, nv2, ne2>}) ->
    {preserves_transport(S, nv1, ne1, nv2, ne2, Nil{}, d2, f1, f2, ef, Unit{}) == Unit{} : Unit}:
  %h@ef : {preserves_transport(S, nv1, ne1, nv2, ne2, Nil{}, d2, f1, _, h, Unit{}) == Unit{} : Unit}
  {==}

def preserves_transport_cons_bind(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +sym: S, +anv: Nat, +ane: Nat, +b: GraphMap<anv, ane, nv1, ne1>,
    +rest: List<&2, Formula<S, nv1, ne1>>, +d2: List<&2, Formula<S, nv2, ne2>>,
    +f1: GraphMap<nv1, ne1, nv2, ne2>, +f2: GraphMap<nv1, ne1, nv2, ne2>,
    ef: {f1 == f2 : GraphMap<nv1, ne1, nv2, ne2>},
    +m: MemFormula(S, nv2, ne2, Formula{sym, anv, ane, comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f1)}, d2),
    +pr: PreservesDecls(S, nv1, ne1, nv2, ne2, rest, d2, f1)) ->
    {preserves_transport(S, nv1, ne1, nv2, ne2, Formula{sym, anv, ane, b} <> rest, d2, f1, f2, ef, (m, pr)) ==
     (mem_rewrite_bind(S, nv2, ne2, sym, anv, ane,
        comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f2),
        comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f1), d2,
        Equal.sym(GraphMap<anv, ane, nv2, ne2>,
          comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f1),
          comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f2),
          Equal.cong(GraphMap<nv1, ne1, nv2, ne2>, GraphMap<anv, ane, nv2, ne2>,
            gm => comp_map(anv, ane, nv1, ne1, nv2, ne2, b, gm), f1, f2, ef)), m),
      preserves_transport(S, nv1, ne1, nv2, ne2, rest, d2, f1, f2, ef, pr)) :
     PreservesDecls(S, nv1, ne1, nv2, ne2, Formula{sym, anv, ane, b} <> rest, d2, f2)}:
  %h@ef : {preserves_transport(S, nv1, ne1, nv2, ne2, Formula{sym, anv, ane, b} <> rest, d2, f1, _, h, (m, pr)) ==
           (mem_rewrite_bind(S, nv2, ne2, sym, anv, ane,
              comp_map(anv, ane, nv1, ne1, nv2, ne2, b, _),
              comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f1), d2,
              Equal.sym(GraphMap<anv, ane, nv2, ne2>,
                comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f1),
                comp_map(anv, ane, nv1, ne1, nv2, ne2, b, _),
                Equal.cong(GraphMap<nv1, ne1, nv2, ne2>, GraphMap<anv, ane, nv2, ne2>,
                  gm => comp_map(anv, ane, nv1, ne1, nv2, ne2, b, gm), f1, _, h)), m),
            preserves_transport(S, nv1, ne1, nv2, ne2, rest, d2, f1, _, h, pr)) :
           PreservesDecls(S, nv1, ne1, nv2, ne2, Formula{sym, anv, ane, b} <> rest, d2, _)}
  {==}

def assoc_bind_head(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +nv3: Nat, +ne3: Nat, +nv4: Nat, +ne4: Nat,
    +sym: S, +anv: Nat, +ane: Nat, +b: GraphMap<anv, ane, nv1, ne1>,
    +d2: List<&2, Formula<S, nv2, ne2>>, +d3: List<&2, Formula<S, nv3, ne3>>, +d4: List<&2, Formula<S, nv4, ne4>>,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +j: GraphMap<nv2, ne2, nv3, ne3>, +m: GraphMap<nv3, ne3, nv4, ne4>,
    +mf: MemFormula(S, nv2, ne2, Formula{sym, anv, ane, comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f)}, d2),
    +pj: PreservesDecls(S, nv2, ne2, nv3, ne3, d2, d3, j),
    +pm: PreservesDecls(S, nv3, ne3, nv4, ne4, d3, d4, m)) ->
    {mem_rewrite_bind(S, nv4, ne4, sym, anv, ane,
       comp_map(anv, ane, nv1, ne1, nv4, ne4, b,
         comp_map(nv1, ne1, nv2, ne2, nv4, ne4, f, comp_map(nv2, ne2, nv3, ne3, nv4, ne4, j, m))),
       comp_map(anv, ane, nv1, ne1, nv4, ne4, b,
         comp_map(nv1, ne1, nv3, ne3, nv4, ne4, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j), m)), d4,
       Equal.sym(GraphMap<anv, ane, nv4, ne4>,
         comp_map(anv, ane, nv1, ne1, nv4, ne4, b,
           comp_map(nv1, ne1, nv3, ne3, nv4, ne4, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j), m)),
         comp_map(anv, ane, nv1, ne1, nv4, ne4, b,
           comp_map(nv1, ne1, nv2, ne2, nv4, ne4, f, comp_map(nv2, ne2, nv3, ne3, nv4, ne4, j, m))),
         Equal.cong(GraphMap<nv1, ne1, nv4, ne4>, GraphMap<anv, ane, nv4, ne4>,
           gm => comp_map(anv, ane, nv1, ne1, nv4, ne4, b, gm),
           comp_map(nv1, ne1, nv3, ne3, nv4, ne4, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j), m),
           comp_map(nv1, ne1, nv2, ne2, nv4, ne4, f, comp_map(nv2, ne2, nv3, ne3, nv4, ne4, j, m)),
           map_comp_assoc(nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4, f, j, m))),
       comp_mem_step(S, nv1, ne1, nv3, ne3, nv4, ne4, d3, d4,
         comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j), m, Formula{sym, anv, ane, b},
         comp_mem_step(S, nv1, ne1, nv2, ne2, nv3, ne3, d2, d3, f, j, Formula{sym, anv, ane, b}, mf, pj), pm)) ==
     comp_mem_step(S, nv1, ne1, nv2, ne2, nv4, ne4, d2, d4,
       f, comp_map(nv2, ne2, nv3, ne3, nv4, ne4, j, m), Formula{sym, anv, ane, b}, mf,
       comp_preserves_decls(S, nv2, ne2, nv3, ne3, nv4, ne4, d2, d3, d4, j, m, pj, pm)) :
     MemFormula(S, nv4, ne4,
       Formula{sym, anv, ane, comp_map(anv, ane, nv1, ne1, nv4, ne4, b,
         comp_map(nv1, ne1, nv2, ne2, nv4, ne4, f, comp_map(nv2, ne2, nv3, ne3, nv4, ne4, j, m)))}, d4)}:
  +bf: GraphMap<anv, ane, nv2, ne2> = comp_map(anv, ane, nv1, ne1, nv2, ne2, b, f)
  +fj: GraphMap<nv1, ne1, nv3, ne3> = comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)
  +jm: GraphMap<nv2, ne2, nv4, ne4> = comp_map(nv2, ne2, nv3, ne3, nv4, ne4, j, m)
  +fj_m: GraphMap<nv1, ne1, nv4, ne4> = comp_map(nv1, ne1, nv3, ne3, nv4, ne4, fj, m)
  +f_jm: GraphMap<nv1, ne1, nv4, ne4> = comp_map(nv1, ne1, nv2, ne2, nv4, ne4, f, jm)
  +p0: GraphMap<anv, ane, nv4, ne4> = comp_map(anv, ane, nv1, ne1, nv4, ne4, b, f_jm)
  +p1: GraphMap<anv, ane, nv4, ne4> = comp_map(anv, ane, nv1, ne1, nv4, ne4, b, fj_m)
  +p2: GraphMap<anv, ane, nv4, ne4> =
    comp_map(anv, ane, nv3, ne3, nv4, ne4, comp_map(anv, ane, nv1, ne1, nv3, ne3, b, fj), m)
  +p3: GraphMap<anv, ane, nv4, ne4> =
    comp_map(anv, ane, nv3, ne3, nv4, ne4, comp_map(anv, ane, nv2, ne2, nv3, ne3, bf, j), m)
  +q1: GraphMap<anv, ane, nv4, ne4> = comp_map(anv, ane, nv2, ne2, nv4, ne4, bf, jm)
  +e01: {p0 == p1 : GraphMap<anv, ane, nv4, ne4>} =
    Equal.sym(GraphMap<anv, ane, nv4, ne4>, p1, p0,
      Equal.cong(GraphMap<nv1, ne1, nv4, ne4>, GraphMap<anv, ane, nv4, ne4>,
        gm => comp_map(anv, ane, nv1, ne1, nv4, ne4, b, gm), fj_m, f_jm,
        map_comp_assoc(nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4, f, j, m)))
  +e12: {p1 == p2 : GraphMap<anv, ane, nv4, ne4>} =
    Equal.sym(GraphMap<anv, ane, nv4, ne4>, p2, p1,
      map_comp_assoc(anv, ane, nv1, ne1, nv3, ne3, nv4, ne4, b, fj, m))
  +eb: {comp_map(anv, ane, nv1, ne1, nv3, ne3, b, fj) == comp_map(anv, ane, nv2, ne2, nv3, ne3, bf, j) : GraphMap<anv, ane, nv3, ne3>} =
    Equal.sym(GraphMap<anv, ane, nv3, ne3>,
      comp_map(anv, ane, nv2, ne2, nv3, ne3, bf, j), comp_map(anv, ane, nv1, ne1, nv3, ne3, b, fj),
      map_comp_assoc(anv, ane, nv1, ne1, nv2, ne2, nv3, ne3, b, f, j))
  +e23: {p2 == p3 : GraphMap<anv, ane, nv4, ne4>} =
    Equal.cong(GraphMap<anv, ane, nv3, ne3>, GraphMap<anv, ane, nv4, ne4>,
      x => comp_map(anv, ane, nv3, ne3, nv4, ne4, x, m),
      comp_map(anv, ane, nv1, ne1, nv3, ne3, b, fj), comp_map(anv, ane, nv2, ne2, nv3, ne3, bf, j), eb)
  +r01: {p0 == q1 : GraphMap<anv, ane, nv4, ne4>} =
    Equal.sym(GraphMap<anv, ane, nv4, ne4>, q1, p0,
      map_comp_assoc(anv, ane, nv1, ne1, nv2, ne2, nv4, ne4, b, f, jm))
  +r13: {q1 == p3 : GraphMap<anv, ane, nv4, ne4>} =
    Equal.sym(GraphMap<anv, ane, nv4, ne4>, p3, q1,
      map_comp_assoc(anv, ane, nv2, ne2, nv3, ne3, nv4, ne4, bf, j, m))
  +mj: MemFormula(S, nv3, ne3, Formula{sym, anv, ane, comp_map(anv, ane, nv2, ne2, nv3, ne3, bf, j)}, d3) =
    preserves_lookup(S, nv2, ne2, nv3, ne3, d2, d3, j, Formula{sym, anv, ane, bf}, mf, pj)
  +mjm: MemFormula(S, nv4, ne4, Formula{sym, anv, ane, p3}, d4) =
    preserves_lookup(S, nv3, ne3, nv4, ne4, d3, d4, m,
      Formula{sym, anv, ane, comp_map(anv, ane, nv2, ne2, nv3, ne3, bf, j)}, mj, pm)
  %Equal.sym(MemFormula(S, nv4, ne4, Formula{sym, anv, ane, p2}, d4),
    preserves_lookup(S, nv3, ne3, nv4, ne4, d3, d4, m,
      Formula{sym, anv, ane, comp_map(anv, ane, nv1, ne1, nv3, ne3, b, fj)},
      mem_rewrite_bind(S, nv3, ne3, sym, anv, ane,
        comp_map(anv, ane, nv1, ne1, nv3, ne3, b, fj), comp_map(anv, ane, nv2, ne2, nv3, ne3, bf, j), d3, eb, mj), pm),
    mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p2, p3, d4, e23, mjm),
    preserves_lookup_bind_go(S, nv3, ne3, nv4, ne4, d3, d4, m, sym, anv, ane,
      comp_map(anv, ane, nv1, ne1, nv3, ne3, b, fj), comp_map(anv, ane, nv2, ne2, nv3, ne3, bf, j), eb, pm)(mj)) :
    {mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p0, p1, d4, e01,
       mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p1, p2, d4, e12, _)) ==
     mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p0, q1, d4, r01,
       preserves_lookup(S, nv2, ne2, nv4, ne4, d2, d4, jm, Formula{sym, anv, ane, bf}, mf,
         comp_preserves_decls(S, nv2, ne2, nv3, ne3, nv4, ne4, d2, d3, d4, j, m, pj, pm))) :
     MemFormula(S, nv4, ne4, Formula{sym, anv, ane, p0}, d4)}
  %Equal.sym(MemFormula(S, nv4, ne4, Formula{sym, anv, ane, q1}, d4),
    preserves_lookup(S, nv2, ne2, nv4, ne4, d2, d4, jm, Formula{sym, anv, ane, bf}, mf,
      comp_preserves_decls(S, nv2, ne2, nv3, ne3, nv4, ne4, d2, d3, d4, j, m, pj, pm)),
    mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, q1, p3, d4, r13, mjm),
    preserves_lookup_comp(S, nv2, ne2, nv3, ne3, nv4, ne4, d2, d3, d4, j, m,
      Formula{sym, anv, ane, bf}, mf, pj, pm)) :
    {mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p0, p1, d4, e01,
       mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p1, p2, d4, e12,
         mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p2, p3, d4, e23, mjm))) ==
     mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p0, q1, d4, r01, _) :
     MemFormula(S, nv4, ne4, Formula{sym, anv, ane, p0}, d4)}
  %Equal.sym(MemFormula(S, nv4, ne4, Formula{sym, anv, ane, p1}, d4),
    mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p1, p2, d4, e12,
      mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p2, p3, d4, e23, mjm)),
    mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p1, p3, d4,
      Equal.trans(GraphMap<anv, ane, nv4, ne4>, p1, p2, p3, e12, e23), mjm),
    mem_rewrite_bind_trans(S, nv4, ne4, sym, anv, ane, p1, p2, p3, d4, e12, e23)(mjm)) :
    {mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p0, p1, d4, e01, _) ==
     mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p0, q1, d4, r01,
       mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, q1, p3, d4, r13, mjm)) :
     MemFormula(S, nv4, ne4, Formula{sym, anv, ane, p0}, d4)}
  %Equal.sym(MemFormula(S, nv4, ne4, Formula{sym, anv, ane, p0}, d4),
    mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p0, p1, d4, e01,
      mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p1, p3, d4,
        Equal.trans(GraphMap<anv, ane, nv4, ne4>, p1, p2, p3, e12, e23), mjm)),
    mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p0, p3, d4,
      Equal.trans(GraphMap<anv, ane, nv4, ne4>, p0, p1, p3, e01,
        Equal.trans(GraphMap<anv, ane, nv4, ne4>, p1, p2, p3, e12, e23)), mjm),
    mem_rewrite_bind_trans(S, nv4, ne4, sym, anv, ane, p0, p1, p3, d4, e01,
      Equal.trans(GraphMap<anv, ane, nv4, ne4>, p1, p2, p3, e12, e23))(mjm)) :
    {_ == mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p0, q1, d4, r01,
            mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, q1, p3, d4, r13, mjm)) :
     MemFormula(S, nv4, ne4, Formula{sym, anv, ane, p0}, d4)}
  %Equal.sym(MemFormula(S, nv4, ne4, Formula{sym, anv, ane, p0}, d4),
    mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p0, q1, d4, r01,
      mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, q1, p3, d4, r13, mjm)),
    mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p0, p3, d4,
      Equal.trans(GraphMap<anv, ane, nv4, ne4>, p0, q1, p3, r01, r13), mjm),
    mem_rewrite_bind_trans(S, nv4, ne4, sym, anv, ane, p0, q1, p3, d4, r01, r13)(mjm)) :
    {mem_rewrite_bind(S, nv4, ne4, sym, anv, ane, p0, p3, d4,
       Equal.trans(GraphMap<anv, ane, nv4, ne4>, p0, p1, p3, e01,
         Equal.trans(GraphMap<anv, ane, nv4, ne4>, p1, p2, p3, e12, e23)), mjm) == _ :
     MemFormula(S, nv4, ne4, Formula{sym, anv, ane, p0}, d4)}
  mem_rewrite_bind_uip(S, nv4, ne4, sym, anv, ane, p0, p3, d4,
    Equal.trans(GraphMap<anv, ane, nv4, ne4>, p0, p1, p3, e01,
      Equal.trans(GraphMap<anv, ane, nv4, ne4>, p1, p2, p3, e12, e23)),
    Equal.trans(GraphMap<anv, ane, nv4, ne4>, p0, q1, p3, r01, r13), mjm)

def preserves_comp_assoc(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +nv3: Nat, +ne3: Nat, +nv4: Nat, +ne4: Nat,
    +d1: List<&2, Formula<S, nv1, ne1>>, +d2: List<&2, Formula<S, nv2, ne2>>,
    +d3: List<&2, Formula<S, nv3, ne3>>, +d4: List<&2, Formula<S, nv4, ne4>>,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +j: GraphMap<nv2, ne2, nv3, ne3>, +m: GraphMap<nv3, ne3, nv4, ne4>,
    +pf: PreservesDecls(S, nv1, ne1, nv2, ne2, d1, d2, f),
    +pj: PreservesDecls(S, nv2, ne2, nv3, ne3, d2, d3, j),
    +pm: PreservesDecls(S, nv3, ne3, nv4, ne4, d3, d4, m)) ->
    {preserves_transport(S, nv1, ne1, nv4, ne4, d1, d4,
       comp_map(nv1, ne1, nv3, ne3, nv4, ne4, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j), m),
       comp_map(nv1, ne1, nv2, ne2, nv4, ne4, f, comp_map(nv2, ne2, nv3, ne3, nv4, ne4, j, m)),
       map_comp_assoc(nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4, f, j, m),
       comp_preserves_decls(S, nv1, ne1, nv3, ne3, nv4, ne4, d1, d3, d4,
         comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j), m,
         comp_preserves_decls(S, nv1, ne1, nv2, ne2, nv3, ne3, d1, d2, d3, f, j, pf, pj), pm)) ==
     comp_preserves_decls(S, nv1, ne1, nv2, ne2, nv4, ne4, d1, d2, d4,
       f, comp_map(nv2, ne2, nv3, ne3, nv4, ne4, j, m),
       pf, comp_preserves_decls(S, nv2, ne2, nv3, ne3, nv4, ne4, d2, d3, d4, j, m, pj, pm)) :
     PreservesDecls(S, nv1, ne1, nv4, ne4, d1, d4,
       comp_map(nv1, ne1, nv2, ne2, nv4, ne4, f, comp_map(nv2, ne2, nv3, ne3, nv4, ne4, j, m)))}:
  match d1:
    case Nil{}:
      preserves_transport_nil(S, nv1, ne1, nv4, ne4, d4,
        comp_map(nv1, ne1, nv3, ne3, nv4, ne4, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j), m),
        comp_map(nv1, ne1, nv2, ne2, nv4, ne4, f, comp_map(nv2, ne2, nv3, ne3, nv4, ne4, j, m)),
        map_comp_assoc(nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4, f, j, m))
    case Formula{sym, anv, ane, b} <> rest:
      match pf:
        case (mf, pf_rest):
          +fj: GraphMap<nv1, ne1, nv3, ne3> = comp_map(nv1, ne1, nv2, ne2, nv3, ne3, f, j)
          +jm: GraphMap<nv2, ne2, nv4, ne4> = comp_map(nv2, ne2, nv3, ne3, nv4, ne4, j, m)
          +fj_m: GraphMap<nv1, ne1, nv4, ne4> = comp_map(nv1, ne1, nv3, ne3, nv4, ne4, fj, m)
          +f_jm: GraphMap<nv1, ne1, nv4, ne4> = comp_map(nv1, ne1, nv2, ne2, nv4, ne4, f, jm)
          +ea: {fj_m == f_jm : GraphMap<nv1, ne1, nv4, ne4>} =
            map_comp_assoc(nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4, f, j, m)
          +lhs_h: MemFormula(S, nv4, ne4, Formula{sym, anv, ane, comp_map(anv, ane, nv1, ne1, nv4, ne4, b, fj_m)}, d4) =
            comp_mem_step(S, nv1, ne1, nv3, ne3, nv4, ne4, d3, d4, fj, m, Formula{sym, anv, ane, b},
              comp_mem_step(S, nv1, ne1, nv2, ne2, nv3, ne3, d2, d3, f, j, Formula{sym, anv, ane, b}, mf, pj), pm)
          +lhs_t: PreservesDecls(S, nv1, ne1, nv4, ne4, rest, d4, fj_m) =
            comp_preserves_decls(S, nv1, ne1, nv3, ne3, nv4, ne4, rest, d3, d4, fj, m,
              comp_preserves_decls(S, nv1, ne1, nv2, ne2, nv3, ne3, rest, d2, d3, f, j, pf_rest, pj), pm)
          %Equal.sym(PreservesDecls(S, nv1, ne1, nv4, ne4, Formula{sym, anv, ane, b} <> rest, d4, f_jm),
            preserves_transport(S, nv1, ne1, nv4, ne4, Formula{sym, anv, ane, b} <> rest, d4, fj_m, f_jm, ea, (lhs_h, lhs_t)),
            (mem_rewrite_bind(S, nv4, ne4, sym, anv, ane,
               comp_map(anv, ane, nv1, ne1, nv4, ne4, b, f_jm),
               comp_map(anv, ane, nv1, ne1, nv4, ne4, b, fj_m), d4,
               Equal.sym(GraphMap<anv, ane, nv4, ne4>,
                 comp_map(anv, ane, nv1, ne1, nv4, ne4, b, fj_m),
                 comp_map(anv, ane, nv1, ne1, nv4, ne4, b, f_jm),
                 Equal.cong(GraphMap<nv1, ne1, nv4, ne4>, GraphMap<anv, ane, nv4, ne4>,
                   gm => comp_map(anv, ane, nv1, ne1, nv4, ne4, b, gm), fj_m, f_jm, ea)), lhs_h),
             preserves_transport(S, nv1, ne1, nv4, ne4, rest, d4, fj_m, f_jm, ea, lhs_t)),
            preserves_transport_cons_bind(S, nv1, ne1, nv4, ne4, sym, anv, ane, b, rest, d4, fj_m, f_jm, ea, lhs_h, lhs_t)) :
            {_ == comp_preserves_decls(S, nv1, ne1, nv2, ne2, nv4, ne4, Formula{sym, anv, ane, b} <> rest, d2, d4,
                    f, jm, (mf, pf_rest),
                    comp_preserves_decls(S, nv2, ne2, nv3, ne3, nv4, ne4, d2, d3, d4, j, m, pj, pm)) :
             PreservesDecls(S, nv1, ne1, nv4, ne4, Formula{sym, anv, ane, b} <> rest, d4, f_jm)}
          tuple_congr(
            MemFormula(S, nv4, ne4, Formula{sym, anv, ane, comp_map(anv, ane, nv1, ne1, nv4, ne4, b, f_jm)}, d4),
            PreservesDecls(S, nv1, ne1, nv4, ne4, rest, d4, f_jm),
            mem_rewrite_bind(S, nv4, ne4, sym, anv, ane,
              comp_map(anv, ane, nv1, ne1, nv4, ne4, b, f_jm),
              comp_map(anv, ane, nv1, ne1, nv4, ne4, b, fj_m), d4,
              Equal.sym(GraphMap<anv, ane, nv4, ne4>,
                comp_map(anv, ane, nv1, ne1, nv4, ne4, b, fj_m),
                comp_map(anv, ane, nv1, ne1, nv4, ne4, b, f_jm),
                Equal.cong(GraphMap<nv1, ne1, nv4, ne4>, GraphMap<anv, ane, nv4, ne4>,
                  gm => comp_map(anv, ane, nv1, ne1, nv4, ne4, b, gm), fj_m, f_jm, ea)), lhs_h),
            comp_mem_step(S, nv1, ne1, nv2, ne2, nv4, ne4, d2, d4, f, jm, Formula{sym, anv, ane, b}, mf,
              comp_preserves_decls(S, nv2, ne2, nv3, ne3, nv4, ne4, d2, d3, d4, j, m, pj, pm)),
            preserves_transport(S, nv1, ne1, nv4, ne4, rest, d4, fj_m, f_jm, ea, lhs_t),
            comp_preserves_decls(S, nv1, ne1, nv2, ne2, nv4, ne4, rest, d2, d4, f, jm, pf_rest,
              comp_preserves_decls(S, nv2, ne2, nv3, ne3, nv4, ne4, d2, d3, d4, j, m, pj, pm)),
            assoc_bind_head(S, nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4, sym, anv, ane, b, d2, d3, d4, f, j, m, mf, pj, pm),
            preserves_comp_assoc(S, nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4, rest, d2, d3, d4, f, j, m, pf_rest, pj, pm))

def hom_eq_go(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +g1: DPGraph<S, nv1, ne1>, +g2: DPGraph<S, nv2, ne2>,
    +m1: GraphMap<nv1, ne1, nv2, ne2>, +m2: GraphMap<nv1, ne1, nv2, ne2>,
    +h1: {is_hom_bool(nv1, ne1, nv2, ne2, dp_carrier(S, nv1, ne1, g1), dp_carrier(S, nv2, ne2, g2), m1) == True{} : Bool},
    +p1: PreservesDecls(S, nv1, ne1, nv2, ne2, dp_decls(S, nv1, ne1, g1), dp_decls(S, nv2, ne2, g2), m1),
    em: {m1 == m2 : GraphMap<nv1, ne1, nv2, ne2>}) ->
    @+h2: {is_hom_bool(nv1, ne1, nv2, ne2, dp_carrier(S, nv1, ne1, g1), dp_carrier(S, nv2, ne2, g2), m2) == True{} : Bool} ->
    @+p2: PreservesDecls(S, nv1, ne1, nv2, ne2, dp_decls(S, nv1, ne1, g1), dp_decls(S, nv2, ne2, g2), m2) ->
    @ep: {preserves_transport(S, nv1, ne1, nv2, ne2, dp_decls(S, nv1, ne1, g1), dp_decls(S, nv2, ne2, g2), m1, m2, em, p1) == p2 :
          PreservesDecls(S, nv1, ne1, nv2, ne2, dp_decls(S, nv1, ne1, g1), dp_decls(S, nv2, ne2, g2), m2)} ->
    {Hom{m1, h1, p1} == Hom{m2, h2, p2} : Hom<S, nv1, ne1, nv2, ne2, g1, g2>}:
  %hem@em :
    @+h2: {is_hom_bool(nv1, ne1, nv2, ne2, dp_carrier(S, nv1, ne1, g1), dp_carrier(S, nv2, ne2, g2), _) == True{} : Bool} ->
    @+p2: PreservesDecls(S, nv1, ne1, nv2, ne2, dp_decls(S, nv1, ne1, g1), dp_decls(S, nv2, ne2, g2), _) ->
    @ep: {preserves_transport(S, nv1, ne1, nv2, ne2, dp_decls(S, nv1, ne1, g1), dp_decls(S, nv2, ne2, g2), m1, _, hem, p1) == p2 :
          PreservesDecls(S, nv1, ne1, nv2, ne2, dp_decls(S, nv1, ne1, g1), dp_decls(S, nv2, ne2, g2), _)} ->
    {Hom{m1, h1, p1} == Hom{_, h2, p2} : Hom<S, nv1, ne1, nv2, ne2, g1, g2>}
  +h2 => +p2 => ep =>
    Equal.trans(Hom<S, nv1, ne1, nv2, ne2, g1, g2>,
      Hom{m1, h1, p1}, Hom{m1, h2, p1}, Hom{m1, h2, p2},
      Equal.cong(
        {is_hom_bool(nv1, ne1, nv2, ne2, dp_carrier(S, nv1, ne1, g1), dp_carrier(S, nv2, ne2, g2), m1) == True{} : Bool},
        Hom<S, nv1, ne1, nv2, ne2, g1, g2>,
        h => Hom{m1, h, p1}, h1, h2,
        true_unique_erased(
          is_hom_bool(nv1, ne1, nv2, ne2, dp_carrier(S, nv1, ne1, g1), dp_carrier(S, nv2, ne2, g2), m1), h1, h2)),
      Equal.cong(
        PreservesDecls(S, nv1, ne1, nv2, ne2, dp_decls(S, nv1, ne1, g1), dp_decls(S, nv2, ne2, g2), m1),
        Hom<S, nv1, ne1, nv2, ne2, g1, g2>,
        p => Hom{m1, h2, p}, p1, p2, ep))

# [proof->req~dpgraph-category~1]
def hom_comp_assoc(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +nv3: Nat, +ne3: Nat, +nv4: Nat, +ne4: Nat,
    +g1: DPGraph<S, nv1, ne1>, +g2: DPGraph<S, nv2, ne2>,
    +g3: DPGraph<S, nv3, ne3>, +g4: DPGraph<S, nv4, ne4>,
    +f: Hom<S, nv1, ne1, nv2, ne2, g1, g2>,
    +j: Hom<S, nv2, ne2, nv3, ne3, g2, g3>,
    +m: Hom<S, nv3, ne3, nv4, ne4, g3, g4>) ->
    {comp_hom(S, nv1, ne1, nv3, ne3, nv4, ne4, g1, g3, g4,
       comp_hom(S, nv1, ne1, nv2, ne2, nv3, ne3, g1, g2, g3, f, j), m) ==
     comp_hom(S, nv1, ne1, nv2, ne2, nv4, ne4, g1, g2, g4,
       f, comp_hom(S, nv2, ne2, nv3, ne3, nv4, ne4, g2, g3, g4, j, m)) :
     Hom<S, nv1, ne1, nv4, ne4, g1, g4>}:
  match g1 g2 g3 g4 f j m:
    case DPGraph{c1, d1} DPGraph{c2, d2} DPGraph{c3, d3} DPGraph{c4, d4} Hom{fm, fh, fp} Hom{jm, jh, jp} Hom{mm, mh, mp}:
      hom_eq_go(S, nv1, ne1, nv4, ne4, DPGraph{c1, d1}, DPGraph{c4, d4},
        comp_map(nv1, ne1, nv3, ne3, nv4, ne4, comp_map(nv1, ne1, nv2, ne2, nv3, ne3, fm, jm), mm),
        comp_map(nv1, ne1, nv2, ne2, nv4, ne4, fm, comp_map(nv2, ne2, nv3, ne3, nv4, ne4, jm, mm)),
        is_hom_comp(nv1, ne1, nv3, ne3, nv4, ne4, c1, c3, c4,
          comp_map(nv1, ne1, nv2, ne2, nv3, ne3, fm, jm), mm,
          is_hom_comp(nv1, ne1, nv2, ne2, nv3, ne3, c1, c2, c3, fm, jm, fh, jh), mh),
        comp_preserves_decls(S, nv1, ne1, nv3, ne3, nv4, ne4, d1, d3, d4,
          comp_map(nv1, ne1, nv2, ne2, nv3, ne3, fm, jm), mm,
          comp_preserves_decls(S, nv1, ne1, nv2, ne2, nv3, ne3, d1, d2, d3, fm, jm, fp, jp), mp),
        map_comp_assoc(nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4, fm, jm, mm))(
        is_hom_comp(nv1, ne1, nv2, ne2, nv4, ne4, c1, c2, c4,
          fm, comp_map(nv2, ne2, nv3, ne3, nv4, ne4, jm, mm),
          fh, is_hom_comp(nv2, ne2, nv3, ne3, nv4, ne4, c2, c3, c4, jm, mm, jh, mh)))(
        comp_preserves_decls(S, nv1, ne1, nv2, ne2, nv4, ne4, d1, d2, d4,
          fm, comp_map(nv2, ne2, nv3, ne3, nv4, ne4, jm, mm),
          fp, comp_preserves_decls(S, nv2, ne2, nv3, ne3, nv4, ne4, d2, d3, d4, jm, mm, jp, mp)))(
        preserves_comp_assoc(S, nv1, ne1, nv2, ne2, nv3, ne3, nv4, ne4,
          d1, d2, d3, d4, fm, jm, mm, fp, jp, mp))

# ---------------------------------------------------------------------------
# Abstract interpretation, satisfaction, and contravariant model reduct (B.5)
# ---------------------------------------------------------------------------

# [impl->req~dpgraph-interpretation~1]
type Interpretation<-S: Data, -om_nv: Nat, -om_ne: Nat> is Type:
  Interpretation{meaning: Formula<S, om_nv, om_ne> -> Bool}

def interp_eval(-S: Data, -om_nv: Nat, -om_ne: Nat,
    I: Interpretation<S, om_nv, om_ne>, phi: Formula<S, om_nv, om_ne>) -> Bool:
  match I:
    case Interpretation{f}: f(phi)

# [impl->req~dpgraph-interpretation~1]
def Satisfies(-S: Data, +nv: Nat, +ne: Nat, +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    +m: GraphMap<nv, ne, om_nv, om_ne>, +phi: Formula<S, nv, ne>) -> Data:
  {interp_eval(S, om_nv, om_ne, I, translate(S, nv, ne, om_nv, om_ne, phi, m)) == True{} : Bool}

# [proof->req~dpgraph-interpretation~1]
def satisfies_translate(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    +phi: Formula<S, nv1, ne1>,
    +f: GraphMap<nv1, ne1, nv2, ne2>,
    +m: GraphMap<nv2, ne2, om_nv, om_ne>) ->
    {interp_eval(S, om_nv, om_ne, I,
       translate(S, nv2, ne2, om_nv, om_ne, translate(S, nv1, ne1, nv2, ne2, phi, f), m)) ==
     interp_eval(S, om_nv, om_ne, I,
       translate(S, nv1, ne1, om_nv, om_ne, phi, comp_map(nv1, ne1, nv2, ne2, om_nv, om_ne, f, m))) :
     Bool}:
  %translate_comp(S, nv1, ne1, nv2, ne2, om_nv, om_ne, phi, f, m) :
    {interp_eval(S, om_nv, om_ne, I,
       translate(S, nv2, ne2, om_nv, om_ne, translate(S, nv1, ne1, nv2, ne2, phi, f), m)) ==
     interp_eval(S, om_nv, om_ne, I, _) : Bool}
  {==}

def satisfies_translate_mp(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    +phi: Formula<S, nv1, ne1>,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +m: GraphMap<nv2, ne2, om_nv, om_ne>,
    h: Satisfies(S, nv2, ne2, om_nv, om_ne, I, m, translate(S, nv1, ne1, nv2, ne2, phi, f))) ->
    Satisfies(S, nv1, ne1, om_nv, om_ne, I, comp_map(nv1, ne1, nv2, ne2, om_nv, om_ne, f, m), phi):
  %satisfies_translate(S, nv1, ne1, nv2, ne2, om_nv, om_ne, I, phi, f, m) : {_ == True{} : Bool}
  h

def satisfies_translate_mpr(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    +phi: Formula<S, nv1, ne1>,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +m: GraphMap<nv2, ne2, om_nv, om_ne>,
    h: Satisfies(S, nv1, ne1, om_nv, om_ne, I, comp_map(nv1, ne1, nv2, ne2, om_nv, om_ne, f, m), phi)) ->
    Satisfies(S, nv2, ne2, om_nv, om_ne, I, m, translate(S, nv1, ne1, nv2, ne2, phi, f)):
  %Equal.sym(Bool,
    interp_eval(S, om_nv, om_ne, I,
      translate(S, nv2, ne2, om_nv, om_ne, translate(S, nv1, ne1, nv2, ne2, phi, f), m)),
    interp_eval(S, om_nv, om_ne, I,
      translate(S, nv1, ne1, om_nv, om_ne, phi, comp_map(nv1, ne1, nv2, ne2, om_nv, om_ne, f, m))),
    satisfies_translate(S, nv1, ne1, nv2, ne2, om_nv, om_ne, I, phi, f, m)) : {_ == True{} : Bool}
  h

# [impl->req~dpgraph-interpretation~1]
def AllSat(-S: Data, +nv: Nat, +ne: Nat, +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    +decls: List<&2, Formula<S, nv, ne>>,
    +m: GraphMap<nv, ne, om_nv, om_ne>) -> Data:
  match decls:
    case Nil{}: Unit
    case phi <> rest:
      Logic.And(
        Satisfies(S, nv, ne, om_nv, om_ne, I, m, phi),
        AllSat(S, nv, ne, om_nv, om_ne, I, rest, m))

def all_sat_unique(-S: Data, +nv: Nat, +ne: Nat, +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    +decls: List<&2, Formula<S, nv, ne>>, +m: GraphMap<nv, ne, om_nv, om_ne>,
    +p: AllSat(S, nv, ne, om_nv, om_ne, I, decls, m),
    +q: AllSat(S, nv, ne, om_nv, om_ne, I, decls, m)) ->
    {p == q : AllSat(S, nv, ne, om_nv, om_ne, I, decls, m)}:
  match decls:
    case Nil{}:
      match p q:
        case Unit{} Unit{}: {==}
    case phi <> rest:
      match p q:
        case Tuple{ph, pt} Tuple{qh, qt}:
          tuple_congr(
            Satisfies(S, nv, ne, om_nv, om_ne, I, m, phi),
            AllSat(S, nv, ne, om_nv, om_ne, I, rest, m),
            ph, qh, pt, qt,
            true_unique_erased(
              interp_eval(S, om_nv, om_ne, I, translate(S, nv, ne, om_nv, om_ne, phi, m)), ph, qh),
            all_sat_unique(S, nv, ne, om_nv, om_ne, I, rest, m, pt, qt))

def all_sat_lookup_head(-S: Data, +nv: Nat, +ne: Nat, +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>, +m: GraphMap<nv, ne, om_nv, om_ne>,
    +phi: Formula<S, nv, ne>, +h: Formula<S, nv, ne>,
    eq: {phi == h : Formula<S, nv, ne>},
    sh: Satisfies(S, nv, ne, om_nv, om_ne, I, m, h)) ->
    Satisfies(S, nv, ne, om_nv, om_ne, I, m, phi):
  %Equal.sym(Formula<S, nv, ne>, phi, h, eq) : Satisfies(S, nv, ne, om_nv, om_ne, I, m, _)
  sh

def all_sat_lookup(-S: Data, +nv: Nat, +ne: Nat, +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    +decls: List<&2, Formula<S, nv, ne>>, +m: GraphMap<nv, ne, om_nv, om_ne>,
    +phi: Formula<S, nv, ne>,
    +mem: MemFormula(S, nv, ne, phi, decls),
    +sat: AllSat(S, nv, ne, om_nv, om_ne, I, decls, m)) ->
    Satisfies(S, nv, ne, om_nv, om_ne, I, m, phi):
  match decls:
    case Nil{}: Empty.absurd(Satisfies(S, nv, ne, om_nv, om_ne, I, m, phi), mem)
    case h <> t:
      match mem sat:
        case Inl{eq} Tuple{sh, _}:
          all_sat_lookup_head(S, nv, ne, om_nv, om_ne, I, m, phi, h, eq, sh)
        case Inr{mt} Tuple{_, st}:
          all_sat_lookup(S, nv, ne, om_nv, om_ne, I, t, m, phi, mt, st)

def reduct_all_sat(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    +d1: List<&2, Formula<S, nv1, ne1>>, +d2: List<&2, Formula<S, nv2, ne2>>,
    +f: GraphMap<nv1, ne1, nv2, ne2>, +m: GraphMap<nv2, ne2, om_nv, om_ne>,
    +pf: PreservesDecls(S, nv1, ne1, nv2, ne2, d1, d2, f),
    +sat2: AllSat(S, nv2, ne2, om_nv, om_ne, I, d2, m)) ->
    AllSat(S, nv1, ne1, om_nv, om_ne, I, d1, comp_map(nv1, ne1, nv2, ne2, om_nv, om_ne, f, m)):
  match d1:
    case Nil{}: Unit{}
    case phi <> rest:
      match pf:
        case (mf, pr):
          (satisfies_translate_mp(S, nv1, ne1, nv2, ne2, om_nv, om_ne, I, phi, f, m,
             all_sat_lookup(S, nv2, ne2, om_nv, om_ne, I, d2, m,
               translate(S, nv1, ne1, nv2, ne2, phi, f), mf, sat2)),
           reduct_all_sat(S, nv1, ne1, nv2, ne2, om_nv, om_ne, I, rest, d2, f, m, pr, sat2))

# [impl->req~dpgraph-model-reduct~1]
type Model<-S: Data, -nv: Nat, -ne: Nat, -om_nv: Nat, -om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    -g: DPGraph<S, nv, ne>, -om: Graph<om_nv, om_ne>> is Data:
  Model{
    +gmap: GraphMap<nv, ne, om_nv, om_ne>,
    +hom_ok: {is_hom_bool(nv, ne, om_nv, om_ne,
        dp_carrier(S, nv, ne, g), om, gmap) == True{} : Bool},
    +sat_ok: AllSat(S, nv, ne, om_nv, om_ne, I, dp_decls(S, nv, ne, g), gmap)
  }

def model_gmap(-S: Data, -nv: Nat, -ne: Nat, -om_nv: Nat, -om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    -g: DPGraph<S, nv, ne>, -om: Graph<om_nv, om_ne>,
    m: Model<S, nv, ne, om_nv, om_ne, I, g, om>) -> GraphMap<nv, ne, om_nv, om_ne>:
  match m:
    case Model{gm, _, _}: gm

# [impl->req~dpgraph-model-reduct~1]
def reduct(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat,
    +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    +g1: DPGraph<S, nv1, ne1>, +g2: DPGraph<S, nv2, ne2>, +om: Graph<om_nv, om_ne>,
    +f: Hom<S, nv1, ne1, nv2, ne2, g1, g2>,
    +m: Model<S, nv2, ne2, om_nv, om_ne, I, g2, om>) ->
    Model<S, nv1, ne1, om_nv, om_ne, I, g1, om>:
  match g1 g2 f m:
    case DPGraph{c1, d1} DPGraph{c2, d2} Hom{fm, fh, fp} Model{mm, mh, ms}:
      Model{
        comp_map(nv1, ne1, nv2, ne2, om_nv, om_ne, fm, mm),
        is_hom_comp(nv1, ne1, nv2, ne2, om_nv, om_ne, c1, c2, om, fm, mm, fh, mh),
        reduct_all_sat(S, nv1, ne1, nv2, ne2, om_nv, om_ne, I, d1, d2, fm, mm, fp, ms)
      }

def model_ext_go(-S: Data, +nv: Nat, +ne: Nat, +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    +g: DPGraph<S, nv, ne>, +om: Graph<om_nv, om_ne>,
    +m1: GraphMap<nv, ne, om_nv, om_ne>, +m2: GraphMap<nv, ne, om_nv, om_ne>,
    +h1: {is_hom_bool(nv, ne, om_nv, om_ne, dp_carrier(S, nv, ne, g), om, m1) == True{} : Bool},
    +s1: AllSat(S, nv, ne, om_nv, om_ne, I, dp_decls(S, nv, ne, g), m1),
    em: {m1 == m2 : GraphMap<nv, ne, om_nv, om_ne>}) ->
    @+h2: {is_hom_bool(nv, ne, om_nv, om_ne, dp_carrier(S, nv, ne, g), om, m2) == True{} : Bool} ->
    @+s2: AllSat(S, nv, ne, om_nv, om_ne, I, dp_decls(S, nv, ne, g), m2) ->
    {Model{m1, h1, s1} == Model{m2, h2, s2} : Model<S, nv, ne, om_nv, om_ne, I, g, om>}:
  %em :
    @+h2: {is_hom_bool(nv, ne, om_nv, om_ne, dp_carrier(S, nv, ne, g), om, _) == True{} : Bool} ->
    @+s2: AllSat(S, nv, ne, om_nv, om_ne, I, dp_decls(S, nv, ne, g), _) ->
    {Model{m1, h1, s1} == Model{_, h2, s2} : Model<S, nv, ne, om_nv, om_ne, I, g, om>}
  +h2 => +s2 =>
    Equal.trans(Model<S, nv, ne, om_nv, om_ne, I, g, om>,
      Model{m1, h1, s1}, Model{m1, h2, s1}, Model{m1, h2, s2},
      Equal.cong(
        {is_hom_bool(nv, ne, om_nv, om_ne, dp_carrier(S, nv, ne, g), om, m1) == True{} : Bool},
        Model<S, nv, ne, om_nv, om_ne, I, g, om>,
        h => Model{m1, h, s1}, h1, h2,
        true_unique_erased(
          is_hom_bool(nv, ne, om_nv, om_ne, dp_carrier(S, nv, ne, g), om, m1), h1, h2)),
      Equal.cong(
        AllSat(S, nv, ne, om_nv, om_ne, I, dp_decls(S, nv, ne, g), m1),
        Model<S, nv, ne, om_nv, om_ne, I, g, om>,
        s => Model{m1, h2, s}, s1, s2,
        all_sat_unique(S, nv, ne, om_nv, om_ne, I, dp_decls(S, nv, ne, g), m1, s1, s2)))

def model_ext(-S: Data, +nv: Nat, +ne: Nat, +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    +g: DPGraph<S, nv, ne>, +om: Graph<om_nv, om_ne>,
    +m1: Model<S, nv, ne, om_nv, om_ne, I, g, om>,
    +m2: Model<S, nv, ne, om_nv, om_ne, I, g, om>,
    em: {model_gmap(S, nv, ne, om_nv, om_ne, I, g, om, m1) ==
         model_gmap(S, nv, ne, om_nv, om_ne, I, g, om, m2) : GraphMap<nv, ne, om_nv, om_ne>}) ->
    {m1 == m2 : Model<S, nv, ne, om_nv, om_ne, I, g, om>}:
  match m1 m2:
    case Model{gm1, h1, s1} Model{gm2, h2, s2}:
      model_ext_go(S, nv, ne, om_nv, om_ne, I, g, om, gm1, gm2, h1, s1, em)(h2)(s2)

# [proof->req~dpgraph-model-reduct~1]
def reduct_id(-S: Data, +nv: Nat, +ne: Nat, +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    +g: DPGraph<S, nv, ne>, +om: Graph<om_nv, om_ne>,
    +m: Model<S, nv, ne, om_nv, om_ne, I, g, om>) ->
    {reduct(S, nv, ne, nv, ne, om_nv, om_ne, I, g, g, om, id_hom(S, nv, ne, g), m) == m :
     Model<S, nv, ne, om_nv, om_ne, I, g, om>}:
  match g m:
    case DPGraph{c, d} Model{mm, mh, ms}:
      model_ext(S, nv, ne, om_nv, om_ne, I, DPGraph{c, d}, om,
        reduct(S, nv, ne, nv, ne, om_nv, om_ne, I, DPGraph{c, d}, DPGraph{c, d}, om,
          id_hom(S, nv, ne, DPGraph{c, d}), Model{mm, mh, ms}),
        Model{mm, mh, ms},
        map_id_comp(nv, ne, om_nv, om_ne, mm))

# [proof->req~dpgraph-model-reduct~1]
def reduct_comp(-S: Data, +nv1: Nat, +ne1: Nat, +nv2: Nat, +ne2: Nat, +nv3: Nat, +ne3: Nat,
    +om_nv: Nat, +om_ne: Nat,
    -I: Interpretation<S, om_nv, om_ne>,
    +g1: DPGraph<S, nv1, ne1>, +g2: DPGraph<S, nv2, ne2>, +g3: DPGraph<S, nv3, ne3>,
    +om: Graph<om_nv, om_ne>,
    +f: Hom<S, nv1, ne1, nv2, ne2, g1, g2>,
    +j: Hom<S, nv2, ne2, nv3, ne3, g2, g3>,
    +m: Model<S, nv3, ne3, om_nv, om_ne, I, g3, om>) ->
    {reduct(S, nv1, ne1, nv3, ne3, om_nv, om_ne, I, g1, g3, om,
       comp_hom(S, nv1, ne1, nv2, ne2, nv3, ne3, g1, g2, g3, f, j), m) ==
     reduct(S, nv1, ne1, nv2, ne2, om_nv, om_ne, I, g1, g2, om,
       f, reduct(S, nv2, ne2, nv3, ne3, om_nv, om_ne, I, g2, g3, om, j, m)) :
     Model<S, nv1, ne1, om_nv, om_ne, I, g1, om>}:
  match g1 g2 g3 f j m:
    case DPGraph{c1, d1} DPGraph{c2, d2} DPGraph{c3, d3} Hom{fm, fh, fp} Hom{jm, jh, jp} Model{mm, mh, ms}:
      model_ext(S, nv1, ne1, om_nv, om_ne, I, DPGraph{c1, d1}, om,
        reduct(S, nv1, ne1, nv3, ne3, om_nv, om_ne, I, DPGraph{c1, d1}, DPGraph{c3, d3}, om,
          comp_hom(S, nv1, ne1, nv2, ne2, nv3, ne3, DPGraph{c1, d1}, DPGraph{c2, d2}, DPGraph{c3, d3},
            Hom{fm, fh, fp}, Hom{jm, jh, jp}),
          Model{mm, mh, ms}),
        reduct(S, nv1, ne1, nv2, ne2, om_nv, om_ne, I, DPGraph{c1, d1}, DPGraph{c2, d2}, om,
          Hom{fm, fh, fp},
          reduct(S, nv2, ne2, nv3, ne3, om_nv, om_ne, I, DPGraph{c2, d2}, DPGraph{c3, d3}, om,
            Hom{jm, jh, jp}, Model{mm, mh, ms})),
        map_comp_assoc(nv1, ne1, nv2, ne2, nv3, ne3, om_nv, om_ne, fm, jm, mm))
