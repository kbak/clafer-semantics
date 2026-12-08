import Base

# SoSyM Appendix 2 Definition 6: an unbundled graph is (V, E).
# No finiteness, decidable equality or copyability is assumed.
# [impl->req~bend-graph-foundation~1]
# [impl->req~dpgraph-core~1]
type GraphMap<-V: Type, -E: @-x: V -> @-y: V -> Type,
              -W: Type, -F: @-x: W -> @-y: W -> Type> is Type:
  MkMap{obj: V -> W, edge: @-x: V -> @-y: V -> E(x, y) -> F(obj(x), obj(y))}

def identity(-V: Type, -E: @-x: V -> @-y: V -> Type) -> GraphMap<V, E, V, E>:
  MkMap{x => x, x => y => e => e}

def compose(-V: Type, -E: @-x: V -> @-y: V -> Type,
            -W: Type, -F: @-x: W -> @-y: W -> Type,
            -U: Type, -G: @-x: U -> @-y: U -> Type,
            f: GraphMap<V, E, W, F>, g: GraphMap<W, F, U, G>) -> GraphMap<V, E, U, G>:
  match f g:
    case MkMap{fo, fe} MkMap{go, ge}:
      MkMap{x => go(fo(x)), x => y => e => ge(fo(x), fo(y), fe(x, y, e))}

def vertex(-V: Type, -E: @-x: V -> @-y: V -> Type,
           -W: Type, -F: @-x: W -> @-y: W -> Type,
           f: GraphMap<V, E, W, F>, x: V) -> W:
  match f:
    case MkMap{fo, fe}:
      fo(x)

def edge(-V: Type, -E: @-x: V -> @-y: V -> Type,
         -W: Type, -F: @-x: W -> @-y: W -> Type,
         f: GraphMap<V,E,W,F>, -x: V, -y: V, e: E(x,y)) ->
    F(vertex(V,E,W,F,f,x), vertex(V,E,W,F,f,y)):
  match f:
    case MkMap{fo,fe}:
      fe(x,y,e)
