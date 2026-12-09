import Base
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../vocabulary/Code.bend as Vocabulary
import ../vocabulary/Embed.bend as Embed

def source(-V: Data, -E: Data, shape: Graph.Shape<V,E>) -> Fn.Code<E,V>:
  match shape:
    case Graph.Shape{s,t}: s

def target(-V: Data, -E: Data, shape: Graph.Shape<V,E>) -> Fn.Code<E,V>:
  match shape:
    case Graph.Shape{s,t}: t

def endpoint(-V: Data, -E: Data, s: E -> V, t: E -> V, edge: E, x: Arity.Unary) -> V:
  match x:
    case Arity.Source{}: s(edge)
    case Arity.Target{}: t(edge)

# SoSyM §6.1.2, B.4 Definitions 7–8: both endpoint images and the actual arrow
# form the unary binding. Names and mode do not change its graph identity.
# [impl->req~formalcd-declarations~1]
def binding(-V: Data, -E: Data, shape: Graph.Shape<V,E>, -edge: E) -> Graph.Code<Arity.Unary,Unit,V,E>:
  match shape:
    case Graph.Shape{Fn.Code{s},Fn.Code{t}}:
      Graph.Code{Fn.Code{endpoint(V,E,s,t,edge)},Fn.Code{x => edge}}

def vertex(-V: Data, -E: Data, +shape: Graph.Shape<V,E>, +edge: E,
           rs: Fn.RealizationAt(E,V,source(V,E,shape),edge),
           rt: Fn.RealizationAt(E,V,target(V,E,shape),edge), +x: Arity.Unary) ->
    Fn.RealizationAt(Arity.Unary,V,Graph.vertex_code(Arity.Unary,Unit,V,E,binding(V,E,shape,edge)),x):
  match shape x:
    case Graph.Shape{Fn.Code{s},Fn.Code{t}} Arity.Source{}:
      rs
    case Graph.Shape{Fn.Code{s},Fn.Code{t}} Arity.Target{}:
      rt

# [proof->req~formalcd-declarations~1]
def valid(-V: Data, -E: Data, +shape: Graph.Shape<V,E>, +edge: E, live: Graph.ShapeValid(V,E,shape)) ->
    Graph.Valid(Arity.Unary,Unit,V,E,Arity.unary(),shape,binding(V,E,shape,edge)):
  match shape:
    case Graph.Shape{Fn.Code{s},Fn.Code{t}}:
      match live:
        case (rs,rt):
          (x => vertex(V,E,Graph.Shape{Fn.Code{s},Fn.Code{t}},edge,rs(edge),rt(edge),x), x => (edge,({==},({==},{==}))))

def translated_vertex(-V: Data, -E: Data, -W: Data, -F: Data,
                      -s: E -> V, -t: E -> V, -u: F -> W, -v: F -> W, -fv: V -> W, -edge: E, -mapped: F,
                      hs: {u(mapped) == fv(s(edge)) : W}, ht: {v(mapped) == fv(t(edge)) : W}, x: Arity.Unary) ->
    {fv(endpoint(V,E,s,t,edge,x)) == endpoint(W,F,u,v,mapped,x) : W}:
  match x:
    case Arity.Source{}: Equal.sym(W,u(mapped),fv(s(edge)),hs)
    case Arity.Target{}: Equal.sym(W,v(mapped),fv(t(edge)),ht)

# Full-map equality after translation includes each endpoint independently.
# [proof->req~formula-translation~1]
def translated_at(-V: Data, -E: Data, -W: Data, -F: Data,
                  +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>, +map: Graph.Code<V,E,W,F>, +edge: E,
                  result: Graph.EdgeAt(V,E,W,F,source,target,map,edge)) ->
    &mapped: F -> (Fn.At(E,F,Graph.edge_code(V,E,W,F,map),edge,mapped) &
      Graph.Same(Arity.Unary,Unit,W,F,Graph.compose(Arity.Unary,Unit,V,E,W,F,binding(V,E,source,edge),map),binding(W,F,target,mapped))):
  match source target map:
    case Graph.Shape{Fn.Code{s},Fn.Code{t}} Graph.Shape{Fn.Code{u},Fn.Code{v}} Graph.Code{Fn.Code{fv},Fn.Code{fe}}:
      match result:
        case (mapped,(he,(hs,ht))):
          +he: {mapped == fe(edge) : F} = he
          +hs: {u(mapped) == fv(s(edge)) : W} = hs
          +ht: {v(mapped) == fv(t(edge)) : W} = ht
          (mapped,(he,(x => translated_vertex(V,E,W,F,s,t,u,v,fv,edge,mapped,hs,ht,x),x => Equal.sym(F,mapped,fe(edge),he))))

# [proof->req~formula-translation~1]
def translated(-V: Data, -E: Data, -W: Data, -F: Data,
               +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>, +map: Graph.Code<V,E,W,F>, +edge: E,
               live: Graph.Valid(V,E,W,F,source,target,map)) ->
    &mapped: F -> (Fn.At(E,F,Graph.edge_code(V,E,W,F,map),edge,mapped) &
      Graph.Same(Arity.Unary,Unit,W,F,Graph.compose(Arity.Unary,Unit,V,E,W,F,binding(V,E,source,edge),map),binding(W,F,target,mapped))):
  match live:
    case (vertices,edges):
      translated_at(V,E,W,F,source,target,map,edge,edges(edge))

# [impl->req~formalcd-declarations~1]
def inclusion(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -include: Builtin.Symbol -> S,
              -V: Data, -E: Data, code: Vocabulary.Code<S,A,R,include>, shape: Graph.Shape<V,E>, -edge: E) ->
    Graph.Code<A(include(Builtin.Inclusion{})),R(include(Builtin.Inclusion{})),V,E>:
  Embed.binding(S,A,R,include,V,E,code,Builtin.Inclusion{},binding(V,E,shape,edge))

# [impl->req~formalcd-declarations~1]
def set_valued(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data, -include: Builtin.Symbol -> S,
               -V: Data, -E: Data, code: Vocabulary.Code<S,A,R,include>, shape: Graph.Shape<V,E>, -edge: E) ->
    Graph.Code<A(include(Builtin.SetValued{})),R(include(Builtin.SetValued{})),V,E>:
  Embed.binding(S,A,R,include,V,E,code,Builtin.SetValued{},binding(V,E,shape,edge))

# [proof->req~formalcd-declarations~1]
def inclusion_valid(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                    -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
                    -V: Data, -E: Data, +code: Vocabulary.Code<S,A,R,include>, +shape: Graph.Shape<V,E>, +edge: E,
                    at: Vocabulary.At<S,A,R,arity,include,code,Builtin.Inclusion{}>, live: Graph.ShapeValid(V,E,shape)) ->
    Graph.Valid(A(include(Builtin.Inclusion{})),R(include(Builtin.Inclusion{})),V,E,arity(include(Builtin.Inclusion{})),shape,inclusion(S,A,R,include,V,E,code,shape,edge)):
  Embed.valid_at(S,A,R,arity,include,V,E,shape,code,Builtin.Inclusion{},binding(V,E,shape,edge),at,valid(V,E,shape,edge,live))

# [proof->req~formalcd-declarations~1]
def set_valued_valid(-S: Data, -A: @p: S -> Data, -R: @p: S -> Data,
                     -arity: @p: S -> Graph.Shape<A(p),R(p)>, -include: Builtin.Symbol -> S,
                     -V: Data, -E: Data, +code: Vocabulary.Code<S,A,R,include>, +shape: Graph.Shape<V,E>, +edge: E,
                     at: Vocabulary.At<S,A,R,arity,include,code,Builtin.SetValued{}>, live: Graph.ShapeValid(V,E,shape)) ->
    Graph.Valid(A(include(Builtin.SetValued{})),R(include(Builtin.SetValued{})),V,E,arity(include(Builtin.SetValued{})),shape,set_valued(S,A,R,include,V,E,code,shape,edge)):
  Embed.valid_at(S,A,R,arity,include,V,E,shape,code,Builtin.SetValued{},binding(V,E,shape,edge),at,valid(V,E,shape,edge,live))

def embedded_finish(-X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data,
                    +project: Graph.Code<X,Y,Arity.Unary,Unit>, +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>,
                    +map: Graph.Code<V,E,W,F>, +edge: E, project_live: Graph.Realizes(X,Y,Arity.Unary,Unit,project),
                    result: &mapped: F -> (Fn.At(E,F,Graph.edge_code(V,E,W,F,map),edge,mapped) &
                      Graph.Same(Arity.Unary,Unit,W,F,Graph.compose(Arity.Unary,Unit,V,E,W,F,binding(V,E,source,edge),map),binding(W,F,target,mapped)))) ->
    &mapped: F -> (Fn.At(E,F,Graph.edge_code(V,E,W,F,map),edge,mapped) &
      Graph.Same(X,Y,W,F,Graph.compose(X,Y,V,E,W,F,Graph.compose(X,Y,Arity.Unary,Unit,V,E,project,binding(V,E,source,edge)),map),
        Graph.compose(X,Y,Arity.Unary,Unit,W,F,project,binding(W,F,target,mapped)))):
  match result:
    case (mapped,(hm,same)):
      (mapped,(hm,Graph.trans(X,Y,W,F,
        Graph.compose(X,Y,V,E,W,F,Graph.compose(X,Y,Arity.Unary,Unit,V,E,project,binding(V,E,source,edge)),map),
        Graph.compose(X,Y,Arity.Unary,Unit,W,F,project,Graph.compose(Arity.Unary,Unit,V,E,W,F,binding(V,E,source,edge),map)),
        Graph.compose(X,Y,Arity.Unary,Unit,W,F,project,binding(W,F,target,mapped)),
        Graph.associative(X,Y,Arity.Unary,Unit,V,E,W,F,project,binding(V,E,source,edge),map),
        Graph.compose_cong(X,Y,Arity.Unary,Unit,W,F,project,project,
          Graph.compose(Arity.Unary,Unit,V,E,W,F,binding(V,E,source,edge),map),binding(W,F,target,mapped),
          project_live,Graph.refl(X,Y,Arity.Unary,Unit,project),same))))

# [proof->req~formula-translation~1]
def embedded_translated(-X: Data, -Y: Data, -V: Data, -E: Data, -W: Data, -F: Data,
                        +project: Graph.Code<X,Y,Arity.Unary,Unit>, +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>,
                        +map: Graph.Code<V,E,W,F>, +edge: E, project_live: Graph.Realizes(X,Y,Arity.Unary,Unit,project),
                        map_live: Graph.Valid(V,E,W,F,source,target,map)) ->
    &mapped: F -> (Fn.At(E,F,Graph.edge_code(V,E,W,F,map),edge,mapped) &
      Graph.Same(X,Y,W,F,Graph.compose(X,Y,V,E,W,F,Graph.compose(X,Y,Arity.Unary,Unit,V,E,project,binding(V,E,source,edge)),map),
        Graph.compose(X,Y,Arity.Unary,Unit,W,F,project,binding(W,F,target,mapped)))):
  embedded_finish(X,Y,V,E,W,F,project,source,target,map,edge,project_live,translated(V,E,W,F,source,target,map,edge,map_live))
