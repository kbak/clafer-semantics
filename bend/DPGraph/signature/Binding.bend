import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ./Vocabulary.bend as Vocabulary
import ./Arity.bend as Arity

# B.4 Definitions 6–9: a binding contains every vertex and every edge action.
# No injectivity condition prevents repeated predicate arguments.
# [impl->req~predicate-arities~1]
# [impl->req~dpgraph-core~1]
def Code(-V: Data, -E: Data, +symbol: Vocabulary.Symbol) -> Data:
  Graph.Code<Arity.vertices(symbol),Arity.edges(symbol),V,E>

def Valid(-V: Data, -E: Data, +target: Graph.Shape<V,E>, +symbol: Vocabulary.Symbol, +binding: Code(V,E,symbol)) -> Type:
  Graph.Valid(Arity.vertices(symbol),Arity.edges(symbol),V,E,Arity.shape(symbol),target,binding)

def Binding(-V: Data, -E: Data, +target: Graph.Shape<V,E>, +symbol: Vocabulary.Symbol) -> Type:
  Graph.CertifiedMap<Arity.vertices(symbol),Arity.edges(symbol),V,E,Arity.shape(symbol),target>

def Same(-V: Data, -E: Data, +symbol: Vocabulary.Symbol, first: Code(V,E,symbol), second: Code(V,E,symbol)) -> Type:
  Graph.Same(Arity.vertices(symbol),Arity.edges(symbol),V,E,first,second)

def certified(-V: Data, -E: Data, +target: Graph.Shape<V,E>, +symbol: Vocabulary.Symbol, +code: Code(V,E,symbol), valid: Valid(V,E,target,symbol,code)) -> Binding(V,E,target,symbol):
  Graph.Mapping{code,valid}

def underlying(-V: Data, -E: Data, +target: Graph.Shape<V,E>, +symbol: Vocabulary.Symbol, binding: Binding(V,E,target,symbol)) -> Code(V,E,symbol):
  match binding:
    case Graph.Mapping{code,valid}:
      code

def vertex_at(-V: Data, -E: Data, +target: Graph.Shape<V,E>, +symbol: Vocabulary.Symbol,
                +binding: Code(V,E,symbol), valid: Valid(V,E,target,symbol,binding), +vertex: Arity.vertices(symbol)) ->
    Fn.RealizationAt(Arity.vertices(symbol),V,Graph.vertex_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,binding),vertex):
  match binding:
    case Graph.Code{vertices,edges}:
      match valid:
        case (live_vertices,live_edges):
          live_vertices(vertex)

# [proof->req~predicate-arities~1]
def vertex(-V: Data, -E: Data, +target: Graph.Shape<V,E>, +symbol: Vocabulary.Symbol,
             binding: Binding(V,E,target,symbol), +vertex: Arity.vertices(symbol)) ->
    Fn.RealizationAt(Arity.vertices(symbol),V,Graph.vertex_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,underlying(V,E,target,symbol,binding)),vertex):
  match binding:
    case Graph.Mapping{code,valid}:
      vertex_at(V,E,target,symbol,code,valid,vertex)

def edge_at(-V: Data, -E: Data, +target: Graph.Shape<V,E>, +symbol: Vocabulary.Symbol,
              +binding: Code(V,E,symbol), valid: Valid(V,E,target,symbol,binding), +edge: Arity.edges(symbol)) ->
    Graph.EdgeAt(Arity.vertices(symbol),Arity.edges(symbol),V,E,Arity.shape(symbol),target,binding,edge):
  match valid:
    case (live_vertices,live_edges):
      live_edges(edge)

# The returned actual edge retains both incidence equations and its action value.
# [proof->req~predicate-arities~1]
def edge(-V: Data, -E: Data, +target: Graph.Shape<V,E>, +symbol: Vocabulary.Symbol,
           binding: Binding(V,E,target,symbol), +edge: Arity.edges(symbol)) ->
    Graph.EdgeAt(Arity.vertices(symbol),Arity.edges(symbol),V,E,Arity.shape(symbol),target,underlying(V,E,target,symbol,binding),edge):
  match binding:
    case Graph.Mapping{code,valid}:
      edge_at(V,E,target,symbol,code,valid,edge)

# Full equality includes isolated vertices even when the edge carrier is empty.
# [proof->req~predicate-arities~1]
def same_vertices(-V: Data, -E: Data, +symbol: Vocabulary.Symbol, +first: Code(V,E,symbol), +second: Code(V,E,symbol), same: Same(V,E,symbol,first,second)) ->
    Fn.Same(Arity.vertices(symbol),V,Graph.vertex_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,first),Graph.vertex_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,second)):
  match first second:
    case Graph.Code{fv,fe} Graph.Code{sv,se}:
      match same:
        case (vertices,edges):
          vertices

# [proof->req~predicate-arities~1]
def same_edges(-V: Data, -E: Data, +symbol: Vocabulary.Symbol, +first: Code(V,E,symbol), +second: Code(V,E,symbol), same: Same(V,E,symbol,first,second)) ->
    Fn.Same(Arity.edges(symbol),E,Graph.edge_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,first),Graph.edge_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,second)):
  match first second:
    case Graph.Code{fv,fe} Graph.Code{sv,se}:
      match same:
        case (vertices,edges):
          edges

# [proof->req~predicate-arities~1]
def same_from_actions(-V: Data, -E: Data, +symbol: Vocabulary.Symbol, +first: Code(V,E,symbol), +second: Code(V,E,symbol),
                        vertices: Fn.Same(Arity.vertices(symbol),V,Graph.vertex_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,first),Graph.vertex_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,second)),
                        edges: Fn.Same(Arity.edges(symbol),E,Graph.edge_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,first),Graph.edge_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,second))) -> Same(V,E,symbol,first,second):
  match first second:
    case Graph.Code{fv,fe} Graph.Code{sv,se}:
      (vertices,edges)

# [proof->req~dpgraph-core~1]
def compose(-V: Data, -E: Data, -W: Data, -F: Data, +target: Graph.Shape<V,E>, +next: Graph.Shape<W,F>, +symbol: Vocabulary.Symbol,
              binding: Binding(V,E,target,symbol), map: Graph.CertifiedMap<V,E,W,F,target,next>) -> Binding(W,F,next,symbol):
  Graph.compose_mapping(Arity.vertices(symbol),Arity.edges(symbol),V,E,W,F,Arity.shape(symbol),target,next,binding,map)

# Both endpoint equations follow for every declared edge, on arbitrary carriers.
def GraphCommutes(-A: Data, -R: Data, -V: Data, -E: Data,
                    source: Graph.Shape<A,R>, target: Graph.Shape<V,E>, binding: Graph.Code<A,R,V,E>) -> Type:
  match source target binding:
    case Graph.Shape{Fn.Code{ss},Fn.Code{st}} Graph.Shape{Fn.Code{ts},Fn.Code{tt}} Graph.Code{Fn.Code{vertices},Fn.Code{edges}}:
      @+x: R -> ({ts(edges(x)) == vertices(ss(x)) : V} & {tt(edges(x)) == vertices(st(x)) : V})

def endpoints_at(-A: Data, -R: Data, -V: Data, -E: Data,
                   -ss: R -> A, -st: R -> A, -ts: E -> V, -tt: E -> V, -vertices: A -> V, -edges: R -> E, -x: R, -y: E,
                   +action: {y == edges(x) : E}, source: {ts(y) == vertices(ss(x)) : V}, target: {tt(y) == vertices(st(x)) : V}) ->
    ({ts(edges(x)) == vertices(ss(x)) : V} & {tt(edges(x)) == vertices(st(x)) : V}):
  (Equal.trans(V,ts(edges(x)),ts(y),vertices(ss(x)),Equal.cong(E,V,ts,edges(x),y,Equal.sym(E,y,edges(x),action)),source),
   Equal.trans(V,tt(edges(x)),tt(y),vertices(st(x)),Equal.cong(E,V,tt,edges(x),y,Equal.sym(E,y,edges(x),action)),target))

def endpoints_result(-A: Data, -R: Data, -V: Data, -E: Data,
                       -ss: R -> A, -st: R -> A, -ts: E -> V, -tt: E -> V, -vertices: A -> V, -edges: R -> E, -x: R,
                       result: &y: E -> ({y == edges(x) : E} & ({ts(y) == vertices(ss(x)) : V} & {tt(y) == vertices(st(x)) : V}))) ->
    ({ts(edges(x)) == vertices(ss(x)) : V} & {tt(edges(x)) == vertices(st(x)) : V}):
  match result:
    case (y,(action,(source,target))):
      endpoints_at(A,R,V,E,ss,st,ts,tt,vertices,edges,x,y,action,source,target)

# [proof->req~dpgraph-core~1]
def graph_endpoints(-A: Data, -R: Data, -V: Data, -E: Data,
                      +source: Graph.Shape<A,R>, +target: Graph.Shape<V,E>, +binding: Graph.Code<A,R,V,E>, valid: Graph.Valid(A,R,V,E,source,target,binding)) -> GraphCommutes(A,R,V,E,source,target,binding):
  match source target binding:
    case Graph.Shape{Fn.Code{ss},Fn.Code{st}} Graph.Shape{Fn.Code{ts},Fn.Code{tt}} Graph.Code{Fn.Code{vertices},Fn.Code{edges}}:
      match valid:
        case (live_vertices,live_edges):
          x => endpoints_result(A,R,V,E,ss,st,ts,tt,vertices,edges,x,live_edges(x))

# [proof->req~predicate-arities~1]
def endpoints(-V: Data, -E: Data, +target: Graph.Shape<V,E>, +symbol: Vocabulary.Symbol,
                +binding: Code(V,E,symbol), valid: Valid(V,E,target,symbol,binding)) ->
    GraphCommutes(Arity.vertices(symbol),Arity.edges(symbol),V,E,Arity.shape(symbol),target,binding):
  graph_endpoints(Arity.vertices(symbol),Arity.edges(symbol),V,E,Arity.shape(symbol),target,binding,valid)

# The existing diagram API uses these exact concrete arity families.
def Object(-V: Data, -E: Data) -> Type:
  Diagram.Object<Vocabulary.Symbol,Arity.vertices,Arity.edges,V,E>

def Declared(-V: Data, -E: Data, -target: Graph.Shape<V,E>,
               -P: @p: Vocabulary.Symbol -> @b: Code(V,E,p) -> Type,
               +symbol: Vocabulary.Symbol, +binding: Code(V,E,symbol)) -> Type:
  Diagram.Declared(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V,E,target,P,symbol,binding)

# [proof->req~dpgraph-core~1]
def declared(-V: Data, -E: Data, +target: Graph.Shape<V,E>,
               -P: @p: Vocabulary.Symbol -> @b: Code(V,E,p) -> Type, +symbol: Vocabulary.Symbol, +binding: Code(V,E,symbol),
               valid: Valid(V,E,target,symbol,binding), member: P(symbol,binding)) -> Declared(V,E,target,P,symbol,binding):
  (valid,member)

def Hom(-V: Data, -E: Data, -W: Data, -F: Data, -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>,
          -P: @p: Vocabulary.Symbol -> @b: Code(V,E,p) -> Type, -Q: @p: Vocabulary.Symbol -> @b: Code(W,F,p) -> Type) -> Type:
  Diagram.Hom<Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V,E,W,F,source,target,P,Q>

# [proof->req~dpgraph-core~1]
def preserves(-V: Data, -E: Data, -W: Data, -F: Data, +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>,
                -P: @p: Vocabulary.Symbol -> @b: Code(V,E,p) -> Type, -Q: @p: Vocabulary.Symbol -> @b: Code(W,F,p) -> Type,
                map: Hom(V,E,W,F,source,target,P,Q), +symbol: Vocabulary.Symbol, +binding: Code(V,E,symbol), declaration: Declared(V,E,source,P,symbol,binding)) ->
    Diagram.Preserved(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V,E,W,F,source,target,P,Q,map,symbol,binding):
  match map:
    case Diagram.Hom{code,valid,preserves}:
      preserves(symbol,binding,declaration)

def map_code(-V: Data, -E: Data, -W: Data, -F: Data, -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>,
               map: Graph.CertifiedMap<V,E,W,F,source,target>) -> Graph.Code<V,E,W,F>:
  match map:
    case Graph.Mapping{code,valid}:
      code

# [proof->req~predicate-arities~1]
def compose_actions(-V: Data, -E: Data, -W: Data, -F: Data, +target: Graph.Shape<V,E>, +next: Graph.Shape<W,F>, +symbol: Vocabulary.Symbol,
                      binding: Binding(V,E,target,symbol), map: Graph.CertifiedMap<V,E,W,F,target,next>) ->
    Same(W,F,symbol,underlying(W,F,next,symbol,compose(V,E,W,F,target,next,symbol,binding,map)),
      Graph.compose(Arity.vertices(symbol),Arity.edges(symbol),V,E,W,F,underlying(V,E,target,symbol,binding),map_code(V,E,W,F,target,next,map))):
  match binding map:
    case Graph.Mapping{binding_code,binding_valid} Graph.Mapping{map_code,map_valid}:
      Graph.refl(Arity.vertices(symbol),Arity.edges(symbol),W,F,Graph.compose(Arity.vertices(symbol),Arity.edges(symbol),V,E,W,F,binding_code,map_code))

# Typed formulas retain the symbol payload together with its full certified binding.
# [impl->req~dpgraph-core~1]
type Formula<-V: Data, -E: Data, -target: Graph.Shape<V,E>> is Type:
  Formula{+symbol: Vocabulary.Symbol, binding: Binding(V,E,target,symbol)}

def formula_symbol(-V: Data, -E: Data, -target: Graph.Shape<V,E>, formula: Formula<V,E,target>) -> Vocabulary.Symbol:
  match formula:
    case Formula{symbol,binding}:
      symbol

def formula_binding(-V: Data, -E: Data, +target: Graph.Shape<V,E>, formula: Formula<V,E,target>) ->
    Binding(V,E,target,formula_symbol(V,E,target,formula)):
  match formula:
    case Formula{symbol,binding}:
      binding

def formula_code(-V: Data, -E: Data, +target: Graph.Shape<V,E>, formula: Formula<V,E,target>) -> Code(V,E,formula_symbol(V,E,target,formula)):
  match formula:
    case Formula{symbol,binding}:
      underlying(V,E,target,symbol,binding)

# [impl->req~dpgraph-core~1]
def translate(-V: Data, -E: Data, -W: Data, -F: Data, +target: Graph.Shape<V,E>, +next: Graph.Shape<W,F>,
                formula: Formula<V,E,target>, map: Graph.CertifiedMap<V,E,W,F,target,next>) -> Formula<W,F,next>:
  match formula:
    case Formula{symbol,binding}:
      Formula{symbol,compose(V,E,W,F,target,next,symbol,binding,map)}

# [proof->req~dpgraph-core~1]
def translate_symbol(-V: Data, -E: Data, -W: Data, -F: Data, +target: Graph.Shape<V,E>, +next: Graph.Shape<W,F>,
                       formula: Formula<V,E,target>, map: Graph.CertifiedMap<V,E,W,F,target,next>) ->
    {formula_symbol(W,F,next,translate(V,E,W,F,target,next,formula,map)) == formula_symbol(V,E,target,formula) : Vocabulary.Symbol}:
  match formula:
    case Formula{symbol,binding}:
      {==}
