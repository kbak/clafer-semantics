import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ./Vertex.bend as Vertex
import ./Arrow.bend as Arrow

# This is a presentation graph. Admission supplies the live semantic evidence;
# raw descriptor equality is not identified with subset extent equality.
# [impl->req~setmap-semantic-graph~1]
def shape(-U: Data) -> Graph.Shape<Vertex.Code<U>,Arrow.Code<U>>:
  Graph.Shape{Fn.Code{Arrow.source(U)},Fn.Code{Arrow.target(U)}}

def shape_valid(-U: Data) -> Graph.ShapeValid(Vertex.Code<U>,Arrow.Code<U>,shape(U)):
  (e => (Arrow.source(U,e),{==}),e => (Arrow.target(U,e),{==}))

def VertexAt(-U: Data, -V: Data, +code: Fn.Code<V,Vertex.Code<U>>, -x: V) -> Type:
  &v: Vertex.Code<U> -> (Fn.At(V,Vertex.Code<U>,code,x,v) & Vertex.Valid(U,v))

def ArrowAt(-U: Data, -E: Data, +code: Fn.Code<E,Arrow.Code<U>>, -x: E) -> Type:
  &e: Arrow.Code<U> -> (Fn.At(E,Arrow.Code<U>,code,x,e) & Arrow.Valid(U,e))

# Every vertex is admitted, even if it has no incident edge.
# [impl->req~setmap-semantic-graph~1]
def Admission(-U: Data, -V: Data, -E: Data, +code: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  (@+v: V -> VertexAt(U,V,Graph.vertex_code(V,E,Vertex.Code<U>,Arrow.Code<U>,code),v)) &
    (@+e: E -> ArrowAt(U,E,Graph.edge_code(V,E,Vertex.Code<U>,Arrow.Code<U>,code),e))

def Valid(-U: Data, -V: Data, -E: Data, +source: Graph.Shape<V,E>, +code: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Graph.Valid(V,E,Vertex.Code<U>,Arrow.Code<U>,source,shape(U),code) & Admission(U,V,E,code)

type Binding<-U: Data, -V: Data, -E: Data, -source: Graph.Shape<V,E>> is Type:
  Binding{+code: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>, valid: Valid(U,V,E,source,code)}

# [proof->req~dpgraph-core~1]
def underlying(-U: Data, -V: Data, -E: Data, +source: Graph.Shape<V,E>, binding: Binding<U,V,E,source>) ->
    Graph.CertifiedMap<V,E,Vertex.Code<U>,Arrow.Code<U>,source,shape(U)>:
  match binding:
    case Binding{code,(map,admission)}:
      Graph.Mapping{code,map}

def vertex_realization(-U: Data, -V: Data, +code: Fn.Code<V,Vertex.Code<U>>, -x: V, result: VertexAt(U,V,code,x)) ->
    Fn.RealizationAt(V,Vertex.Code<U>,code,x):
  match code:
    case Fn.Code{f}:
      match result:
        case (v,(same,valid)):
          (v,same)

def arrow_realization(-U: Data, -E: Data, +code: Fn.Code<E,Arrow.Code<U>>, -x: E, result: ArrowAt(U,E,code,x)) ->
    Fn.RealizationAt(E,Arrow.Code<U>,code,x):
  match code:
    case Fn.Code{f}:
      match result:
        case (e,(same,valid)):
          (e,same)

# Admission includes actual vertex/arrow observations, not only erased code.
# [proof->req~setmap-semantic-graph~1]
def realizes(-U: Data, -V: Data, -E: Data, +code: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>, admission: Admission(U,V,E,code)) -> Graph.Realizes(V,E,Vertex.Code<U>,Arrow.Code<U>,code):
  match code:
    case Graph.Code{v,e}:
      match admission:
        case (vertices,arrows):
          (x => vertex_realization(U,V,v,x,vertices(x)),x => arrow_realization(U,E,e,x,arrows(x)))

def read_vertex(-U: Data, -V: Data, -code: Fn.Code<V,Vertex.Code<U>>, -x: V, result: VertexAt(U,V,code,x)) -> Vertex.Code<U>:
  match result:
    case (v,evidence):
      v

def read_arrow(-U: Data, -E: Data, -code: Fn.Code<E,Arrow.Code<U>>, -x: E, result: ArrowAt(U,E,code,x)) -> Arrow.Code<U>:
  match result:
    case (e,evidence):
      e

# Composition preserves the admission proof for the actual returned object.
def certified_finish(-A: Data, -B: Data, -C: Data, -f: A -> B, -g: B -> C, -P: C -> Type, -x: A, -y: B,
    first: {y == f(x) : B}, result: &z: C -> ({z == g(y) : C} & P(z))) -> &z: C -> ({z == g(f(x)) : C} & P(z)):
  match result:
    case (z,(second,proof)):
      (z,(Equal.trans(C,z,g(y),g(f(x)),second,Equal.cong(B,C,g,y,f(x),first)),proof))

def certified_selected(-A: Data, -B: Data, -C: Data, -f: A -> B, -g: B -> C, -P: C -> Type, -x: A,
    after: @+y: B -> (&z: C -> ({z == g(y) : C} & P(z))), +y: B, first: {y == f(x) : B}) ->
    &z: C -> ({z == g(f(x)) : C} & P(z)):
  certified_finish(A,B,C,f,g,P,x,y,first,after(y))

def certified_step(-A: Data, -B: Data, -C: Data, -f: A -> B, -g: B -> C, -P: C -> Type, -x: A,
    after: @+y: B -> (&z: C -> ({z == g(y) : C} & P(z))), first: &y: B -> {y == f(x) : B}) ->
    &z: C -> ({z == g(f(x)) : C} & P(z)):
  match first:
    case (y,same):
      certified_selected(A,B,C,f,g,P,x,after,y,same)

# [proof->req~setmap-semantic-graph~1]
def restrict_admission(-U: Data, -V: Data, -E: Data, -W: Data, -F: Data,
    +f: Graph.Code<V,E,W,F>, +b: Graph.Code<W,F,Vertex.Code<U>,Arrow.Code<U>>,
    live: Graph.Realizes(V,E,W,F,f), admitted: Admission(U,W,F,b)) ->
    Admission(U,V,E,Graph.compose(V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,f,b)):
  match f b:
    case Graph.Code{Fn.Code{fv},Fn.Code{fe}} Graph.Code{Fn.Code{bv},Fn.Code{be}}:
      match live:
        case (vertices,edges):
          match admitted:
            case (av,ae):
              (x => certified_step(V,W,Vertex.Code<U>,fv,bv,v => Vertex.Valid(U,v),x,av,vertices(x)),
               x => certified_step(E,F,Arrow.Code<U>,fe,be,e => Arrow.Valid(U,e),x,ae,edges(x)))

# The separately supplied realizer is the same full map, not a second binding.
# Mathematical correspondence justifies this independent affine proof resource.
# [proof->req~setmap-semantic-graph~1]
def restrict(-U: Data, -V: Data, -E: Data, -W: Data, -F: Data,
    +source: Graph.Shape<V,E>, +middle: Graph.Shape<W,F>, +f: Graph.Code<V,E,W,F>,
    valid: Graph.Valid(V,E,W,F,source,middle,f), live: Graph.Realizes(V,E,W,F,f), binding: Binding<U,W,F,middle>) -> Binding<U,V,E,source>:
  match binding:
    case Binding{b,(map,admitted)}:
      Binding{Graph.compose(V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,f,b),
        (Graph.valid_compose(V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,source,middle,shape(U),f,b,valid,map),
         restrict_admission(U,V,E,W,F,f,b,live,admitted))}
