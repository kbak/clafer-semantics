import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../ambient/Vertex.bend as Vertex
import ./Arrow.bend as Arrow
import ./Equality.bend as Equality

# Fixed semantic span views form a presentation graph. Admission retains live
# support evidence. Full semantic equality below is distinct from raw code equality.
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

# SoSyM B.4 Definitions 6–10: every vertex and every edge contributes to equality.
# Isolated vertices remain observable. Actual values and fixed-callback equations
# are retained so no erased descriptor is evaluated as a live value.
# [impl->req~setmap-semantic-graph~1]
# [impl->req~dpgraph-morphisms~1]
def Same(-U: Data,-V: Data,-E: Data,+first: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,+second: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>) -> Type:
  Equality.Same(V,Vertex.Code<U>,Vertex.SameExtent(U),Graph.vertex_code(V,E,Vertex.Code<U>,Arrow.Code<U>,first),Graph.vertex_code(V,E,Vertex.Code<U>,Arrow.Code<U>,second)) &
  Equality.Same(E,Arrow.Code<U>,Arrow.Same(U),Graph.edge_code(V,E,Vertex.Code<U>,Arrow.Code<U>,first),Graph.edge_code(V,E,Vertex.Code<U>,Arrow.Code<U>,second))

# This live resource is already supplied by ordinary binding admission.
# [proof->req~dpgraph-morphisms~1]
def same_refl(-U: Data,-V: Data,-E: Data,+code: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
    live: Graph.Realizes(V,E,Vertex.Code<U>,Arrow.Code<U>,code)) -> Same(U,V,E,code,code):
  match code:
    case Graph.Code{v,e}:
      match live:
        case (vertices,arrows):
          (Equality.refl(V,Vertex.Code<U>,Vertex.SameExtent(U),v,x => Vertex.refl(U,x),vertices),
           Equality.refl(E,Arrow.Code<U>,Arrow.Same(U),e,x => Arrow.refl(U,x),arrows))

# [proof->req~dpgraph-morphisms~1]
def same_sym(-U: Data,-V: Data,-E: Data,+first: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,+second: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
    same: Same(U,V,E,first,second)) -> Same(U,V,E,second,first):
  match first second:
    case Graph.Code{fv,fe} Graph.Code{gv,ge}:
      match same:
        case (vertices,arrows):
          (Equality.sym(V,Vertex.Code<U>,Vertex.SameExtent(U),fv,gv,x => y => proof => Vertex.symm(U,x,y,proof),vertices),
           Equality.sym(E,Arrow.Code<U>,Arrow.Same(U),fe,ge,x => y => proof => Arrow.sym(U,x,y,proof),arrows))

# [proof->req~dpgraph-morphisms~1]
def same_trans(-U: Data,-V: Data,-E: Data,+first: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,+second: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,+third: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
    ab: Same(U,V,E,first,second),bc: Same(U,V,E,second,third)) -> Same(U,V,E,first,third):
  match first second third:
    case Graph.Code{fv,fe} Graph.Code{gv,ge} Graph.Code{hv,he}:
      match ab:
        case (av,ae):
          match bc:
            case (bv,be):
              (Equality.trans(V,Vertex.Code<U>,Vertex.SameExtent(U),fv,gv,hv,x => y => z => p => q => Vertex.trans(U,x,y,z,p,q),av,bv),
               Equality.trans(E,Arrow.Code<U>,Arrow.Same(U),fe,ge,he,x => y => z => p => q => Arrow.trans(U,x,y,z,p,q),ae,be))

# Raw full-map equality implies semantic full-map equality; the converse need
# not hold when support bookkeeping or extent presentations differ.
# [proof->req~dpgraph-morphisms~1]
def same_of_raw(-U: Data,-V: Data,-E: Data,+first: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,+second: Graph.Code<V,E,Vertex.Code<U>,Arrow.Code<U>>,
    same: Graph.Same(V,E,Vertex.Code<U>,Arrow.Code<U>,first,second),live: Graph.Realizes(V,E,Vertex.Code<U>,Arrow.Code<U>,first)) -> Same(U,V,E,first,second):
  match first second:
    case Graph.Code{fv,fe} Graph.Code{gv,ge}:
      match same:
        case (sv,se):
          match live:
            case (lv,le):
              (Equality.of_raw(V,Vertex.Code<U>,Vertex.SameExtent(U),fv,gv,x => Vertex.refl(U,x),sv,lv),
               Equality.of_raw(E,Arrow.Code<U>,Arrow.Same(U),fe,ge,x => Arrow.refl(U,x),se,le))

# [proof->req~dpgraph-morphisms~1]
def same_restrict(-U: Data,-V: Data,-E: Data,-W: Data,-F: Data,+map: Graph.Code<V,E,W,F>,
    +first: Graph.Code<W,F,Vertex.Code<U>,Arrow.Code<U>>,+second: Graph.Code<W,F,Vertex.Code<U>,Arrow.Code<U>>,
    live: Graph.Realizes(V,E,W,F,map),same: Same(U,W,F,first,second)) ->
    Same(U,V,E,Graph.compose(V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,map,first),Graph.compose(V,E,W,F,Vertex.Code<U>,Arrow.Code<U>,map,second)):
  match map first second:
    case Graph.Code{mv,me} Graph.Code{fv,fe} Graph.Code{gv,ge}:
      match live:
        case (lv,le):
          match same:
            case (sv,se):
              (Equality.restrict(V,W,Vertex.Code<U>,Vertex.SameExtent(U),mv,fv,gv,lv,sv),
               Equality.restrict(E,F,Arrow.Code<U>,Arrow.Same(U),me,fe,ge,le,se))
