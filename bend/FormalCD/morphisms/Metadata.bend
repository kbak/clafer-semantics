import Base
import ../structure/Name.bend as Name
import ../structure/Metadata.bend as Metadata
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# Adopted name/annotation/mode-preserving specialization of B.4 Definition 10.
# Live actions return the original mapped identity, retaining all metadata.
# [impl->req~formalcd-morphisms~1]
def VertexMap(-V: Data, -E: Data, -W: Data, -F: Data, code: Graph.Code<V,E,W,F>, -v: V, -w: W) -> Data:
  match code:
    case Graph.Code{Fn.Code{vertices},edges}: {w == vertices(v) : W}

def EdgeMap(-V: Data, -E: Data, -W: Data, -F: Data, code: Graph.Code<V,E,W,F>, -e: E, -f: F) -> Data:
  match code:
    case Graph.Code{vertices,Fn.Code{edges}}: {f == edges(e) : F}

def ClassNames(-V: Data, -E: Data, -W: Data, -F: Data, -Id: Data,
               source: Metadata.Code<V,E,Id>, target: Metadata.Code<W,F,Id>, -v: V, -w: W) -> Data:
  match source target:
    case Metadata.Code{Fn.Code{sn},sm,sa,sk} Metadata.Code{Fn.Code{tn},tm,ta,tk}: Name.Same(tn(w),sn(v))

def Annotations(-V: Data, -E: Data, -W: Data, -F: Data, -Id: Data,
                source: Metadata.Code<V,E,Id>, target: Metadata.Code<W,F,Id>, -v: V, -w: W) -> Data:
  match source target:
    case Metadata.Code{sn,sm,Fn.Code{sa},sk} Metadata.Code{tn,tm,Fn.Code{ta},tk}: {ta(w) == sa(v) : Metadata.Annotation<Id>}

def MapNames(-V: Data, -E: Data, -W: Data, -F: Data, -Id: Data,
             source: Metadata.Code<V,E,Id>, target: Metadata.Code<W,F,Id>, -e: E, -f: F) -> Data:
  match source target:
    case Metadata.Code{sn,Fn.Code{sm},sa,sk} Metadata.Code{tn,Fn.Code{tm},ta,tk}: Name.Same(tm(f),sm(e))

def Modes(-V: Data, -E: Data, -W: Data, -F: Data, -Id: Data,
          source: Metadata.Code<V,E,Id>, target: Metadata.Code<W,F,Id>, -e: E, -f: F) -> Data:
  match source target:
    case Metadata.Code{sn,sm,sa,Fn.Code{sk}} Metadata.Code{tn,tm,ta,Fn.Code{tk}}: {tk(f) == sk(e) : Metadata.Mode}

type VertexAt<-V: Data, -E: Data, -W: Data, -F: Data, -Id: Data,
              -source: Metadata.Code<V,E,Id>, -target: Metadata.Code<W,F,Id>, -code: Graph.Code<V,E,W,F>, -v: V> is Data:
  Vertex{+value: W, +mapped: VertexMap(V,E,W,F,code,v,value),
         +names: ClassNames(V,E,W,F,Id,source,target,v,value), +annotations: Annotations(V,E,W,F,Id,source,target,v,value)}

type EdgeAt<-V: Data, -E: Data, -W: Data, -F: Data, -Id: Data,
            -source: Metadata.Code<V,E,Id>, -target: Metadata.Code<W,F,Id>, -code: Graph.Code<V,E,W,F>, -e: E> is Data:
  Edge{+value: F, +mapped: EdgeMap(V,E,W,F,code,e,value),
       +names: MapNames(V,E,W,F,Id,source,target,e,value), +modes: Modes(V,E,W,F,Id,source,target,e,value)}

# This is evidence about one fixed map; its live callbacks are not copied.
# [impl->req~formalcd-morphisms~1]
type Preserves<-V: Data, -E: Data, -W: Data, -F: Data, -Id: Data,
               -source: Metadata.Code<V,E,Id>, -target: Metadata.Code<W,F,Id>, -code: Graph.Code<V,E,W,F>> is Type:
  Preserves{vertices: @+v: V -> VertexAt<V,E,W,F,Id,source,target,code,v>,
            edges: @+e: E -> EdgeAt<V,E,W,F,Id,source,target,code,e>}

# [proof->req~formalcd-morphisms~1]
def identity(-V: Data, -E: Data, -Id: Data, +metadata: Metadata.Code<V,E,Id>) ->
    Preserves<V,E,V,E,Id,metadata,metadata,Graph.identity(V,E)>:
  match metadata:
    case Metadata.Code{Fn.Code{names},Fn.Code{maps},Fn.Code{annotations},Fn.Code{modes}}:
      Preserves{v => Vertex{v,{==},{==},{==}},e => Edge{e,{==},{==},{==}}}

def vertex_finish(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Id: Data,
                  +source: Metadata.Code<V,E,Id>, +middle: Metadata.Code<W,F,Id>, +target: Metadata.Code<U,G,Id>,
                  +first: Graph.Code<V,E,W,F>, +second: Graph.Code<W,F,U,G>, -v: V, +w: W,
                  +mapped: VertexMap(V,E,W,F,first,v,w),
                  +names: ClassNames(V,E,W,F,Id,source,middle,v,w), +annotations: Annotations(V,E,W,F,Id,source,middle,v,w),
                  next: VertexAt<W,F,U,G,Id,middle,target,second,w>) ->
    VertexAt<V,E,U,G,Id,source,target,Graph.compose(V,E,W,F,U,G,first,second),v>:
  match source middle target first second:
    case Metadata.Code{Fn.Code{sn},sm,Fn.Code{sa},sk} Metadata.Code{Fn.Code{mn},mm,Fn.Code{ma},mk}
         Metadata.Code{Fn.Code{tn},tm,Fn.Code{ta},tk} Graph.Code{Fn.Code{fv},fe} Graph.Code{Fn.Code{gv},ge}:
      match next:
        case Vertex{u,hm,hn,ha}:
          Vertex{u,Equal.trans(U,u,gv(w),gv(fv(v)),hm,Equal.cong(W,U,gv,w,fv(v),mapped)),
            Equal.trans(String,Name.text(tn(u)),Name.text(mn(w)),Name.text(sn(v)),hn,names),
            Equal.trans(Metadata.Annotation<Id>,ta(u),ma(w),sa(v),ha,annotations)}

def vertex_step(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Id: Data,
                +source: Metadata.Code<V,E,Id>, +middle: Metadata.Code<W,F,Id>, +target: Metadata.Code<U,G,Id>,
                +first: Graph.Code<V,E,W,F>, +second: Graph.Code<W,F,U,G>, -v: V,
                next: @+w: W -> VertexAt<W,F,U,G,Id,middle,target,second,w>,
                current: VertexAt<V,E,W,F,Id,source,middle,first,v>) ->
    VertexAt<V,E,U,G,Id,source,target,Graph.compose(V,E,W,F,U,G,first,second),v>:
  match current:
    case Vertex{w,mapped,names,annotations}:
      vertex_finish(V,E,W,F,U,G,Id,source,middle,target,first,second,v,w,mapped,names,annotations,next(w))

def edge_finish(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Id: Data,
                +source: Metadata.Code<V,E,Id>, +middle: Metadata.Code<W,F,Id>, +target: Metadata.Code<U,G,Id>,
                +first: Graph.Code<V,E,W,F>, +second: Graph.Code<W,F,U,G>, -e: E, +f: F,
                +mapped: EdgeMap(V,E,W,F,first,e,f),
                +names: MapNames(V,E,W,F,Id,source,middle,e,f), +modes: Modes(V,E,W,F,Id,source,middle,e,f),
                next: EdgeAt<W,F,U,G,Id,middle,target,second,f>) ->
    EdgeAt<V,E,U,G,Id,source,target,Graph.compose(V,E,W,F,U,G,first,second),e>:
  match source middle target first second:
    case Metadata.Code{sn,Fn.Code{sm},sa,Fn.Code{sk}} Metadata.Code{mn,Fn.Code{mm},ma,Fn.Code{mk}}
         Metadata.Code{tn,Fn.Code{tm},ta,Fn.Code{tk}} Graph.Code{fv,Fn.Code{fe}} Graph.Code{gv,Fn.Code{ge}}:
      match next:
        case Edge{g,hm,hn,hk}:
          Edge{g,Equal.trans(G,g,ge(f),ge(fe(e)),hm,Equal.cong(F,G,ge,f,fe(e),mapped)),
            Equal.trans(String,Name.text(tm(g)),Name.text(mm(f)),Name.text(sm(e)),hn,names),
            Equal.trans(Metadata.Mode,tk(g),mk(f),sk(e),hk,modes)}

def edge_step(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Id: Data,
              +source: Metadata.Code<V,E,Id>, +middle: Metadata.Code<W,F,Id>, +target: Metadata.Code<U,G,Id>,
              +first: Graph.Code<V,E,W,F>, +second: Graph.Code<W,F,U,G>, -e: E,
              next: @+f: F -> EdgeAt<W,F,U,G,Id,middle,target,second,f>,
              current: EdgeAt<V,E,W,F,Id,source,middle,first,e>) ->
    EdgeAt<V,E,U,G,Id,source,target,Graph.compose(V,E,W,F,U,G,first,second),e>:
  match current:
    case Edge{f,mapped,names,modes}:
      edge_finish(V,E,W,F,U,G,Id,source,middle,target,first,second,e,f,mapped,names,modes,next(f))

# [proof->req~formalcd-morphisms~1]
def compose(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Id: Data,
            +source: Metadata.Code<V,E,Id>, +middle: Metadata.Code<W,F,Id>, +target: Metadata.Code<U,G,Id>,
            +first: Graph.Code<V,E,W,F>, +second: Graph.Code<W,F,U,G>,
            f: Preserves<V,E,W,F,Id,source,middle,first>, g: Preserves<W,F,U,G,Id,middle,target,second>) ->
    Preserves<V,E,U,G,Id,source,target,Graph.compose(V,E,W,F,U,G,first,second)>:
  match f g:
    case Preserves{fv,fe} Preserves{gv,ge}:
      Preserves{v => vertex_step(V,E,W,F,U,G,Id,source,middle,target,first,second,v,gv,fv(v)),
                e => edge_step(V,E,W,F,U,G,Id,source,middle,target,first,second,e,ge,fe(e))}
