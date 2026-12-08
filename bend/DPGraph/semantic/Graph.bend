import Base
import ./Function.bend as Fn

# SoSyM Appendix 2 Definition 6: total edges retain identity and endpoints.
# Data means copyable mathematical elements, not finite or decidable carriers.
# [impl->req~dpgraph-core~1]
type Shape<-V: Data, -E: Data> is Data:
  Shape{source: Fn.Code<E,V>, target: Fn.Code<E,V>}

def ShapeValid(-V: Data, -E: Data, shape: Shape<V,E>) -> Type:
  match shape:
    case Shape{s,t}:
      Fn.Realizes(E,V,s) & Fn.Realizes(E,V,t)

type Code<-V: Data, -E: Data, -W: Data, -F: Data> is Data:
  Code{vertices: Fn.Code<V,W>, edges: Fn.Code<E,F>}

def VertexEvidence(-V: Data, -E: Data, -W: Data, -F: Data, m: Code<V,E,W,F>) -> Type:
  match m:
    case Code{v,e}:
      Fn.Realizes(V,W,v)

def vertex_code(-V: Data, -E: Data, -W: Data, -F: Data, m: Code<V,E,W,F>) -> Fn.Code<V,W>:
  match m:
    case Code{v,e}:
      v

def edge_code(-V: Data, -E: Data, -W: Data, -F: Data, m: Code<V,E,W,F>) -> Fn.Code<E,F>:
  match m:
    case Code{v,e}:
      e

def Incidence(-V: Data, -E: Data, -W: Data, -F: Data,
              g: Shape<V,E>, h: Shape<W,F>, m: Code<V,E,W,F>, -x: E, -y: F) -> Type:
  match g h m:
    case Shape{Fn.Code{gs},Fn.Code{gt}} Shape{Fn.Code{hs},Fn.Code{ht}} Code{Fn.Code{mv},Fn.Code{me}}:
      {hs(y) == mv(gs(x)) : W} & {ht(y) == mv(gt(x)) : W}

def EdgeAt(-V: Data, -E: Data, -W: Data, -F: Data,
           +g: Shape<V,E>, +h: Shape<W,F>, +m: Code<V,E,W,F>, -x: E) -> Type:
  &y: F -> (Fn.At(E,F,edge_code(V,E,W,F,m),x,y) & Incidence(V,E,W,F,g,h,m,x,y))

def Valid(-V: Data, -E: Data, -W: Data, -F: Data,
          +g: Shape<V,E>, +h: Shape<W,F>, +m: Code<V,E,W,F>) -> Type:
  VertexEvidence(V,E,W,F,m) & (@+x: E -> EdgeAt(V,E,W,F,g,h,m,x))

def Same(-V: Data, -E: Data, -W: Data, -F: Data, f: Code<V,E,W,F>, g: Code<V,E,W,F>) -> Type:
  match f g:
    case Code{fv,fe} Code{gv,ge}:
      Fn.Same(V,W,fv,gv) & Fn.Same(E,F,fe,ge)

def identity(-V: Data, -E: Data) -> Code<V,E,V,E>:
  Code{Fn.identity(V),Fn.identity(E)}

def compose(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
            f: Code<V,E,W,F>, g: Code<W,F,U,G>) -> Code<V,E,U,G>:
  match f g:
    case Code{fv,fe} Code{gv,ge}:
      Code{Fn.compose(V,W,U,fv,gv),Fn.compose(E,F,G,fe,ge)}

def valid_identity(-V: Data, -E: Data, +g: Shape<V,E>) -> Valid(V,E,V,E,g,g,identity(V,E)):
  match g:
    case Shape{Fn.Code{gs},Fn.Code{gt}}:
      (Fn.realize_identity(V), x => (x,({==},({==},{==}))))

def edge_finish(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                -gs: E -> V, -gt: E -> V, -hs: F -> W, -ht: F -> W, -ks: G -> U, -kt: G -> U,
                -fv: V -> W, -fe: E -> F, -gv: W -> U, -ge: F -> G, -x: E, -y: F,
                fy: {y == fe(x) : F}, fs: {hs(y) == fv(gs(x)) : W}, ft: {ht(y) == fv(gt(x)) : W},
                r: &z: G -> ({z == ge(y) : G} & ({ks(z) == gv(hs(y)) : U} & {kt(z) == gv(ht(y)) : U}))) ->
    &z: G -> ({z == ge(fe(x)) : G} & ({ks(z) == gv(fv(gs(x))) : U} & {kt(z) == gv(fv(gt(x))) : U})):
  match r:
    case (z,(gz,(ss,tt))):
      (z,(Equal.trans(G,z,ge(y),ge(fe(x)),gz,Equal.cong(F,G,ge,y,fe(x),fy)),
        (Equal.trans(U,ks(z),gv(hs(y)),gv(fv(gs(x))),ss,Equal.cong(W,U,gv,hs(y),fv(gs(x)),fs)),
         Equal.trans(U,kt(z),gv(ht(y)),gv(fv(gt(x))),tt,Equal.cong(W,U,gv,ht(y),fv(gt(x)),ft)))))

def edge_step(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
              -gs: E -> V, -gt: E -> V, -hs: F -> W, -ht: F -> W, -ks: G -> U, -kt: G -> U,
              -fv: V -> W, -fe: E -> F, -gv: W -> U, -ge: F -> G, -x: E,
              rg: @+y: F -> (&z: G -> ({z == ge(y) : G} & ({ks(z) == gv(hs(y)) : U} & {kt(z) == gv(ht(y)) : U}))),
              r: &y: F -> ({y == fe(x) : F} & ({hs(y) == fv(gs(x)) : W} & {ht(y) == fv(gt(x)) : W}))) ->
    &z: G -> ({z == ge(fe(x)) : G} & ({ks(z) == gv(fv(gs(x))) : U} & {kt(z) == gv(fv(gt(x))) : U})):
  match r:
    case (y,(fy,(fs,ft))):
      edge_finish(V,E,W,F,U,G,gs,gt,hs,ht,ks,kt,fv,fe,gv,ge,x,y,fy,fs,ft,rg(y))

def valid_compose(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                  +a: Shape<V,E>, +b: Shape<W,F>, +c: Shape<U,G>,
                  +f: Code<V,E,W,F>, +g: Code<W,F,U,G>,
                  rf: Valid(V,E,W,F,a,b,f), rg: Valid(W,F,U,G,b,c,g)) ->
    Valid(V,E,U,G,a,c,compose(V,E,W,F,U,G,f,g)):
  match a b c f g:
    case Shape{Fn.Code{asrc},Fn.Code{atgt}} Shape{Fn.Code{bsrc},Fn.Code{btgt}} Shape{Fn.Code{csrc},Fn.Code{ctgt}} Code{Fn.Code{fv},Fn.Code{fe}} Code{Fn.Code{gv},Fn.Code{ge}}:
      match rf:
        case (vf,ef):
          match rg:
            case (vg,eg):
              (Fn.realize_compose(V,W,U,Fn.Code{fv},Fn.Code{gv},vf,vg),
               x => edge_step(V,E,W,F,U,G,asrc,atgt,bsrc,btgt,csrc,ctgt,fv,fe,gv,ge,x,eg,ef(x)))

def refl(-V: Data, -E: Data, -W: Data, -F: Data, m: Code<V,E,W,F>) -> Same(V,E,W,F,m,m):
  match m:
    case Code{v,e}:
      (Fn.refl(V,W,v),Fn.refl(E,F,e))

def sym(-V: Data, -E: Data, -W: Data, -F: Data, f: Code<V,E,W,F>, g: Code<V,E,W,F>,
        eq: Same(V,E,W,F,f,g)) -> Same(V,E,W,F,g,f):
  match f g:
    case Code{fv,fe} Code{gv,ge}:
      match eq:
        case (ev,ee):
          (Fn.sym(V,W,fv,gv,ev),Fn.sym(E,F,fe,ge,ee))

def trans(-V: Data, -E: Data, -W: Data, -F: Data,
          f: Code<V,E,W,F>, g: Code<V,E,W,F>, h: Code<V,E,W,F>,
          fg: Same(V,E,W,F,f,g), gh: Same(V,E,W,F,g,h)) -> Same(V,E,W,F,f,h):
  match f g h:
    case Code{fv,fe} Code{gv,ge} Code{hv,he}:
      match fg:
        case (fgv,fge):
          match gh:
            case (ghv,ghe):
              (Fn.trans(V,W,fv,gv,hv,fgv,ghv),Fn.trans(E,F,fe,ge,he,fge,ghe))

def edge_value(-V: Data, -E: Data, -W: Data, -F: Data,
               -a: Shape<V,E>, -b: Shape<W,F>, +m: Code<V,E,W,F>, -x: E,
               r: EdgeAt(V,E,W,F,a,b,m,x)) -> Fn.RealizationAt(E,F,edge_code(V,E,W,F,m),x):
  match m:
    case Code{v,Fn.Code{e}}:
      match r:
        case (y,(hy,incidence)):
          (y,hy)

def Realizes(-V: Data, -E: Data, -W: Data, -F: Data, m: Code<V,E,W,F>) -> Type:
  match m:
    case Code{v,e}:
      Fn.Realizes(V,W,v) & Fn.Realizes(E,F,e)

def realizes(-V: Data, -E: Data, -W: Data, -F: Data,
             -a: Shape<V,E>, -b: Shape<W,F>, +m: Code<V,E,W,F>, r: Valid(V,E,W,F,a,b,m)) -> Realizes(V,E,W,F,m):
  match m:
    case Code{v,e}:
      match r:
        case (rv,re):
          (rv,x => edge_value(V,E,W,F,a,b,Code{v,e},x,re(x)))

def compose_cong(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                 +f: Code<V,E,W,F>, +f2: Code<V,E,W,F>, +g: Code<W,F,U,G>, +g2: Code<W,F,U,G>,
                 rf: Realizes(V,E,W,F,f), ef: Same(V,E,W,F,f,f2), eg: Same(W,F,U,G,g,g2)) ->
    Same(V,E,U,G,compose(V,E,W,F,U,G,f,g),compose(V,E,W,F,U,G,f2,g2)):
  match f f2 g g2:
    case Code{fv,fe} Code{f2v,f2e} Code{gv,ge} Code{g2v,g2e}:
      match rf:
        case (rv,re):
          match ef:
            case (ev,ee):
              match eg:
                case (gvv,gee):
                  (Fn.compose_cong(V,W,U,fv,f2v,gv,g2v,rv,ev,gvv),
                   Fn.compose_cong(E,F,G,fe,f2e,ge,g2e,re,ee,gee))

def identity_left(-V: Data, -E: Data, -W: Data, -F: Data, +f: Code<V,E,W,F>) ->
    Same(V,E,W,F,compose(V,E,V,E,W,F,identity(V,E),f),f):
  match f:
    case Code{Fn.Code{v},Fn.Code{e}}:
      (x => {==},x => {==})

def identity_right(-V: Data, -E: Data, -W: Data, -F: Data, +f: Code<V,E,W,F>) ->
    Same(V,E,W,F,compose(V,E,W,F,W,F,f,identity(W,F)),f):
  match f:
    case Code{Fn.Code{v},Fn.Code{e}}:
      (x => {==},x => {==})

def associative(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data, -Z: Data, -H: Data,
                +f: Code<V,E,W,F>, +g: Code<W,F,U,G>, +h: Code<U,G,Z,H>) ->
    Same(V,E,Z,H,compose(V,E,U,G,Z,H,compose(V,E,W,F,U,G,f,g),h),
         compose(V,E,W,F,Z,H,f,compose(W,F,U,G,Z,H,g,h))):
  match f g h:
    case Code{Fn.Code{fv},Fn.Code{fe}} Code{Fn.Code{gv},Fn.Code{ge}} Code{Fn.Code{hv},Fn.Code{he}}:
      (x => {==},x => {==})

def post_cong(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
              +f: Code<V,E,W,F>, +g: Code<V,E,W,F>, +h: Code<W,F,U,G>,
              eq: Same(V,E,W,F,f,g)) -> Same(V,E,U,G,compose(V,E,W,F,U,G,f,h),compose(V,E,W,F,U,G,g,h)):
  match f g h:
    case Code{fv,fe} Code{gv,ge} Code{hv,he}:
      match eq:
        case (ev,ee):
          (Fn.post_cong(V,W,U,fv,gv,hv,ev),Fn.post_cong(E,F,G,fe,ge,he,ee))

# The public map value pairs its reusable actions with live incidence and
# realization evidence. Code alone is only a candidate description.
type CertifiedMap<-V: Data, -E: Data, -W: Data, -F: Data,
                  -source: Shape<V,E>, -target: Shape<W,F>> is Type:
  Mapping{+code: Code<V,E,W,F>, valid: Valid(V,E,W,F,source,target,code)}

def EqualMap(-V: Data, -E: Data, -W: Data, -F: Data,
             -source: Shape<V,E>, -target: Shape<W,F>,
             f: CertifiedMap<V,E,W,F,source,target>, g: CertifiedMap<V,E,W,F,source,target>) -> Type:
  match f g:
    case Mapping{fc,fv} Mapping{gc,gv}:
      Same(V,E,W,F,fc,gc)

def compose_mapping(-V: Data, -E: Data, -W: Data, -F: Data, -U: Data, -G: Data,
                    +source: Shape<V,E>, +middle: Shape<W,F>, +target: Shape<U,G>,
                    f: CertifiedMap<V,E,W,F,source,middle>, g: CertifiedMap<W,F,U,G,middle,target>) ->
    CertifiedMap<V,E,U,G,source,target>:
  match f g:
    case Mapping{fc,fv} Mapping{gc,gv}:
      Mapping{compose(V,E,W,F,U,G,fc,gc),valid_compose(V,E,W,F,U,G,source,middle,target,fc,gc,fv,gv)}
