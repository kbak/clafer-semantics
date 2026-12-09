import Base
import ./Image.bend as Image
import ../semantic/Function.bend as Fn

# SoSyM Appendix 2 Definitions 6–10: endpoint consistency is stated on original
# referents; the used endpoint is derived through an actual representative.
# [impl->req~dpgraph-referent-image~1]
def descend(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data,
            endpoint: Fn.Code<E,V>, vertices: Image.Code<V,CV,UV>, edges: Image.Code<E,CE,UE>) -> Fn.Code<UE,UV>:
  Fn.compose(UE,V,UV,Fn.compose(UE,E,V,Image.representative(E,CE,UE,edges),endpoint),Image.label(V,CV,UV,vertices))

def Respect(-V: Data, -E: Data, -CV: Data, -CE: Data,
            +endpoint: Fn.Code<E,V>, +vertices: Fn.Code<V,CV>, +edges: Fn.Code<E,CE>) -> Type:
  match endpoint:
    case Fn.Code{end}:
      @+x: E -> @+y: E -> Image.Same(E,CE,edges,x,y) -> Image.Same(V,CV,vertices,end(x),end(y))

def ValueAt(-A: Data, -B: Data, f: Fn.Code<A,B>, -x: A, -y: B) -> Data:
  match f:
    case Fn.Code{run}:
      {y == run(x) : B}

# One original representative and its referent equality can be used by both ends.
type Representative<-E: Data, -CE: Data, -UE: Data, -f: Fn.Code<E,CE>, -code: Image.Code<E,CE,UE>, -e: E> is Data:
  Representative{+used: UE, +occurrence: E,
    +label_eq: ValueAt(E,UE,Image.label(E,CE,UE,code),e,used),
    +representative_eq: ValueAt(UE,E,Image.representative(E,CE,UE,code),used,occurrence),
    +referent_eq: Image.Same(E,CE,f,occurrence,e)}

def representative_finish(-E: Data, -CE: Data, -UE: Data, +f: Fn.Code<E,CE>, +code: Image.Code<E,CE,UE>, +e: E,
                          +h: UE, he: Fn.At(E,UE,Image.label(E,CE,UE,code),e,h),
                          section: Image.SectionAt(E,CE,UE,code,h), factor: Image.FactorPair(E,CE,UE,f,code),
                          r: Fn.RealizationAt(UE,E,Image.representative(E,CE,UE,code),h)) -> Representative<E,CE,UE,f,code,e>:
  match code:
    case Image.Code{Fn.Code{label},embed,Fn.Code{rep}}:
      match r:
        case (x,hx):
          +x: E = x
          +hx: {x == rep(h) : E} = hx
          +he: {h == label(e) : UE} = he
          Representative{h,x,he,hx,
            Image.same_forward(E,CE,UE,f,Image.Code{Fn.Code{label},embed,Fn.Code{rep}},x,e,factor(x,e),
              Equal.trans(UE,label(x),label(rep(h)),label(e),Equal.cong(E,UE,label,x,rep(h),hx),
                Equal.trans(UE,label(rep(h)),h,label(e),section,he)))}

def representative_step(-E: Data, -CE: Data, -UE: Data, +f: Fn.Code<E,CE>, +code: Image.Code<E,CE,UE>, +e: E,
                        representatives: Fn.Realizes(UE,E,Image.representative(E,CE,UE,code)),
                        section: @+h: UE -> Image.SectionAt(E,CE,UE,code,h), factor: Image.FactorPair(E,CE,UE,f,code),
                        r: Fn.RealizationAt(E,UE,Image.label(E,CE,UE,code),e)) -> Representative<E,CE,UE,f,code,e>:
  match code:
    case Image.Code{Fn.Code{l},embed,rep}:
      match r:
        case (h,he):
          +h: UE = h
          representative_finish(E,CE,UE,f,Image.Code{Fn.Code{l},embed,rep},e,h,he,section(h),factor,representatives(h))

# [proof->req~dpgraph-referent-image~1]
def choose(-E: Data, -CE: Data, -UE: Data, +f: Fn.Code<E,CE>, +code: Image.Code<E,CE,UE>,
           labels: Fn.Realizes(E,UE,Image.label(E,CE,UE,code)),
           representatives: Fn.Realizes(UE,E,Image.representative(E,CE,UE,code)),
           section: @+h: UE -> Image.SectionAt(E,CE,UE,code,h), factor: Image.FactorPair(E,CE,UE,f,code), +e: E) ->
    Representative<E,CE,UE,f,code,e>:
  representative_step(E,CE,UE,f,code,e,representatives,section,factor,labels(e))

def label_respect_at(-V: Data, -E: Data, -CV: Data, -UV: Data,
                    +end: Fn.Code<E,V>, +f: Fn.Code<V,CV>, +code: Image.Code<V,CV,UV>, -x: E, -y: E,
                    labels: Image.PairRealizes(V,UV,Image.label(V,CV,UV,code)), factor: Image.FactorPair(V,CV,UV,f,code),
                    injective: Image.Injective(UV,CV,Image.referent(V,CV,UV,code)),
                    pair: Image.Images<E,V,end,x,y>,
                    same: Image.Same(E,CV,Fn.compose(E,V,CV,end,f),x,y)) ->
    Image.Same(E,UV,Fn.compose(E,V,UV,end,Image.label(V,CV,UV,code)),x,y):
  match end f code:
    case Fn.Code{end} Fn.Code{f} Image.Code{Fn.Code{label},embed,rep}:
      match pair:
        case Image.Images{a,b,ha,hb}:
          Equal.trans(UV,label(end(x)),label(a),label(end(y)),Equal.cong(V,UV,label,end(x),a,ha),
            Equal.trans(UV,label(a),label(b),label(end(y)),
              Image.same_backward(V,CV,UV,Fn.Code{f},Image.Code{Fn.Code{label},embed,rep},labels,factor,injective,a,b,
                Equal.trans(CV,f(a),f(end(x)),f(b),Equal.cong(V,CV,f,a,end(x),Equal.sym(V,end(x),a,ha)),
                  Equal.trans(CV,f(end(x)),f(end(y)),f(b),same,Equal.cong(V,CV,f,end(y),b,hb)))),
              Equal.cong(V,UV,label,b,end(y),Equal.sym(V,end(y),b,hb))))

# [proof->req~dpgraph-referent-image~1]
def label_respect(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data,
                  +end: Fn.Code<E,V>, +fv: Fn.Code<V,CV>, +fe: Fn.Code<E,CE>, +vertices: Image.Code<V,CV,UV>,
                  live: Image.PairRealizes(E,V,end),
                  labels: Image.PairRealizes(V,UV,Image.label(V,CV,UV,vertices)), factor: Image.FactorPair(V,CV,UV,fv,vertices),
                  injective: Image.Injective(UV,CV,Image.referent(V,CV,UV,vertices)),
                  respects: Respect(V,E,CV,CE,end,fv,fe), +x: E, +y: E, same: Image.Same(E,CE,fe,x,y)) ->
    Image.Same(E,UV,Fn.compose(E,V,UV,end,Image.label(V,CV,UV,vertices)),x,y):
  match end fv:
    case Fn.Code{run} Fn.Code{f}:
      label_respect_at(V,E,CV,UV,Fn.Code{run},Fn.Code{f},vertices,x,y,labels,factor,injective,live(x,y),respects(x,y,same))

def OnRepresentative(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data,
                     end: Fn.Code<E,V>, vertices: Image.Code<V,CV,UV>, edges: Image.Code<E,CE,UE>, -e: E, -h: UE) -> Data:
  match end vertices edges:
    case Fn.Code{end} Image.Code{Fn.Code{label},embed,vr} Image.Code{el,ee,Fn.Code{rep}}:
      {label(end(rep(h))) == label(end(e)) : UV}

# [proof->req~dpgraph-referent-image~1]
def on_representative(-V: Data, -E: Data, -CV: Data, -CE: Data, -UV: Data, -UE: Data,
                      +end: Fn.Code<E,V>, +fv: Fn.Code<V,CV>, +fe: Fn.Code<E,CE>,
                      +vertices: Image.Code<V,CV,UV>, +edges: Image.Code<E,CE,UE>,
                      live: Image.PairRealizes(E,V,end),
                      labels: Image.PairRealizes(V,UV,Image.label(V,CV,UV,vertices)), factor: Image.FactorPair(V,CV,UV,fv,vertices),
                      injective: Image.Injective(UV,CV,Image.referent(V,CV,UV,vertices)), respects: Respect(V,E,CV,CE,end,fv,fe),
                      +e: E, +h: UE, +r: E,
                      hr: Fn.At(UE,E,Image.representative(E,CE,UE,edges),h,r), same: Image.Same(E,CE,fe,r,e)) ->
    OnRepresentative(V,E,CV,CE,UV,UE,end,vertices,edges,e,h):
  match end vertices edges:
    case Fn.Code{end} Image.Code{Fn.Code{label},embed,vr} Image.Code{el,ee,Fn.Code{rep}}:
      Equal.trans(UV,label(end(rep(h))),label(end(r)),label(end(e)),
        Equal.cong(E,UV,x => label(end(x)),rep(h),r,Equal.sym(E,r,rep(h),hr)),
        label_respect(V,E,CV,CE,UV,Fn.Code{end},fv,fe,Image.Code{Fn.Code{label},embed,vr},live,labels,factor,injective,respects,r,e,same))
