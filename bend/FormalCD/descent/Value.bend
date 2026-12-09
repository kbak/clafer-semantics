import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/referent/Endpoint.bend as Endpoint

# SoSyM 6.1.1-3 and 6.2.5: metadata descends through equal referents.
# The observation can forget name-validity certificates without equating them.
# [impl->req~formalcd-referent-descent~1]
def descend(-A: Data, -B: Data, -H: Data, -M: Data,
            image: Image.Code<A,B,H>, values: Fn.Code<A,M>) -> Fn.Code<H,M>:
  Fn.compose(H,A,M,Image.representative(A,B,H,image),values)

def Observe(-A: Data, -M: Data, -O: Data, values: Fn.Code<A,M>, observation: Fn.Code<M,O>) -> Fn.Code<A,O>:
  Fn.compose(A,M,O,values,observation)

# Equality of actual original and returned metadata actions after observation.
def Preserved(-A: Data, -H: Data, -M: Data, -O: Data,
              labels: Fn.Code<A,H>, original: Fn.Code<A,M>, returned: Fn.Code<H,M>, +observe: Fn.Code<M,O>) -> Type:
  Fn.Same(A,O,Fn.compose(A,H,O,labels,Observe(H,M,O,returned,observe)),Observe(A,M,O,original,observe))

# [impl->req~formalcd-referent-descent~1]
def Compatible(-A: Data, -B: Data, -M: Data, -O: Data,
               +referents: Fn.Code<A,B>, +values: Fn.Code<A,M>, +observation: Fn.Code<M,O>) -> Type:
  @+x: A -> @+y: A -> Image.Same(A,B,referents,x,y) -> Image.Same(A,O,Observe(A,M,O,values,observation),x,y)

# The actual metadata value is evaluated through an original representative.
# [proof->req~formalcd-referent-descent~1]
def realizes(-A: Data, -B: Data, -H: Data, -M: Data,
             +image: Image.Code<A,B,H>, +values: Fn.Code<A,M>,
             representatives: Fn.Realizes(H,A,Image.representative(A,B,H,image)),
             live: Fn.Realizes(A,M,values)) -> Fn.Realizes(H,M,descend(A,B,H,M,image,values)):
  Fn.realize_compose(H,A,M,Image.representative(A,B,H,image),values,representatives,live)

def LabelAt(-A: Data, -B: Data, -H: Data, -M: Data, -O: Data,
            image: Image.Code<A,B,H>, values: Fn.Code<A,M>, observation: Fn.Code<M,O>, -a: A) -> Data:
  match image values observation:
    case Image.Code{Fn.Code{label},embed,Fn.Code{representative}} Fn.Code{value} Fn.Code{observe}:
      {observe(value(representative(label(a)))) == observe(value(a)) : O}

def label_at(-A: Data, -B: Data, -H: Data, -M: Data, -O: Data,
             +referents: Fn.Code<A,B>, +image: Image.Code<A,B,H>, +values: Fn.Code<A,M>, +observation: Fn.Code<M,O>,
             compatible: Compatible(A,B,M,O,referents,values,observation), +a: A,
             representative: Endpoint.Representative<A,B,H,referents,image,a>) -> LabelAt(A,B,H,M,O,image,values,observation,a):
  match image values observation:
    case Image.Code{Fn.Code{label},embed,Fn.Code{rep}} Fn.Code{value} Fn.Code{observe}:
      match representative:
        case Endpoint.Representative{h,r,he,hr,same}:
          Equal.trans(O,observe(value(rep(label(a)))),observe(value(r)),observe(value(a)),
            Equal.cong(A,O,x => observe(value(x)),rep(label(a)),r,
              Equal.trans(A,rep(label(a)),rep(h),r,
                Equal.cong(H,A,rep,label(a),h,Equal.sym(H,h,label(a),he)),Equal.sym(A,r,rep(h),hr))),
            compatible(r,a,same))

# [proof->req~formalcd-referent-descent~1]
def labeling(-A: Data, -B: Data, -H: Data, -M: Data, -O: Data,
             +referents: Fn.Code<A,B>, +image: Image.Code<A,B,H>, +values: Fn.Code<A,M>, +observation: Fn.Code<M,O>,
             valid: Image.Valid<A,B,H,referents,image>, compatible: Compatible(A,B,M,O,referents,values,observation)) ->
    (@+a: A -> LabelAt(A,B,H,M,O,image,values,observation,a)):
  match valid:
    case Image.Valid{labels,referent_values,representatives,factor,injective,section}:
      a => label_at(A,B,H,M,O,referents,image,values,observation,compatible,a,
        Endpoint.choose(A,B,H,referents,image,Image.realize_label(A,H,Image.label(A,B,H,image),labels),representatives,section,factor,a))

# Both descriptions return the same observation at each original occurrence.
# [proof->req~formalcd-referent-descent~1]
def labeling_same(-A: Data, -B: Data, -H: Data, -M: Data, -O: Data,
             +referents: Fn.Code<A,B>, +image: Image.Code<A,B,H>, +values: Fn.Code<A,M>, +observation: Fn.Code<M,O>,
             valid: Image.Valid<A,B,H,referents,image>, compatible: Compatible(A,B,M,O,referents,values,observation)) ->
    Fn.Same(A,O,Fn.compose(A,H,O,Image.label(A,B,H,image),Observe(H,M,O,descend(A,B,H,M,image,values),observation)),Observe(A,M,O,values,observation)):
  match image values observation:
    case Image.Code{Fn.Code{label},embed,Fn.Code{rep}} Fn.Code{value} Fn.Code{observe}:
      labeling(A,B,H,M,O,referents,image,values,observation,valid,compatible)

# Independence concerns semantic observations, not equality of proof records.
# [proof->req~formalcd-referent-descent~1]
def representative_independent(-A: Data, -B: Data, -H: Data, -M: Data, -O: Data,
             +referents: Fn.Code<A,B>, +image: Image.Code<A,B,H>, +values: Fn.Code<A,M>, +observation: Fn.Code<M,O>,
             factor: Image.FactorPair(A,B,H,referents,image), compatible: Compatible(A,B,M,O,referents,values,observation),
             +x: A, +y: A, same: Image.Same(A,H,Image.label(A,B,H,image),x,y)) ->
    Image.Same(A,O,Observe(A,M,O,values,observation),x,y):
  compatible(x,y,Image.same_forward(A,B,H,referents,image,x,y,factor(x,y),same))
