import Base
import ./Inherited.bend as Inherited
import ../integer/Integer.bend as Z
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/span/Span.bend as Raw
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/admitted/Span.bend as Ends

# Reindex endpoints by their ambient embeddings; original supports are unchanged.
def span(-A: Data, -B: Data, -H: Data, -U: Data, q: Raw.Code<A,B,H>, fa: Fn.Code<A,U>, fb: Fn.Code<B,U>) -> Raw.Code<U,U,H>:
  match q fa fb:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Fn.Code{a} Fn.Code{b}:
      Raw.Code{Fn.Code{x => a(s(x))},Fn.Code{x => b(t(x))}}

def typed(-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
  inc: Raw.Code<A,C,H>, ver: Raw.Code<C,B,V>, fb: Fn.Code<B,U>, decode: Fn.Code<U,Z.Integer>) -> Inherited.Code<A,C,B,H,V>:
  Inherited.Code{inc,ver,Fn.compose(B,U,Z.Integer,fb,decode)}

def code(-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
  inc: Raw.Code<A,C,H>, ver: Raw.Code<C,B,V>, fa: Fn.Code<A,U>, +fc: Fn.Code<C,U>, fb: Fn.Code<B,U>, decode: Fn.Code<U,Z.Integer>) -> Inherited.Code<U,U,U,H,V>:
  Inherited.Code{span(A,C,H,U,inc,fa,fc),span(C,B,V,U,ver,fc,fb),decode}

def At(-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
  -inc: Raw.Code<A,C,H>, -ver: Raw.Code<C,B,V>, fa: Fn.Code<A,U>, -fc: Fn.Code<C,U>, -fb: Fn.Code<B,U>, -decode: Fn.Code<U,Z.Integer>, -a: A, -n: Z.Integer) -> Data:
  match fa:
    case Fn.Code{f}: Inherited.Witness<U,U,U,H,V,code(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode),f(a),n>

# [proof->req~formalcd-vc-semantics~1]
def forward(-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
  +inc: Raw.Code<A,C,H>, +ver: Raw.Code<C,B,V>, +fa: Fn.Code<A,U>, +fc: Fn.Code<C,U>, +fb: Fn.Code<B,U>, +decode: Fn.Code<U,Z.Integer>, -a: A, -n: Z.Integer,
  witness: Inherited.Witness<A,C,B,H,V,typed(U,A,C,B,H,V,inc,ver,fb,decode),a,n>) -> At(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,n):
  match inc ver fa fc fb decode:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Raw.Code{Fn.Code{vs},Fn.Code{vt}} Fn.Code{av} Fn.Code{cv} Fn.Code{bv} Fn.Code{d}:
      Inherited.fold(A,C,B,H,V,At(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,n),typed(U,A,C,B,H,V,inc,ver,fb,decode),a,n,
        h => v => owned => joined => decoded => Inherited.witness(U,U,U,H,V,code(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode),av(a),n,h,v,Equal.cong(A,U,av,s(h),a,owned),Equal.cong(C,U,cv,t(h),vs(v),joined),decoded),witness)


# Actual values of the fixed endpoints support live injectivity queries.
type Endpoints<-A: Data, -C: Data, -B: Data, -H: Data, -V: Data, -inc: Raw.Code<A,C,H>, -ver: Raw.Code<C,B,V>, -h: H, -v: V> is Data:
  Endpoints{+source: A, +inc_target: C, +ver_source: C,
    +source_eq: Ends.EqAt(A,H,A,Fn.identity(A),Raw.source(A,C,H,inc),source,h),
    +target_eq: Ends.EqAt(C,H,C,Fn.identity(C),Raw.target(A,C,H,inc),inc_target,h),
    +version_eq: Ends.EqAt(C,V,C,Fn.identity(C),Raw.source(C,B,V,ver),ver_source,v)}

def endpoints(-A: Data, -C: Data, -B: Data, -H: Data, -V: Data, +inc: Raw.Code<A,C,H>, +ver: Raw.Code<C,B,V>, -h: H, -v: V,
  first: Fn.RealizationAt(H,A,Raw.source(A,C,H,inc),h), second: Fn.RealizationAt(H,C,Raw.target(A,C,H,inc),h), third: Fn.RealizationAt(V,C,Raw.source(C,B,V,ver),v)) -> Endpoints<A,C,B,H,V,inc,ver,h,v>:
  match inc ver:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Raw.Code{Fn.Code{vs},vt}:
      match first:
        case (a,ae):
          match second:
            case (c,ce):
              match third:
                case (d,de): Endpoints{a,c,d,ae,ce,de}

type Reflection<-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data, -inc: Raw.Code<A,C,H>, -ver: Raw.Code<C,B,V>, -fa: Fn.Code<A,U>, -fc: Fn.Code<C,U>> is Type:
  Reflection{source_injective: Ambient.Injective(A,U,fa), component_injective: Ambient.Injective(C,U,fc),
    inclusion: Raw.Valid(A,C,H,inc), version_source: Fn.Realizes(V,C,Raw.source(C,B,V,ver))}

def backward_fields(-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
  +inc: Raw.Code<A,C,H>, +ver: Raw.Code<C,B,V>, +fa: Fn.Code<A,U>, +fc: Fn.Code<C,U>, +fb: Fn.Code<B,U>, +decode: Fn.Code<U,Z.Integer>, +a: A, -n: Z.Integer, +h: H, +v: V,
  ai: Ambient.Injective(A,U,fa), ci: Ambient.Injective(C,U,fc),
  owned: Ends.EqAt(H,A,U,Fn.compose(H,A,U,Raw.source(A,C,H,inc),fa),fa,h,a),
  joined: Ends.EqAt(H,V,U,Fn.compose(H,C,U,Raw.target(A,C,H,inc),fc),Fn.compose(V,C,U,Raw.source(C,B,V,ver),fc),h,v),
  decoded: Inherited.Decoded(A,C,B,H,V,typed(U,A,C,B,H,V,inc,ver,fb,decode),v,n),
  actual: Endpoints<A,C,B,H,V,inc,ver,h,v>) -> Inherited.Witness<A,C,B,H,V,typed(U,A,C,B,H,V,inc,ver,fb,decode),a,n>:
  match inc ver fa fc:
    case Raw.Code{Fn.Code{s},Fn.Code{t}} Raw.Code{Fn.Code{vs},vt} Fn.Code{av} Fn.Code{cv}:
      match actual:
        case Endpoints{sa,tc,vc,se,te,ve}:
          Inherited.witness(A,C,B,H,V,typed(U,A,C,B,H,V,inc,ver,fb,decode),a,n,h,v,
            Equal.trans(A,s(h),sa,a,Equal.sym(A,sa,s(h),se),ai(sa,a,Equal.trans(U,av(sa),av(s(h)),av(a),Equal.cong(A,U,av,sa,s(h),se),owned))),
            Equal.trans(C,t(h),tc,vs(v),Equal.sym(C,tc,t(h),te),Equal.trans(C,tc,vc,vs(v),ci(tc,vc,
              Equal.trans(U,cv(tc),cv(t(h)),cv(vc),Equal.cong(C,U,cv,tc,t(h),te),Equal.trans(U,cv(t(h)),cv(vs(v)),cv(vc),joined,Equal.cong(C,U,cv,vs(v),vc,Equal.sym(C,vc,vs(v),ve))))),ve)),decoded)

# [proof->req~formalcd-vc-semantics~1]
def backward(-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
  +inc: Raw.Code<A,C,H>, +ver: Raw.Code<C,B,V>, +fa: Fn.Code<A,U>, +fc: Fn.Code<C,U>, +fb: Fn.Code<B,U>, +decode: Fn.Code<U,Z.Integer>, +a: A, -n: Z.Integer,
  reflection: Reflection<U,A,C,B,H,V,inc,ver,fa,fc>, witness: At(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,n)) -> Inherited.Witness<A,C,B,H,V,typed(U,A,C,B,H,V,inc,ver,fb,decode),a,n>:
  match inc ver fa fc fb decode:
    case Raw.Code{Fn.Code{isource},Fn.Code{itarget}} Raw.Code{Fn.Code{vsource},Fn.Code{vtarget}} Fn.Code{av} Fn.Code{cv} Fn.Code{bv} Fn.Code{dv}:
      match reflection:
        case Reflection{ai,ci,(source,target),version_source}:
          Inherited.fold(U,U,U,H,V,Inherited.Witness<A,C,B,H,V,typed(U,A,C,B,H,V,inc,ver,fb,decode),a,n>,code(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode),av(a),n,
            h => v => owned => joined => decoded => backward_fields(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,n,h,v,ai,ci,owned,joined,decoded,endpoints(A,C,B,H,V,inc,ver,h,v,source(h),target(h),version_source(v))),witness)

def reflect_source(-U: Data, -A: Data, -C: Data, -B: Data, -H: Data, -V: Data,
  +inc: Raw.Code<A,C,H>, +ver: Raw.Code<C,B,V>, +fa: Fn.Code<A,U>, +fc: Fn.Code<C,U>, +fb: Fn.Code<B,U>, +decode: Fn.Code<U,Z.Integer>, -a: A, +actual: A, +same: {actual == a : A}, -n: Z.Integer,
  reflection: Reflection<U,A,C,B,H,V,inc,ver,fa,fc>, witness: At(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,a,n)) -> Inherited.Witness<A,C,B,H,V,typed(U,A,C,B,H,V,inc,ver,fb,decode),a,n>:
  match fa:
    case Fn.Code{av}:
      Inherited.cast_source(A,C,B,H,V,typed(U,A,C,B,H,V,inc,ver,fb,decode),actual,a,same,n,
        backward(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode,actual,n,reflection,
          Inherited.cast_source(U,U,U,H,V,code(U,A,C,B,H,V,inc,ver,fa,fc,fb,decode),av(a),av(actual),Equal.cong(A,U,av,a,actual,Equal.sym(A,actual,a,same)),n,witness)))
